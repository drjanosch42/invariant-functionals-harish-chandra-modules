module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import AutomorphicPeriods.InducedFunctionals.BC.EndToEnd

/-!
# Non-vacuity witnesses for `MateSquare`/`MateTransport`/`ConcentratedData`/`RhoData`

The inputs of the data are separate theorems
(`idConcentrated_fullyFaithful`, `idConcentrated_iso`, `idRhoDataOf_singleDegree`,
`idRhoDataOf_factorization`, `dblRhoDataOf_singleDegree`, `dblRhoDataOf_factorization`).

The square of identity functors on `ModuleCat ℂ` (all four forgetful functors and both Zuckerman
functors the identity, `σ = 𝟙`; `β = 𝟙`), the transport along the autoequivalence of `ModuleCat ℂ` given by
restriction of scalars along complex conjugation (a non-trivial `Φ`: all four equivalences are the same
twist, commuting strictly with the identity forgetful functors), and the bundle `RhoData` at `M = ℂ`
(`ρ = 𝟙 ≠ 0`). `rhononzero` is then applied: `ρ ≠ 0` for the conjugate datum. The hypotheses of
`bc_scalar` are met at `R₀ = R = idRhoDataOf ℂ` by `ρ_geo = 𝟙`, `Θ = Iso.refl` (so `β = 𝟙`).

Joint witness for `RhoData.rho_eq_smul` and `bc_end_to_end`: the datum
`dblRhoDataOf ℂ` with `Res = dbl : M ↦ M × M` (faithful, `ℂ`-linear, not full, so not an equivalence), at
`Vg = Ig = ℂ`. There `hline` holds on `Mod`-morphisms (`End_ℂ(ℂ) = ℂ`) while the corresponding hypothesis on
`Mod'`-morphisms `V ⟶ I` (`V = I = ℂ²`) fails for every candidate `ρgeo` (`dbl_hom_not_line`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AutomorphicPeriods.InducedFunctionals.BC

open Hyp Deferred

universe v u

/-- The square of identity functors on `X`. -/
def idSquare (X : Type u) [Category.{v} X] : MateSquare X X X X where
  fKC := 𝟭 X
  gKC := 𝟭 X
  adjKC := Adjunction.id
  fKL := 𝟭 X
  fCT := 𝟭 X
  fLT := 𝟭 X
  gLT := 𝟭 X
  adjLT := Adjunction.id
  σ := 𝟙 _

theorem idSquare_beta (X : Type u) [Category.{v} X] (M : X) : (idSquare X).beta.app M = 𝟙 M := by
  dsimp [MateSquare.beta, idSquare, mateEquiv]
  simp

/-- The transport of the identity square along an autoequivalence `E` (all four equivalences `E`,
commuting strictly with the identity forgetful functors). -/
def idTransport {X : Type u} [Category.{v} X] (E : X ≌ X) :
    MateTransport (idSquare X) (idSquare X) where
  eK := E
  eC := E
  eL := E
  eT := E
  τKC := Iso.refl _
  τKL := Iso.refl _
  τCT := Iso.refl _
  τLT := Iso.refl _
  coh k := by simp [idSquare]

/-- Restriction of scalars along complex conjugation, an autoequivalence of `ModuleCat ℂ`. -/
noncomputable def conjTwist : ModuleCat.{0} ℂ ≌ ModuleCat.{0} ℂ :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv Complex.conjAe.toRingEquiv

/-- `ConcentratedData` for the identity (every object is concentrated). -/
def idConcentrated (X : Type u) [Category.{v} X] : ConcentratedData X X where
  ι := 𝟭 X
  Hs := 𝟭 X

theorem idConcentrated_fullyFaithful (X : Type u) [Category.{v} X] :
    PlacementFullyFaithful (idConcentrated X) :=
  ⟨inferInstanceAs (𝟭 X).Full, inferInstanceAs (𝟭 X).Faithful⟩

theorem idConcentrated_iso (X : Type u) [Category.{v} X] : ConcentratedIso (idConcentrated X) :=
  ⟨⟨fun _ _ => Iso.refl _, fun _ _ f => by simp [idConcentrated]⟩⟩

/-- `RhoData` over the identity square of `ModuleCat ℂ` at an arbitrary module `M`, with `ρ = 𝟙`. -/
def idRhoDataOf (M : ModuleCat.{0} ℂ) : RhoData (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ)
    (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) where
  S := idSquare _
  M := M
  cd := idConcentrated _
  Res := 𝟭 _
  resFaithful := inferInstanceAs (𝟭 _).Faithful
  resZero := inferInstance
  V := M
  I := M
  Z := M
  ρ := 𝟙 _
  g := 𝟙 _
  b := Iso.refl _
  D1 := Iso.refl _
  D2 := Iso.refl _
  hρ := by simp; rfl

theorem idRhoDataOf_singleDegree (M : ModuleCat.{0} ℂ) : ZuckermanSingleDegree (idRhoDataOf M) :=
  ⟨Functor.obj_mem_essImage _ _, Functor.obj_mem_essImage _ _⟩

theorem idRhoDataOf_factorization (M : ModuleCat.{0} ℂ) :
    DeltaAlphaFactorization (idRhoDataOf M) :=
  ⟨by simp [idRhoDataOf, idConcentrated, idSquare_beta]; rfl⟩

theorem idRhoDataOf_ρ_ne_zero : (idRhoDataOf (ModuleCat.of ℂ ℂ)).ρ ≠ 0 := by
  intro h
  have := congrArg (fun f => f.hom (1 : ℂ)) (show (𝟙 (ModuleCat.of ℂ ℂ)) = 0 from h)
  simp at this

/-- `rhononzero` applied to the conjugation transport (`Φ = idTransport conjTwist`, `Ξ = refl`):
the datum at the conjugate module has `ρ ≠ 0`. All hypotheses of `rhononzero` are met non-trivially
(`ρ = 𝟙 ≠ 0` at `M = ℂ`, a non-trivial autoequivalence `Φ`). -/
theorem rhononzero_witness :
    (idRhoDataOf (conjTwist.functor.obj (ModuleCat.of ℂ ℂ))).ρ ≠ 0 :=
  rhononzero (idRhoDataOf (ModuleCat.of ℂ ℂ)) (idRhoDataOf (conjTwist.functor.obj (ModuleCat.of ℂ ℂ)))
    (idConcentrated_fullyFaithful _) (idConcentrated_iso _) (idRhoDataOf_singleDegree _)
    (idRhoDataOf_factorization _) (idConcentrated_fullyFaithful _) (idConcentrated_iso _)
    (idRhoDataOf_singleDegree _) (idRhoDataOf_factorization _)
    ⟨⟨idTransport conjTwist, MateTransport.refl _, ⟨Iso.refl _⟩⟩⟩ ⟨idRhoDataOf_ρ_ne_zero⟩

/-- `bc_scalar` itself applied at the identity datum `R₀ = R = idRhoDataOf ℂ` (`ρ = 𝟙 ≠ 0`,
`Φ = Ξ = MateTransport.refl`): `hline` is `End_ℂ(ℂ) = ℂ` (every morphism `ℂ ⟶ ℂ` is the scalar
`f(1)` times `𝟙`), `ΘK = Θs = Iso.refl`, `ρ_geo = 𝟙`; `β = 𝟙`. -/
theorem bc_scalar_witness :
    ∃ c : ℂ, c ≠ 0 ∧ (Iso.refl (ModuleCat.of ℂ ℂ)).hom ≫
      (idRhoDataOf (ModuleCat.of ℂ ℂ)).cd.Hs.map
        ((idRhoDataOf (ModuleCat.of ℂ ℂ)).S.beta.app (idRhoDataOf (ModuleCat.of ℂ ℂ)).M) =
      c • (𝟙 (ModuleCat.of ℂ ℂ) ≫ (Iso.refl (ModuleCat.of ℂ ℂ)).hom) := by
  refine bc_scalar (idRhoDataOf (ModuleCat.of ℂ ℂ)) (idRhoDataOf (ModuleCat.of ℂ ℂ))
    (idConcentrated_fullyFaithful _) (idConcentrated_iso _) (idRhoDataOf_singleDegree _)
    (idRhoDataOf_factorization _) (idConcentrated_fullyFaithful _) (idConcentrated_iso _)
    (idRhoDataOf_singleDegree _) (idRhoDataOf_factorization _)
    ⟨⟨MateTransport.refl _, MateTransport.refl _, ⟨Iso.refl _⟩⟩⟩ ⟨idRhoDataOf_ρ_ne_zero⟩
    (Iso.refl (ModuleCat.of ℂ ℂ)) (Iso.refl (ModuleCat.of ℂ ℂ)) (𝟙 (ModuleCat.of ℂ ℂ)) ⟨?_⟩
  intro f
  refine ⟨f.hom 1, ?_⟩
  ext
  simp [ModuleCat.hom_smul]

/-- The doubling functor `M ↦ M × M` on `ModuleCat ℂ` (faithful, `ℂ`-linear, not full). -/
noncomputable def dbl : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℂ where
  obj M := ModuleCat.of ℂ (M × M)
  map f := ModuleCat.ofHom (f.hom.prodMap f.hom)

instance dbl_faithful : dbl.Faithful where
  map_injective {X Y} f g h := by
    ext x
    exact congrArg (fun k => (k.hom (x, 0)).1) h

theorem dbl_map_smul {X Y : ModuleCat.{0} ℂ} (c : ℂ) (f : X ⟶ Y) : dbl.map (c • f) = c • dbl.map f := by
  ext x; rfl

/-- `RhoData` over the identity square of `ModuleCat ℂ` at `M`, with `Res = dbl` and `ρ = 𝟙`. -/
noncomputable def dblRhoDataOf (M : ModuleCat.{0} ℂ) : RhoData (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ)
    (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) where
  S := idSquare _
  M := M
  cd := idConcentrated _
  Res := dbl
  resFaithful := dbl_faithful
  resZero := ⟨fun X Y => by ext x; rfl⟩
  V := dbl.obj M
  I := dbl.obj M
  Z := dbl.obj M
  ρ := 𝟙 _
  g := 𝟙 _
  b := Iso.refl _
  D1 := Iso.refl _
  D2 := Iso.refl _
  hρ := (by simp : 𝟙 (dbl.obj M) = 𝟙 (dbl.obj M) ≫ 𝟙 (dbl.obj M) ≫ 𝟙 (dbl.obj M))

theorem dblRhoDataOf_singleDegree (M : ModuleCat.{0} ℂ) : ZuckermanSingleDegree (dblRhoDataOf M) :=
  ⟨Functor.obj_mem_essImage _ _, Functor.obj_mem_essImage _ _⟩

theorem dblRhoDataOf_factorization (M : ModuleCat.{0} ℂ) :
    DeltaAlphaFactorization (dblRhoDataOf M) := by
  refine ⟨?_⟩
  simp only [dblRhoDataOf, idConcentrated, idSquare_beta, Iso.refl_hom]
  exact (dbl.map_id M).symm

theorem dblRhoDataOf_ρ_ne_zero : (dblRhoDataOf (ModuleCat.of ℂ ℂ)).ρ ≠ 0 := by
  intro h
  have := congrArg (fun f => (f.hom ((1 : ℂ), (0 : ℂ))).1)
    (show (𝟙 (dbl.obj (ModuleCat.of ℂ ℂ))) = 0 from h)
  exact one_ne_zero this

/-- `hline` on `Mod`-morphisms at `Vg = Ig = ℂ`: `End_ℂ(ℂ) = ℂ`. -/
theorem hline_C (f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ) : ∃ c : ℂ, f = c • 𝟙 _ := by
  refine ⟨f.hom 1, ?_⟩
  ext
  simp [ModuleCat.hom_smul]

/-- `Hom_ℂ(ℂ², ℂ²)` is not a line. -/
theorem not_line_C2 (ρ' : ModuleCat.of ℂ (ℂ × ℂ) ⟶ ModuleCat.of ℂ (ℂ × ℂ)) :
    ¬ ∀ f : ModuleCat.of ℂ (ℂ × ℂ) ⟶ ModuleCat.of ℂ (ℂ × ℂ), ∃ c : ℂ, f = c • ρ' := by
  intro h
  let P : ModuleCat.of ℂ (ℂ × ℂ) ⟶ ModuleCat.of ℂ (ℂ × ℂ) :=
    ModuleCat.ofHom ((LinearMap.inl ℂ ℂ ℂ) ∘ₗ (LinearMap.fst ℂ ℂ ℂ))
  obtain ⟨c₁, h₁⟩ := h (𝟙 _)
  obtain ⟨c₂, h₂⟩ := h P
  have h₃ : c₁ • P = c₂ • 𝟙 _ := by rw [h₁, h₂]; exact smul_comm _ _ _
  have e1 := congrArg (fun f => (f.hom ((0 : ℂ), (1 : ℂ))).2) h₃
  simp [P] at e1
  subst e1
  have e2 := congrArg (fun f => (f.hom ((1 : ℂ), (0 : ℂ))).1) h₂
  simp [P] at e2

/-- The hypothesis `hline` in its former (`Mod'`) form fails for the doubled datum: no morphism
`ρ' : V ⟶ I` (`V = I = ℂ²`) spans `Hom_{Mod'}(V, I)`. -/
theorem dbl_hom_not_line (ρ' : (dblRhoDataOf (ModuleCat.of ℂ ℂ)).V ⟶ (dblRhoDataOf (ModuleCat.of ℂ ℂ)).I) :
    ¬ ∀ f : (dblRhoDataOf (ModuleCat.of ℂ ℂ)).V ⟶ (dblRhoDataOf (ModuleCat.of ℂ ℂ)).I,
      ∃ c : ℂ, f = c • ρ' :=
  not_line_C2 ρ'

/-- `RhoData.rho_eq_smul` at the doubled datum: `hline` on `Mod`-morphisms only. -/
theorem rho_eq_smul_witness :
    ∃ c : ℂ, c ≠ 0 ∧ (dblRhoDataOf (ModuleCat.of ℂ ℂ)).ρ =
      c • (((dblRhoDataOf (ModuleCat.of ℂ ℂ)).D1.hom ≫ dbl.map (Iso.refl _).inv) ≫
        dbl.map (𝟙 (ModuleCat.of ℂ ℂ)) ≫ (dbl.map (Iso.refl (ModuleCat.of ℂ ℂ)).hom ≫
          (dblRhoDataOf (ModuleCat.of ℂ ℂ)).b.hom ≫ (dblRhoDataOf (ModuleCat.of ℂ ℂ)).D2.inv)) :=
  (dblRhoDataOf (ModuleCat.of ℂ ℂ)).rho_eq_smul (idConcentrated_fullyFaithful _)
    (idConcentrated_iso _) (dblRhoDataOf_singleDegree _) (dblRhoDataOf_factorization _) dbl_map_smul
    (Iso.refl _) (Iso.refl _) (𝟙 _) ⟨hline_C⟩ dblRhoDataOf_ρ_ne_zero

/-- `bc_end_to_end` applied jointly: `R₀ = idRhoDataOf ℂ`, `R = dblRhoDataOf ℂ` (`Res = dbl`),
`Φ = Ξ = refl`, `Θ_K = Θ_* = Iso.refl`, `ρ_geo = 𝟙`, `hline` from `End_ℂ(ℂ) = ℂ`;
`aug_s = aug^geo_s = Λ_s = pr₁`, `w = (1, 0)`, `ℓ = 1`, `p = 1`, `a = a' = 1`, `E = ∅`. -/
theorem bc_end_to_end_witness :
    (∃ κ : ℂ, κ ≠ 0 ∧ ∀ s : ℂ, (fun _ => (1 : ℂ)) s = κ * (fun _ => (1 : ℂ)) s) ∧
      (∀ s : ℂ, (fun _ => (1 : ℂ)) s = 0 → s ∈ (∅ : Set ℂ)) ∧ (∃ s : ℂ, (fun _ => (1 : ℂ)) s ≠ 0) ∧
      ∀ s ∉ (∅ : Set ℂ), (fun _ => LinearMap.fst ℂ ℂ ℂ : ℂ → Module.Dual ℂ (ℂ × ℂ)) s ≠ 0 := by
  have hfst : (LinearMap.fst ℂ ℂ ℂ : Module.Dual ℂ (ℂ × ℂ)) ≠ 0 := by
    intro h
    have := congrArg (fun f => f ((1 : ℂ), (0 : ℂ))) h
    simp at this
  exact bc_end_to_end (idRhoDataOf (ModuleCat.of ℂ ℂ)) (dblRhoDataOf (ModuleCat.of ℂ ℂ))
    (idConcentrated_fullyFaithful _) (idConcentrated_iso _) (idRhoDataOf_singleDegree _)
    (idRhoDataOf_factorization _) (idConcentrated_fullyFaithful _) (idConcentrated_iso _)
    (dblRhoDataOf_singleDegree _) (dblRhoDataOf_factorization _)
    ⟨⟨MateTransport.refl _, MateTransport.refl _, ⟨Iso.refl _⟩⟩⟩ ⟨idRhoDataOf_ρ_ne_zero⟩
    dbl_map_smul (Iso.refl _) (Iso.refl _) (𝟙 (ModuleCat.of ℂ ℂ)) ⟨hline_C⟩
    (fun _ => LinearMap.fst ℂ ℂ ℂ) (fun _ => LinearMap.fst ℂ ℂ ℂ) (fun _ => hfst)
    ⟨fun _ => ⟨1, fun x => by rw [one_mul]; rfl⟩⟩
    ((1 : ℂ), (0 : ℂ)) 1 one_ne_zero (fun _ => rfl) (Polynomial.C 1)
    ⟨fun _ => by rw [Polynomial.eval_C]; rfl⟩
    (fun _ => hfst) (a := fun _ => 1) (a' := fun _ => 1)
    ⟨fun _ => LinearMap.ext fun _ => (one_smul ℂ _).symm,
      fun _ => LinearMap.ext fun _ => (one_smul ℂ _).symm⟩
    (by simp) ⟨fun _ _ => one_ne_zero⟩ (fun _ => (one_smul ℂ _).symm)

end AutomorphicPeriods.InducedFunctionals.BC
