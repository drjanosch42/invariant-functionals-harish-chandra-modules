module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Transport of mates along equivalences (Proposition 6.21 of [IndFunct])

Source: Proposition 6.21 of [IndFunct], proof, third paragraph: "An equivalence commuting
with
the forgetful functors commutes with their right adjoints and carries mates to mates; so `Φ` carries
`β^equi_{μ₀}` to `β^equi_μ`", used to deduce that `β^equi_μ(M_{x,μ}) ≠ 0` if `β^equi_{μ₀}(M_{x,μ₀}) ≠ 0`.

Abstraction. The four equivariant derived categories `D(A,H)`, `H ∈ {K, C, L, 1}`, of
Pandžić 2007 §2.3 are four categories with zero morphisms `K, C, L, T`; the forgetful functors are
`fKC, fKL, fCT, fLT`, the equivariant Zuckerman functors are the right adjoints `gKC` of `fKC` and `gLT` of
`fLT` (Pandžić 2007, 3.1.3, 3.1.5), and `σ : fKL ⋙ fLT ⟶ fKC ⋙ fCT` is the identification of the two
composite forgetful functors. `β^equi` is the mate of `σ` (`MateSquare.beta`). A functor `Φ` of
the paper is a quadruple of equivalences with isomorphisms `τ` (commuting with the forgetful functors) and
the coherence `coh` of `σ` with the `τ`'s (the paper's equality of composites of forgetful functors).

The theorem proved is the direction used in the paper: `β_{μ₀}(X) ≠ 0 ⇒ β_μ(Φ X) ≠ 0`
(`MateTransport.beta_ne_zero`). The converse follows by applying the theorem to the inverse transport; it is
not formalized (not used).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AutomorphicPeriods.InducedFunctionals.BC

universe v u

/-- A commuting square of categories with forgetful functors `fKC, fKL, fCT, fLT`, right adjoints
`gKC ⊣` and `gLT` of `fKC` and `fLT`, and the identification `σ` of the two composites. Corresponds to
the diagram `(𝔤,K) → (𝔤,L)`, `(𝔤,C) → (𝔤,1)` of Lemma 6.16 of [IndFunct](ii), (iii). -/
structure MateSquare (K C L T : Type u) [Category.{v} K] [Category.{v} C] [Category.{v} L]
    [Category.{v} T] where
  fKC : K ⥤ C
  gKC : C ⥤ K
  adjKC : fKC ⊣ gKC
  fKL : K ⥤ L
  fCT : C ⥤ T
  fLT : L ⥤ T
  gLT : T ⥤ L
  adjLT : fLT ⊣ gLT
  σ : fKL ⋙ fLT ⟶ fKC ⋙ fCT

namespace MateSquare

variable {K C L T : Type u} [Category.{v} K] [Category.{v} C] [Category.{v} L] [Category.{v} T]
  (S : MateSquare K C L T)

/-- `β^equi = fKL ∘ gKC ⟶ gLT ∘ fCT`, the mate of `σ` (Lemma 6.16 of [IndFunct](ii)). -/
def beta : S.gKC ⋙ S.fKL ⟶ S.fCT ⋙ S.gLT := mateEquiv S.adjKC S.adjLT S.σ

/-- The transpose of `β` under `fLT ⊣ gLT`:
`fLT(fKL(gKC X)) → fKC(gKC X) → X` read through `σ`. -/
def transpose (X : C) : S.fLT.obj (S.fKL.obj (S.gKC.obj X)) ⟶ S.fCT.obj X :=
  S.σ.app (S.gKC.obj X) ≫ S.fCT.map (S.adjKC.counit.app X)

theorem fLT_map_beta_counit (X : C) :
    S.fLT.map (S.beta.app X) ≫ S.adjLT.counit.app (S.fCT.obj X) = S.transpose X :=
  mateEquiv_counit S.adjKC S.adjLT S.σ X

variable [HasZeroMorphisms L] [HasZeroMorphisms T]

/-- `β_X = 0 ⇔` its transpose vanishes. -/
theorem beta_app_eq_zero_iff (X : C) : S.beta.app X = 0 ↔ S.transpose X = 0 := by
  have : S.fLT.IsLeftAdjoint := S.adjLT.isLeftAdjoint
  have h := S.fLT_map_beta_counit X
  constructor
  · intro h0; rw [← h, h0]; simp
  · intro h0
    have : (S.adjLT.homEquiv _ _).symm (S.beta.app X) = (S.adjLT.homEquiv _ _).symm 0 := by
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h, h0]; simp
    exact (S.adjLT.homEquiv _ _).symm.injective this

end MateSquare

/-- `β_X ≠ 0` is invariant under isomorphisms `X ≅ Y` of the argument (naturality of `β`). -/
theorem MateSquare.beta_ne_zero_of_iso {C L T K : Type u} [Category.{v} K] [Category.{v} C]
    [Category.{v} L] [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T]
    (S : MateSquare K C L T) {X Y : C} (e : X ≅ Y) (h : S.beta.app X ≠ 0) : S.beta.app Y ≠ 0 := by
  intro h0
  apply h
  have n := S.beta.naturality e.hom
  simp only [Functor.comp_map, h0, Limits.comp_zero] at n
  have h1 : S.beta.app X ≫ (S.fCT ⋙ S.gLT).map e.hom = 0 := n.symm
  calc S.beta.app X = (S.beta.app X ≫ (S.fCT ⋙ S.gLT).map e.hom) ≫ (S.fCT ⋙ S.gLT).map e.inv := by
        rw [Category.assoc, ← Functor.map_comp]; simp
    _ = 0 := by rw [h1]; simp

/-- A transport `Φ` from `S` to `S'` (the functor `Φ` of the proof of
Proposition 6.21 of [IndFunct]): four
equivalences, isomorphisms commuting with the four forgetful functors, and the coherence of the
identifications `σ`, `σ'` (the paper's equality of the composite forgetful functors, transported). -/
structure MateTransport {K C L T K' C' L' T' : Type u} [Category.{v} K] [Category.{v} C]
    [Category.{v} L] [Category.{v} T] [Category.{v} K'] [Category.{v} C'] [Category.{v} L']
    [Category.{v} T'] (S : MateSquare K C L T) (S' : MateSquare K' C' L' T') where
  eK : K ≌ K'
  eC : C ≌ C'
  eL : L ≌ L'
  eT : T ≌ T'
  τKC : S.fKC ⋙ eC.functor ≅ eK.functor ⋙ S'.fKC
  τKL : S.fKL ⋙ eL.functor ≅ eK.functor ⋙ S'.fKL
  τCT : S.fCT ⋙ eT.functor ≅ eC.functor ⋙ S'.fCT
  τLT : S.fLT ⋙ eT.functor ≅ eL.functor ⋙ S'.fLT
  coh : ∀ k : K, τLT.hom.app (S.fKL.obj k) ≫ S'.fLT.map (τKL.hom.app k) ≫ S'.σ.app (eK.functor.obj k) =
    eT.functor.map (S.σ.app k) ≫ τCT.hom.app (S.fKC.obj k) ≫ S'.fCT.map (τKC.hom.app k)

namespace MateTransport

variable {K C L T K' C' L' T' : Type u} [Category.{v} K] [Category.{v} C]
    [Category.{v} L] [Category.{v} T] [Category.{v} K'] [Category.{v} C'] [Category.{v} L']
    [Category.{v} T'] {S : MateSquare K C L T} {S' : MateSquare K' C' L' T'}
    [HasZeroMorphisms L] [HasZeroMorphisms T] [HasZeroMorphisms L'] [HasZeroMorphisms T']
    (Φ : MateTransport S S')

/-- The comparison `Φ_K(gKC X) → g'KC(Φ_C X)` (the adjunct of the counit). -/
def theta (X : C) : Φ.eK.functor.obj (S.gKC.obj X) ⟶ S'.gKC.obj (Φ.eC.functor.obj X) :=
  (S'.adjKC.homEquiv _ _) ((Φ.τKC.inv.app (S.gKC.obj X)) ≫ Φ.eC.functor.map (S.adjKC.counit.app X))

omit [HasZeroMorphisms L] [HasZeroMorphisms T] [HasZeroMorphisms L'] [HasZeroMorphisms T'] in
theorem fKC_theta_counit (X : C) :
    S'.fKC.map (Φ.theta X) ≫ S'.adjKC.counit.app _ =
      Φ.τKC.inv.app (S.gKC.obj X) ≫ Φ.eC.functor.map (S.adjKC.counit.app X) := by
  have h := (S'.adjKC.homEquiv _ _).symm_apply_apply
    ((Φ.τKC.inv.app (S.gKC.obj X)) ≫ Φ.eC.functor.map (S.adjKC.counit.app X))
  rw [Adjunction.homEquiv_counit] at h
  exact h

omit [HasZeroMorphisms L] [HasZeroMorphisms T] [HasZeroMorphisms L'] [HasZeroMorphisms T'] in
/-- The key identity: `Φ_T(transpose_X) ≫ τ = ⋯ ≫ transpose'_{Φ X}`. -/
theorem eT_transpose (X : C) :
    Φ.eT.functor.map (S.transpose X) ≫ Φ.τCT.hom.app X =
      Φ.τLT.hom.app (S.fKL.obj (S.gKC.obj X)) ≫
        S'.fLT.map (Φ.τKL.hom.app (S.gKC.obj X) ≫ S'.fKL.map (Φ.theta X)) ≫
          S'.transpose (Φ.eC.functor.obj X) := by
  have n := Φ.τCT.hom.naturality (S.adjKC.counit.app X)
  have nσ := S'.σ.naturality (Φ.theta X)
  have c := Φ.coh (S.gKC.obj X)
  have hθ := congrArg S'.fCT.map (Φ.fKC_theta_counit X)
  simp only [Functor.map_comp, Functor.comp_map, Functor.comp_obj] at n nσ c hθ ⊢
  unfold MateSquare.transpose
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% nσ, hθ]
  rw [reassoc_of% c]
  simp only [← S'.fCT.map_comp_assoc, Iso.hom_inv_id_app]
  erw [Functor.map_id, Category.id_comp]
  exact congrArg (Φ.eT.functor.map (S.σ.app _) ≫ ·) n

/-- **Transport of vanishing** (core of Proposition 6.21 of [IndFunct], third paragraph): if
`β'_{Φ X} = 0` then `β_X = 0`. -/
theorem beta_eq_zero_of_beta_eq_zero (X : C) (h : S'.beta.app (Φ.eC.functor.obj X) = 0) :
    S.beta.app X = 0 := by
  rw [S.beta_app_eq_zero_iff]
  have h1 := (S'.beta_app_eq_zero_iff _).1 h
  have h2 := Φ.eT_transpose X
  rw [h1, Limits.comp_zero, Limits.comp_zero] at h2
  have h3 : Φ.eT.functor.map (S.transpose X) = 0 := by
    have := (cancel_mono (Φ.τCT.hom.app X)).1 (h2.trans (Limits.zero_comp).symm)
    exact this
  exact Functor.zero_of_map_zero _ _ h3

/-- **`β_X ≠ 0 ⇒ β'_{Φ X} ≠ 0`**, the direction used in Proposition 6.21 of [IndFunct] (from
`μ₀ = 0` to `μ`). -/
theorem beta_ne_zero (X : C) (h : S.beta.app X ≠ 0) : S'.beta.app (Φ.eC.functor.obj X) ≠ 0 :=
  fun h' => h (Φ.beta_eq_zero_of_beta_eq_zero X h')

end MateTransport

/-- The identity transport of a square (the case of a trivial character twist). -/
def MateTransport.refl {K C L T : Type u} [Category.{v} K] [Category.{v} C] [Category.{v} L]
    [Category.{v} T] (S : MateSquare K C L T) : MateTransport S S where
  eK := CategoryTheory.Equivalence.refl
  eC := CategoryTheory.Equivalence.refl
  eL := CategoryTheory.Equivalence.refl
  eT := CategoryTheory.Equivalence.refl
  τKC := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  τKL := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  τCT := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  τLT := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  coh k := by simp [CategoryTheory.Equivalence.refl]

end AutomorphicPeriods.InducedFunctionals.BC

