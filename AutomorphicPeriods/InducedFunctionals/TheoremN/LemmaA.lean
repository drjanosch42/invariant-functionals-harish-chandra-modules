module

public import AutomorphicPeriods.InducedFunctionals.Datum
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.GroupTheory.Coset.Basic

/-!
# Lemma A of (Lemma 5.3 of [IndFunct]): Mackey with one double coset, and
Frobenius

Paper label: Lemma 5.3 of [IndFunct], with the induced decomposition
(27) of [IndFunct] and (Coh5).

Statement of [IndFunct]: under (Coh5) `L · K′ = K`, restriction `λ ↦ λ|_{B°}` is an isomorphism
`Hom_L(B, ε) ≅ Hom_{L′}(B°, ε|_{L′})`, where `B = ind_{K′}^K B°` and `L′ = L ∩ K′`.

Encoding:
* `K` is any group (compactness and topology are not used), `ρ : Representation ℂ K B`, `K′, L` subgroups,
  `L′ = L ⊓ K′`, `ε : L →* ℂ`. `B° ⊆ B` is a `K′`-stable subspace (`hB0`).
* `B = ind_{K′}^K B°` ((27) of [IndFunct], "the decomposition into `CK⁰`-isotypic
  pieces") is the internal
  direct sum `B = ⊕_{γ ∈ K/K′} γB°`: the family `translate γ = ρ(g)B°` (`γ = gK′`) is independent (`hindep`) and
  spans (`htop`). This is the algebraic (compactly supported) induction; for `[K : K′] < ∞`, as in [IndFunct], it is
  also the coinduction, which is the "induction and coinduction agreeing" of the proof. Finite index is not
  assumed here.
* `Hom_L(B, ε)` and `Hom_{L′}(B°, ε)` are `Route2.charHom` for the restricted operator families,
  i.e.
  the same interface as `homLB`.
* The proof is direct: injectivity uses only `htop` and (Coh5); surjectivity defines the extension on each
  `γB°` with a representative of `γ` in `L` (exists by (Coh5)) and glues along the direct sum. This is Mackey's
  formula for one double coset plus Frobenius reciprocity, unfolded.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.TheoremN

open Route2 Module

variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B]
  (ρ : Representation ℂ K B) (K' L : Subgroup K) (ε : L →* ℂ) (B0 : Submodule ℂ B)

/-- (Coh5) (Section 5.1 of [IndFunct], key (Coh5) in Section 5.1 of [IndFunct]):
`L · K′ = K`, i.e. `L` meets every coset of `K′ = CK⁰` in `K`.
Statement `def` of a named hypothesis (conventions §4.0, class (i)); trust `-`.
-/
def Coh5 : Prop := ∀ g : K, ∃ l ∈ L, ∃ k ∈ K', g = l * k

/-- `Hom_L(B, ε)`. -/
def homL : Submodule ℂ (Dual ℂ B) := charHom (fun l : L => ρ l) (fun l => ε l)

/-- `ε|_{L′}` on `L′ = L ⊓ K′`. -/
def epsRes (l : ↥(L ⊓ K')) : ℂ := ε ⟨l, (Subgroup.mem_inf.mp l.2).1⟩

variable {K' B0} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0)

/-- The action of `L′` on `B°`. -/
def rhoRes (l : ↥(L ⊓ K')) : End ℂ B0 :=
  (ρ l).restrict (fun b hb => hB0 l (Subgroup.mem_inf.mp l.2).2 b hb)

variable (K')

/-- `Hom_{L′}(B°, ε|_{L′})`. -/
def homLres : Submodule ℂ (Dual ℂ B0) := charHom (rhoRes ρ L hB0) (epsRes K' L ε)

variable {ρ K' L ε hB0}

theorem mem_homL {φ : Dual ℂ B} : φ ∈ homL ρ L ε ↔ ∀ (l : L) v, φ (ρ l v) = ε l * φ v := Iff.rfl

theorem mem_homLres {ψ : Dual ℂ B0} :
    ψ ∈ homLres ρ K' L ε hB0 ↔ ∀ (l : ↥(L ⊓ K')) (b : B0),
      ψ ⟨ρ l b, hB0 l (Subgroup.mem_inf.mp l.2).2 b b.2⟩ = epsRes K' L ε l * ψ b := Iff.rfl

theorem map_eq_of_mem (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) {k : K} (hk : k ∈ K') :
    B0.map (ρ k) = B0 := by
  refine le_antisymm ?_ fun b hb => ?_
  · rintro _ ⟨b, hb, rfl⟩
    exact hB0 k hk b hb
  · refine ⟨ρ k⁻¹ b, hB0 _ (K'.inv_mem hk) b hb, ?_⟩
    change (ρ k * ρ k⁻¹) b = b
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

variable (ρ)

/-- `γB° = ρ(g)B°` for `γ = gK′`. -/
def translate (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) (q : K ⧸ K') : Submodule ℂ B :=
  Quotient.liftOn' q (fun g => B0.map (ρ g)) (by
    intro g h hgh
    have hk : g⁻¹ * h ∈ K' := QuotientGroup.leftRel_apply.mp hgh
    have : h = g * (g⁻¹ * h) := (mul_inv_cancel_left g h).symm
    change B0.map (ρ g) = B0.map (ρ h)
    rw [this, map_mul, Module.End.mul_eq_comp, Submodule.map_comp, map_eq_of_mem hB0 hk])

variable {ρ}

@[simp] theorem translate_mk (g : K) : translate ρ hB0 (g : K ⧸ K') = B0.map (ρ g) := rfl

theorem translate_one : translate ρ hB0 ((1 : K) : K ⧸ K') = B0 := by
  rw [translate_mk, map_one]; exact Submodule.map_id B0

variable (ρ hB0 ε)

/-- Restriction `Hom_L(B, ε) → Hom_{L′}(B°, ε|_{L′})`, `λ ↦ λ|_{B°}`. -/
def resLA : homL ρ L ε →ₗ[ℂ] homLres ρ K' L ε hB0 :=
  (B0.subtype.dualMap).restrict (p := homL ρ L ε) (q := homLres ρ K' L ε hB0) (by
    intro φ hφ l b
    have := hφ ⟨l, (Subgroup.mem_inf.mp l.2).1⟩ (b : B)
    simpa [LinearMap.dualMap_apply, rhoRes, epsRes] using this)

@[simp] theorem resLA_apply (φ : homL ρ L ε) (b : B0) :
    ((resLA ρ ε hB0 φ : homLres ρ K' L ε hB0) : Dual ℂ B0) b = (φ : Dual ℂ B) b := rfl

variable {ρ ε hB0}

/-- Injectivity of restriction: uses `B = Σ γB°` and (Coh5). -/
theorem resLA_injective (htop : iSup (translate ρ hB0) = ⊤)
    (hLK : Coh5 K' L) : Function.Injective (resLA ρ ε hB0) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨φ, hφ⟩ h
  have h0 : ∀ b ∈ B0, φ b = 0 := fun b hb => by
    have := congrArg (fun f : homLres ρ K' L ε hB0 => (f : Dual ℂ B0) ⟨b, hb⟩) h
    simpa using this
  have hall : ∀ q, translate ρ hB0 q ≤ LinearMap.ker φ := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨l, hl, k, hk, rfl⟩ := hLK g
      rw [LinearMap.mem_ker, map_mul, Module.End.mul_apply]
      rw [(mem_homL.mp hφ) ⟨l, hl⟩, h0 _ (hB0 k hk b hb), mul_zero]
  have : LinearMap.ker φ = ⊤ := top_le_iff.mp (htop ▸ iSup_le hall)
  exact Subtype.ext (LinearMap.ker_eq_top.mp this)

/-- A representative in `L` of every coset `γ ∈ K/K′` (Coh5). -/
theorem exists_rep (hLK : Coh5 K' L) (q : K ⧸ K') :
    ∃ l : L, ((l : K) : K ⧸ K') = q := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨l, hl, k, hk, rfl⟩ := hLK g
  refine ⟨⟨l, hl⟩, QuotientGroup.eq.mpr ?_⟩
  simpa using hk

section Surjective

variable (hLK : Coh5 K' L)

/-- The chosen representative. -/
noncomputable def rep (q : K ⧸ K') : L := Classical.choose (exists_rep hLK q)

theorem rep_spec (q : K ⧸ K') : (((rep hLK q : L) : K) : K ⧸ K') = q :=
  Classical.choose_spec (exists_rep hLK q)

theorem translate_eq_rep (q : K ⧸ K') : translate ρ hB0 q = B0.map (ρ (rep hLK q)) := by
  conv_lhs => rw [← rep_spec hLK q]
  rfl

theorem inv_mem_of_mem_translate {q : K ⧸ K'} {x : B} (hx : x ∈ translate ρ hB0 q) :
    ρ ((rep hLK q : K)⁻¹) x ∈ B0 := by
  rw [translate_eq_rep hLK] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  change (ρ ((rep hLK q : K)⁻¹) * ρ (rep hLK q : K)) b ∈ B0
  rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  exact hb

variable (ε) (ψ : Dual ℂ B0)

/-- The extension of `ψ` to `γB°`: `x ↦ ε(l_γ) ψ(ρ(l_γ)⁻¹ x)`. -/
noncomputable def extPiece (q : K ⧸ K') : translate ρ hB0 q →ₗ[ℂ] ℂ :=
  ε (rep hLK q) • (ψ ∘ₗ LinearMap.codRestrict B0
    ((ρ ((rep hLK q : K)⁻¹)).comp (translate ρ hB0 q).subtype)
    (fun x => inv_mem_of_mem_translate hLK x.2))

theorem extPiece_apply (q : K ⧸ K') (x : translate ρ hB0 q) :
    extPiece ε hLK ψ q x =
      ε (rep hLK q) * ψ ⟨ρ ((rep hLK q : K)⁻¹) x, inv_mem_of_mem_translate hLK x.2⟩ := rfl

variable (hindep : iSupIndep (translate ρ hB0)) (htop : iSup (translate ρ hB0) = ⊤)

/-- The glued extension `φ` on `B = ⊕ γB°`. -/
noncomputable def extend : Dual ℂ B := by
  classical
  exact DirectSum.toModule ℂ (K ⧸ K') ℂ (extPiece ε hLK ψ) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (translate ρ hB0))
      ((DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop))).symm.toLinearMap

theorem extend_apply_of_mem {q : K ⧸ K'} {x : B} (hx : x ∈ translate ρ hB0 q) :
    extend ε hLK ψ hindep htop x = extPiece ε hLK ψ q ⟨x, hx⟩ := by
  classical
  unfold extend
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (translate ρ hB0))
      ((DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop))
  have he : e.symm x = DirectSum.lof ℂ (K ⧸ K') (fun q => translate ρ hB0 q) q ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of _ q ⟨x, hx⟩).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, DirectSum.toModule_lof]

variable {ε ψ}

/-- The extension is `L`-equivariant. -/
theorem extend_mem_homL (hψ : ψ ∈ homLres ρ K' L ε hB0) : extend ε hLK ψ hindep htop ∈ homL ρ L ε := by
  intro l v
  have hv : v ∈ iSup (translate ρ hB0) := htop ▸ Submodule.mem_top
  refine Submodule.iSup_induction (translate ρ hB0)
    (motive := fun v => extend ε hLK ψ hindep htop (ρ l v) = ε l * extend ε hLK ψ hindep htop v) hv
    ?_ ?_ ?_
  · intro q v hv
    set r := rep hLK q
    set q' : K ⧸ K' := QuotientGroup.mk ((l * r : L) : K)
    set r' := rep hLK q'
    have hlv : ρ l v ∈ translate ρ hB0 q' := by
      rw [translate_eq_rep hLK] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      refine ⟨b, hb, ?_⟩
      rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
    set m : L := r'⁻¹ * l * r
    have hmK : (m : K) ∈ K' := by
      have h := rep_spec hLK q'
      have : (m : K) = ((r' : L) : K)⁻¹ * ((l * r : L) : K) := by
        simp [m, mul_assoc]
      rw [this]
      exact QuotientGroup.eq.mp h
    have hmem : (m : K) ∈ L ⊓ K' := Subgroup.mem_inf.mpr ⟨m.2, hmK⟩
    have hb : ρ ((r : K)⁻¹) v ∈ B0 := inv_mem_of_mem_translate hLK hv
    rw [extend_apply_of_mem ε hLK ψ hindep htop hlv, extend_apply_of_mem ε hLK ψ hindep htop hv,
      extPiece_apply, extPiece_apply]
    have key : (⟨ρ ((r' : K)⁻¹) (ρ l v), inv_mem_of_mem_translate hLK hlv⟩ : B0) =
        rhoRes ρ L hB0 ⟨m, hmem⟩ ⟨ρ ((r : K)⁻¹) v, hb⟩ := by
      apply Subtype.ext
      change ρ ((r' : K)⁻¹) (ρ l v) = ρ (m : K) (ρ ((r : K)⁻¹) v)
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2
      simp [m, mul_assoc]
    rw [key, hψ ⟨m, hmem⟩ ⟨ρ ((r : K)⁻¹) v, hb⟩]
    have hε : ε r' * ε m = ε l * ε r := by
      rw [← map_mul, ← map_mul]
      congr 1
      simp [m, mul_assoc]
    simp only [epsRes]
    have hmm : (⟨(m : K), (Subgroup.mem_inf.mp hmem).1⟩ : L) = m := rfl
    rw [hmm, ← mul_assoc, hε, mul_assoc]
  · simp
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy, mul_add]

/-- The extension restricts to `ψ` on `B°`. -/
theorem extend_restrict (hψ : ψ ∈ homLres ρ K' L ε hB0) (b : B0) :
    extend ε hLK ψ hindep htop (b : B) = ψ b := by
  have hb : (b : B) ∈ translate ρ hB0 ((1 : K) : K ⧸ K') := by
    rw [translate_one]; exact b.2
  rw [extend_apply_of_mem ε hLK ψ hindep htop hb, extPiece_apply]
  set r := rep hLK ((1 : K) : K ⧸ K')
  have hr : ((r : K))⁻¹ ∈ K' := by
    have := QuotientGroup.eq.mp (rep_spec hLK ((1 : K) : K ⧸ K'))
    simpa using this
  have hmem : ((r⁻¹ : L) : K) ∈ L ⊓ K' := Subgroup.mem_inf.mpr ⟨(r⁻¹).2, by simpa using hr⟩
  have key : (⟨ρ ((r : K)⁻¹) b, inv_mem_of_mem_translate hLK hb⟩ : B0) =
      rhoRes ρ L hB0 ⟨(r⁻¹ : L), hmem⟩ b := by
    apply Subtype.ext
    rfl
  rw [key, hψ ⟨(r⁻¹ : L), hmem⟩ b]
  simp only [epsRes]
  have hmm : (⟨((r⁻¹ : L) : K), (Subgroup.mem_inf.mp hmem).1⟩ : L) = r⁻¹ := rfl
  rw [hmm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

end Surjective

/-- Lemma A (Lemma 5.3 of [IndFunct]) with the decomposition `B = ⊕_{γ ∈ K/K′} γB°`
((27) of [IndFunct]) as the raw hypotheses `hindep`, `htop`: restriction is a linear
equivalence `Hom_L(B, ε) ≃ Hom_{L′}(B°, ε|_{L′})` (`LinearEquiv.ofBijective (resLA …)`, see
`lemmaAEquiv_apply`). An unmapped helper; the printed statement, with the decomposition as the input
`Deferred.BottomInduced`, is `TheoremN.lemmaA` (`TheoremN/LemmaAInduced.lean`). -/
noncomputable def lemmaAEquiv (hindep : iSupIndep (translate ρ hB0)) (htop : iSup (translate ρ hB0) = ⊤)
    (hLK : Coh5 K' L) :
    homL ρ L ε ≃ₗ[ℂ] homLres ρ K' L ε hB0 :=
  LinearEquiv.ofBijective (resLA ρ ε hB0) ⟨resLA_injective htop hLK, fun ψ => by
    refine ⟨⟨extend ε hLK ψ hindep htop, extend_mem_homL hLK hindep htop ψ.2⟩, ?_⟩
    apply Subtype.ext
    ext b
    exact extend_restrict hLK hindep htop ψ.2 b⟩

@[simp] theorem lemmaAEquiv_apply (hindep : iSupIndep (translate ρ hB0))
    (htop : iSup (translate ρ hB0) = ⊤) (hLK : Coh5 K' L)
    (φ : homL ρ L ε) (b : B0) :
    ((lemmaAEquiv hindep htop hLK φ : homLres ρ K' L ε hB0) : Dual ℂ B0) b = (φ : Dual ℂ B) b := rfl

end AutomorphicPeriods.InducedFunctionals.TheoremN
