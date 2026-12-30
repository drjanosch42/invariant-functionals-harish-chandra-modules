module

public import AutomorphicPeriods.InducedFunctionals.Route2.Rigidity
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The datum of (Section 2.1 of [IndFunct]): `W_ψ(V)`, `Hom_{𝔥,L}(V, ψ)`, bottom layer,
restriction from `V^∞`

[IndFunct]: `W_ψ(V)` and `Hom_{𝔥,L}(V, ψ)` as the dual of
`V / W_ψ(V)` (Section 2.1 of [IndFunct]), bottom-layer generation
(1) of [IndFunct] and the injectivity
equivalence after it, the restriction (3) of [IndFunct] and its injectivity by
density.

Nothing here uses [MultOne].
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Datum

open Route2 Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

section General

variable {ι : Type*} (ρ : ι → Module.End ℂ V) (χ : ι → ℂ)

/-- `W_ψ(V)`: the span of the vectors `ρ i v − χ i • v` (Section 2.1 of [IndFunct]). -/
def coinvSpan : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ i v, x = ρ i v - χ i • v}

/-- `Hom_{𝔥,L}(V, ψ)` is the dual of `V / W_ψ(V)`: a functional lies in `charHom ρ χ` iff it vanishes
on `W_ψ(V)`. -/
theorem mem_charHom_iff_le_ker (φ : Module.Dual ℂ V) :
    φ ∈ charHom ρ χ ↔ coinvSpan ρ χ ≤ LinearMap.ker φ := by
  constructor
  · intro h
    refine Submodule.span_le.mpr ?_
    rintro x ⟨i, v, rfl⟩
    have := h i v
    simp [LinearMap.mem_ker, this]
  · intro h i v
    have hx : ρ i v - χ i • v ∈ coinvSpan ρ χ := Submodule.subset_span ⟨i, v, rfl⟩
    have := h hx
    simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at this
    exact sub_eq_zero.mp this

variable {ρ χ}

/-- **(C1) ⇒ (C4)**: if `V = B + W_ψ(V)`, an element of `Hom_{𝔥,L}(V, ψ)` vanishing on `B` is zero.
-/
theorem eq_zero_of_restrict_eq_zero {B : Submodule ℂ V} (hV : B ⊔ coinvSpan ρ χ = ⊤)
    {φ : Module.Dual ℂ V} (hφ : φ ∈ charHom ρ χ) (hBk : B ≤ LinearMap.ker φ) :
    φ = 0 := by
  have hW := (mem_charHom_iff_le_ker ρ χ φ).mp hφ
  have htop : LinearMap.ker φ = ⊤ := top_le_iff.mp (hV ▸ sup_le hBk hW)
  exact LinearMap.ker_eq_top.mp htop

/-- **(C1), both forms** ((1) of [IndFunct] and the equivalence after it):
`B ⊔ W_ψ(V) = ⊤` iff every element of
`Hom_{𝔥,L}(V, ψ)` vanishing on `B` is zero. The converse uses that functionals separate the quotient
`V/(B + W_ψ(V))` (`Submodule.exists_le_ker_of_lt_top`). -/
theorem sup_coinvSpan_eq_top_iff (B : Submodule ℂ V) :
    B ⊔ coinvSpan ρ χ = ⊤ ↔
      ∀ φ ∈ charHom ρ χ, B ≤ LinearMap.ker φ → φ = 0 := by
  constructor
  · intro hV φ hφ hB
    exact eq_zero_of_restrict_eq_zero hV hφ hB
  · intro h
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := (B ⊔ coinvSpan ρ χ).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    exact hf0 (h f ((mem_charHom_iff_le_ker ρ χ f).mpr (le_trans le_sup_right hf))
      (le_trans le_sup_left hf))

end General

section BottomLayer

variable {ιh ιL : Type*} (ρh : ιh → Module.End ℂ V) (dψ : ιh → ℂ)
  (ρL : ιL → Module.End ℂ V) (ε : ιL → ℂ)

/-- `Hom_{𝔥,L}(V, ψ)` for the character `ψ = (dψ, ε)` of `(𝔥, L)`. -/
abbrev homHL : Submodule ℂ (Module.Dual ℂ V) := charHom (Sum.elim ρh ρL) (Sum.elim dψ ε)

/-- `W_ψ(V)`, the span of the `Xv − dψ(X)v` and `lv − ε(l)v`. -/
abbrev Wpsi : Submodule ℂ V := coinvSpan (Sum.elim ρh ρL) (Sum.elim dψ ε)

variable {ρL} (B : Submodule ℂ V) (hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B)

/-- `Hom_L(B, ε)` for an `L`-stable subspace `B` (the bottom layer). -/
def homLB : Submodule ℂ (Module.Dual ℂ B) :=
  charHom (fun l => (ρL l).restrict (fun b hb => hB l b hb)) ε

/-- Restriction `Hom_{𝔥,L}(V, ψ) → Hom_L(B, ε)`, `φ ↦ φ|_B`
((1) of [IndFunct]). -/
def resB : homHL ρh dψ ρL ε →ₗ[ℂ] homLB ε B hB :=
  (B.subtype.dualMap).restrict (p := homHL ρh dψ ρL ε) (q := homLB ε B hB) (by
    intro φ hφ l b
    have := hφ (Sum.inr l) (b : V)
    simpa [LinearMap.dualMap_apply] using this)

@[simp] theorem resB_apply (φ : homHL ρh dψ ρL ε) (b : B) :
    ((resB ρh dψ ε B hB φ : homLB ε B hB) : Module.Dual ℂ B) b = (φ : Module.Dual ℂ V) b := rfl

variable {ρh dψ ε B hB}

/-- **(C1) ⇒ injectivity** of `Hom_{𝔥,L}(V, ψ) → Hom_L(B, ε)` (Lemma 4.1 of [MultOne]
(iii), second half; in [IndFunct] the equivalence after (1) of [IndFunct]). -/
theorem resB_injective (hV : B ⊔ Wpsi ρh dψ ρL ε = ⊤) : Function.Injective (resB ρh dψ ε B hB) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨φ, hφ⟩ h
  refine Subtype.ext (eq_zero_of_restrict_eq_zero hV hφ fun b hb => ?_)
  have := congrArg (fun f : homLB ε B hB => (f : Module.Dual ℂ B) ⟨b, hb⟩) h
  simpa using this

/-- The converse: injectivity of restriction implies `V = B + W_ψ(V)` (the equivalence after
(1) of [IndFunct]). -/
theorem sup_Wpsi_eq_top_of_injective (hinj : Function.Injective (resB ρh dψ ε B hB)) :
    B ⊔ Wpsi ρh dψ ρL ε = ⊤ := by
  refine (sup_coinvSpan_eq_top_iff B).mpr fun φ hφ hBk => ?_
  have : resB ρh dψ ε B hB ⟨φ, hφ⟩ = 0 := by
    apply Subtype.ext
    ext b
    simpa using hBk b.2
  simpa using congrArg Subtype.val (hinj (this.trans (map_zero _).symm))

end BottomLayer

section Concrete

variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]

/-- `Hom_H(V^∞, ψ)`: continuous linear functionals `Λ` with `Λ (σ h x) = ψ h * Λ x`. -/
def homH {H : Type*} (σ : H → Vinf →L[ℂ] Vinf) (ψ : H → ℂ) : Submodule ℂ (Vinf →L[ℂ] ℂ) where
  carrier := {Λ | ∀ h x, Λ (σ h x) = ψ h * Λ x}
  add_mem' {a b} ha hb h x := by simp [ha h x, hb h x, mul_add]
  zero_mem' h x := by simp
  smul_mem' c a ha h x := by simp [ha h x]; ring

/-- Restriction `Λ ↦ Λ ∘ j` of a continuous functional on `V^∞` to `V`. -/
def resInf (j : V →ₗ[ℂ] Vinf) : (Vinf →L[ℂ] ℂ) →ₗ[ℂ] Module.Dual ℂ V where
  toFun Λ := (Λ : Vinf →ₗ[ℂ] ℂ) ∘ₗ j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem resInf_apply (j : V →ₗ[ℂ] Vinf) (Λ : Vinf →L[ℂ] ℂ) (v : V) : resInf j Λ v = Λ (j v) := rfl

/-- Restriction to a dense subspace is injective on continuous functionals (the injectivity of
`Hom_H(V^∞, ψ) → Hom_{𝔥,L}(V, ψ)`, "density"). -/
theorem resInf_injective {j : V →ₗ[ℂ] Vinf} (hj : DenseRange j) : Function.Injective (resInf j) := by
  intro Λ₁ Λ₂ h
  ext x
  have hz : ∀ y ∈ Set.range j, Λ₁ y = Λ₂ y := by
    rintro _ ⟨v, rfl⟩
    simpa using LinearMap.congr_fun h v
  exact congrFun (Continuous.ext_on hj Λ₁.continuous Λ₂.continuous hz) x

/-- (An) ⇒ `Λ|_V ≠ 0` by density (injectivity of (3) of [IndFunct]; proof of
Proposition 3.1 of [MultOne]). -/
theorem resInf_ne_zero {j : V →ₗ[ℂ] Vinf} (hj : DenseRange j) {Λ : Vinf →L[ℂ] ℂ} (hΛ : Λ ≠ 0) :
    resInf j Λ ≠ 0 := fun h => hΛ (resInf_injective hj (h.trans (map_zero _).symm))

end Concrete

end AutomorphicPeriods.InducedFunctionals.Datum
