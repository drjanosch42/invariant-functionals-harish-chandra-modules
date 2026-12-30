module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Products
public import Mathlib.RingTheory.PiTensorProduct

/-!
# Non-vacuity of `theoremA_five` with two places

Two places (`S = Fin 2`), `V_v = V_v^∞ = ℂ`, `L_v` acting by the identity with `ε_v = 1`, no `𝔥_v`-operators,
`Fil_r V_v = V_v` for all `r` (so `B_v = V_v`, `d_r = 0` for `r ≥ 1`, `d_0 ≤ 1`), `H_v = H = Unit` acting by the
identity with `ψ = 1`, and `j : ⨂_{Fin 2} ℂ ≃ ℂ` the multiplication map. `TensorGlobalization` holds
with `Λ' = (∏_v Λ_v(1)) · id` (`of_two`), the differentiation step holds (`hdiff_two`), and all
hypotheses of `theoremA_five` hold (`witness_five`); the product functional satisfies `Λ(x₀ ⊗ x₁) =
x₀ x₁`. Unlike `TensorGlobalization.of_unit`, the product formula of the field `tensor` and the
factorwise operators `opAt` are exercised on a genuine two-fold tensor product.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA
open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum Module
  PiTensorProduct
open scoped TensorProduct
namespace NVProduct2

/-- One-dimensional factors. -/

abbrev Vc : Fin 2 → Type := fun _ => ℂ
def ρLc : ∀ v : Fin 2, Unit → Module.End ℂ (Vc v) := fun _ _ => LinearMap.id
def ρhc : ∀ v : Fin 2, Empty → Module.End ℂ (Vc v) := fun _ e => e.elim
-- witness signature
set_option linter.unusedVariables false in
def dψc : ∀ v : Fin 2, Empty → ℂ := fun _ e => e.elim
-- witness signature
set_option linter.unusedVariables false in
def εc : ∀ v : Fin 2, Unit → ℂ := fun _ _ => 1
-- witness signature
set_option linter.unusedVariables false in
def Shc : ∀ v : Fin 2, Set Empty := fun _ => ∅
def Filc : ∀ v : Fin 2, ℕ → Submodule ℂ (Vc v) := fun _ _ => ⊤

noncomputable def jc : (⨂[ℂ] _ : Fin 2, ℂ) →ₗ[ℂ] ℂ :=
  (constantBaseRingEquiv (Fin 2) ℂ).toLinearMap

theorem jc_tprod (x : Fin 2 → ℂ) : jc (tprod ℂ x) = ∏ i, x i := constantBaseRingEquiv_tprod x

theorem opAt_id (v : Fin 2) : opAt (V := Vc) v LinearMap.id = LinearMap.id := by
  unfold opAt
  have : Function.update (fun w => (LinearMap.id : Module.End ℂ (Vc w))) v LinearMap.id =
      fun w => LinearMap.id := by
    funext w; by_cases h : w = v
    · subst h; simp
    · simp [h]
  rw [this, PiTensorProduct.map_id]

/-- Each factor `ℂ` is its own globalization. -/
def Gc : ∀ v : Fin 2, CWGlobalization (Vc v) ℂ := fun _ => ⟨LinearMap.id,
    Function.surjective_id.denseRange⟩

/-- The product globalization at two places (density,
equivariance and the differentiation step are `dense_two`, `equiv_two`, `hdiff_two`). -/
noncomputable def of_two :
    TensorGlobalization (V := Vc) (Vinfv := fun _ : Fin 2 => ℂ) Gc (Vinf := ℂ) where
  j := jc
  tensor Λ := by
    refine ⟨(∏ v, Λ v 1) • ContinuousLinearMap.id ℂ ℂ, fun x => ?_⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul,
      jc_tprod, LinearMap.id_apply, Gc]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have := (Λ v).map_smul (x v) (1 : ℂ)
    simp only [smul_eq_mul, mul_one] at this
    rw [this, mul_comm]

@[simp] theorem of_two_j : of_two.j = jc := rfl

/-- Density for the witness at two places (the binder `hdense` of `theoremA_five`). -/
theorem dense_two : DenseRange of_two.j := (constantBaseRingEquiv (Fin 2) ℂ).surjective.denseRange

-- witness signature
set_option linter.unusedVariables false in
/-- Equivariance for the witness at two places (the binder `hequiv` of `theoremA_five`). -/
theorem equiv_two : ∀ Λ : ∀ v : Fin 2, ℂ →L[ℂ] ℂ,
    (∀ v, Λ v ∈ homH (H := Unit) (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun _ => 1)) →
    ∀ Λ' : ℂ →L[ℂ] ℂ, (∀ x : ∀ v, Vc v, Λ' (of_two.j (tprod ℂ x)) = ∏ v, Λ v ((Gc v).j (x v))) →
      Λ' ∈ homH (H := Unit) (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun _ => 1) :=
  fun _ _ _ _ _ _ => by simp

-- witness signature
set_option linter.unusedVariables false in
/-- The differentiation step for the product at two places (the binder `hdiff` of `theoremA_five`).
-/
theorem hdiff_two : ∀ Λ ∈ homH (H := Unit) (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun _ => 1),
    resInf of_two.j Λ ∈
      homHL (ρhP ρhc) (fun i : Σ v, Empty => dψc i.1 i.2) (ρLP ρLc) (fun i : Σ v, Unit => εc i.1
          i.2) := by
  intro Λ _
  rintro (⟨_, i⟩ | ⟨v, ⟨⟩⟩) t
  · exact i.elim
  · simp [ρLP, ρLc, opAt_id, εc]

theorem graded (v : Fin 2) : GradedFiltration (ρhc v) (ρLc v) (Shc v) (Filc v) where
  mono _ _ _ := le_rfl
  stable _ _ _ _ := trivial
  step _ i := i.elim
  exhaustive := by simp [Filc]

theorem hd (v : Fin 2) (r : ℕ) (hr : r ≠ 0) :
    Module.rank ℂ (homGr (ρhc v) (ρLc v) (εc v) (Shc v) (Filc v) (graded v).stable r) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [rank_eq_zero_iff]
  intro φ
  refine ⟨1, one_ne_zero, ?_⟩
  obtain ⟨φ, hφ⟩ := φ
  have h1 := (Submodule.mem_inf.mp hφ).1
  apply Subtype.ext
  simp only [one_smul, Submodule.coe_zero]
  have htop : Submodule.comap (Filc v (r+1)).subtype (Nsub (ρhc v) (Shc v) (Filc v) (r+1)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, _⟩ _
    show x ∈ Nsub _ _ _ _
    exact Submodule.mem_sup_left (show x ∈ Filc v r from trivial)
  rw [htop, Submodule.mem_dualAnnihilator] at h1
  ext x; exact h1 x trivial

theorem hd0 (v : Fin 2) :
    Module.rank ℂ (homGr (ρhc v) (ρLc v) (εc v) (Shc v) (Filc v) (graded v).stable 0) ≤ 1 := by
  calc _ ≤ Module.rank ℂ (Module.Dual ℂ (Filc v 0)) := Submodule.rank_le _
    _ = 1 := by
      have h : finrank ℂ (Filc v 0) = 1 := by
        show finrank ℂ (⊤ : Submodule ℂ ℂ) = 1
        rw [finrank_top, Module.finrank_self]
      rw [← Module.finrank_eq_rank, Subspace.dual_finrank_eq, h]
      simp

instance (v : Fin 2) : FiniteDimensional ℂ (Filc v 0) := by
  show FiniteDimensional ℂ (⊤ : Submodule ℂ ℂ); infer_instance

theorem witness_five :
    ∃ Λ ∈ homH (fun _ : Unit => ContinuousLinearMap.id ℂ ℂ) (fun _ => 1), Λ ≠ 0 ∧
      ∀ x : Fin 2 → ℂ, Λ (jc (tprod ℂ x)) = x 0 * x 1 := by
  have hΛH : ∀ v : Fin 2, ContinuousLinearMap.id ℂ ℂ ∈
      homH (fun _ : Unit => ContinuousLinearMap.id ℂ ℂ) (fun _ => (1 : ℂ)) := fun _ _ _ => by simp
  have hΛ0 : ∀ v : Fin 2, ContinuousLinearMap.id ℂ ℂ ≠ 0 := fun _ h => by
    simpa using congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h
  obtain ⟨Λ, hΛ, hne, hprod, -⟩ := theoremA_five (Λv := fun _ => ContinuousLinearMap.id ℂ ℂ)
    (Sh := Shc) (Fil := Filc) graded (fun v r hr => hd v r hr) hd0 of_two dense_two equiv_two
        hdiff_two
    (fun v => ⟨hΛH v, hΛ0 v⟩)
  exact ⟨Λ, hΛ, hne, fun x => by simpa [Fin.prod_univ_two, Gc] using hprod x⟩

end NVProduct2
end AutomorphicPeriods.HCMultiplicityOne.TheoremA
