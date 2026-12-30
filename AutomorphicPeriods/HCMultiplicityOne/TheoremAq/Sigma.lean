module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Basic.Complex.Basic

/-!
# The involution `w` and `σ = -w` on `X^*(T_y)` (Lemma 8.63 of [MultOne])

Paper label: Lemma 8.63 of [MultOne].

Model of the proof. `T` is a commutative group (the `σ`-stable maximal torus `T_y` of `K_ℂ`), `σ : T → T` an
involutive homomorphism, `e : ι → (T →* ℂˣ)` the weights of `T` on the basis `v_i` of `ℂⁿ`, pairwise distinct;
`B_{ij} = β(v_i, v_j)` is the Gram matrix of the symmetric non-degenerate form `β` (`det B ≠ 0`), and the hypothesis
`hcompat` is the identity `β(t v_i, v_j) = β(v_i, t^† v_j)` for `t^† = σ(t)⁻¹` (the adjoint for `β`), written out on the
basis. Conclusion: the involution `w`, `B_{ij} ≠ 0 ↔ j = w i`, and `e_i ∘ σ = -e_{w i}` (here `(e_i ∘ σ)(t) =
(e_{w i}(t))⁻¹`). The identification of `σ`, `T_y`, `β` with the symplectic setting is the paper's.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremAq

open Matrix

section Sigma

variable {T : Type*} [CommGroup T] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 8.63 of [MultOne].** `hcompat` carries the assertion on `K_ℂ` of
Lemma 8.61 of [MultOne] (untracked [d] entry of the row). Trust: d* (open gap D-HCMultiplicityOne-43). -/
theorem spsigma (σ : T →* T) (hσ : ∀ t, σ (σ t) = t) (e : ι → (T →* ℂˣ)) (he : Function.Injective e)
    (B : Matrix ι ι ℂ) (hB : ∀ i j, B i j = B j i) (hdet : B.det ≠ 0)
    (hcompat : ∀ t i j, (e i t : ℂ) * B i j = B i j * (e j (σ t)⁻¹ : ℂ)) :
    ∃ w : ι → ι, (∀ i, w (w i) = i) ∧ (∀ i j, B i j ≠ 0 ↔ j = w i) ∧
      ∀ i t, e i (σ t) = (e (w i) t)⁻¹ := by
  -- `t ↦ σ(t)⁻¹` is surjective
  have hsurj : ∀ s : T, ∃ t, (σ t)⁻¹ = s := fun s => ⟨σ s⁻¹, by simp [hσ]⟩
  -- every row is non-zero
  have hrow : ∀ i, ∃ j, B i j ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    exact hdet (det_eq_zero_of_row_eq_zero i h)
  -- `B i j ≠ 0` identifies the weights
  have hrel : ∀ i j, B i j ≠ 0 → ∀ t, e i t = e j (σ t)⁻¹ := by
    intro i j hij t
    apply Units.ext
    exact mul_right_cancel₀ hij (by rw [hcompat t i j, mul_comm])
  have huniq : ∀ i j j', B i j ≠ 0 → B i j' ≠ 0 → j = j' := by
    intro i j j' h h'
    refine he.eq_iff.mp ?_
    refine MonoidHom.ext fun s => ?_
    obtain ⟨t, rfl⟩ := hsurj s
    exact (hrel i j h t).symm.trans (hrel i j' h' t)
  choose w hw using hrow
  have hiff : ∀ i j, B i j ≠ 0 ↔ j = w i := fun i j =>
    ⟨fun h => huniq i j (w i) h (hw i), fun h => h ▸ hw i⟩
  refine ⟨w, fun i => ?_, hiff, fun i t => ?_⟩
  · have h1 : B (w i) i ≠ 0 := by rw [hB]; exact hw i
    exact ((hiff (w i) i).mp h1).symm
  · have := hrel i (w i) (hw i) (σ t)
    rw [this, hσ]
    simp

end Sigma

end AutomorphicPeriods.HCMultiplicityOne.TheoremAq
