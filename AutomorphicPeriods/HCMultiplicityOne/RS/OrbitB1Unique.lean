module

public import AutomorphicPeriods.HCMultiplicityOne.RS.OrbitCaseAStep

/-!
# Theorem 8.6 of [MultOne]: case (B1), uniqueness

Source: Lemma 8.4 of [MultOne], uniqueness part ("the pair `(s,ε)` is an invariant"),
applied `r` times in case (B1).

Instead of the recursion through Lemma 8.4 of [MultOne] we use one invariant for all steps at
once: for the flag
`ℓ ⊂ ℓ + ℂ f_{c₁} ⊂ ⋯` of `Rep.B1 s α σ ε` (`c_k` the coordinate of `f_{ε_k(σ(k)+1)}`),
`c_k = min{j : E_{k+1} ⊆ E_k + V_j}`, and `E_{k+1} ⊆ E_k + V_j` is preserved by `B_L`, which preserves
every `V_j = ⟨b₁,…,b_j⟩` (`BL_map_Vsub`). This is the relative-position form of the invariant `(s, ε)` of
Lemma 8.4 of [MultOne], iterated.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-- `V_j = ⟨b₁, …, b_j⟩`. -/
def Vsub (n j : ℕ) : Submodule ℂ (Vec n) where
  carrier := {x | ∀ i : Fin (n + 1), ((i : ℕ) = 0 ∨ j < (i : ℕ)) → x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

lemma BL_map_Vsub_le {n : ℕ} {g : Mat n} (hg : g ∈ BL n) (j : ℕ) :
    (Vsub n j).map (Matrix.toLin' g) ≤ Vsub n j := by
  rintro _ ⟨x, hx, rfl⟩ i hi
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : x y = 0
  · rw [hy, mul_zero]
  · have hy' : ¬ ((y : ℕ) = 0 ∨ j < (y : ℕ)) := fun h => hy (hx y h)
    push Not at hy'
    rcases hi with hi | hi
    · have : i = 0 := Fin.ext hi
      subst this
      rw [hg.2.2.2.1 y hy'.1, zero_mul]
    · rw [hg.2.2.2.2 i y (by rw [Fin.lt_def]; omega), zero_mul]

lemma BL_map_Vsub {n : ℕ} {g : Mat n} (hg : g ∈ BL n) (j : ℕ) :
    (Vsub n j).map (Matrix.toLin' g) = Vsub n j := by
  refine le_antisymm (BL_map_Vsub_le hg j) ?_
  have h := Submodule.map_mono (f := Matrix.toLin' g) (BL_map_Vsub_le (BLinv_mem hg) j)
  rwa [← Submodule.map_comp, ← Matrix.toLin'_mul, mul_BLinv hg.2.1, Matrix.toLin'_one,
    Submodule.map_id] at h

/-- The relative-position test is `B_L`-invariant. -/
lemma test_invariant {n : ℕ} {g : Mat n} (hg : g ∈ BL n) {L L' : List (Vec n)} (h : FlagMap g L L')
    (k j : ℕ) :
    spanTake L (k + 1) ≤ spanTake L k ⊔ Vsub n j ↔ spanTake L' (k + 1) ≤ spanTake L' k ⊔ Vsub n j := by
  rw [← h (k + 1), ← h k]
  conv_rhs => rw [← BL_map_Vsub hg j, ← Submodule.map_sup,
    Submodule.map_le_map_iff_of_injective (BL_injective hg)]

lemma coord_mem_Vsub (n c j : ℕ) (hc : 1 ≤ c) (hcj : c ≤ j) : coord n c ∈ Vsub n j := by
  intro i hi
  rw [coord_apply, ite_eq_right (by omega)]

lemma coord_zero_of_span {n : ℕ} (S : Set (Vec n)) (c : Fin (n + 1)) (hS : ∀ v ∈ S, v c = 0) :
    ∀ x ∈ Submodule.span ℂ S, x c = 0 := by
  intro x hx
  have : Submodule.span ℂ S ≤ LinearMap.ker (LinearMap.proj c : Vec n →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    intro v hv
    exact hS v hv
  exact this hx

section B1

variable (s : ℕ) (α : Bool)

/-- The coordinate of the `k`-th vector of the (B1) flag. -/
def cB1 (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool) (k : Fin (s + 1)) : ℕ :=
  fidx (2 * s + 3) ((σ k : ℕ) + 1) (ε k)

lemma cB1_range (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool) (k : Fin (s + 1)) :
    1 ≤ cB1 s σ ε k ∧ cB1 s σ ε k ≤ 2 * s + 3 ∧ cB1 s σ ε k ≠ s + 2 := by
  have := (σ k).isLt
  simp only [cB1, fidx]; split_ifs <;> omega

lemma cB1_inj (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool) {k k' : Fin (s + 1)}
    (h : cB1 s σ ε k = cB1 s σ ε k') : k = k' := by
  have h1 := (σ k).isLt
  have h2 := (σ k').isLt
  have : σ k = σ k' := by
    simp only [cB1, fidx] at h
    split_ifs at h <;> exact Fin.ext (by omega)
  exact σ.injective this

lemma flagB1_take (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool) (k : ℕ) :
    spanTake (flagVecs (Rep.B1 s α σ ε)) (k + 1) = Submodule.span ℂ
      (insert (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3))
        ((fun i : Fin (s + 1) => coord (2 * s + 3) (cB1 s σ ε i)) '' {i | (i : ℕ) < k})) := by
  simp only [flagVecs, spanTake, List.take_succ_cons, List.mem_cons]
  rw [show {v | v = sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3) ∨
      v ∈ (List.ofFn fun k : Fin (s + 1) => fvec (2 * s + 3) ((σ k : ℕ) + 1) (ε k)).take k} =
      insert (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3))
        {v | v ∈ (List.ofFn fun k : Fin (s + 1) => fvec (2 * s + 3) ((σ k : ℕ) + 1) (ε k)).take k} from rfl,
    take_ofFn_set]
  rfl

/-- The test on the (B1) flag: `E_{k+2} ⊆ E_{k+1} + V_j ⇔ c_k ≤ j`. -/
lemma test_B1 (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool) (k : Fin (s + 1)) (j : ℕ) :
    spanTake (flagVecs (Rep.B1 s α σ ε)) ((k : ℕ) + 1 + 1) ≤
      spanTake (flagVecs (Rep.B1 s α σ ε)) ((k : ℕ) + 1) ⊔ Vsub (2 * s + 3) j ↔ cB1 s σ ε k ≤ j := by
  have hr := cB1_range s σ ε k
  rw [flagB1_take, flagB1_take]
  have himg : (fun i : Fin (s + 1) => coord (2 * s + 3) (cB1 s σ ε i)) '' {i | (i : ℕ) < k + 1} =
      insert (coord (2 * s + 3) (cB1 s σ ε k))
        ((fun i : Fin (s + 1) => coord (2 * s + 3) (cB1 s σ ε i)) '' {i | (i : ℕ) < k}) := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact Or.inr ⟨i, h, rfl⟩
      · exact Or.inl (by rw [Fin.ext h])
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
  rw [himg, Set.insert_comm, Submodule.span_insert (coord (2 * s + 3) (cB1 s σ ε k))]
  constructor
  · intro h
    by_contra hj
    push Not at hj
    have hmem : coord (2 * s + 3) (cB1 s σ ε k) ∈ Submodule.span ℂ
        (insert (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3))
          ((fun i : Fin (s + 1) => coord (2 * s + 3) (cB1 s σ ε i)) '' {i | (i : ℕ) < k})) ⊔
        Vsub (2 * s + 3) j :=
      h (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    set c : Fin (2 * s + 3 + 1) := ⟨cB1 s σ ε k, by omega⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    have h1 : y c = 0 := by
      refine coord_zero_of_span _ c ?_ y hy
      rintro v (rfl | ⟨i, hi, rfl⟩)
      · rw [b1vec_apply]
        simp only [c, rk]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      · dsimp only
        rw [coord_apply]
        simp only [c]
        rw [ite_eq_right]
        intro e
        have := cB1_inj s σ ε e.symm
        rw [this] at hi
        exact lt_irrefl _ (show (k : ℕ) < k from hi)
    have h2 : z c = 0 := hz c (Or.inr hj)
    have := congrFun hyz c
    rw [Pi.add_apply, h1, h2, add_zero, coord_apply, ite_eq_left rfl] at this
    exact zero_ne_one this
  · intro hj
    refine sup_le ?_ le_sup_left
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_sup_right (coord_mem_Vsub _ _ _ hr.1 hj)

/-- Case (B1), uniqueness. -/
theorem stepB1_unique : StepB1Unique := by
  intro s α σ σ' ε ε' g hg hfm
  have hc : ∀ k, cB1 s σ ε k = cB1 s σ' ε' k := by
    intro k
    have hiff : ∀ j, cB1 s σ ε k ≤ j ↔ cB1 s σ' ε' k ≤ j := by
      intro j
      rw [← test_B1 s α σ ε k j, ← test_B1 s α σ' ε' k j]
      exact test_invariant hg hfm _ j
    exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)
  have hk : ∀ k, σ k = σ' k ∧ ε k = ε' k := by
    intro k
    have h := hc k
    have h1 := (σ k).isLt
    have h2 := (σ' k).isLt
    simp only [cB1, fidx] at h
    cases hε : ε k <;> cases hε' : ε' k <;> rw [hε, hε'] at h <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
      first | exact ⟨Fin.ext (by omega), rfl⟩ | (exfalso; omega)
  exact ⟨Equiv.ext fun k => (hk k).1, funext fun k => (hk k).2⟩

end B1

end AutomorphicPeriods.HCMultiplicityOne.RS
