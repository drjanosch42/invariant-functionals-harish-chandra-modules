module

public import AutomorphicPeriods.HCMultiplicityOne.RS.Datum
public import AutomorphicPeriods.HCMultiplicityOne.RS.Encoding

/-!
# Proofs for the RS encoding: `rsnegative`

Paper label: Lemma 8.8 of [MultOne].
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

lemma adj_apply (n : ℕ) (X : Mat n) (x y : Fin (n + 1)) :
    adj n X x y = X (sig n y) (sig n x) := by
  have h1 : ∀ j, (gram n * Xᵀ) x j = X j (sig n x) := by
    intro j
    simp [Matrix.mul_apply, gram_eq]
  have h2 : ∀ j : Fin (n + 1), (y = sig n j) ↔ (j = sig n y) := fun j =>
    ⟨fun h => by rw [h, sig_sig], fun h => by rw [h, sig_sig]⟩
  unfold adj
  rw [Matrix.mul_apply]
  simp only [h1, gram_eq, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

lemma adj_adj (n : ℕ) (X : Mat n) : adj n (adj n X) = X := by
  ext x y
  rw [adj_apply, adj_apply, sig_sig, sig_sig]

lemma gram_transpose (n : ℕ) : (gram n)ᵀ = gram n := by
  ext x y
  have h : (x = sig n y) = (y = sig n x) :=
    propext ⟨fun h => by rw [h, sig_sig], fun h => by rw [h, sig_sig]⟩
  simp only [Matrix.transpose_apply, gram_eq, h]

lemma trace_mul_adj (n : ℕ) (X E : Mat n) :
    Matrix.trace (X * adj n E) = Matrix.trace (adj n X * E) := by
  have h1 : (X * adj n E)ᵀ = gram n * E * (gram n * Xᵀ) := by
    unfold adj
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, gram_transpose, Matrix.mul_assoc]
  rw [← Matrix.trace_transpose, h1, Matrix.mul_assoc, Matrix.trace_mul_comm (gram n),
    Matrix.trace_mul_comm (adj n X)]
  unfold adj
  simp only [Matrix.mul_assoc]

lemma sig_ne_zero (n : ℕ) (x : Fin (n + 1)) (hx : (x : ℕ) ≠ 0) : (sig n x : ℕ) ≠ 0 := by
  have := x.isLt
  simp only [sig, ite_eq_right hx]; omega

lemma sig_zero (n : ℕ) : sig n 0 = 0 := by ext; simp [sig]

lemma sig_val (n : ℕ) (x : Fin (n + 1)) (hx : (x : ℕ) ≠ 0) :
    (sig n x : ℕ) = n + 1 - (x : ℕ) := by
  simp only [sig, ite_eq_right hx]

/-- The test element `E_{y,x} + ε E_{y,x}†` is block-diagonal and upper triangular. -/
lemma test_mem (n : ℕ) (x y : Fin (n + 1)) (hx : (x : ℕ) ≠ 0) (hy : (y : ℕ) ≠ 0) (hyx : y ≤ x)
    (ε : ℂ) : Matrix.single y x (1 : ℂ) + ε • adj n (Matrix.single y x 1) ∈ bx n := by
  have hx' := x.isLt
  have hy' := y.isLt
  have hsx := sig_val n x hx
  have hsy := sig_val n y hy
  have zero : ∀ i j : Fin (n + 1), ((i : ℕ) = 0 ∨ (j : ℕ) = 0 ∨ j < i) →
      (Matrix.single y x (1 : ℂ) + ε • adj n (Matrix.single y x 1)) i j = 0 := by
    intro i j h
    have h1 : ¬ (y = i ∧ x = j) := by
      rintro ⟨rfl, rfl⟩
      rcases h with h | h | h
      · exact hy h
      · exact hx h
      · exact absurd hyx (not_le.mpr h)
    have h2 : ¬ (y = sig n j ∧ x = sig n i) := by
      rintro ⟨e1, e2⟩
      have ei : i = sig n x := by rw [e2, sig_sig]
      have ej : j = sig n y := by rw [e1, sig_sig]
      rcases h with h | h | h
      · rw [ei] at h; omega
      · rw [ej] at h; omega
      · rw [ei, ej, Fin.lt_def] at h
        have : (y : ℕ) ≤ x := hyx
        omega
    simp only [Matrix.add_apply, Matrix.smul_apply, adj_apply, Matrix.single_apply, ite_eq_right h1,
      ite_eq_right h2, smul_zero, add_zero]
  exact ⟨fun i => ⟨zero i 0 (Or.inr (Or.inl rfl)), zero 0 i (Or.inl rfl)⟩,
    fun i j h => zero i j (Or.inr (Or.inr h))⟩

lemma adj_add_smul (n : ℕ) (E : Mat n) (ε : ℂ) (hε : ε * ε = 1) :
    adj n (E + ε • adj n E) = ε • (E + ε • adj n E) := by
  ext i j
  simp only [adj_apply, Matrix.add_apply, Matrix.smul_apply, sig_sig, smul_eq_mul]
  linear_combination (-(E (sig n j) (sig n i))) * hε

/-- The compression `A` of `X` to `V_n` is strictly upper triangular
(Lemma 8.7 of [MultOne]). Not mapped: one inclusion of the lemma (`A ∈ 𝔲_{x'}`), in the
form used in the proofs of Lemmas rsnegative and rsbtwo; the row of the lemma is `omitted`. -/
lemma compression_zero (n : ℕ) (X : Mat n) (ε : ℂ) (hε : ε * ε = 1) (hX : adj n X = ε • X)
    (S : Set (Mat n)) (horth : X ∈ trOrth n S)
    (hS : ∀ W : Mat n, W ∈ bx n → adj n W = ε • W → W ∈ S)
    (x y : Fin (n + 1)) (hx : (x : ℕ) ≠ 0) (hy : (y : ℕ) ≠ 0) (hyx : y ≤ x) : X x y = 0 := by
  have h := horth _ (hS _ (test_mem n x y hx hy hyx ε) (adj_add_smul n _ ε hε))
  have t : Matrix.trace (X * Matrix.single y x (1 : ℂ)) = X x y := by
    rw [Matrix.trace_mul_single]; simp
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, trace_mul_adj, hX,
    Matrix.smul_mul, Matrix.trace_smul, t, smul_smul, hε, one_smul, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-! #### Weight components -/

lemma wt_sig (n : ℕ) (x : Fin (n + 1)) (a : Fin (rk n)) : wt n (sig n x) a = - wt n x a := by
  have hx := x.isLt
  have ha : (a : ℕ) < n / 2 := a.isLt
  have hr : rk n = n / 2 := rfl
  obtain ⟨d, hd⟩ : ∃ d, d + (a : ℕ) = n := ⟨n - a, by omega⟩
  have hd' : n - (a : ℕ) = d := by omega
  by_cases h0 : (x : ℕ) = 0
  · have : sig n x = x := by ext; simp [sig, h0]
    rw [this]; unfold wt; rw [hd', ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  have hs := sig_val n x h0
  obtain ⟨y, hy⟩ : ∃ y, y + (x : ℕ) = n + 1 := ⟨n + 1 - x, by omega⟩
  have hs' : (sig n x : ℕ) = y := by omega
  unfold wt
  rw [hs', hd']
  split_ifs <;> omega

lemma pair_sig (n : ℕ) (ψ : Fin (rk n) → ℤ) (x : Fin (n + 1)) :
    pair n ψ (sig n x) = - pair n ψ x := by
  simp only [pair, wt_sig, mul_neg, Finset.sum_neg_distrib]

lemma pair_zero (n : ℕ) (ψ : Fin (rk n) → ℤ) : pair n ψ 0 = 0 := by
  have h := pair_sig n ψ 0
  rw [sig_zero] at h
  omega

/-- The component of `X` of `ψ`-degree `β`. -/
def comp (n : ℕ) (ψ : Fin (rk n) → ℤ) (β : ℤ) (X : Mat n) : Mat n :=
  fun x y => if pair n ψ x - pair n ψ y = β then X x y else 0

lemma cochar_conj_apply (n : ℕ) (ψ : Fin (rk n) → ℤ) (z : ℂˣ) (X : Mat n) (x y : Fin (n + 1)) :
    (cochar n ψ z * X * cochar n ψ z⁻¹) x y
      = (z : ℂ) ^ (pair n ψ x - pair n ψ y) * X x y := by
  unfold cochar
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, zpow_sub₀ (Units.ne_zero z)]
  simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, _root_.inv_zpow]
  ring

lemma up_conj {n : ℕ} (p : Rep n) (ψ : Fin (rk n) → ℤ) (hψ : ∀ z : ℂˣ, Stabilizes p (cochar n ψ z))
    (z : ℂˣ) (X : Mat n) (hX : X ∈ up p) : cochar n ψ z * X * cochar n ψ z⁻¹ ∈ up p := by
  intro k hk hk' v hv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact hψ z (k - 1) (by omega) _ (hX k hk hk' _ (hψ z⁻¹ k hk' v hv))

lemma up_add {n : ℕ} (p : Rep n) (X Y : Mat n) (hX : X ∈ up p) (hY : Y ∈ up p) : X + Y ∈ up p := by
  intro k hk hk' v hv
  rw [Matrix.add_mulVec]
  exact add_mem (hX k hk hk' v hv) (hY k hk hk' v hv)

lemma up_smul {n : ℕ} (p : Rep n) (c : ℂ) (X : Mat n) (hX : X ∈ up p) : c • X ∈ up p := by
  intro k hk hk' v hv
  rw [Matrix.smul_mulVec]
  exact Submodule.smul_mem _ c (hX k hk hk' v hv)

lemma two_zpow_injective {a b : ℤ} (h : (2 : ℂ) ^ a = (2 : ℂ) ^ b) : a = b := by
  have h' : ((2 : ℝ) ^ a : ℝ) = (2 : ℝ) ^ b := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h'

/-- `𝔲_p` is stable under taking `ψ`-weight components. -/
lemma up_comp {n : ℕ} (p : Rep n) (ψ : Fin (rk n) → ℤ) (hψ : ∀ z : ℂˣ, Stabilizes p (cochar n ψ z))
    (β : ℤ) (X : Mat n) (hX : X ∈ up p) : comp n ψ β X ∈ up p := by
  suffices ∀ s : Finset ℤ, ∀ X ∈ up p,
      (∀ x y, X x y ≠ 0 → pair n ψ x - pair n ψ y = β ∨ pair n ψ x - pair n ψ y ∈ s) →
      comp n ψ β X ∈ up p by
    exact this (Finset.univ.image fun q : Fin (n + 1) × Fin (n + 1) =>
      pair n ψ q.1 - pair n ψ q.2) X hX
      (fun x y _ => Or.inr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩))
  intro s
  induction s using Finset.induction with
  | empty =>
    intro X hX h
    have : comp n ψ β X = X := by
      ext x y
      unfold comp
      split_ifs with hd
      · rfl
      · by_contra hne
        rcases h x y (Ne.symm hne) with h | h
        · exact hd h
        · simp at h
    rwa [this]
  | insert γ s hγ ih =>
    intro X hX h
    by_cases hγβ : γ = β
    · refine ih X hX fun x y hxy => ?_
      rcases h x y hxy with h | h
      · exact Or.inl h
      · rcases Finset.mem_insert.mp h with h | h
        · exact Or.inl (h.trans hγβ)
        · exact Or.inr h
    let z : ℂˣ := Units.mk0 2 two_ne_zero
    set X' := cochar n ψ z * X * cochar n ψ z⁻¹ + (-((2 : ℂ) ^ γ)) • X with hX'
    have happ : ∀ x y, X' x y = ((2 : ℂ) ^ (pair n ψ x - pair n ψ y) - 2 ^ γ) * X x y := by
      intro x y
      rw [hX', Matrix.add_apply, Matrix.smul_apply, cochar_conj_apply]
      simp only [z, Units.val_mk0, smul_eq_mul]
      ring
    have hX'up : X' ∈ up p := up_add p _ _ (up_conj p ψ hψ z X hX) (up_smul p _ X hX)
    have h' := ih X' hX'up (fun x y hxy => by
      rw [happ] at hxy
      have h1 := left_ne_zero_of_mul hxy
      rcases h x y (right_ne_zero_of_mul hxy) with h | h
      · exact Or.inl h
      · rcases Finset.mem_insert.mp h with h | h
        · rw [h, sub_self] at h1; exact absurd rfl h1
        · exact Or.inr h)
    have hne : (2 : ℂ) ^ β - 2 ^ γ ≠ 0 := by
      rw [sub_ne_zero]
      exact fun e => hγβ (two_zpow_injective e).symm
    have e : comp n ψ β X = ((2 : ℂ) ^ β - 2 ^ γ)⁻¹ • comp n ψ β X' := by
      ext x y
      rw [Matrix.smul_apply]
      unfold comp
      split_ifs with hd
      · rw [happ, hd, smul_eq_mul, inv_mul_cancel_left₀ hne]
      · rw [smul_zero]
    rw [e]
    exact up_smul p _ _ h'

/-- The weight-vector argument of Lemma 8.8 of [MultOne]. -/
lemma negative_core {n : ℕ} (p : Rep n) (u : Vec n) (hu0 : u 0 = 0)
    (hfirst : (flagVecs p).head? = some (u + e0 n))
    (ψ : Fin (rk n) → ℤ) (hψ : ∀ z : ℂˣ, Stabilizes p (cochar n ψ z))
    (X : Mat n) (hX : X ∈ up p) (ε : ℂ) (hadj : adj n X = ε • X)
    (c : ℤ) (hA : ∀ x y : Fin (n + 1), (x : ℕ) ≠ 0 → (y : ℕ) ≠ 0 → X x y ≠ 0 →
      c ≤ pair n ψ x - pair n ψ y) :
    ∀ x y, X x y ≠ 0 → c ≤ pair n ψ x - pair n ψ y := by
  intro x₀ y₀ hne
  by_contra hlt
  set β := pair n ψ x₀ - pair n ψ y₀ with hβ
  set Y := comp n ψ β X with hY
  have hYup : Y ∈ up p := up_comp p ψ hψ β X hX
  have hYadj : ∀ x y, Y (sig n y) (sig n x) = ε * Y x y := by
    intro x y
    have h1 : X (sig n y) (sig n x) = ε * X x y := by
      have := congrFun (congrFun hadj x) y
      rwa [adj_apply, Matrix.smul_apply, smul_eq_mul] at this
    have h2 : pair n ψ (sig n y) - pair n ψ (sig n x) = pair n ψ x - pair n ψ y := by
      rw [pair_sig, pair_sig]; ring
    simp only [hY, comp, h2, h1, mul_ite, mul_zero]
  have hYA : ∀ x y : Fin (n + 1), x ≠ 0 → y ≠ 0 → Y x y = 0 := by
    intro x y hx hy
    simp only [hY, comp]
    split_ifs with hd
    · by_contra h
      have := hA x y (fun h => hx (Fin.ext h)) (fun h => hy (Fin.ext h)) h
      omega
    · rfl
  -- the first vector of the flag
  have hlen := flagVecs_length p
  obtain ⟨L, hL⟩ : ∃ L, flagVecs p = (u + e0 n) :: L := by
    cases hf : flagVecs p with
    | nil => rw [hf] at hfirst; simp at hfirst
    | cons a L =>
      rw [hf] at hfirst
      simp only [List.head?_cons, Option.some.injEq] at hfirst
      exact ⟨L, by rw [hfirst]⟩
  have hd : 1 ≤ dd n := by
    rw [← hlen, hL]; simp
  have hw : u + e0 n ∈ fullFlag p 1 := by
    unfold fullFlag
    rw [ite_eq_left hd]
    refine Submodule.subset_span ?_
    simp [hL]
  have h0 : fullFlag p 0 = ⊥ := by
    unfold fullFlag
    rw [ite_eq_left (Nat.zero_le _)]
    simp
  have hYw : Y *ᵥ (u + e0 n) = 0 := by
    have := hYup 1 le_rfl (by omega) _ hw
    rwa [Nat.sub_self, h0, Submodule.mem_bot] at this
  have he0 : ∀ y : Fin (n + 1), y ≠ 0 → (u + e0 n) y = u y := by
    intro y hy
    have : (y : ℕ) ≠ 0 := fun h => hy (Fin.ext h)
    simp [e0, coord, this]
  have he00 : (u + e0 n) 0 = 1 := by simp [e0, coord, hu0]
  have hcol : ∀ x : Fin (n + 1), x ≠ 0 → Y x 0 = 0 := by
    intro x hx
    have := congrFun hYw x
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [Finset.sum_eq_single 0] at this
    · rwa [he00, mul_one] at this
    · intro y _ hy
      rw [hYA x y hx hy, zero_mul]
    · simp
  have hrow : ∀ y : Fin (n + 1), y ≠ 0 → Y 0 y = 0 := by
    intro y hy
    have hs : sig n y ≠ 0 := fun h => by
      have := sig_ne_zero n y (fun h => hy (Fin.ext h))
      rw [h] at this; simp at this
    have h := hYadj (sig n y) 0
    rw [sig_zero, sig_sig, hcol _ hs] at h
    -- `h : Y 0 y = ε * Y (sig n y) 0`
    simpa using h
  have h00 : Y 0 0 = 0 := by
    have := congrFun hYw 0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [Finset.sum_eq_single 0] at this
    · rwa [he00, mul_one] at this
    · intro y _ hy
      rw [hrow y hy, zero_mul]
    · simp
  have hY0 : Y x₀ y₀ = 0 := by
    by_cases hx : x₀ = 0
    · by_cases hy : y₀ = 0
      · rw [hx, hy]; exact h00
      · rw [hx]; exact hrow _ hy
    · by_cases hy : y₀ = 0
      · rw [hy]; exact hcol _ hx
      · exact hYA _ _ hx hy
  apply hne
  have : Y x₀ y₀ = X x₀ y₀ := by simp only [hY, comp, hβ, ite_true]
  rw [← this]; exact hY0

/-- Lemma 8.8 of [MultOne]: if the first line of `p` is `ℂ(u + e₀)`,
`u ∈ V_n`, and `ψ ∈ X_*(T)` for a torus `T ⊆ T_L ∩ B_p` takes weakly decreasing values on
`b₁, …, bₙ`, then `ψ ≥ 0` on the weights of `N^*(p)`, `Z(p)`, `R(p)`, `𝔲_C(p)`; if strictly
decreasing, `ψ > 0` on those of `N^*(p)`, `Z(p)`, `𝔲_C(p)`. Stated for the representatives `p` of
Theorem 8.6 of [MultOne] (specialization, D-HCMultiplicityOne-48).
Trust: a. -/
theorem rsnegative {n : ℕ} (p : Rep n) (u : Vec n) (hu0 : u 0 = 0)
    (hfirst : (flagVecs p).head? = some (u + e0 n))
    (ψ : Fin (rk n) → ℤ) (hψ : ∀ z : ℂˣ, Stabilizes p (cochar n ψ z))
    (hdec : ∀ i k : Fin (n + 1), 1 ≤ (i : ℕ) → i ≤ k → pair n ψ k ≤ pair n ψ i) :
    PairsGE ψ (Nstar p) 0 ∧ PairsGE ψ (Zsp p) 0 ∧ PairsGE ψ (Rsp p) 0 ∧ PairsGE ψ (uC p) 0 ∧
    ((∀ i k : Fin (n + 1), 1 ≤ (i : ℕ) → i < k → pair n ψ k < pair n ψ i) →
      PairsGE ψ (Nstar p) 1 ∧ PairsGE ψ (Zsp p) 1 ∧ PairsGE ψ (uC p) 1) := by
  have lower : ∀ x y : Fin (n + 1), (x : ℕ) ≠ 0 → x ≤ y → 0 ≤ pair n ψ x - pair n ψ y := by
    intro x y hx hxy
    have := hdec x y (by omega) hxy
    omega
  -- `N^*(p)` and `Z(p)`
  have main : ∀ c : ℤ, (∀ x y : Fin (n + 1), (x : ℕ) ≠ 0 → x < y → c ≤ pair n ψ x - pair n ψ y) →
      PairsGE ψ (Nstar p) c ∧ PairsGE ψ (Zsp p) c ∧ PairsGE ψ (uC p) c := by
    intro c hc
    refine ⟨fun X hX => ?_, fun X hX => ?_, fun X hX x y hne => ?_⟩
    · obtain ⟨⟨hup, hk⟩, horth⟩ := hX
      have hadj : adj n X = (-1 : ℂ) • X := by rw [neg_one_smul]; exact hk
      refine negative_core p u hu0 hfirst ψ hψ X hup (-1) hadj c fun x y hx hy hne => ?_
      refine hc x y hx (lt_of_not_ge fun hyx => hne ?_)
      refine compression_zero n X (-1) (by ring) hadj (bL n) horth (fun W hW hWa => ?_)
        x y hx hy hyx
      refine ⟨⟨?_, hW.1⟩, hW⟩
      show adj n W = -W
      rw [hWa, neg_one_smul]
    · obtain ⟨⟨hup, hk⟩, horth⟩ := hX
      have hadj : adj n X = (1 : ℂ) • X := by rw [one_smul]; exact hk
      refine negative_core p u hu0 hfirst ψ hψ X hup 1 hadj c fun x y hx hy hne => ?_
      refine hc x y hx (lt_of_not_ge fun hyx => hne ?_)
      refine compression_zero n X 1 (by ring) hadj (psmall n ∩ bx n) horth (fun W hW hWa => ?_)
        x y hx hy hyx
      refine ⟨⟨?_, hW.1⟩, hW⟩
      show adj n W = W
      rw [hWa, one_smul]
    · have h := hX.1.2
      have hx : (x : ℕ) ≠ 0 := fun e => hne (by
        have : x = 0 := Fin.ext e
        rw [this]; exact (h.1 y).2)
      exact hc x y hx (lt_of_not_ge fun hyx => hne (h.2 x y hyx))
  have h0 := main 0 (fun x y hx hxy => lower x y hx hxy.le)
  refine ⟨h0.1, h0.2.1, fun X hX x y hne => ?_, h0.2.2, fun hstrict => ?_⟩
  · have h := hX.1.2
    have hx : (x : ℕ) ≠ 0 := fun e => hne (by
      have : x = 0 := Fin.ext e
      rw [this]; exact (h.1 y).2)
    exact lower x y hx (le_of_not_gt fun hyx => hne (h.2 x y hyx))
  · exact main 1 (fun x y hx hxy => by
      have := hstrict x y (by omega) hxy
      omega)

end AutomorphicPeriods.HCMultiplicityOne.RS
