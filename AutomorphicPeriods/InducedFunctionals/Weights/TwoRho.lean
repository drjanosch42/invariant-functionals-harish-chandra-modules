module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The weights `2ρ(𝔲 ∩ 𝔰)` and the restriction (Wt)

Paper labels:

* the multiset `Δ(𝔲 ∩ 𝔰)` for `GL_m(ℝ)`: proof of Corollary 3.10 of [IndFunct];
  "the coefficient of `e_j` in `2ρ(𝔲 ∩ 𝔰)` is `m + 2 − 2j` for `GL_m(ℝ)`": (bottom layers
  at a real place), proof of Proposition 5.9 of [IndFunct] and of
  Lemma 7.1 of [IndFunct]; the coefficient `2` of `e_l` for `m = 2l`;
* the complex place: `2ρ(𝔲 ∩ 𝔰) = 2ρ(𝔲 ∩ 𝔨) = (m − 1, m − 3, …, 1 − m)` on `U(m)` (proof of
  Proposition 5.9 of [IndFunct]), via `(H, −Hᵗ)·(X, ±Xᵗ) = ([H, X], ±[H, X]ᵗ)` for diagonal `H`;
* (Wt): `f_j|_𝔱 = e_j`, `f_{m+1−j}|_𝔱 = −e_j`, so `(Σ_j μ_j f_j)|_𝔱 = (μ_j − μ_{m+1−j})_j`, and `𝔟` (defined by
  `ξ₁ > ⋯ > ξ_l > 0`) has the positive roots `f_i − f_j`, `i < j` (proof of
  Lemma 3.13 of [IndFunct]).

Indexing: Lean coordinates are `0`-based. The `1`-based coefficient `m + 2 − 2j` is `m − 2j` for `j : Fin (m / 2)`;
`μ_{m+1−j}` is `μ (m − 1 − j)`. Weights `μ` are sequences `ℕ → ℤ` of which only the first `m` entries are used.

What is formalized: the multiset `Δ(𝔲 ∩ 𝔰)` **as listed in [IndFunct]** (`deltaUS`) and its sum; the identification of that
list with the positive part of the weights of `𝔱` on `Sym² ℂ^m` is the short argument of [IndFunct] and is
not formalized (cross-checked in exact arithmetic for `m ≤ 14`, scratch script, not committed). No hypothesis, no `axiom`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Weights

open Finset

/-- The coordinate vector `e_i ∈ ℤ^l`. -/
def ee {l : ℕ} (i : Fin l) : Fin l → ℤ := fun j => if j = i then 1 else 0

/-- **`Δ(𝔲 ∩ 𝔰)` for `GL_m(ℝ)`** (proof of Corollary 3.10 of [IndFunct]): the `2e_i`, the
`e_i ± e_j` (`i < j`), and the `e_i` if `m` is odd, each once, in coordinates `e_1, …, e_l` of `𝔱`, `l = ⌊m/2⌋`. -/
def deltaUS (m : ℕ) : Multiset (Fin (m / 2) → ℤ) :=
  (univ.val.map fun i => 2 • ee i)
  + ((univ.filter fun p : Fin (m / 2) × Fin (m / 2) => p.1 < p.2).val.map fun p => ee p.1 + ee p.2)
  + ((univ.filter fun p : Fin (m / 2) × Fin (m / 2) => p.1 < p.2).val.map fun p => ee p.1 - ee p.2)
  + (if m % 2 = 1 then univ.val.map ee else 0)

/-- `2ρ(𝔲 ∩ 𝔰)` for `GL_m(ℝ)`: the sum of `Δ(𝔲 ∩ 𝔰)`. -/
def twoRhoReal (m : ℕ) : Fin (m / 2) → ℤ := (deltaUS m).sum

/-- `Σ_{p.1 < p.2} [p.1 = j] = #{j′ > j} = l − 1 − j`. -/
theorem sum_pairs_fst {l : ℕ} (j : Fin l) (c : ℤ) :
    ∑ p ∈ (univ.filter fun p : Fin l × Fin l => p.1 < p.2), (if j = p.1 then c else 0) =
      c * ((l - 1 - j : ℕ) : ℤ) := by
  rw [sum_filter, Fintype.sum_prod_type]
  have h1 : ∀ a b : Fin l, (if a < b then (if j = a then c else 0) else 0) =
      if j = a then (if j < b then c else 0) else 0 := by
    intro a b; by_cases h : j = a
    · subst h; simp
    · simp [h]
  simp only [h1]
  rw [Fintype.sum_eq_single j (fun x hx => by simp [Ne.symm hx])]
  simp only [ite_true]
  rw [← sum_filter, sum_const, filter_lt_eq_Ioi, Fin.card_Ioi, nsmul_eq_mul, mul_comm]

/-- `Σ_{p.1 < p.2} [p.2 = j] = #{j′ < j} = j`. -/
theorem sum_pairs_snd {l : ℕ} (j : Fin l) (c : ℤ) :
    ∑ p ∈ (univ.filter fun p : Fin l × Fin l => p.1 < p.2), (if j = p.2 then c else 0) =
      c * ((j : ℕ) : ℤ) := by
  rw [sum_filter, Fintype.sum_prod_type, sum_comm]
  have h1 : ∀ b a : Fin l, (if a < b then (if j = b then c else 0) else 0) =
      if j = b then (if a < j then c else 0) else 0 := by
    intro b a; by_cases h : j = b
    · subst h; simp
    · simp [h]
  simp only [h1]
  rw [Fintype.sum_eq_single j (fun x hx => by simp [Ne.symm hx])]
  simp only [ite_true]
  rw [← sum_filter, sum_const, filter_gt_eq_Iio, Fin.card_Iio, nsmul_eq_mul, mul_comm]

/-- **The coefficient of `e_j` in `2ρ(𝔲 ∩ 𝔰)` is `m + 2 − 2j`** (`1`-based; here `m − 2j`,
`0`-based) for `GL_m(ℝ)`. -/
theorem twoRhoReal_apply (m : ℕ) (j : Fin (m / 2)) : twoRhoReal m j = (m : ℤ) - 2 * (j : ℕ) := by
  have hpair : ∀ p : Fin (m / 2) × Fin (m / 2), (ee p.1 + ee p.2) j + (ee p.1 - ee p.2) j =
      if j = p.1 then 2 else 0 := by
    intro p; simp only [ee, Pi.add_apply, Pi.sub_apply]; split_ifs <;> simp
  have hdiag : ∑ i : Fin (m / 2), (2 • ee i) j = 2 := by
    simp [ee]
  have hodd : (if m % 2 = 1 then (univ.val.map (ee (l := m / 2))) else 0).sum j =
      if m % 2 = 1 then 1 else 0 := by
    split_ifs
    · rw [← sum_eq_multiset_sum, Finset.sum_apply]; simp [ee]
    · simp
  have hj := j.2
  unfold twoRhoReal deltaUS
  rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, hodd,
    ← sum_eq_multiset_sum, ← sum_eq_multiset_sum, ← sum_eq_multiset_sum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_apply, hdiag, add_assoc 2, ← sum_add_distrib]
  simp_rw [hpair]
  rw [sum_pairs_fst]
  split_ifs with h <;> omega

/-- The last coefficient of `2ρ(𝔲 ∩ 𝔰)` for `m = 2l` even is `2`. -/
theorem twoRhoReal_last (l : ℕ) (hl : 0 < l) :
    twoRhoReal (2 * l) ⟨l - 1, by rw [Nat.mul_div_cancel_left l two_pos]; omega⟩ = 2 := by
  rw [twoRhoReal_apply]; push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hl.ne')]; ring

/-- `2ρ(𝔲 ∩ 𝔨)` for `U(m)`: the sum of the positive roots `e_i − e_j`, `i < j`. -/
def twoRhoCx (m : ℕ) : Fin m → ℤ :=
  ∑ p ∈ (univ.filter fun p : Fin m × Fin m => p.1 < p.2), (ee p.1 - ee p.2)

/-- **`2ρ = (m − 1, m − 3, …, 1 − m)` on `U(m)`**: coefficient `m − 1 − 2j`
(`0`-based). -/
theorem twoRhoCx_apply (m : ℕ) (j : Fin m) : twoRhoCx m j = (m : ℤ) - 1 - 2 * (j : ℕ) := by
  have h : ∀ p : Fin m × Fin m, (ee p.1 - ee p.2) j = (if j = p.1 then 1 else 0) - (if j = p.2 then 1 else 0) := by
    intro p; simp [ee]
  unfold twoRhoCx
  rw [Finset.sum_apply]
  simp_rw [h]
  rw [sum_sub_distrib, sum_pairs_fst, sum_pairs_snd]
  have := j.2
  omega

section Complex

variable {k : Type*} [CommRing k] {m : ℕ}

/-- For diagonal `D`: `[D, Xᵗ] = −[D, X]ᵗ`. -/
theorem lie_diagonal_transpose (d : Fin m → k) (X : Matrix (Fin m) (Fin m) k) :
    Matrix.diagonal d * X.transpose - X.transpose * Matrix.diagonal d =
      -(Matrix.diagonal d * X - X * Matrix.diagonal d).transpose := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]; abel

/-- **`(H, −H)·(X, ±Xᵗ) = ([H, X], ±[H, X]ᵗ)`** for `H` diagonal: the map
`X ↦ (X, ±Xᵗ)` from `𝔫` to `𝔲 ∩ 𝔰` (sign `+`) and to `𝔲 ∩ 𝔨` (sign `−`) intertwines `ad H` with `ad (H, −H)`; so
the weights of `𝔠 ∩ 𝔨` on `𝔲 ∩ 𝔰` and on `𝔲 ∩ 𝔨` are those of `ad H` on `𝔫`, and `2ρ(𝔲 ∩ 𝔰) = 2ρ(𝔲 ∩ 𝔨)`.
-/
theorem lie_pair_diagonal (d : Fin m → k) (X : Matrix (Fin m) (Fin m) k) (ε : k) :
    (Matrix.diagonal (-d)) * (ε • X.transpose) - (ε • X.transpose) * Matrix.diagonal (-d) =
      ε • (Matrix.diagonal d * X - X * Matrix.diagonal d).transpose := by
  have h := lie_diagonal_transpose d X
  have hneg : Matrix.diagonal (-d) = -Matrix.diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  calc _ = -(ε • (Matrix.diagonal d * X.transpose - X.transpose * Matrix.diagonal d)) := by
        rw [hneg, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        abel
    _ = _ := by rw [h, smul_neg, neg_neg]

end Complex

/-- The restriction `f_i|_𝔱` of the weights of `𝔠` on `ℂ^m` (proof of
Lemma 3.13 of [IndFunct]),
as in [IndFunct]: `e_i` for `i < l`, `−e_{m−1−i}` for `i ≥ m − l`, and `0` for the middle index if `m` is odd
(`0`-based, `l = ⌊m/2⌋`), evaluated at the coordinate `j`. -/
def fres (m i j : ℕ) : ℤ :=
  if i < m / 2 then (if i = j then 1 else 0) else if m - m / 2 ≤ i then -(if m - 1 - i = j then 1 else 0) else 0

/-- For `j < l`: `f_i|_𝔱(e_j)` is `[i = j] − [i = m − 1 − j]`. -/
theorem fres_eq (m i j : ℕ) (hj : j < m / 2) (hi : i < m) :
    fres m i j = (if i = j then 1 else 0) - (if i = m - 1 - j then 1 else 0) := by
  unfold fres
  split_ifs <;> omega

/-- **(Wt), restriction step**: `(Σ_i μ_i f_i)|_𝔱 = (μ_j − μ_{m−1−j})_j`. -/
theorem restrict_weight (m : ℕ) (μ : ℕ → ℤ) (j : ℕ) (hj : j < m / 2) :
    ∑ i ∈ range m, μ i * fres m i j = μ j - μ (m - 1 - j) := by
  rw [sum_congr rfl fun i hi => by rw [fres_eq m i j hj (mem_range.mp hi)]]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- The value `f_i(ξ)` for `ξ ∈ 𝔱` with coordinates `ξ_j`. -/
def fxi (m : ℕ) (ξ : ℕ → ℤ) (i : ℕ) : ℤ := ∑ j ∈ range (m / 2), fres m i j * ξ j

/-- **The ordering of `𝔟`**: for `ξ₁ > ⋯ > ξ_l > 0`, `i ↦ f_i(ξ)` is strictly
decreasing on `0 ≤ i < m`; so the positive roots `f_i − f_j` of `𝔟` are those with `i < j`, and the highest weight of
`M_μ` (`μ` dominant) with respect to `𝔟` is `Σ_j μ_j f_j`. -/
theorem fxi_strictAnti (m : ℕ) (ξ : ℕ → ℤ) (hξ : ∀ i i', i < i' → i' < m / 2 → ξ i' < ξ i)
    (hpos : ∀ i < m / 2, 0 < ξ i) {i i' : ℕ} (hii : i < i') (hi' : i' < m) : fxi m ξ i' < fxi m ξ i := by
  have hval : ∀ a < m, fxi m ξ a =
      if a < m / 2 then ξ a else if m - m / 2 ≤ a then -ξ (m - 1 - a) else 0 := by
    intro a ha
    unfold fxi fres
    split_ifs with h1 h2
    · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, ite_eq_left h1]
    · simp only [neg_mul, ite_mul, one_mul, zero_mul, sum_neg_distrib, sum_ite_eq, mem_range]
      rw [ite_eq_left (by omega)]
    · simp
  rw [hval i' hi', hval i (by omega)]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first
    | omega
    | exact hξ _ _ (by omega) (by omega)
    | (have := hpos (m - 1 - i') (by omega); omega)
    | (have := hpos i (by omega); omega)
    | (have := hpos (m - 1 - i') (by omega); have := hpos i (by omega); omega)
    | (have := hξ (m - 1 - i') (m - 1 - i) (by omega) (by omega); omega)

end AutomorphicPeriods.InducedFunctionals.Weights
