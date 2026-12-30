module

public import AutomorphicPeriods.InducedFunctionals.Weights.TwoRho
public import AutomorphicPeriods.InducedFunctionals.Hyp.Interlacing
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-!
# (Il) from (Bal_ℝ), Proposition Nzero, balanced branching (combinatorial core)

Paper labels:

* Lemma 3.13 of [IndFunct], second paragraph of the proof: (Il) from
  (Bal_ℝ) through (Br) for `GL_{n+1} ⊇ GL_n`;
* Corollary 5.8 of [IndFunct] (e): the condition on the highest weights `k`, `l` of
  `B°|_{K⁰}` (`CondE`), and (d) (`dist(a, λ(b, 0)) = 0`, the notation of
  Lemma 3.13 of [IndFunct]);
* Proposition 5.9 of [IndFunct]: at `μ = 0`, `k_j = n + 3 − 2j`,
  `l_j = n + 2 − 2j` satisfy (e); at a complex place `a = (n, …, −n)`, `b = (n − 1, …, 1 − n)`, `λ(b, 0) = b`
  interlaces `a`;
* Lemma 7.1 of [IndFunct].

Indexing is `0`-based (`k j` is [IndFunct]'s `k_{j+1}`). Weights are sequences `ℕ → ℤ`; only the entries in range are used.

**What is a hypothesis.** (Br) (Fulton–Harris (25.34), (25.35), p. 426, Exercise 6.12, p. 80, as cited in [IndFunct]
checked from page images, proof-bearing locators Knapp Thms 9.14, 9.16 and
Goodman–Wallach 8.1 not checked, per the `\comment` there) enters only through its combinatorial consequence:
in `il_of_interlacing` the interlacing `μ₁ ≥ a − ν_n ≥ μ₂ ≥ ⋯ ≥ μ_{n+1}`, which [IndFunct] derives from (Bal_ℝ) by (Br);
in `nzero_real_hom`, `nzero_cx_hom`, `balanced_real_hom` the implication `himp`: "(e) ⇒ `P`" resp.
"(d) ⇒ `P`" for an abstract proposition `P` (logical helper lemmas, not mapped). At
`P = (Hom_{L′}(B°, ε|_{L′}) ≠ 0)` the implication is Cor Corollary 5.8 of [IndFunct] (e), (d) without
Lemma A, for the highest weights of `B°`: the inputs `Hyp.BranchingSO`, `Hyp.BranchingU`, with the
highest weight tied to `B°` by `Deferred.KTypeHighestWeight` (Proposition 2.27 of [IndFunct],
resting on Knapp–Vogan 1995, Prop. 4.173 through Theorem 2.11 of [IndFunct]); see
`nzero_real`,
`nzero_cx`, `balanced_real_homLres` (`Weights/Nzero.lean`). Here the weights `k`, `l` (`a`, `b`) are
free arguments, and `hk`, `hlast`, `ha`, `hb` state their values at `μ = 0`.

The interlacing hypothesis `hIl` of `il_of_interlacing`,
`antitone_of_interlacing`, `antitone_nu_of_interlacing`, `balanced_real`, `balanced_real_hom` is the
structure `Hyp.BranchingInterlacing`, a numerical encoding of the cited consequence of (Br)
(D-InducedFunctionals-06). The implication hypotheses `himp` of `nzero_real_hom`, `nzero_cx_hom`,
`balanced_real_hom` have the abstract conclusion `P` and stay raw.

No `axiom`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Weights

open Finset Hyp

/-! ### (Il) from the interlacing (proof of Lemma 3.13 of [IndFunct]) -/

/-- `k_j = μ_j − μ_{n+2−j} + n + 3 − 2j` (`1`-based): (Wt) plus `2ρ(𝔲 ∩ 𝔰)` for `GL_{n+1}(ℝ)`. -/
def kOf (n : ℕ) (μ : ℕ → ℤ) (j : ℕ) : ℤ := μ j - μ (n - j) + ((n : ℤ) + 1 - 2 * j)

/-- `l_j = ν_j − ν_{n+1−j} + n + 2 − 2j` (`1`-based): (Wt) plus `2ρ(𝔲 ∩ 𝔰)` for `GL_n(ℝ)`. -/
def lOf (n : ℕ) (ν : ℕ → ℤ) (j : ℕ) : ℤ := ν j - ν (n - 1 - j) + ((n : ℤ) - 2 * j)

/-- `kOf` is `(Wt)` plus `twoRhoReal (n + 1)`. -/
theorem kOf_eq (n : ℕ) (μ : ℕ → ℤ) (j : ℕ) (hj : j < (n + 1) / 2) :
    kOf n μ j = ∑ i ∈ range (n + 1), μ i * fres (n + 1) i j + twoRhoReal (n + 1) ⟨j, hj⟩ := by
  rw [restrict_weight _ _ _ hj, twoRhoReal_apply, kOf, Nat.add_sub_cancel]; push_cast; try ring

/-- `lOf` is `(Wt)` plus `twoRhoReal n`. -/
theorem lOf_eq (n : ℕ) (ν : ℕ → ℤ) (j : ℕ) (hj : j < n / 2) :
    lOf n ν j = ∑ i ∈ range n, ν i * fres n i j + twoRhoReal n ⟨j, hj⟩ := by
  rw [restrict_weight _ _ _ hj, twoRhoReal_apply, lOf]

/-- **(Il) from (Bal_ℝ)** (Lemma 3.13 of [IndFunct], second assertion): if
`μ_i ≥ a − ν_{n−1−i} ≥ μ_{i+1}` for `i < n` (`0`-based; the consequence of (Bal_ℝ) by (Br)), then
`k_j > l_j > k_{j+1}` whenever the terms are defined. The first assertion (Wt) is not stated; the formulae for
`k`, `l` are built into `kOf`, `lOf` (omitted part D-InducedFunctionals-40). Trust: d/c*
(untracked: Lemma 3.11 of [IndFunct], from which (Wt) is obtained, and the results its proof
uses, and Corollary 3.10 of [IndFunct], for the formulae built into `kOf`, `lOf`, conventions §12 item 20; free use of
`BranchingInterlacing`, Q2, D-InducedFunctionals-06); `Hyp` input `BranchingInterlacing`. -/
theorem il_of_interlacing (n : ℕ) (μ ν : ℕ → ℤ) (a : ℤ)
    (hIl : BranchingInterlacing n μ ν a) :
    (∀ j, j < n / 2 → lOf n ν j < kOf n μ j) ∧
      (∀ j, j < n / 2 → j + 1 < (n + 1) / 2 → kOf n μ (j + 1) < lOf n ν j) := by
  constructor
  · intro j hj
    have h1 := (hIl.interlace j (by omega)).1
    have h2 := (hIl.interlace (n - 1 - j) (by omega)).2
    rw [show n - 1 - j + 1 = n - j by omega, show n - 1 - (n - 1 - j) = j by omega] at h2
    unfold kOf lOf; omega
  · intro j hj hj1
    have h1 := (hIl.interlace j (by omega)).2
    have h2 := (hIl.interlace (n - 1 - j) (by omega)).1
    rw [show n - 1 - (n - 1 - j) = j by omega] at h2
    unfold kOf lOf
    rw [show n - (j + 1) = n - 1 - j by omega]; push_cast; omega

/-! ### The condition of Corollary 5.8 of [IndFunct] (e) -/

/-- The chain `k₁, l₁, k₂, l₂, …` (`0`-based: `c (2j) = k j`, `c (2j + 1) = l j`); it has `n` terms. -/
def interleave (k l : ℕ → ℤ) (i : ℕ) : ℤ := if i % 2 = 0 then k (i / 2) else l (i / 2)

/-- **Condition (e) of Corollary 5.8 of [IndFunct]** on `k = (k₁, …, k_{⌊(n+1)/2⌋})`,
`l = (l₁, …, l_{⌊n/2⌋})`:
`k₁ ≥ l₁ ≥ k₂ ≥ l₂ ≥ ⋯`, the last inequality being `k_r ≥ |l_r|` for `n = 2r` and `l_{r−1} ≥ |k_r|` for
`n = 2r − 1 ≥ 3`; empty for `n = 1`. Encoded on the chain `c = interleave k l` of `n` terms:
`c₀ ≥ c₁ ≥ ⋯ ≥ c_{n−2} ≥ |c_{n−1}|`. -/
def CondE (n : ℕ) (k l : ℕ → ℤ) : Prop :=
  (∀ i, i + 2 < n → interleave k l (i + 1) ≤ interleave k l i) ∧
    (2 ≤ n → |interleave k l (n - 1)| ≤ interleave k l (n - 2))

/-- The last term of the chain is `k_r` for `n = 2r − 1` and `l_r` for `n = 2r` (`1`-based); so (e) involves the
last coordinate of the even orthogonal factor only through its absolute value ("up to the sign of the last
coordinate", proof of Proposition 5.9 of [IndFunct]). -/
theorem condE_congr (n : ℕ) {k l k' l' : ℕ → ℤ}
    (h : ∀ i, i + 1 < n → interleave k' l' i = interleave k l i)
    (hlast : |interleave k' l' (n - 1)| = |interleave k l (n - 1)|) : CondE n k' l' ↔ CondE n k l := by
  unfold CondE
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hn => ?_⟩
    · rw [← h i (by omega), ← h (i + 1) (by omega)]; exact h1 i hi
    · rw [← hlast, ← h (n - 2) (by omega)]; exact h2 hn
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hn => ?_⟩
    · rw [h i (by omega), h (i + 1) (by omega)]; exact h1 i hi
    · rw [hlast, h (n - 2) (by omega)]; exact h2 hn

/-! ### Proposition Nzero (Proposition 5.9 of [IndFunct]) -/

/-- `k_j = n + 3 − 2j` (`1`-based) at `μ = 0`: `2ρ(𝔲 ∩ 𝔰)` for `GL_{n+1}(ℝ)`. -/
def kZero (n : ℕ) (j : ℕ) : ℤ := (n : ℤ) + 1 - 2 * j

/-- `l_j = n + 2 − 2j` (`1`-based) at `μ = 0`: `2ρ(𝔲 ∩ 𝔰)` for `GL_n(ℝ)`. -/
def lZero (n : ℕ) (j : ℕ) : ℤ := (n : ℤ) - 2 * j

theorem kZero_eq (n j : ℕ) (hj : j < (n + 1) / 2) : kZero n j = twoRhoReal (n + 1) ⟨j, hj⟩ := by
  rw [twoRhoReal_apply, kZero]; push_cast; ring

theorem lZero_eq (n j : ℕ) (hj : j < n / 2) : lZero n j = twoRhoReal n ⟨j, hj⟩ := by
  rw [twoRhoReal_apply, lZero]

/-- The chain at `μ = 0` is `n + 1, n, n − 1, …, 2`: `k_j − l_j = 1 = l_j − k_{j+1}`. -/
theorem interleave_zero (n i : ℕ) : interleave (kZero n) (lZero n) i = (n : ℤ) + 1 - i := by
  unfold interleave kZero lZero
  split_ifs with h <;> omega

/-- **Proposition 5.9 of [IndFunct], real place, combinatorial core**: `kZero`, `lZero`
satisfy (e) for every `n ≥ 1`; the last inequality is `3 ≥ 2`. -/
theorem condE_zero (n : ℕ) : CondE n (kZero n) (lZero n) := by
  refine ⟨fun i _ => ?_, fun hn => ?_⟩
  · rw [interleave_zero, interleave_zero]; push_cast; omega
  · rw [interleave_zero, interleave_zero, abs_of_nonneg (by omega)]; omega

/-- **Proposition 5.9 of [IndFunct], real place.** Let `k`, `l` be the highest weights of
`B°|_{K⁰}`, which are
`kZero`, `lZero` up to the sign of the last coordinate of the even orthogonal factor (Proposition 2.27 of [IndFunct] at `μ = 0`). Here `k`, `l` are free; the link to `B°` is made in
`nzero_real`. Assume (`himp`) that (e) implies the abstract proposition `P` (in `nzero_real`:
`Hom_{L′}(B°, ε|_{L′}) ≠ 0`, Lemma A being applied separately). Then `P`, for every `n ≥ 1`. -/
theorem nzero_real_hom (n : ℕ) (k l : ℕ → ℤ) {P : Prop}
    (hk : ∀ i, i + 1 < n → interleave k l i = interleave (kZero n) (lZero n) i)
    (hlast : |interleave k l (n - 1)| = |interleave (kZero n) (lZero n) (n - 1)|)
    (himp : CondE n k l → P) : P :=
  himp ((condE_congr n hk hlast).mpr (condE_zero n))

/-! ### The complex place: `dist(a, λ(b, l))` -/

/-- `λ(b, l) = (l − b_n, …, l − b₁)`, the highest weight of `B_σ^* ⊗ det^l`. -/
def lam (n : ℕ) (b : ℕ → ℤ) (l : ℤ) (i : ℕ) : ℤ := l - b (n - 1 - i)

/-- `dist(a, λ) = Σ_{i=1}^{n} ((λ_i − a_i)_+ + (a_{i+1} − λ_i)_+)`. -/
def dist (n : ℕ) (a lam : ℕ → ℤ) : ℤ := ∑ i ∈ range n, (max (lam i - a i) 0 + max (a (i + 1) - lam i) 0)

/-- `dist(a, λ) = 0` iff `λ` interlaces `a`: `a_i ≥ λ_i ≥ a_{i+1}`. -/
theorem dist_eq_zero_iff (n : ℕ) (a lam : ℕ → ℤ) :
    dist n a lam = 0 ↔ ∀ i < n, a (i + 1) ≤ lam i ∧ lam i ≤ a i := by
  unfold dist
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (le_max_right _ _) (le_max_right _ _))]
  refine forall_congr' fun i => ?_
  rw [mem_range]
  refine imp_congr_right fun _ => ?_
  constructor
  · intro h
    have h1 := le_max_left (lam i - a i) 0
    have h2 := le_max_left (a (i + 1) - lam i) 0
    have h3 := le_max_right (lam i - a i) 0
    have h4 := le_max_right (a (i + 1) - lam i) 0
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp

/-- `a = (n, n − 2, …, −n)`: `2ρ(𝔲 ∩ 𝔰)` on `U(n + 1)` at `μ = 0`. -/
def aZero (n : ℕ) (i : ℕ) : ℤ := (n : ℤ) - 2 * i

/-- `b = (n − 1, n − 3, …, 1 − n)`: `2ρ(𝔲 ∩ 𝔰)` on `U(n)` at `μ = 0`. -/
def bZero (n : ℕ) (i : ℕ) : ℤ := (n : ℤ) - 1 - 2 * i

theorem aZero_eq (n i : ℕ) (hi : i < n + 1) : aZero n i = twoRhoCx (n + 1) ⟨i, hi⟩ := by
  rw [twoRhoCx_apply, aZero]; push_cast; ring

theorem bZero_eq (n i : ℕ) (hi : i < n) : bZero n i = twoRhoCx n ⟨i, hi⟩ := by
  rw [twoRhoCx_apply, bZero]

/-- **Proposition 5.9 of [IndFunct], complex place, combinatorial core**: `λ(b, 0) = b`,
and it interlaces `a`, i.e. `dist(a, λ(b, 0)) = 0`. -/
theorem lam_bZero (n i : ℕ) (hi : i < n) : lam n (bZero n) 0 i = bZero n i := by
  unfold lam bZero; rw [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]; ring

theorem dist_zero (n : ℕ) : dist n (aZero n) (lam n (bZero n) 0) = 0 := by
  rw [dist_eq_zero_iff]
  intro i hi
  rw [lam_bZero n i hi]
  unfold aZero bZero; push_cast; constructor <;> linarith

/-- **Proposition 5.9 of [IndFunct], complex place.** With `a`, `b` the highest weights of
the bottom layers equal to
`aZero`, `bZero` (`ha`, `hb`: Prop Proposition 2.27 of [IndFunct] at `μ = 0`, and the
identification of `2ρ(𝔲 ∩ 𝔰)` in
`TwoRho.lean`) and (`himp`) `dist(a, λ(b, 0)) = 0 ⇒ P`, `P` holds ([IndFunct]: a quasi-character
is trivial on `U(n)`, so `ε = 1 = det⁰`). -/
theorem nzero_cx_hom (n : ℕ) (a b : ℕ → ℤ) {P : Prop} (ha : ∀ i < n + 1, a i = aZero n i)
    (hb : ∀ i < n, b i = bZero n i) (himp : dist n a (lam n b 0) = 0 → P) : P := by
  apply himp
  rw [dist_eq_zero_iff]
  intro i hi
  have h := (dist_eq_zero_iff n _ _).mp (dist_zero n) i hi
  rw [ha i (by omega), ha (i + 1) (by omega)]
  unfold lam at h ⊢
  rw [hb (n - 1 - i) (by omega)]
  exact h

/-! ### Balanced branching (Lemma 7.1 of [IndFunct]), combinatorial core -/

/-- The interlacing forces `μ` antitone on `0, …, n`. Trust: c* (free use of `BranchingInterlacing`,
Q2, D-InducedFunctionals-06). -/
theorem antitone_of_interlacing (n : ℕ) (μ ν : ℕ → ℤ) (a : ℤ)
    (hIl : BranchingInterlacing n μ ν a) :
    ∀ i j, i ≤ j → j ≤ n → μ j ≤ μ i := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := hIl.interlace j (by omega)
    have := ih (by omega)
    linarith [this]

/-- ... and `ν` antitone on `0, …, n − 1`. Trust: c* (as `antitone_of_interlacing`). -/
theorem antitone_nu_of_interlacing (n : ℕ) (μ ν : ℕ → ℤ) (a : ℤ)
    (hIl : BranchingInterlacing n μ ν a) :
    ∀ i j, i ≤ j → j + 1 ≤ n → ν j ≤ ν i := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    -- `a − ν_j ≤ μ_{n−1−j} ≤ a − ν_{j+1}`
    have := ih (by omega)
    have h4 := (hIl.interlace (n - 2 - j) (by omega)).2
    have h5 := (hIl.interlace (n - 1 - j) (by omega)).1
    rw [show n - 2 - j + 1 = n - 1 - j by omega, show n - 1 - (n - 2 - j) = j + 1 by omega] at h4
    rw [show n - 1 - (n - 1 - j) = j by omega] at h5
    linarith

/-- **Lemma 7.1 of [IndFunct], real place, the "more precisely" clause**: under the
interlacing (from (D4) by (Br)),
`k₁ > l₁ > k₂ > ⋯` strictly, `k_j ≥ n + 3 − 2j ≥ 2` and `l_j ≥ n + 2 − 2j ≥ 2` (`1`-based); hence (e).
Not the row's declaration: the printed assertion `Hom ≠ 0` is `balanced_real_homLres` (`Weights/Nzero.lean`),
the row of the lemma (omitted part D-InducedFunctionals-41). The formulae for `k`, `l` are built into `kOf`,
`lOf` and rest on printed results without Lean proof (D-InducedFunctionals-40, -42).
Trust: c* as computed from its binders (free use of
`BranchingInterlacing`, Q2, D-InducedFunctionals-06); `Hyp` input `BranchingInterlacing`. -/
theorem balanced_real (n : ℕ) (μ ν : ℕ → ℤ) (a : ℤ)
    (hIl : BranchingInterlacing n μ ν a) :
    (∀ i, i + 1 < n → interleave (kOf n μ) (lOf n ν) (i + 1) < interleave (kOf n μ) (lOf n ν) i) ∧
      (∀ i < n, 2 ≤ interleave (kOf n μ) (lOf n ν) i) ∧ CondE n (kOf n μ) (lOf n ν) := by
  obtain ⟨hIl1, hIl2⟩ := il_of_interlacing n μ ν a hIl
  have hμ := antitone_of_interlacing n μ ν a hIl
  have hν := antitone_nu_of_interlacing n μ ν a hIl
  have hstrict : ∀ i, i + 1 < n → interleave (kOf n μ) (lOf n ν) (i + 1) < interleave (kOf n μ) (lOf n ν) i := by
    intro i hi
    unfold interleave
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [ite_eq_right (by omega), ite_eq_left h]
      rw [show (i + 1) / 2 = i / 2 by omega]
      exact hIl1 _ (by omega)
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      rw [show (i + 1) / 2 = i / 2 + 1 by omega]
      exact hIl2 _ (by omega) (by omega)
  have hge : ∀ i < n, 2 ≤ interleave (kOf n μ) (lOf n ν) i := by
    intro i hi
    unfold interleave kOf lOf
    split_ifs with h
    · have := hμ (i / 2) (n - i / 2) (by omega) (by omega); push_cast; omega
    · have := hν (i / 2) (n - 1 - i / 2) (by omega) (by omega); push_cast; omega
  refine ⟨hstrict, hge, fun i hi => (hstrict i (by omega)).le, fun hn => ?_⟩
  have h1 := hstrict (n - 2) (by omega)
  have h2 := hge (n - 1) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at h1
  rw [abs_of_nonneg (by omega)]; exact h1.le

/-- **Lemma 7.1 of [IndFunct], real place**, logical form: with an implication `himp`
from (e)
to an abstract `P`, and `k`, `l` equal to `kOf`, `lOf` up to the sign of the last coordinate, `P`
holds. The form with `P = (Hom_{L′}(B°, ε|_{L′}) ≠ 0)` and the highest weights tied to `B°` is
`balanced_real_homLres` (`Weights/Nzero.lean`). The formulae for `k`, `l` are built into `kOf`,
`lOf` and rest on printed results without Lean proof (D-InducedFunctionals-40, -42). Trust: c*
(free use of `BranchingInterlacing`, Q2, D-InducedFunctionals-06); `Hyp` input
`BranchingInterlacing`. -/
theorem balanced_real_hom (n : ℕ) (μ ν : ℕ → ℤ) (a : ℤ)
    (hIl : BranchingInterlacing n μ ν a) (k l : ℕ → ℤ) {P : Prop}
    (hk : ∀ i, i + 1 < n → interleave k l i = interleave (kOf n μ) (lOf n ν) i)
    (hlast : |interleave k l (n - 1)| = |interleave (kOf n μ) (lOf n ν) (n - 1)|)
    (himp : CondE n k l → P) : P :=
  himp ((condE_congr n hk hlast).mpr (balanced_real n μ ν a hIl).2.2)

/-- **Lemma 7.1 of [IndFunct], complex place**: if `Y` interlaces `X`
(`X_i ≥ Y_i ≥ X_{i+1}`), then `a = X + (n, n − 2, …, −n)` and `λ = Y + (n − 1, …, 1 − n)` satisfy
`a_i − λ_i = X_i − Y_i + 1 ≥ 1` and `λ_i − a_{i+1} = Y_i − X_{i+1} + 1 ≥ 1`; so `dist(a, λ) = 0`. -/
theorem balanced_cx (n : ℕ) (X Y : ℕ → ℤ) (hXY : ∀ i < n, X (i + 1) ≤ Y i ∧ Y i ≤ X i) :
    (∀ i < n, 1 ≤ (X i + aZero n i) - (Y i + bZero n i) ∧ 1 ≤ (Y i + bZero n i) - (X (i + 1) + aZero n (i + 1))) ∧
      dist n (fun i => X i + aZero n i) (fun i => Y i + bZero n i) = 0 := by
  have h : ∀ i < n, 1 ≤ (X i + aZero n i) - (Y i + bZero n i) ∧
      1 ≤ (Y i + bZero n i) - (X (i + 1) + aZero n (i + 1)) := by
    intro i hi
    have := hXY i hi
    unfold aZero bZero; push_cast; constructor <;> linarith
  refine ⟨h, (dist_eq_zero_iff _ _ _).mpr fun i hi => ?_⟩
  have := h i hi
  constructor <;> linarith

/-- Interlacing is preserved under sums (proof of Lemma 7.1 of [IndFunct]). -/
theorem interlace_add (n : ℕ) (X₁ Y₁ X₂ Y₂ : ℕ → ℤ) (h₁ : ∀ i < n, X₁ (i + 1) ≤ Y₁ i ∧ Y₁ i ≤ X₁ i)
    (h₂ : ∀ i < n, X₂ (i + 1) ≤ Y₂ i ∧ Y₂ i ≤ X₂ i) :
    ∀ i < n, X₁ (i + 1) + X₂ (i + 1) ≤ Y₁ i + Y₂ i ∧ Y₁ i + Y₂ i ≤ X₁ i + X₂ i := by
  intro i hi
  have := h₁ i hi; have := h₂ i hi
  constructor <;> linarith

end AutomorphicPeriods.InducedFunctionals.Weights
