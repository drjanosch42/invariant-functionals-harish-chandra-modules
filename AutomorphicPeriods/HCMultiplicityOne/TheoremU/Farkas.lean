module

public import Mathlib

/-!
# Farkas' lemma over a linear ordered field (Fourier–Motzkin)

Mathlib has only the topological Farkas lemma (`ProperCone.hyperplane_separation_point`, over `ℝ`) and no
finite-dimensional statement over an arbitrary ordered field (`PointedCone.DualFG` is a definition, and
Minkowski–Weyl is not proved). Corollary 7.2 of [MultOne] needs the statement over `ℚ`, since
cocharacters are integral
points. This file proves it from scratch by Fourier–Motzkin elimination:

* `fm_certificate` (inhomogeneous affine Farkas lemma, proved by Fourier–Motzkin elimination; not Motzkin's
  transposition theorem, which is `cone_ii`): a finite system `e i ≤ ∑ j, A i j * x j` without solution has a
  certificate `l ≥ 0` with `∑ i, l i * A i j = 0` and `∑ i, l i * e i > 0`;
* `cone_farkas` (Farkas): `b ∉ cone(a)` implies a functional `φ ≥ 0` on the generators with `φ b < 0`.

No hypothesis beyond the ordered field. The converse directions are `fm_infeasible_of_certificate` and
`not_mem_cone_of_functional`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremU

open Finset

section FM

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- Choosing a point between two finite families of bounds. -/
theorem exists_between {ι : Type*} (P M : Finset ι) (lo up : ι → K)
    (h : ∀ i ∈ P, ∀ k ∈ M, lo i ≤ up k) :
    ∃ t : K, (∀ i ∈ P, lo i ≤ t) ∧ ∀ k ∈ M, t ≤ up k := by
  by_cases hP : P.Nonempty
  · refine ⟨P.sup' hP lo, fun i hi => Finset.le_sup' lo hi, fun k hk => ?_⟩
    exact Finset.sup'_le hP lo fun i hi => h i hi k hk
  · by_cases hM : M.Nonempty
    · refine ⟨M.inf' hM up, fun i hi => (hP ⟨i, hi⟩).elim, fun k hk => Finset.inf'_le up hk⟩
    · refine ⟨0, fun i hi => (hP ⟨i, hi⟩).elim, fun k hk => (hM ⟨k, hk⟩).elim⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reindexing identity for the Fourier–Motzkin combination of certificates. -/
theorem comb_sum {ι : Type*} [Fintype ι] (μ p q : ι → ι → K) (f : ι → K) :
    ∑ i, (∑ k, μ i k * p i k + ∑ a, μ a i * q a i) * f i
      = ∑ i, ∑ k, μ i k * (p i k * f i + q i k * f k) := by
  have h1 : ∑ i, (∑ k, μ i k * p i k + ∑ a, μ a i * q a i) * f i
      = ∑ i, ∑ k, μ i k * p i k * f i + ∑ i, ∑ a, μ a i * q a i * f i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  have h2 : ∑ i, ∑ k, μ i k * (p i k * f i + q i k * f k)
      = ∑ i, ∑ k, μ i k * p i k * f i + ∑ i, ∑ k, μ i k * q i k * f k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, h2]
  congr 1
  rw [Finset.sum_comm]

/-- The easy direction of the affine Farkas lemma. -/
theorem fm_infeasible_of_certificate {ι : Type*} [Fintype ι] {n : ℕ} (A : ι → Fin n → K) (e : ι → K)
    (l : ι → K) (hl : ∀ i, 0 ≤ l i) (hA : ∀ j, ∑ i, l i * A i j = 0) (he : 0 < ∑ i, l i * e i) :
    ¬ ∃ x : Fin n → K, ∀ i, e i ≤ ∑ j, A i j * x j := by
  rintro ⟨x, hx⟩
  have h1 : ∑ i, l i * e i ≤ ∑ i, l i * ∑ j, A i j * x j :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hl i)
  have h2 : ∑ i, l i * ∑ j, A i j * x j = 0 := by
    have : ∑ i, l i * ∑ j, A i j * x j = ∑ j, (∑ i, l i * A i j) * x j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [this]; simp [hA]
  linarith

/-- Fourier–Motzkin elimination: a finite system of linear inequalities over an ordered field without a
solution has a non-negative linear combination of the rows that is `0 ≥ c` with `c > 0`
(the inhomogeneous, affine Farkas lemma). -/
theorem fm_certificate : ∀ (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Fin n → K) (e : ι → K),
    (¬ ∃ x : Fin n → K, ∀ i, e i ≤ ∑ j, A i j * x j) →
    ∃ l : ι → K, (∀ i, 0 ≤ l i) ∧ (∀ j, ∑ i, l i * A i j = 0) ∧ 0 < ∑ i, l i * e i := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ A e hinf
    have : ∃ i, 0 < e i := by
      by_contra hc
      push Not at hc
      exact hinf ⟨fun j => j.elim0, fun i => by simpa using hc i⟩
    obtain ⟨i, hi⟩ := this
    refine ⟨Pi.single i 1, fun i' => ?_, fun j => j.elim0, ?_⟩
    · by_cases h : i' = i
      · subst h; simp
      · simp [h]
    · simpa [Pi.single_apply] using hi
  | succ n ih =>
    intro ι _ _ A e hinf
    classical
    let c : ι → K := fun i => A i (Fin.last n)
    let p : ι → ι → K := fun i k =>
      if 0 < c i ∧ c k < 0 then -c k else if i = k ∧ c i = 0 then 1 else 0
    let q : ι → ι → K := fun i k => if 0 < c i ∧ c k < 0 then c i else 0
    have hp : ∀ i k, 0 ≤ p i k := by
      intro i k
      simp only [p]
      split_ifs with h1 h2
      · linarith [h1.2]
      · exact zero_le_one
      · exact le_rfl
    have hq : ∀ i k, 0 ≤ q i k := by
      intro i k
      simp only [q]
      split_ifs with h1
      · exact h1.1.le
      · exact le_rfl
    have hpq : ∀ i k, p i k * c i + q i k * c k = 0 := by
      intro i k
      by_cases h1 : 0 < c i ∧ c k < 0
      · simp only [p, q, ite_eq_left h1]; ring
      · by_cases h2 : i = k ∧ c i = 0
        · obtain ⟨rfl, h0⟩ := h2
          simp [p, q, h0]
        · simp [p, q, h1, h2]
    let A' : ι × ι → Fin n → K := fun ik j =>
      p ik.1 ik.2 * A ik.1 j.castSucc + q ik.1 ik.2 * A ik.2 j.castSucc
    let e' : ι × ι → K := fun ik => p ik.1 ik.2 * e ik.1 + q ik.1 ik.2 * e ik.2
    have hinf' : ¬ ∃ x : Fin n → K, ∀ ik, e' ik ≤ ∑ j, A' ik j * x j := by
      rintro ⟨x, hx⟩
      let S : ι → K := fun i => ∑ j : Fin n, A i j.castSucc * x j
      have hS : ∀ ik : ι × ι, ∑ j, A' ik j * x j = p ik.1 ik.2 * S ik.1 + q ik.1 ik.2 * S ik.2 := by
        intro ik
        simp only [A', S, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
      have hx' : ∀ i k, p i k * e i + q i k * e k ≤ p i k * S i + q i k * S k := by
        intro i k
        have := hx (i, k)
        rw [hS] at this
        exact this
      -- bounds
      let P : Finset ι := Finset.univ.filter fun i => 0 < c i
      let M : Finset ι := Finset.univ.filter fun i => c i < 0
      let lo : ι → K := fun i => (e i - S i) / c i
      let up : ι → K := fun k => (S k - e k) / (-c k)
      have hlu : ∀ i ∈ P, ∀ k ∈ M, lo i ≤ up k := by
        intro i hi k hk
        simp only [P, M, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
        have h := hx' i k
        have hp' : p i k = -c k := by simp [p, hi, hk]
        have hq' : q i k = c i := by simp [q, hi, hk]
        rw [hp', hq'] at h
        simp only [lo, up]
        rw [div_le_div_iff₀ hi (by linarith)]
        nlinarith
      obtain ⟨t, ht1, ht2⟩ := exists_between P M lo up hlu
      apply hinf
      refine ⟨Fin.snoc x t, fun i => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      change e i ≤ S i + c i * t
      rcases lt_trichotomy (c i) 0 with h | h | h
      · have hk : i ∈ M := by simp [M, h]
        have := ht2 i hk
        simp only [up] at this
        rw [le_div_iff₀ (by linarith)] at this
        nlinarith
      · have := hx' i i
        have hp' : p i i = 1 := by simp [p, h]
        have hq' : q i i = 0 := by simp [q, h]
        rw [hp', hq'] at this
        rw [h]; linarith
      · have hi : i ∈ P := by simp [P, h]
        have := ht1 i hi
        simp only [lo] at this
        rw [div_le_iff₀ h] at this
        linarith
    obtain ⟨μ, hμ0, hμA, hμe⟩ := ih A' e' hinf'
    refine ⟨fun i => ∑ k, μ (i, k) * p i k + ∑ a, μ (a, i) * q a i, fun i => ?_, fun j => ?_, ?_⟩
    · exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hμ0 _) (hp _ _))
        (Finset.sum_nonneg fun a _ => mul_nonneg (hμ0 _) (hq _ _))
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · have key := comb_sum (fun i k => μ (i, k)) p q c
        show ∑ i, (∑ k, μ (i, k) * p i k + ∑ a, μ (a, i) * q a i) * c i = 0
        rw [key]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
        simp [hpq]
      · have key := comb_sum (fun i k => μ (i, k)) p q (fun i => A i j'.castSucc)
        have h0 := hμA j'
        rw [Fintype.sum_prod_type] at h0
        show ∑ i, (∑ k, μ (i, k) * p i k + ∑ a, μ (a, i) * q a i) * A i j'.castSucc = 0
        rw [key, ← h0]
    · have key := comb_sum (fun i k => μ (i, k)) p q e
      show 0 < ∑ i, (∑ k, μ (i, k) * p i k + ∑ a, μ (a, i) * q a i) * e i
      rw [key]
      rw [Fintype.sum_prod_type] at hμe
      refine lt_of_lt_of_eq hμe ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [e']

end FM

/-! ### Farkas' lemma for finitely generated cones -/

section Farkas

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `b` lies in the cone spanned by the finite family `a` of vectors of `K^n`. -/
def InCone {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → K) (b : Fin n → K) : Prop :=
  ∃ c : ι → K, (∀ i, 0 ≤ c i) ∧ ∀ j, b j = ∑ i, c i * a i j

/-- The pairing `φ ⬝ v` on `K^n`. -/
def dotp {n : ℕ} (φ v : Fin n → K) : K := ∑ j, φ j * v j

/-- **Farkas' lemma** over a linear ordered field: a vector outside a finitely generated cone is separated
from it by a linear form that is `≥ 0` on the generators and `< 0` on the vector. -/
theorem cone_farkas {ι : Type} [Fintype ι] {n : ℕ} (a : ι → Fin n → K) (b : Fin n → K)
    (hb : ¬ InCone a b) : ∃ φ : Fin n → K, (∀ i, 0 ≤ dotp φ (a i)) ∧ dotp φ b < 0 := by
  classical
  by_contra hcon
  push Not at hcon
  let A : Option ι → Fin n → K := fun o j => o.elim (-b j) (fun i => a i j)
  let e : Option ι → K := fun o => o.elim 1 (fun _ => 0)
  have hinf : ¬ ∃ x : Fin n → K, ∀ o, e o ≤ ∑ j, A o j * x j := by
    rintro ⟨x, hx⟩
    have h1 : ∀ i, 0 ≤ dotp x (a i) := fun i => by
      have := hx (some i)
      simpa [A, e, dotp, mul_comm] using this
    have h2 := hx none
    have h3 : dotp x b < 0 := by
      simp only [A, e, Option.elim] at h2
      have : ∑ j, -b j * x j = -dotp x b := by
        simp [dotp, mul_comm, Finset.sum_neg_distrib]
      linarith
    have := hcon x h1
    linarith
  obtain ⟨l, hl0, hlA, hle⟩ := fm_certificate n A e hinf
  have hn : 0 < l none := by
    have : ∑ o, l o * e o = l none := by simp [e, Fintype.sum_option]
    rw [this] at hle; exact hle
  apply hb
  refine ⟨fun i => l (some i) / l none, fun i => div_nonneg (hl0 _) hn.le, fun j => ?_⟩
  have h := hlA j
  simp only [A, Fintype.sum_option, Option.elim] at h
  have h' : b j = (∑ i, l (some i) * a i j) / l none := by
    rw [eq_div_iff hn.ne']
    linarith
  rw [h', Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The easy direction: a form which is `≥ 0` on the generators and `< 0` on `b` excludes `b ∈ cone`. -/
theorem not_mem_cone_of_functional {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → K)
    (b φ : Fin n → K) (h1 : ∀ i, 0 ≤ dotp φ (a i)) (h2 : dotp φ b < 0) : ¬ InCone a b := by
  rintro ⟨c, hc, hb⟩
  have : dotp φ b = ∑ i, c i * dotp φ (a i) := by
    simp only [dotp, hb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : 0 ≤ ∑ i, c i * dotp φ (a i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (h1 i)
  linarith

end Farkas

end AutomorphicPeriods.HCMultiplicityOne.TheoremU
