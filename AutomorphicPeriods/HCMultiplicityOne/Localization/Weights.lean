module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Basic

/-!
# The weight bound at a non-open orbit

Paper labels:
Lemma 5.8 of [MultOne] (i), Definition 5.10 of [MultOne], Theorem 5.11 of [MultOne],
Lemma 5.12 of [MultOne],
the paragraph following it, the algebraic core of Lemma 5.13 of [MultOne].

Honest meaning.
* `schur_weight_identity` is Lemma schur (i), weight part, proved: if the entries of a square matrix over a
  polynomial ring are weighted homogeneous of weight `ω_a - κ_b` and its value at `t = 0` is invertible, then
  `Σ ω_a = Σ κ_b`. (The torus acts on the coordinates `t_l` through the weights `wt t_l`; the matrix is
  `A_{I₀J₀}`, with `I₀` and `J₀` identified with one index type.)
* `SliceWeights` records, at a non-open orbit `𝒞 ∋ y`, the `T_𝒞`-weights entering the proof of
  Theorem lpweightbound: of the coordinates `t_l` of the slice (`= wt N_𝒞^*`), of the rows `I₀` and `I'` of `F`
  (`I'` carries the weights of `R_y`, Lemma schur (ii)), of the columns `J₀`, `J'` of `Φ_y` (the `κ_b`, `b ∈ J'`,
  are the weights of `Z_y^*`, Lemma schur (ii)), of `𝔲_𝒞`, and the fibre weight of `𝓛' = 𝓛 ⊗ det N^{-1}`.
  The weight of `𝓛_y` is `wt 𝓛'_y + Σ_b κ_b` (`𝓛 = 𝓛' ⊗ det N`). The identification of the weights of `R_y`,
  `Z_y^*` with the rows `I'` and columns `J'` (Lemma schur (ii)) is built into the encoding.
  `SliceWeights` also carries the minor `A_{I₀J₀}`; under its homogeneity and invertibility at `0`
  (`SliceWeights.SchurMinor`) the weight identity of Lemma schur (i) is derived
  (`SchurMinor.schurId`).
* `SliceWeights.displayed` is the set of weights of the vectors `ξ_P ⊗ t^{-1-α} c_{J'}^β e_S ⊗ v` of the proof of
  Theorem lpweightbound, with all `P`, `α`, `β`, `S`; the degree constraints `|S| = c - p`, `|β| = d - |S|` are
  dropped, which only enlarges the set. That every `T_𝒞`-weight of `Λ^a 𝔲_𝒞^* ⊗ ℍ^p_y(Σ, 𝒦_d|_Σ)` lies in this set
  is Lemmas schur (iii) and slicelocalcoh (Koszul reduction and local cohomology of a polynomial ring); this is
  the `Deferred` input `Deferred.SliceLocalWeights` (`Deferred/Localization.lean`), not proved here.
* `lpweightbound`, `mplus` prove the weight inequalities of Theorem lpweightbound and Lemma mplus for every
  displayed weight, and hence (LV_𝒞) (`lv_of_lp`, `lv_of_mplus`): no displayed weight is `0`.
* `mplus_shift` is the paragraph following Lemma mplus; `lpmonotone_core` the weight step of Lemma lpmonotone.
A cocharacter is an additive map `φ : M →+ ℤ` on the character lattice `M`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.Localization

open MvPolynomial Finset

/-! ### Lemma schur (i): the weight identity -/

section Schur

variable {R : Type*} [CommRing R] {ι : Type*} {M : Type*} [AddCommGroup M] (w : ι → M)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a matrix whose `(a, b)` entry is weighted homogeneous of weight `ω a - κ b` is weighted
homogeneous of weight `Σ ω - Σ κ`. -/
theorem det_isWeightedHomogeneous (A : Matrix n n (MvPolynomial ι R)) (ω κ : n → M)
    (hA : ∀ a b, IsWeightedHomogeneous w (A a b) (ω a - κ b)) :
    IsWeightedHomogeneous w A.det (∑ a, ω a - ∑ b, κ b) := by
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ (fun σ _ => ?_)
  have hp : IsWeightedHomogeneous w (∏ i, A (σ i) i) (∑ i, (ω (σ i) - κ i)) :=
    IsWeightedHomogeneous.prod _ _ _ (fun i _ => hA (σ i) i)
  have hs : ∑ i, (ω (σ i) - κ i) = ∑ a, ω a - ∑ b, κ b := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ ω]
  rw [hs] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul]; exact hp.neg

/-- A weighted homogeneous polynomial with non-zero constant term has weight `0`. -/
theorem weight_eq_zero_of_constantCoeff_ne_zero {p : MvPolynomial ι R} {m : M}
    (hp : IsWeightedHomogeneous w p m) (h0 : constantCoeff p ≠ 0) : m = 0 := by
  have h : p.coeff 0 ≠ 0 := by rwa [← constantCoeff_eq]
  have := hp h
  simpa using this.symm

/-- **Lemma schur (i)**, weight part (Lemma 5.8 of [MultOne]). Let the entries of the square
matrix `A` (the minor `A_{I₀J₀}`, rows and columns identified with `n`) be weighted homogeneous of weight
`ω_a - κ_b`, and let `A(0)` be invertible. Then `Σ_{a∈I₀} ω_a = Σ_{b∈J₀} κ_b`. `h0` is printed (class (i)); `hA`, the
homogeneity of the set-up of Section 5.3 of [MultOne], is a gap (D-HCMultiplicityOne-21). Only the
weight part of (i) (omitted part, D-HCMultiplicityOne-22). Trust: a* (open gap `hA`). -/
theorem schur_weight_identity (A : Matrix n n (MvPolynomial ι R)) (ω κ : n → M)
    (hA : ∀ a b, IsWeightedHomogeneous w (A a b) (ω a - κ b))
    (h0 : (A.map constantCoeff).det ≠ 0) : ∑ a, ω a = ∑ b, κ b := by
  have h := det_isWeightedHomogeneous w A ω κ hA
  have hc : constantCoeff A.det ≠ 0 := by
    rw [RingHom.map_det]; exact h0
  exact sub_eq_zero.mp (weight_eq_zero_of_constantCoeff_ne_zero w h hc)

end Schur

/-! ### The weight bound -/

/-- The `T_𝒞`-weights at a non-open orbit entering Theorem lpweightbound, in a character lattice `M`:
`c = k_𝒞` coordinates `t_l` of the slice, `k` rows `I₀` / columns `J₀` of the invertible minor, `m'` rows `I'`
(weights of `R_y`), `r = r_𝒞` columns `J'` (weights of `Z_y^*`), `u` weights of `𝔲_𝒞`, and the fibre weight of
`𝓛'`; and the minor `A_{I₀J₀}` over `A = ℂ[t_1, …, t_c]` of the set-up of
Section 5.3 of [MultOne] and Lemma 5.8 of [MultOne] (its properties are
`SchurMinor`). -/
structure SliceWeights (M : Type*) [AddCommGroup M] where
  c : ℕ
  k : ℕ
  m' : ℕ
  r : ℕ
  u : ℕ
  /-- weights of the coordinates `t_l`, i.e. of `N_𝒞^*` -/
  tw : Fin c → M
  /-- weights `ω_a` of the rows `I₀` of `F` -/
  ω₀ : Fin k → M
  /-- weights `ω_s` of the rows `I'` (the weights of `R_y`) -/
  ω' : Fin m' → M
  /-- weights `κ_b` of the columns `J₀` -/
  κ₀ : Fin k → M
  /-- weights `κ_b` of the columns `J'` (the weights of `Z_y^*`) -/
  κ' : Fin r → M
  /-- weights of `𝔲_𝒞` -/
  uw : Fin u → M
  /-- the fibre weight of `𝓛' = 𝓛 ⊗ det N^{-1}` at `y` -/
  wtL' : M
  /-- the minor `A_{I₀J₀}` (rows `I₀`, columns `J₀`, both identified with `Fin k`) -/
  A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin c) ℂ)

namespace SliceWeights

variable {M : Type*} [AddCommGroup M] (D : SliceWeights M)

/-- The fibre weight of `𝓛 = 𝓛' ⊗ det N` at `y`. -/
def wtL : M := D.wtL' + (∑ b, D.κ₀ b + ∑ b, D.κ' b)

/-- The weights of the vectors `ξ_P ⊗ t^{-1-α} c_{J'}^β e_S ⊗ v` (proof of
Theorem 5.11 of [MultOne]), for all
`P ⊆ 𝔲`-indices, `α ∈ ℕ^c`, `β ∈ ℕ^{J'}`, `S ⊆ I'`. -/
def displayed : Set M :=
  {x | ∃ (P : Finset (Fin D.u)) (α : Fin D.c → ℕ) (β : Fin D.r → ℕ) (S : Finset (Fin D.m')),
    x = -(∑ j ∈ P, D.uw j) - ∑ l, (α l + 1) • D.tw l + ∑ b, β b • D.κ' b + ∑ s ∈ S, D.ω' s + D.wtL}

/-- (Ω): the weights of `F`, with multiplicity, sum to `0` (`F = I₀ ⊔ I'`). -/
def Omega : Prop := ∑ a, D.ω₀ a + ∑ s, D.ω' s = 0

/-- The weight identity of Lemma schur (i): `Σ_{I₀} ω_a = Σ_{J₀} κ_b`. -/
def SchurId : Prop := ∑ a, D.ω₀ a = ∑ b, D.κ₀ b

/-- The properties of the minor `A_{I₀J₀}` of `D` used in Lemma schur (i): its entries are weighted
homogeneous of weight `ω_a - κ_b` (set-up of Section 5.3 of [MultOne]), and `A_{I₀J₀}(0)`
is invertible (the choice of `I₀`, `J₀` in Lemma 5.8 of [MultOne]). Both fields are class
(iii) (D-HCMultiplicityOne-21). -/
structure SchurMinor : Prop where
  schur_hom : ∀ a b, IsWeightedHomogeneous D.tw (D.A a b) (D.ω₀ a - D.κ₀ b)
  schur_inv : (D.A.map constantCoeff).det ≠ 0

variable {D} in
/-- Lemma schur (i) for the minor of `D` (`schur_weight_identity`). -/
theorem SchurMinor.schurId (hA : D.SchurMinor) : D.SchurId :=
  schur_weight_identity D.tw D.A D.ω₀ D.κ₀ hA.schur_hom hA.schur_inv

/-- (LP')(a)–(d) ((LP$'$) in Definition 5.10 of [MultOne]) for `φ`: (a) `φ > 0` on `N_𝒞^*`; (b) `φ > 0` on `Z_y`,
i.e. `φ(κ_b) < 0`,
`b ∈ J'`; (c) `φ ≥ 0` on `R_y`; (d) `φ ≥ 0` on `𝔲_𝒞`. Statement `def` of (LP$'$) in Definition 5.10 of [MultOne]
(a)–(d) (trust `-`); (M) is `CondM` (D-HCMultiplicityOne-27). -/
structure LPad (φ : M →+ ℤ) : Prop where
  a : ∀ l, 0 < φ (D.tw l)
  b : ∀ b, φ (D.κ' b) < 0
  c : ∀ s, 0 ≤ φ (D.ω' s)
  d : ∀ j, 0 ≤ φ (D.uw j)

/-- (M) ((M) in Definition 5.10 of [MultOne]): `⟨φ, wt 𝓛'_y⟩ ≤ 0`. -/
def CondM (φ : M →+ ℤ) : Prop := φ D.wtL' ≤ 0

/-- (M⁺) ((\mathrm M^+) in Lemma 5.12 of [MultOne]): `⟨φ, wt 𝓛'_y⟩ < ⟨φ, wt det N_𝒞^*⟩ + ⟨φ, wt det Z_y⟩`. -/
def CondMplus (φ : M →+ ℤ) : Prop :=
  φ D.wtL' < ∑ l, φ (D.tw l) + ∑ b, -φ (D.κ' b)

/-- `ν_𝒞 = wt 𝓛'_y - wt det N_𝒞^* - wt det Z_y`. -/
def nu : M := D.wtL' - ∑ l, D.tw l + ∑ b, D.κ' b

variable {D}

/-- The identity of the proof of Theorem lpweightbound: under (Ω) and Lemma schur (i),
`Σ_{s∈S} ω_s + wt 𝓛_y = Σ_{b∈J'} κ_b - Σ_{s∉S} ω_s + wt 𝓛'_y`. -/
theorem key_identity (hΩ : D.Omega) (hS : D.SchurId) (S : Finset (Fin D.m')) :
    ∑ s ∈ S, D.ω' s + D.wtL = ∑ b, D.κ' b - ∑ s ∈ Sᶜ, D.ω' s + D.wtL' := by
  have hsplit := Finset.sum_add_sum_compl S D.ω'
  unfold Omega at hΩ; unfold SchurId at hS; unfold wtL
  rw [← hS]
  have : ∑ a, D.ω₀ a = -∑ s, D.ω' s := eq_neg_of_add_eq_zero_left hΩ
  rw [this, ← hsplit]
  abel

/-- The pairing of `φ` with a displayed weight, bounded under (a)–(d) by
`-Σ_l ⟨φ, wt t_l⟩ + Σ_{b∈J'} ⟨φ, κ_b⟩ + ⟨φ, wt 𝓛'_y⟩`. -/
theorem pairing_le (hΩ : D.Omega) (hS : D.SchurId) {φ : M →+ ℤ} (h : D.LPad φ) {x : M}
    (hx : x ∈ D.displayed) :
    φ x ≤ -(∑ l, φ (D.tw l)) + ∑ b, φ (D.κ' b) + φ D.wtL' := by
  obtain ⟨P, α, β, S, rfl⟩ := hx
  have hid := key_identity hΩ hS S
  have e : -(∑ j ∈ P, D.uw j) - ∑ l, (α l + 1) • D.tw l + ∑ b, β b • D.κ' b + ∑ s ∈ S, D.ω' s + D.wtL
      = -(∑ j ∈ P, D.uw j) - ∑ l, (α l + 1) • D.tw l + ∑ b, β b • D.κ' b +
          (∑ b, D.κ' b - ∑ s ∈ Sᶜ, D.ω' s + D.wtL') := by
    rw [← hid]; abel
  rw [e]
  simp only [map_add, map_sub, map_neg, map_sum, map_nsmul]
  have h1 : 0 ≤ ∑ j ∈ P, φ (D.uw j) := Finset.sum_nonneg (fun j _ => h.d j)
  have h2 : ∑ l, φ (D.tw l) ≤ ∑ l, ((α l : ℤ) + 1) * φ (D.tw l) := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    have := h.a l
    nlinarith [(Nat.cast_nonneg (α l) : (0 : ℤ) ≤ α l)]
  have h2' : ∑ l, (α l + 1) • φ (D.tw l) = ∑ l, ((α l : ℤ) + 1) * φ (D.tw l) := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [nsmul_eq_mul]; push_cast; ring
  have h3 : ∑ b, β b • φ (D.κ' b) ≤ 0 := by
    refine Finset.sum_nonpos (fun b _ => ?_)
    rw [nsmul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h.b b).le
  have h4 : 0 ≤ ∑ s ∈ Sᶜ, φ (D.ω' s) := Finset.sum_nonneg (fun s _ => h.c s)
  simp only [nsmul_eq_mul] at h2' h3 ⊢
  rw [show ∑ l, ((α l + 1 : ℕ) : ℤ) * φ (D.tw l) = ∑ l, ((α l : ℤ) + 1) * φ (D.tw l) by
    refine Finset.sum_congr rfl (fun l _ => ?_); push_cast; ring]
  linarith

/-- `Σ_l ⟨φ, wt t_l⟩ ≥ c` and `-Σ_{b∈J'} ⟨φ, κ_b⟩ ≥ r` under (a), (b). -/
theorem sum_bounds {φ : M →+ ℤ} (ha : ∀ l, 0 < φ (D.tw l)) (hb : ∀ b, φ (D.κ' b) < 0) :
    (D.c : ℤ) ≤ ∑ l, φ (D.tw l) ∧ (D.r : ℤ) ≤ ∑ b, -φ (D.κ' b) := by
  constructor
  · have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D.c)))
      (fun l _ => (show (1 : ℤ) ≤ φ (D.tw l) from ha l))
    simpa using this
  · have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D.r)))
      (fun b _ => (show (1 : ℤ) ≤ -φ (D.κ' b) by linarith [hb b]))
    simpa using this

/-- The weight inequality of Theorem lpweightbound for the displayed weights (unmapped helper; the
mapped declaration of Theorem 5.11 of [MultOne] is
`Localization.lpweightbound_localWeights`, which passes to the `T_𝒞`-weights through
`Deferred.SliceLocalWeights`). Under (Ω), (LP')(a)–(d) and (M), every displayed weight `x` satisfies
`⟨φ, x⟩ ≤ -Σ_l ⟨φ, wt t_l⟩ - Σ_{β ∈ wt Z_y} ⟨φ, β⟩ ≤ -(c + r_𝒞)`, and `≤ -1` if `c ≥ 1`. `hΩ`, `h`, `hM` are
printed (class (i)); Lemma schur (i) is derived from the minor of `D` (`SchurMinor.schurId`), whose
properties `hA` are a gap (D-HCMultiplicityOne-21); Lemma schur (ii) is built into the encoding of
`SliceWeights` (D-HCMultiplicityOne-20); the conclusion is for the displayed weights (omitted part,
D-HCMultiplicityOne-26).
Trust: a* (open gap `hA`). -/
theorem lpweightbound (hΩ : D.Omega) (hA : D.SchurMinor) {φ : M →+ ℤ} (h : D.LPad φ)
    (hM : D.CondM φ)
    {x : M} (hx : x ∈ D.displayed) :
    φ x ≤ -(∑ l, φ (D.tw l)) - ∑ b, -φ (D.κ' b) ∧
      -(∑ l, φ (D.tw l)) - ∑ b, -φ (D.κ' b) ≤ -((D.c : ℤ) + D.r) ∧
      (1 ≤ D.c → φ x ≤ -1) := by
  have h0 := pairing_le hΩ hA.schurId h hx
  obtain ⟨hc, hr⟩ := sum_bounds h.a h.b
  unfold CondM at hM
  have e : ∑ b, -φ (D.κ' b) = -∑ b, φ (D.κ' b) := by simp
  refine ⟨by rw [e]; linarith, by linarith, fun h1 => ?_⟩
  have : (1 : ℤ) ≤ D.c := by exact_mod_cast h1
  have hr0 : (0 : ℤ) ≤ D.r := Nat.cast_nonneg _
  rw [e] at hr
  linarith

/-- The weight inequality of Lemma mplus for the displayed weights (unmapped helper; the mapped
declaration of Lemma 5.12 of [MultOne] is `Localization.mplus_localWeights`): under (Ω),
(a)–(d) and (M⁺), `⟨φ, x⟩ ≤ -1` for every displayed weight. `hΩ`, `h`, `hM` are printed (class (i));
Lemma schur (i), (ii) and the displayed weights as in `lpweightbound` (D-HCMultiplicityOne-20, -21,
-26). Trust: a* (open gap `hA`). -/
theorem mplus (hΩ : D.Omega) (hA : D.SchurMinor) {φ : M →+ ℤ} (h : D.LPad φ) (hM : D.CondMplus φ)
    {x : M} (hx : x ∈ D.displayed) : φ x ≤ -1 := by
  have h0 := pairing_le hΩ hA.schurId h hx
  unfold CondMplus at hM
  have e : ∑ b, -φ (D.κ' b) = -∑ b, φ (D.κ' b) := by simp
  rw [e] at hM
  linarith

/-- At a non-open orbit (`c ≥ 1`), (M) implies (M⁺) under (a), (b). -/
theorem condM_mplus {φ : M →+ ℤ} (ha : ∀ l, 0 < φ (D.tw l)) (hb : ∀ b, φ (D.κ' b) < 0) (hc : 1 ≤ D.c) (hM : D.CondM φ) : D.CondMplus φ := by
  obtain ⟨h1, h2⟩ := sum_bounds ha hb
  unfold CondM at hM; unfold CondMplus
  have : (1 : ℤ) ≤ D.c := by exact_mod_cast hc
  have : (0 : ℤ) ≤ D.r := Nat.cast_nonneg _
  linarith

/-- (LV_𝒞) from (LP'): no displayed weight is `0` (Theorem lpweightbound, last assertion). -/
theorem lv_of_lp (hΩ : D.Omega) (hA : D.SchurMinor) {φ : M →+ ℤ} (h : D.LPad φ) (hM : D.CondM φ)
    (hc : 1 ≤ D.c) {x : M} (hx : x ∈ D.displayed) : x ≠ 0 := by
  rintro rfl
  have := (lpweightbound hΩ hA h hM hx).2.2 hc
  simp at this

/-- (LV_𝒞) from (a)–(d) and (M⁺) (Lemma mplus, last assertion). -/
theorem lv_of_mplus (hΩ : D.Omega) (hA : D.SchurMinor) {φ : M →+ ℤ} (h : D.LPad φ)
    (hM : D.CondMplus φ)
    {x : M} (hx : x ∈ D.displayed) : x ≠ 0 := by
  rintro rfl
  have := mplus hΩ hA h hM hx
  simp at this

/-- (M⁺) is `⟨φ, ν_𝒞⟩ ≤ -1`. -/
theorem condMplus_iff (φ : M →+ ℤ) : D.CondMplus φ ↔ φ D.nu ≤ -1 := by
  unfold CondMplus nu
  simp only [map_add, map_sub, map_sum]
  have e : ∑ b, -φ (D.κ' b) = -∑ b, φ (D.κ' b) := by simp
  rw [e]; omega

/-- The paragraph following Lemma mplus: if `φ₁` satisfies (a)–(d), and `ϱ` is
`≥ 0` on the weights of `N_𝒞^*`, `Z_y`, `R_y`, `𝔲_𝒞` with `⟨ϱ, ν_𝒞⟩ ≤ -1`, then `φ₁ + kϱ` satisfies (a)–(d)
and (M⁺) for `k ≥ max(0, ⟨φ₁, ν_𝒞⟩ + 1)`. -/
theorem mplus_shift {φ₁ ϱ : M →+ ℤ} (h₁ : D.LPad φ₁)
    (ha : ∀ l, 0 ≤ ϱ (D.tw l)) (hb : ∀ b, ϱ (D.κ' b) ≤ 0) (hc : ∀ s, 0 ≤ ϱ (D.ω' s))
    (hd : ∀ j, 0 ≤ ϱ (D.uw j)) (hν : ϱ D.nu ≤ -1) {k : ℕ} (hk : φ₁ D.nu + 1 ≤ k) :
    D.LPad (φ₁ + k • ϱ) ∧ D.CondMplus (φ₁ + k • ϱ) := by
  have k0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  refine ⟨⟨fun l => ?_, fun b => ?_, fun s => ?_, fun j => ?_⟩, ?_⟩
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    nlinarith [h₁.a l, ha l]
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    nlinarith [h₁.b b, hb b]
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    nlinarith [h₁.c s, hc s]
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    nlinarith [h₁.d j, hd j]
  · rw [condMplus_iff]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    nlinarith

/-- The weight step of Lemma lpmonotone (Lemma 5.13 of [MultOne]): if an invariant section
of `𝓛'` restricts on the slice to `f·e` with a monomial `t^α` of `f` of weight `-wt 𝓛'_y`, then (a) gives (M).
The existence of the monomial, from `Γ(𝒳, 𝓛')^{G₀} ≠ 0`, is not formalized. -/
theorem lpmonotone_core {φ : M →+ ℤ} (ha : ∀ l, 0 < φ (D.tw l)) (α : Fin D.c → ℕ)
    (hα : ∑ l, α l • D.tw l = -D.wtL') : D.CondM φ := by
  unfold CondM
  have h : φ (-D.wtL') = ∑ l, (α l : ℤ) * φ (D.tw l) := by
    rw [← hα]; simp [map_sum]
  have : 0 ≤ ∑ l, (α l : ℤ) * φ (D.tw l) :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (Nat.cast_nonneg _) (ha l).le)
  rw [map_neg] at h
  linarith

end SliceWeights

end AutomorphicPeriods.HCMultiplicityOne.Localization
