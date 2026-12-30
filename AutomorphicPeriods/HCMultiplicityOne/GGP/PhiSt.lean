module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Rho

/-!
# The cocharacter `φ_st = (m₀ φ, ζ)` of Theorem 8.32 of [MultOne]

Paper label: the last paragraph of the proof of
Theorem 8.32 of [MultOne], "The cocharacter".

With `m₀ = 2q + 2`, `c₀ = 2^{p+2} + 2`, `lb' = max(lb, -c₀)`, `ub' = min(ub, c₀)` and
`ζ_b = ⌊m₀(lb' + ub')/2⌋ - b` at `(r, s) = (r(b), s(b))`: since `m₀/2 = q + 1` and `lb' + ub' ∈ ℤ`,
`ζ_b = (q+1)(lb' + ub') - b`. `lb'`, `ub'` are the extremes of `lbSet ∪ {-c₀}`, `ubSet ∪ {c₀}`.

Formalized: the pairings of `φ_st` with the weights of `𝔲_𝒞⁺` (`e_i - e_j`, `i ≺ j`), of `Z^±_{[b]}`
(Proposition 8.31 of [MultOne] (ii): `ζ_b - m₀φ(β)`, `β` a weight of `E_{r,s}`; `m₀ φ_i - ζ_b`,
`i ∈ 𝒩_{r,s}`; `-ζ_b` for the
extra weight) are positive, and `ζ_b > ζ_{b'}` when `(r', s') ≥ (r, s)`, `b < b'` (which gives (a), (d) on
`N^{-,*}`). The weights of `N^{+,*}` (the four-case analysis of Theorem 8.32 of [MultOne], linear
algebra on `N^{+,*}`) are not formalized.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

namespace OrbitDatum

variable {p : ℕ} (d : OrbitDatum p)

/-- `c₀ = 2^{p+2} + 2`. -/
def c0 (p : ℕ) : ℤ := 2 ^ (p + 2) + 2

/-- `lb' = max(lb, -c₀)`. -/
noncomputable def lbp (r s : ℕ) : ℤ := (insert (-(c0 p)) (d.lbSet r s)).max' (Finset.insert_nonempty _ _)

/-- `ub' = min(ub, c₀)`. -/
noncomputable def ubp (r s : ℕ) : ℤ := (insert (c0 p) (d.ubSet r s)).min' (Finset.insert_nonempty _ _)

/-- `ζ_b = ⌊m₀(lb' + ub')/2⌋ - b`, `m₀ = 2q + 2`, at `(r,s)`. -/
noncomputable def zeta (q r s b : ℕ) : ℤ := (q + 1) * (d.lbp r s + d.ubp r s) - b

theorem card_Iplus_le : d.Iplus.card ≤ p := by
  calc d.Iplus.card ≤ (Finset.range p).card := by
        apply Finset.card_le_card
        intro i hi; exact Finset.mem_range.mpr ((mem_Iact d).mp ((mem_Iplus d).mp hi).1).1
    _ = p := Finset.card_range p

theorem card_Iminus_le : d.Iminus.card ≤ p := by
  calc d.Iminus.card ≤ (Finset.range p).card := by
        apply Finset.card_le_card
        intro i hi; exact Finset.mem_range.mpr ((mem_Iact d).mp ((mem_Iminus d).mp hi).1).1
    _ = p := Finset.card_range p

/-- `|φ_i| ≤ 2^p`. -/
theorem abs_phi_le (i : ℕ) : |d.phi i| ≤ 2 ^ p := by
  by_cases h1 : i ∈ d.Iplus
  · rw [phi_of_mem_Iplus d h1, abs_of_pos (pow_pos (by norm_num) _)]
    have := d.card_Iplus_le
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · by_cases h2 : i ∈ d.Iminus
    · rw [phi_of_mem_Iminus d h2, abs_neg, abs_of_pos (pow_pos (by norm_num) _)]
      have hlt : d.posMinus i < d.Iminus.card := by
        rw [posMinus_eq d]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ⟨i, h2, ?_⟩
        simp
      have := d.card_Iminus_le
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [phi_of_not_mem d h1 h2]; simp

theorem lbSet_abs {r s : ℕ} {x : ℤ} (hx : x ∈ d.lbSet r s) : |x| ≤ 2 ^ p := by
  rcases (mem_lbSet d).mp hx with ⟨j, _, rfl⟩ | ⟨_, rfl⟩
  · exact d.abs_phi_le j
  · simp

theorem ubSet_abs {r s : ℕ} {x : ℤ} (hx : x ∈ d.ubSet r s) : |x| ≤ 2 ^ p := by
  rcases (mem_ubSet d).mp hx with ⟨j, _, rfl⟩ | ⟨_, rfl⟩
  · exact d.abs_phi_le j
  · simp

theorem two_pow_lt_c0 {p : ℕ} : (2 : ℤ) ^ p < c0 p := by
  unfold c0
  have : (2 : ℤ) ^ p ≤ 2 ^ (p + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have : (0 : ℤ) < 2 := by norm_num
  omega

theorem lb_le_lbp {r s : ℕ} {x : ℤ} (hx : x ∈ d.lbSet r s) : x ≤ d.lbp r s :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem hx)

theorem neg_c0_le_lbp (r s : ℕ) : -(c0 p) ≤ d.lbp r s :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem ubp_le_ub {r s : ℕ} {y : ℤ} (hy : y ∈ d.ubSet r s) : d.ubp r s ≤ y :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem hy)

theorem ubp_le_c0 (r s : ℕ) : d.ubp r s ≤ c0 p :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem lbp_cases (r s : ℕ) : d.lbp r s = -(c0 p) ∨ d.lbp r s ∈ d.lbSet r s := by
  have := Finset.max'_mem (insert (-(c0 p)) (d.lbSet r s)) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp this with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem ubp_cases (r s : ℕ) : d.ubp r s = c0 p ∨ d.ubp r s ∈ d.ubSet r s := by
  have := Finset.min'_mem (insert (c0 p) (d.ubSet r s)) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp this with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- `lb' < ub'`. -/
theorem lbp_lt_ubp (r s : ℕ) : d.lbp r s < d.ubp r s := by
  have hc := two_pow_lt_c0 (p := p)
  have hpos : (0 : ℤ) < 2 ^ p := by positivity
  rcases d.lbp_cases r s with h | h <;> rcases d.ubp_cases r s with h' | h'
  · rw [h, h']; omega
  · have := (abs_le.mp (d.ubSet_abs h')).1
    rw [h]; omega
  · have := (abs_le.mp (d.lbSet_abs h)).2
    rw [h']; omega
  · exact ggplp_separation d r s _ h _ h'

/-- `lb'` and `ub'` weakly decrease in `r` and `s`. -/
theorem lbp_mono {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s') : d.lbp r' s' ≤ d.lbp r s := by
  obtain ⟨hlb, _⟩ := ggplp_monotone d hr hs
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact d.neg_c0_le_lbp r s
  · obtain ⟨x', hx', hle⟩ := hlb _ hz
    exact hle.trans (d.lb_le_lbp hx')

theorem ubp_mono {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s') : d.ubp r' s' ≤ d.ubp r s := by
  obtain ⟨_, hub⟩ := ggplp_monotone d hr hs
  apply Finset.le_min'
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact d.ubp_le_c0 r' s'
  · obtain ⟨y', hy', hle⟩ := hub _ hz
    exact (d.ubp_le_ub hy').trans hle

/-- **`φ_st` of Theorem 8.32 of [MultOne]**, pairings with `Z^±_{[b]}`, for `b < q`:
`m₀ x < ζ_b` for the values `x` of `lb` (weights `ζ_b - m₀ x` of `Z^-_{[b]}`, `x = φ_i`, `i ∈ 𝒫_{r,s}`, or `0` if
`ι_r = 1`), and `ζ_b < m₀ y` for the values `y` of `ub` (weights `m₀ y - ζ_b` of `Z^+_{[b]}`, `y = φ_i`,
`i ∈ 𝒩_{r,s}`, and `0`, i.e. `-ζ_b > 0`, if `r > k₀`, `𝖲 ∩ 𝒫_{r,s} = ∅`).
Trust: a. -/
theorem zeta_pairing (q r s : ℕ) {b : ℕ} (hb : b < q) :
    (∀ x ∈ d.lbSet r s, (2 * q + 2 : ℤ) * x < d.zeta q r s b) ∧
    (∀ y ∈ d.ubSet r s, d.zeta q r s b < (2 * q + 2 : ℤ) * y) := by
  have hlt := d.lbp_lt_ubp r s
  have hq : (0 : ℤ) ≤ q := by positivity
  constructor
  · intro x hx
    have := d.lb_le_lbp hx
    unfold zeta
    have hb' : (b : ℤ) + 1 ≤ q := by exact_mod_cast hb
    nlinarith
  · intro y hy
    have := d.ubp_le_ub hy
    unfold zeta
    have hb' : (b : ℤ) + 1 ≤ q := by exact_mod_cast hb
    have hb0 : (0 : ℤ) ≤ b := by positivity
    nlinarith

/-- Positivity on `𝔲_𝒞⁺`: the weights `e_i - e_j`, `i ≺ j`, pair to `m₀(φ_i - φ_j) > 0`. -/
theorem phiSt_uplus (q : ℕ) {i j : ℕ} (hi : i < p) (hj : j < p) (h : d.prec i j) :
    0 < (2 * q + 2 : ℤ) * (d.phi i - d.phi j) := by
  have := (ggpphi d).2.1 i j hi hj h
  have hq : (0 : ℤ) < 2 * q + 2 := by positivity
  exact mul_pos hq (by omega)

/-- `ζ_b > ζ_{b'}` for `b < b'` and `(r,s) ≤ (r',s')` (`r(b) ≤ r(b')`, `s(b) ≤ s(b')`): (a), (d) on `N^{-,*}`. -/
theorem zeta_decreasing (q : ℕ) {r r' s s' b b' : ℕ} (hr : r ≤ r') (hs : s ≤ s') (hb : b < b') :
    d.zeta q r' s' b' < d.zeta q r s b := by
  have h1 := d.lbp_mono hr hs
  have h2 := d.ubp_mono hr hs
  have hq : (0 : ℤ) ≤ q + 1 := by positivity
  unfold zeta
  have hbb : (b : ℤ) + 1 ≤ b' := by exact_mod_cast hb
  nlinarith

end OrbitDatum

end AutomorphicPeriods.HCMultiplicityOne.GGP
