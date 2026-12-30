module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Blocks

/-!
# The open orbit in Corollary 8.30 of [MultOne] (combinatorial part)

Paper label: Corollary 8.30 of [MultOne], last
sentences of the statement and of the proof: the unique open orbit is that of `y₊⁰ = (0, k ↦ p - k, {0,…,p-1})`
with `S_𝒞⁺ = 1`; an orbit is open if and only if `dim S_𝒞⁺ = 0`, which forces `T_𝒞⁺ = 1`, i.e. `|𝖲| = p`, hence
`J = {0,…,p-1}`, `k₀ = 0`, `ς⁻¹` decreasing (`𝖲` being an antichain); conversely `U_ς = 1` there.

Formalized: `|𝖲| = p` forces the datum `y₊⁰` (`open_datum`), and `y₊⁰` is a datum (`openDatum`). The identification
`dim S_𝒞⁺ = 0 ⇔ |𝖲| = p` (dimension of the stabilizer, `dim B_p = dim Fl(V₁⁺)`) is geometry and is not formalized.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

namespace OrbitDatum

variable {p : ℕ} (d : OrbitDatum p)

/-- `|𝖲| = p` forces `𝖲 = {0,…,p-1}`, `k₀ = 0`, `ς⁻¹(i) = p - i`. -/
theorem open_datum (h : d.S.card = p) :
    d.S = Finset.range p ∧ d.k0 = 0 ∧ ∀ i, i < p → d.sinv i = p - i := by
  have hS : d.S = Finset.range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi; exact Finset.mem_range.mpr (d.S_sub i hi).1
    · simp [h]
  have hk : ∀ i, i < p → d.k0 < d.sinv i := fun i hi =>
    (d.S_sub i (by rw [hS]; exact Finset.mem_range.mpr hi)).2
  have hk0 : d.k0 = 0 := by
    by_contra hne
    have h0 : 0 ∈ (Finset.range p).image d.sinv := by
      rw [d.image_sinv, Finset.mem_erase, Finset.mem_range]
      exact ⟨fun e => hne e.symm, by omega⟩
    obtain ⟨i, hi, hi0⟩ := Finset.mem_image.mp h0
    have := hk i (Finset.mem_range.mp hi)
    omega
  have hdec : ∀ i j, i < j → j < p → d.sinv j < d.sinv i := by
    intro i j hij hj
    have hna := d.S_anti i (by rw [hS]; exact Finset.mem_range.mpr (by omega)) j
      (by rw [hS]; exact Finset.mem_range.mpr hj)
    have hne : d.sinv i ≠ d.sinv j := fun e => by have := d.sinv_inj i j (by omega) hj e; omega
    by_contra hc
    exact hna ⟨hij, by omega⟩
  have hpos : ∀ i, i < p → 1 ≤ d.sinv i := fun i hi => by have := hk i hi; omega
  have hup : ∀ i, i < p → d.sinv i + i ≤ p := by
    intro i
    induction i with
    | zero => intro hi; have := d.sinv_le 0 hi; omega
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hdec i (i + 1) (by omega) hi
      omega
  have hlow : ∀ m i, i + m + 1 = p → p - i ≤ d.sinv i := by
    intro m
    induction m with
    | zero => intro i hi; have := hpos i (by omega); omega
    | succ m ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have h2 := hdec i (i + 1) (by omega) (by omega)
      omega
  refine ⟨hS, hk0, fun i hi => ?_⟩
  have h1 := hup i hi
  have h2 := hlow (p - i - 1) i (by omega)
  omega

/-- The datum `y₊⁰ = (0, k ↦ p - k, {0,…,p-1})` of the open orbit, for every `p`. -/
def openDatum (p : ℕ) : OrbitDatum p where
  k0 := 0
  sinv := fun i => p - i
  k0_le := Nat.zero_le _
  sinv_le := by intro i _; omega
  sinv_ne := by intro i hi; omega
  sinv_inj := by intro i j hi hj h; omega
  S := Finset.range p
  S_sub := by intro i hi; have := Finset.mem_range.mp hi; omega
  S_anti := by intro i hi j hj; have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega

theorem openDatum_card (p : ℕ) : (openDatum p).S.card = p := by simp [openDatum]

/-- For `y₊⁰`, `I_act = ∅` and `T_𝒞⁺ = 1`: `φ` is supported on no index. -/
theorem openDatum_Iact (p : ℕ) : (openDatum p).Iact = ∅ := by
  ext i; simp [Iact, openDatum]

end OrbitDatum

end AutomorphicPeriods.HCMultiplicityOne.GGP
