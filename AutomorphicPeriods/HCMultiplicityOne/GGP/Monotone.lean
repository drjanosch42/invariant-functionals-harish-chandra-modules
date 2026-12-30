module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Words

/-!
# Lemma 8.35 of [MultOne]

Paper label: Lemma 8.35 of [MultOne], with the
displayed formulas for `λ'` along `𝔒`.

Along `𝔒` the entries of `λ'` are `λ'_z = γ_z - n/2 + #{v before z}` for a mark `v^±` and
`λ'_z = γ_z - (n-1)/2 + #{w before z}` for a mark `w^±`; `λ̃'` is `λ'` with `1` subtracted at the first entry of
each minus pair. Encoding: `lamTilde o t = val t - off t + kk t`, with the rational offset `off t` (`n/2` resp.
`(n-1)/2`) and the integer `kk t = #{v (resp. w) before t} - [t is the first entry of a minus pair]`; the first
entry of a minus pair is the position `t` of a mark `v⁻`, `w⁻` with `𝖢_t = 𝖣_t` (by
Lemma 8.33 of [MultOne],
`vm_cases`/`wm_cases`, the second entry of a pair has `𝖢_t ≠ 𝖣_t`). `n = p + q`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

open Mark

namespace HCOrder

variable {p q : ℕ} (o : HCOrder p q)

/-- The integer `#{v (resp. w) before t} - [t first entry of a minus pair]`. -/
def kk (t : ℕ) : ℤ :=
  (if o.mark t = vp ∨ o.mark t = vm then ((o.cnt vp t + o.cnt vm t : ℕ) : ℤ)
    else ((o.cnt wp t + o.cnt wm t : ℕ) : ℤ))
  - (if (o.mark t = vm ∨ o.mark t = wm) ∧ o.cnt vm t = o.cnt wm t then 1 else 0)

/-- The offset `n/2` (mark `v^±`) resp. `(n-1)/2` (mark `w^±`). -/
noncomputable def off (t : ℕ) : ℚ :=
  if o.mark t = vp ∨ o.mark t = vm then ((p + q : ℕ) : ℚ) / 2 else (((p + q : ℕ) : ℚ) - 1) / 2

/-- `λ̃'_t = λ'_t - [t first entry of a minus pair]`. -/
noncomputable def lamTilde (t : ℕ) : ℚ := o.val t - o.off t + o.kk t

theorem mark_par (hg : o.IsGGP) {t : ℕ} (ht : t < N p q) :
    ((o.mark t = vp ∨ o.mark t = wm) → t % 2 = 0) ∧ ((o.mark t = vm ∨ o.mark t = wp) → t % 2 = 1) := by
  have h := hg t ht
  constructor
  · intro hm
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · exact h0
    · have := h.2 h1
      rcases hm with hm | hm <;> rw [hm] at this <;> simp [Mark.inB] at this
  · intro hm
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · have := h.1 h0
      rcases hm with hm | hm <;> rw [hm] at this <;> simp [Mark.inA] at this
    · exact h1

/-- The integer part of `ggpmonotone`: `kk_t - kk_{t+1} ≥ 0` for a transition `v → w`, `≥ -1` otherwise. -/
theorem kk_step (hg : o.IsGGP) (hi : o.PlusInterlacing) {t : ℕ} (ht : t + 1 < N p q) :
    (-1 : ℤ) + (if (o.mark t = vp ∨ o.mark t = vm) ∧ ¬ (o.mark (t + 1) = vp ∨ o.mark (t + 1) = vm)
      then 1 else 0) ≤ o.kk t - o.kk (t + 1) := by
  have ht0 : t < N p q := by omega
  have c0 := CD hg hi t ht0.le
  have c1 := CD hg hi (t + 1) ht.le
  have p0 := o.mark_par hg ht0
  have p1 := o.mark_par hg ht
  have i0 := hi t ht0
  have i1 := hi (t + 1) ht
  have s1 := o.cnt_succ vp t ht0
  have s2 := o.cnt_succ wp t ht0
  have s3 := o.cnt_succ vm t ht0
  have s4 := o.cnt_succ wm t ht0
  rcases hm : o.mark t with _ | _ | _ | _ <;> rcases hm' : o.mark (t + 1) with _ | _ | _ | _ <;>
    simp [kk, hm, hm', s1, s2, s3, s4] at p0 p1 i0 i1 s1 s2 s3 s4 ⊢ <;> omega

theorem val_eq_off (t : ℕ) (ht : t < N p q) : ∃ z : ℤ, o.val t = z + o.off t := by
  obtain ⟨z, hz⟩ := o.coset t ht
  exact ⟨z, by rw [hz]; rfl⟩

/-- **Lemma 8.35 of [MultOne]**: `λ̃'` is integral and weakly decreasing along `𝔒`
(positions `t < N`, `N = 2n + 1`).
Trust: b* (the fields `anti`, `coset` of `HCOrder` encode Harish-Chandra's parametrization of the
discrete series, a cited [b] untracked entry of the row; open gap D-HCMultiplicityOne-32, fields of
`HCOrder`). -/
theorem ggpmonotone (hg : o.IsGGP) (hi : o.PlusInterlacing) :
    (∀ t, t < N p q → ∃ z : ℤ, o.lamTilde t = z) ∧
    (∀ t, t + 1 < N p q → o.lamTilde (t + 1) ≤ o.lamTilde t) := by
  constructor
  · intro t ht
    obtain ⟨z, hz⟩ := o.val_eq_off t ht
    exact ⟨z + o.kk t, by unfold lamTilde; rw [hz]; push_cast; ring⟩
  · intro t ht
    have ht0 : t < N p q := by omega
    obtain ⟨z, hz⟩ := o.val_eq_off t ht0
    obtain ⟨z', hz'⟩ := o.val_eq_off (t + 1) ht
    have hanti : o.val (t + 1) < o.val t := o.anti t (t + 1) (by omega) ht
    have hK := o.kk_step hg hi ht
    have hzz : o.lamTilde t - o.lamTilde (t + 1) = ((z - z' + (o.kk t - o.kk (t + 1)) : ℤ) : ℚ) := by
      unfold lamTilde; rw [hz, hz']; push_cast; ring
    have key : 0 ≤ z - z' + (o.kk t - o.kk (t + 1)) := by
      by_cases hv : o.mark t = vp ∨ o.mark t = vm <;> by_cases hv' : o.mark (t + 1) = vp ∨ o.mark (t + 1) = vm
      · have e : o.off t = o.off (t + 1) := by simp [off, hv, hv']
        rw [hz, hz', e] at hanti
        have : (z' : ℚ) < z := by linarith
        have : z' < z := by exact_mod_cast this
        simp [hv, hv'] at hK
        omega
      · have e : o.off t - o.off (t + 1) = 1 / 2 := by
          simp [off, hv, hv']; ring
        rw [hz, hz'] at hanti
        have : (z' : ℚ) < z + 1 / 2 := by linarith
        have : z' ≤ z := by
          by_contra hc
          have : (z : ℚ) + 1 ≤ z' := by exact_mod_cast (by omega : z + 1 ≤ z')
          linarith
        simp [hv, hv'] at hK
        omega
      · have e : o.off t - o.off (t + 1) = -(1 / 2) := by
          simp [off, hv, hv']; ring
        rw [hz, hz'] at hanti
        have h1 : (z' : ℚ) + o.off (t + 1) < z + o.off t := hanti
        have : (z' : ℚ) < z - 1 / 2 := by linarith
        have : z' + 1 ≤ z := by
          by_contra hc
          have : (z : ℚ) ≤ z' := by exact_mod_cast (by omega : z ≤ z')
          linarith
        simp [hv, hv'] at hK
        omega
      · have e : o.off t = o.off (t + 1) := by simp [off, hv, hv']
        rw [hz, hz', e] at hanti
        have : (z' : ℚ) < z := by linarith
        have : z' < z := by exact_mod_cast this
        simp [hv, hv'] at hK
        omega
    have : (0 : ℚ) ≤ ((z - z' + (o.kk t - o.kk (t + 1)) : ℤ) : ℚ) := by exact_mod_cast key
    linarith

end HCOrder


end AutomorphicPeriods.HCMultiplicityOne.GGP
