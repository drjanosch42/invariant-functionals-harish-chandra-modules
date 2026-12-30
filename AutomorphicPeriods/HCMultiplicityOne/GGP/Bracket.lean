module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Rho
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Words

/-!
# Lemmas 8.38 of [MultOne] and Lemma 8.39 of [MultOne] (orbits of the
first kind)

Paper labels: Lemma 8.38 of [MultOne], Lemma 8.39 of [MultOne].

Setting. `d : OrbitDatum p` is the datum `(k₀, ς, 𝖲)` of the `+`-part of the orbit, `o : HCOrder p q` the
Harish-Chandra order, `pi : Equiv.Perm (Fin q)` stands for `ϖ`, `ϖ(β) = w₋(q-1-β)`, `w₋ ∈ 𝔖_q`. The paper's
`r'_β = #{v⁺ before v⁻_β}` is `rP' β`, `s'_b = #{w⁺ before w⁻_b}` is `sP' b`, and
`r(b) = p + 1 - r'_{ϖ⁻¹(b)}`, `s(b) = s'_b`, `ϱ_b = ϱ(r(b), s(b))`. Only `ϖ` enters, so that `w₋` is arbitrary.
`Σ⁻_t = Σ_{β<𝖢_t} ϱ_{ϖ(β)} - Σ_{b<𝖣_t} ϱ_b`, `Σ⁺_t = Σ⁺(r*, s*)`, `r* = p + 1 - 𝖠_t`, `s* = 𝖡_t`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

open Mark

theorem card_fin_lt (q C : ℕ) (h : C ≤ q) :
    (Finset.univ.filter (fun β : Fin q => β.val < C)).card = C := by
  have : (Finset.univ.filter (fun β : Fin q => β.val < C)).image Fin.val = Finset.range C := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨β, hβ, rfl⟩; exact hβ
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, this]; simp

namespace HCOrder

variable {p q : ℕ} (o : HCOrder p q)

/-- `β < 𝖢_t ⇒` the `β`-th mark `m` lies before `t`. -/
theorem posOf_lt_of_lt_cnt (m : Mark) {t β : ℕ} (h : β < o.cnt m t) : o.posOf m β < t :=
  Nat.nth_lt_of_lt_count (p := fun i => i < N p q ∧ o.mark i = m) h

/-- `𝖢_t ≤ b < (total) ⇒` the `b`-th mark `m` lies at or after `t`. -/
theorem le_posOf_of_cnt_le (m : Mark) {t b : ℕ} (hb : b < o.cnt m (N p q)) (h : o.cnt m t ≤ b) :
    t ≤ o.posOf m b := by
  obtain ⟨t', ht', hm, hc, hp⟩ := o.posOf_spec m hb
  rw [hp]
  by_contra hlt
  push Not at hlt
  have e := o.cnt_succ m t' ht'
  have h1 := o.cnt_mono m (show t' + 1 ≤ t by omega)
  simp only [hm, ite_true] at e
  omega

/-- `r'_β = #{v⁺ before v⁻_β}`. -/
noncomputable def rP' (β : ℕ) : ℕ := o.cnt vp (o.posOf vm β)

/-- `s'_b = #{w⁺ before w⁻_b}`. -/
noncomputable def sP' (b : ℕ) : ℕ := o.cnt wp (o.posOf wm b)

/-- `r(b) = p + 1 - r'_{ϖ⁻¹(b)}`. -/
noncomputable def rB (pi : Equiv.Perm (Fin q)) (b : Fin q) : ℕ := p + 1 - o.rP' (pi.symm b).val

/-- `s(b) = s'_b`. -/
noncomputable def sB (b : Fin q) : ℕ := o.sP' b.val

end HCOrder

namespace OrbitDatum

variable {p q : ℕ} (d : OrbitDatum p) (o : HCOrder p q) (pi : Equiv.Perm (Fin q))

/-- `ϱ_b = ϱ(r(b), s(b))`. -/
noncomputable def rhoB (b : Fin q) : ℤ := d.rho (o.rB pi b) (o.sB b)

/-- `Σ⁻_t = Σ_{β<𝖢_t} ϱ_{ϖ(β)} - Σ_{b<𝖣_t} ϱ_b`. -/
noncomputable def SigMinus (t : ℕ) : ℤ :=
  ∑ β ∈ Finset.univ.filter (fun β : Fin q => β.val < o.cnt vm t), d.rhoB o pi (pi β)
  - ∑ b ∈ Finset.univ.filter (fun b : Fin q => b.val < o.cnt wm t), d.rhoB o pi b

theorem sum_sub_sum_eq {ι : Type*} [DecidableEq ι] (X Y : Finset ι) (g : ι → ℤ) :
    ∑ x ∈ X, g x - ∑ y ∈ Y, g y = ∑ x ∈ X \ Y, g x - ∑ y ∈ Y \ X, g y := by
  have h1 := Finset.sum_inter_add_sum_sdiff X Y g
  have h2 := Finset.sum_inter_add_sum_sdiff Y X g
  rw [Finset.inter_comm] at h2
  linarith

/-- **Lemma 8.38 of [MultOne]**. With `X = ϖ({0,…,𝖢-1})`, `Y = {0,…,𝖣-1}` (`𝖢 = 𝖢_t`,
`𝖣 = 𝖣_t`), `r* = p+1-𝖠_t`, `s* = 𝖡_t`, `ϱ* = ϱ(r*, s*)`, for `t ≤ N`:
every `b ∈ X ∖ Y` has `r(b) ≥ r*`, `s(b) ≥ s*`, hence `ϱ_b ≤ ϱ*`; every `b ∈ Y ∖ X` has `r(b) ≤ r*`,
`s(b) ≤ s*`, hence `ϱ_b ≥ ϱ*`; consequently `Σ⁻_t ≤ (𝖢_t - 𝖣_t) ϱ*`.
Trust: b* (the fields `anti`, `coset` of `HCOrder` encode Harish-Chandra's parametrization of the
discrete series, a cited [b] untracked entry of the row; open gap D-HCMultiplicityOne-32, fields of
`HCOrder`). -/
theorem ggpexchange {t : ℕ} (ht : t ≤ HCOrder.N p q) :
    (∀ b : Fin q, (∃ β : Fin q, β.val < o.cnt vm t ∧ pi β = b) → ¬ b.val < o.cnt wm t →
        p + 1 - o.cnt vp t ≤ o.rB pi b ∧ o.cnt wp t ≤ o.sB b ∧
        d.rhoB o pi b ≤ d.rho (p + 1 - o.cnt vp t) (o.cnt wp t)) ∧
    (∀ b : Fin q, b.val < o.cnt wm t → ¬ (∃ β : Fin q, β.val < o.cnt vm t ∧ pi β = b) →
        o.rB pi b ≤ p + 1 - o.cnt vp t ∧ o.sB b ≤ o.cnt wp t ∧
        d.rho (p + 1 - o.cnt vp t) (o.cnt wp t) ≤ d.rhoB o pi b) ∧
    d.SigMinus o pi t ≤ ((o.cnt vm t : ℤ) - o.cnt wm t) * d.rho (p + 1 - o.cnt vp t) (o.cnt wp t) := by
  classical
  set ρ := d.rho (p + 1 - o.cnt vp t) (o.cnt wp t) with hρ
  have hCq : o.cnt vm t ≤ q := by
    have := o.cnt_mono vm ht; rw [o.cnt_N_vm] at this; exact this
  have hDq : o.cnt wm t ≤ q := by
    have := o.cnt_mono wm ht; rw [o.cnt_N_wm] at this; exact this
  -- part (a)
  have ha : ∀ b : Fin q, (∃ β : Fin q, β.val < o.cnt vm t ∧ pi β = b) → ¬ b.val < o.cnt wm t →
      p + 1 - o.cnt vp t ≤ o.rB pi b ∧ o.cnt wp t ≤ o.sB b ∧ d.rhoB o pi b ≤ ρ := by
    intro b ⟨β, hβ, hb⟩ hbY
    have h1 : p + 1 - o.cnt vp t ≤ o.rB pi b := by
      have hbeta : (pi.symm b) = β := by rw [← hb]; simp
      unfold HCOrder.rB HCOrder.rP'
      rw [hbeta]
      have := o.cnt_mono vp (le_of_lt (o.posOf_lt_of_lt_cnt vm hβ))
      omega
    have h2 : o.cnt wp t ≤ o.sB b := by
      unfold HCOrder.sB HCOrder.sP'
      exact o.cnt_mono wp (o.le_posOf_of_cnt_le wm (by rw [o.cnt_N_wm]; exact b.2) (by omega))
    exact ⟨h1, h2, d.rho_mono h1 h2⟩
  have hb' : ∀ b : Fin q, b.val < o.cnt wm t → ¬ (∃ β : Fin q, β.val < o.cnt vm t ∧ pi β = b) →
      o.rB pi b ≤ p + 1 - o.cnt vp t ∧ o.sB b ≤ o.cnt wp t ∧ ρ ≤ d.rhoB o pi b := by
    intro b hbY hbX
    have h2 : o.sB b ≤ o.cnt wp t := by
      unfold HCOrder.sB HCOrder.sP'
      exact o.cnt_mono wp (le_of_lt (o.posOf_lt_of_lt_cnt wm hbY))
    have h1 : o.rB pi b ≤ p + 1 - o.cnt vp t := by
      have hge : o.cnt vm t ≤ (pi.symm b).val := by
        by_contra hlt
        push Not at hlt
        exact hbX ⟨pi.symm b, hlt, by simp⟩
      unfold HCOrder.rB HCOrder.rP'
      have := o.cnt_mono vp (o.le_posOf_of_cnt_le vm (by rw [o.cnt_N_vm]; exact (pi.symm b).2) hge)
      omega
    exact ⟨h1, h2, d.rho_mono h1 h2⟩
  refine ⟨ha, hb', ?_⟩
  -- part (c)
  set Fb := Finset.univ.filter (fun β : Fin q => β.val < o.cnt vm t) with hFb
  set Y := Finset.univ.filter (fun b : Fin q => b.val < o.cnt wm t) with hY
  set X := Fb.image pi with hX
  have hXc : X.card = o.cnt vm t := by
    rw [hX, Finset.card_image_of_injective _ pi.injective, hFb]; exact card_fin_lt q _ hCq
  have hYc : Y.card = o.cnt wm t := by rw [hY]; exact card_fin_lt q _ hDq
  have hsumX : ∑ β ∈ Fb, d.rhoB o pi (pi β) = ∑ b ∈ X, d.rhoB o pi b := by
    rw [hX, Finset.sum_image (fun a _ b _ h => pi.injective h)]
  have hmemX : ∀ b, b ∈ X ↔ ∃ β : Fin q, β.val < o.cnt vm t ∧ pi β = b := by
    intro b; simp [hX, hFb]
  have hmemY : ∀ b, b ∈ Y ↔ b.val < o.cnt wm t := by intro b; simp [hY]
  unfold SigMinus
  rw [← hFb, ← hY, hsumX]
  set g : Fin q → ℤ := fun b => d.rhoB o pi b - ρ with hg
  have hgsum : ∀ Z : Finset (Fin q), ∑ b ∈ Z, d.rhoB o pi b = ∑ b ∈ Z, g b + Z.card * ρ := by
    intro Z; simp [hg, Finset.sum_sub_distrib]
  rw [hgsum X, hgsum Y, hXc, hYc]
  have key := sum_sub_sum_eq X Y g
  have n1 : ∑ x ∈ X \ Y, g x ≤ 0 := by
    apply Finset.sum_nonpos
    intro b hb
    rw [Finset.mem_sdiff, hmemX, hmemY] at hb
    have := (ha b hb.1 hb.2).2.2
    simp only [hg]; omega
  have n2 : 0 ≤ ∑ y ∈ Y \ X, g y := by
    apply Finset.sum_nonneg
    intro b hb
    rw [Finset.mem_sdiff, hmemX, hmemY] at hb
    have := (hb' b hb.1 hb.2).2.2
    simp only [hg]; omega
  nlinarith

/-- **Lemma 8.39 of [MultOne]**: `Σ⁺_t + Σ⁻_t ≤ 0` for every `t ≤ N`, where
`Σ⁺_t = Σ⁺(r*, s*)`, `r* = p + 1 - 𝖠_t`, `s* = 𝖡_t`.
Trust: b* (the fields `anti`, `coset` of `HCOrder` encode Harish-Chandra's parametrization of the
discrete series, a cited [b] untracked entry of the row; open gap D-HCMultiplicityOne-32, fields of
`HCOrder`). -/
theorem ggpbracket (hg : o.IsGGP) (hi : o.PlusInterlacing) {t : ℕ} (ht : t ≤ HCOrder.N p q) :
    d.SigPlus (p + 1 - o.cnt vp t) (o.cnt wp t) + d.SigMinus o pi t ≤ 0 := by
  have hA : o.cnt vp t ≤ p + 1 := by
    have := o.cnt_mono vp ht; rw [o.cnt_N_vp] at this; exact this
  have hB : o.cnt wp t ≤ p := by
    have := o.cnt_mono wp ht; rw [o.cnt_N_wp] at this; exact this
  have hr : p + 1 - o.cnt vp t ≤ p + 1 := Nat.sub_le _ _
  obtain ⟨S1, S2⟩ := d.ggpsigmaplus hr hB
  have ex := (d.ggpexchange o pi ht).2.2
  obtain ⟨c1, c2⟩ := HCOrder.CD hg hi t ht
  set ρ := d.rho (p + 1 - o.cnt vp t) (o.cnt wp t) with hρ
  have hmod := Nat.mod_two_eq_zero_or_one t
  rcases c2 with h0 | h1
  · -- `𝖠 = 𝖡`
    have hs : p + 1 - o.cnt vp t + o.cnt wp t = p + 1 := by omega
    have S := S2 hs
    rcases hmod with e | e
    · -- `𝖢 = 𝖣`
      have : ((o.cnt vm t : ℤ) - o.cnt wm t) = 0 := by rw [e] at c1; push_cast at c1; omega
      rw [this] at ex
      have := min_le_left 0 ρ
      linarith
    · -- `𝖢 = 𝖣 - 1`
      have : ((o.cnt vm t : ℤ) - o.cnt wm t) = -1 := by rw [e] at c1; push_cast at c1; omega
      rw [this] at ex
      have := min_le_right 0 ρ
      linarith
  · -- `𝖠 = 𝖡 + 1`
    have hs : p + 1 - o.cnt vp t + o.cnt wp t = p := by omega
    have S := S1 hs
    rcases hmod with e | e
    · have : ((o.cnt vm t : ℤ) - o.cnt wm t) = 1 := by rw [e] at c1; push_cast at c1; omega
      rw [this] at ex
      have := le_max_right 0 ρ
      linarith
    · have : ((o.cnt vm t : ℤ) - o.cnt wm t) = 0 := by rw [e] at c1; push_cast at c1; omega
      rw [this] at ex
      have := le_max_left 0 ρ
      linarith

end OrbitDatum


end AutomorphicPeriods.HCMultiplicityOne.GGP
