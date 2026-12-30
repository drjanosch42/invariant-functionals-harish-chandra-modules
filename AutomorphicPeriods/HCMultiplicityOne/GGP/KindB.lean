module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Bracket

/-!
# Lemma 8.40 of [MultOne] ([MultOne], orbits of the second kind)

Paper label: Lemma 8.40 of [MultOne], with the
displayed formulas before it.

At an orbit of the second kind `T_𝒞⁺ = 1`, `N^{+,*} = 0`, `T_𝒞 = T_q`, so that `ϱ ∈ X_*(T_q)` is a family
`ρ : Fin q → ℤ`, `ρ_b = ⟨ϱ, f_b⟩`. Encoding of the data of that subsection:

* `delta2 b = δ_b = r(b) + s(b) - p = 1 - r'_{ϖ⁻¹(b)} + s'_b`;
* `zsum b = (Σ wt Z_y)_b`, which by Proposition 8.31 of [MultOne] (iii) (`Z^-_{[b]}` has
  `max(0, 1-δ_b)` weights `f_b`,
  `Z^+_{[b]}` has `max(0, δ_b)` weights `-f_b`) is `1 - δ_b` for `δ_b ≤ 0` and `-δ_b` for `δ_b ≥ 1`;
  (iii) itself is not formalized (geometry of `Z_y`), this is its numerical content;
* `dgam b = Δγ_b = γ⁻_{π,ϖ⁻¹(b)} - γ⁻_{σ*,b}`; `nuB b = (ν_𝒞)_b = Δγ_b - 1/2 + r'_{ϖ⁻¹(b)} - s'_b - (Σ wt Z_y)_b`
  (the displayed formula; its derivation from Lemma 8.34 of [MultOne] and the formulas for
  `λ'` is not formalized);
* closed cone `ConeB`: `ρ_b - ρ_{b'} ≥ 0` for the weights `f_b - f_{b'}` of `N^{-,*} = 𝔲_𝒞⁻`
  (`b < b'`, `ϖ⁻¹(b) > ϖ⁻¹(b')`), and `⟨ρ, ±f_b⟩ ≥ 0` for the weights of `Z_y` (and of `R_y ⊆ Z_y`):
  `ρ_b ≥ 0` if `δ_b ≤ 0` (then `f_b` occurs), `ρ_b ≤ 0` if `δ_b ≥ 1` (then `-f_b` occurs).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

open Mark

namespace HCOrder

variable {p q : ℕ} (o : HCOrder p q) (pi : Equiv.Perm (Fin q))

theorem posOf_mono (m : Mark) {β β' : ℕ} (h : β ≤ β') (hb' : β' < o.cnt m (N p q)) :
    o.posOf m β ≤ o.posOf m β' := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_refl _
  · obtain ⟨t, ht, hm, hc, hp⟩ := o.posOf_spec m (hlt.trans hb')
    obtain ⟨t', ht', hm', hc', hp'⟩ := o.posOf_spec m hb'
    rw [hp, hp']
    by_contra hcon
    push Not at hcon
    have := o.cnt_mono m hcon.le
    omega

theorem rP'_mono {β β' : ℕ} (h : β ≤ β') (hb' : β' < q) : o.rP' β ≤ o.rP' β' :=
  o.cnt_mono vp (o.posOf_mono vm h (by rw [o.cnt_N_vm]; exact hb'))

theorem sP'_mono {b b' : ℕ} (h : b ≤ b') (hb' : b' < q) : o.sP' b ≤ o.sP' b' :=
  o.cnt_mono wp (o.posOf_mono wm h (by rw [o.cnt_N_wm]; exact hb'))

/-- On `N^{-,*}`-pairs (`b < b'`, `ϖ⁻¹(b') < ϖ⁻¹(b)`): `r(b) ≤ r(b')` and `s(b) ≤ s(b')`. -/
theorem rB_sB_cone (pi : Equiv.Perm (Fin q)) {b b' : Fin q} (h : b < b')
    (h' : pi.symm b' < pi.symm b) : o.rB pi b ≤ o.rB pi b' ∧ o.sB b ≤ o.sB b' := by
  refine ⟨?_, o.sP'_mono h.le b'.2⟩
  unfold HCOrder.rB
  have := o.rP'_mono (show (pi.symm b').val ≤ (pi.symm b).val from h'.le) (pi.symm b).2
  omega

/-- `r'_b - s'_b ∈ {0, 1}` (`δ⁰_b = 1 - r'_b + s'_b ∈ {0,1}`, Lemma 8.33 of [MultOne]). -/
theorem rP'_sP' (hg : o.IsGGP) (hi : o.PlusInterlacing) {b : ℕ} (hb : b < q) :
    o.rP' b = o.sP' b ∨ o.rP' b = o.sP' b + 1 := by
  rcases o.pair hg hi hb with ⟨_, h⟩ | ⟨_, h⟩ <;> unfold delta0 at h <;> unfold rP' sP' <;> omega

/-- `γ⁻_{π,β} - γ⁻_{σ*,b} ≤ -1/2` for `b < β < q`. -/
theorem dgam_le (hg : o.IsGGP) (hi : o.PlusInterlacing) {b β : ℕ} (h : b < β) (hβ : β < q) :
    o.gPi β - o.gSig b ≤ -(1 / 2 : ℚ) := by
  have hb : b < q := h.trans hβ
  have po := o.pairs_ordered hg hi h hβ
  have h1 : o.gPi β < o.gSig b :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le po (min_le_right _ _))
  obtain ⟨t₁, ht₁, hm₁, -, hp₁⟩ := o.pos_vm β hβ
  obtain ⟨t₂, ht₂, hm₂, -, hp₂⟩ := o.pos_wm b hb
  obtain ⟨z, hz⟩ := o.val_gap t₁ t₂ ht₁ ht₂ hm₁ hm₂
  have e : o.gPi β - o.gSig b = z + 1 / 2 := by unfold gPi gSig; rw [hp₁, hp₂]; exact hz
  have : z ≤ -1 := by
    by_contra hc; push Not at hc
    have : (0 : ℚ) ≤ z := by exact_mod_cast (by omega : 0 ≤ z)
    linarith
  have : (z : ℚ) ≤ -1 := by exact_mod_cast this
  linarith

/-- `γ⁻_{π,β} - γ⁻_{σ*,b} ≥ 1/2` for `β < b < q`. -/
theorem dgam_ge (hg : o.IsGGP) (hi : o.PlusInterlacing) {b β : ℕ} (h : β < b) (hb : b < q) :
    (1 / 2 : ℚ) ≤ o.gPi β - o.gSig b := by
  have hβ : β < q := h.trans hb
  have po := o.pairs_ordered hg hi h hb
  have h1 : o.gSig b < o.gPi β :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le po (min_le_left _ _))
  obtain ⟨t₁, ht₁, hm₁, -, hp₁⟩ := o.pos_vm β hβ
  obtain ⟨t₂, ht₂, hm₂, -, hp₂⟩ := o.pos_wm b hb
  obtain ⟨z, hz⟩ := o.val_gap t₁ t₂ ht₁ ht₂ hm₁ hm₂
  have e : o.gPi β - o.gSig b = z + 1 / 2 := by unfold gPi gSig; rw [hp₁, hp₂]; exact hz
  have : 0 ≤ z := by
    by_contra hc; push Not at hc
    have : (z : ℚ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    linarith
  have : (0 : ℚ) ≤ z := by exact_mod_cast this
  linarith

/-- `δ_b = 1 - r'_{ϖ⁻¹(b)} + s'_b`. -/
noncomputable def delta2 (b : Fin q) : ℤ := 1 - (o.rP' (pi.symm b).val : ℤ) + o.sP' b.val

/-- `(Σ wt Z_y)_b`. -/
noncomputable def zsum (b : Fin q) : ℤ := if o.delta2 pi b ≤ 0 then 1 - o.delta2 pi b else - o.delta2 pi b

/-- `Δγ_b`. -/
noncomputable def dgam (b : Fin q) : ℚ := o.gPi (pi.symm b).val - o.gSig b.val

/-- `(ν_𝒞)_b = Δγ_b - 1/2 + r'_{ϖ⁻¹(b)} - s'_b - (Σ wt Z_y)_b`. -/
noncomputable def nuB (b : Fin q) : ℚ :=
  o.dgam pi b - 1 / 2 + (o.rP' (pi.symm b).val : ℚ) - o.sP' b.val - o.zsum pi b

theorem nuB_of_le {b : Fin q} (h : o.delta2 pi b ≤ 0) : o.nuB pi b = o.dgam pi b - 1 / 2 := by
  have e : o.delta2 pi b = 1 - (o.rP' (pi.symm b).val : ℤ) + o.sP' b.val := rfl
  unfold nuB zsum
  simp only [h, ↓reduceIte]
  have : (o.delta2 pi b : ℚ) = 1 - o.rP' (pi.symm b).val + o.sP' b.val := by exact_mod_cast e
  push_cast; linarith

theorem nuB_of_ge {b : Fin q} (h : 1 ≤ o.delta2 pi b) : o.nuB pi b = o.dgam pi b + 1 / 2 := by
  have e : o.delta2 pi b = 1 - (o.rP' (pi.symm b).val : ℤ) + o.sP' b.val := rfl
  have hn : ¬ o.delta2 pi b ≤ 0 := by omega
  unfold nuB zsum
  simp only [hn, ↓reduceIte]
  have : (o.delta2 pi b : ℚ) = 1 - o.rP' (pi.symm b).val + o.sP' b.val := by exact_mod_cast e
  push_cast; linarith

/-- The closed cone at an orbit of the second kind. -/
def ConeB (ρ : Fin q → ℤ) : Prop :=
  (∀ b b' : Fin q, b < b' → pi.symm b' < pi.symm b → 0 ≤ ρ b - ρ b') ∧
  (∀ b : Fin q, (o.delta2 pi b ≤ 0 → 0 ≤ ρ b) ∧ (1 ≤ o.delta2 pi b → ρ b ≤ 0))

theorem delta2_eq (b : Fin q) :
    o.delta2 pi b = 1 - (o.rP' (pi.symm b).val : ℤ) + o.sP' b.val := rfl

section Main

variable {o} (hg : o.IsGGP) (hi : o.PlusInterlacing)
include hg hi


/-- Case `ϖ⁻¹(b₀) > b₀`, `δ_{b₀} ≤ 0`. -/
theorem kindb_caseA {b0 : Fin q} (h1 : b0 < pi.symm b0) (h2 : o.delta2 pi b0 ≤ 0) :
    ∃ ρ : Fin q → ℤ, o.ConeB pi ρ ∧ ∑ b, (ρ b : ℚ) * o.nuB pi b ≤ -1 := by
  classical
  let Y : Fin q → Prop := fun b => b ≤ b0 ∧ pi.symm b0 ≤ pi.symm b
  have hδ : ∀ b, Y b → o.delta2 pi b ≤ o.delta2 pi b0 := by
    intro b ⟨hb, hs⟩
    rw [delta2_eq, delta2_eq]
    have := o.rP'_mono (show (pi.symm b0).val ≤ (pi.symm b).val from hs) (pi.symm b).2
    have := o.sP'_mono (show b.val ≤ b0.val from hb) b0.2
    omega
  have hν : ∀ b, Y b → o.nuB pi b ≤ -1 := by
    intro b hb
    have hd := (hδ b hb).trans h2
    rw [o.nuB_of_le pi hd]
    have hlt : b.val < (pi.symm b).val := by
      have := lt_of_le_of_lt hb.1 (lt_of_lt_of_le h1 hb.2)
      exact this
    have := o.dgam_le hg hi hlt (pi.symm b).2
    unfold dgam; linarith
  refine ⟨fun b => if Y b then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro b b' hbb hs
    by_cases hY : Y b'
    · have hYb : Y b := ⟨le_trans hbb.le hY.1, le_trans hY.2 hs.le⟩
      simp [hY, hYb]
    · by_cases hYb : Y b <;> simp [hY, hYb]
  · intro b
    constructor
    · intro _; by_cases hY : Y b <;> simp [hY]
    · intro hd
      by_cases hY : Y b
      · exfalso; have := (hδ b hY).trans h2; omega
      · simp [hY]
  · calc ∑ b, (((if Y b then (1 : ℤ) else 0) : ℤ) : ℚ) * o.nuB pi b
        ≤ ∑ b, (if b = b0 then (-1 : ℚ) else 0) := by
          apply Finset.sum_le_sum
          intro b _
          by_cases hY : Y b
          · have := hν b hY
            have e : (((if Y b then (1 : ℤ) else 0) : ℤ) : ℚ) = 1 := by simp [hY]
            rw [e, one_mul]
            by_cases hb : b = b0
            · have e2 : (if b = b0 then (-1 : ℚ) else 0) = -1 := by simp [hb]
              rw [e2]; exact this
            · have e2 : (if b = b0 then (-1 : ℚ) else 0) = 0 := by simp [hb]
              rw [e2]; linarith
          · have hb : b ≠ b0 := fun e => hY ⟨e ▸ le_refl _, e ▸ le_refl _⟩
            have e : (((if Y b then (1 : ℤ) else 0) : ℤ) : ℚ) = 0 := by simp [hY]
            have e2 : (if b = b0 then (-1 : ℚ) else 0) = 0 := by simp [hb]
            rw [e, e2]; simp
      _ = -1 := by simp

/-- Case `ϖ⁻¹(b₀) < b₀`, `δ_{b₀} ≥ 1`. -/
theorem kindb_caseB {b0 : Fin q} (h1 : pi.symm b0 < b0) (h2 : 1 ≤ o.delta2 pi b0) :
    ∃ ρ : Fin q → ℤ, o.ConeB pi ρ ∧ ∑ b, (ρ b : ℚ) * o.nuB pi b ≤ -1 := by
  classical
  let Y : Fin q → Prop := fun b => b0 ≤ b ∧ pi.symm b ≤ pi.symm b0
  have hδ : ∀ b, Y b → o.delta2 pi b0 ≤ o.delta2 pi b := by
    intro b ⟨hb, hs⟩
    rw [delta2_eq, delta2_eq]
    have := o.rP'_mono (show (pi.symm b).val ≤ (pi.symm b0).val from hs) (pi.symm b0).2
    have := o.sP'_mono (show b0.val ≤ b.val from hb) b.2
    omega
  have hν : ∀ b, Y b → 1 ≤ o.nuB pi b := by
    intro b hb
    have hd : 1 ≤ o.delta2 pi b := h2.trans (hδ b hb)
    rw [o.nuB_of_ge pi hd]
    have hlt : (pi.symm b).val < b.val := by
      have := lt_of_le_of_lt hb.2 (lt_of_lt_of_le h1 hb.1)
      exact this
    have := o.dgam_ge hg hi hlt b.2
    unfold dgam; linarith
  refine ⟨fun b => if Y b then -1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro b b' hbb hs
    by_cases hYb : Y b
    · have hY : Y b' := ⟨le_trans hYb.1 hbb.le, le_trans hs.le hYb.2⟩
      simp [hY, hYb]
    · by_cases hY : Y b' <;> simp [hY, hYb]
  · intro b
    constructor
    · intro hd
      by_cases hY : Y b
      · exfalso; have := h2.trans (hδ b hY); omega
      · simp [hY]
    · intro _; by_cases hY : Y b <;> simp [hY]
  · calc ∑ b, (((if Y b then (-1 : ℤ) else 0) : ℤ) : ℚ) * o.nuB pi b
        ≤ ∑ b, (if b = b0 then (-1 : ℚ) else 0) := by
          apply Finset.sum_le_sum
          intro b _
          by_cases hY : Y b
          · have := hν b hY
            have e : (((if Y b then (-1 : ℤ) else 0) : ℤ) : ℚ) = -1 := by simp [hY]
            rw [e]
            by_cases hb : b = b0
            · have e2 : (if b = b0 then (-1 : ℚ) else 0) = -1 := by simp [hb]
              rw [e2]; linarith
            · have e2 : (if b = b0 then (-1 : ℚ) else 0) = 0 := by simp [hb]
              rw [e2]; linarith
          · have hb : b ≠ b0 := fun e => hY ⟨e ▸ le_refl _, e ▸ le_refl _⟩
            have e : (((if Y b then (-1 : ℤ) else 0) : ℤ) : ℚ) = 0 := by simp [hY]
            have e2 : (if b = b0 then (-1 : ℚ) else 0) = 0 := by simp [hb]
            rw [e, e2]; simp
      _ = -1 := by simp

/-- If no `b₀` as in cases A, B exists, then `ϖ = id`. -/
theorem kindb_caseC (hA : ∀ b, b < pi.symm b → 1 ≤ o.delta2 pi b)
    (hB : ∀ b, pi.symm b < b → o.delta2 pi b ≤ 0) : pi = 1 := by
  classical
  by_contra hpi
  -- `r' ∘ ϖ⁻¹ = r'`
  have hup : ∀ b : Fin q, b < pi.symm b → o.rP' b.val = o.sP' b.val ∧ o.rP' (pi.symm b).val = o.rP' b.val := by
    intro b hb
    have h1 := hA b hb
    rw [delta2_eq] at h1
    have h2 := o.rP'_sP' hg hi b.2
    have h3 := o.rP'_mono (show b.val ≤ (pi.symm b).val from hb.le) (pi.symm b).2
    omega
  have hdown : ∀ b : Fin q, pi.symm b < b → o.rP' b.val = o.sP' b.val + 1 ∧
      o.rP' (pi.symm b).val = o.rP' b.val := by
    intro b hb
    have h1 := hB b hb
    rw [delta2_eq] at h1
    have h2 := o.rP'_sP' hg hi b.2
    have h3 := o.rP'_mono (show (pi.symm b).val ≤ b.val from hb.le) b.2
    omega
  have hr : ∀ b : Fin q, o.rP' (pi.symm b).val = o.rP' b.val := by
    intro b
    rcases lt_trichotomy b (pi.symm b) with h | h | h
    · exact (hup b h).2
    · rw [← h]
    · exact (hdown b h).2
  -- a non-fixed point
  have hex : ∃ b : Fin q, pi.symm b ≠ b := by
    by_contra hall
    push Not at hall
    apply hpi
    ext b
    have : pi.symm b = b := hall b
    have h2 : pi b = b := by
      have := congrArg pi this
      simpa using this.symm
    simp [h2]
  set F := Finset.univ.filter (fun b : Fin q => pi.symm b ≠ b) with hF
  have hFne : F.Nonempty := by
    obtain ⟨b, hb⟩ := hex; exact ⟨b, by simp [hF, hb]⟩
  set m := F.min' hFne with hm
  have hmF : pi.symm m ≠ m := by
    have := Finset.min'_mem F hFne
    simpa [hF] using this
  have hmin : ∀ b : Fin q, pi.symm b ≠ b → m ≤ b := by
    intro b hb
    exact Finset.min'_le F b (by simp [hF, hb])
  have hmlt : m < pi.symm m := by
    have h1 : pi.symm (pi.symm m) ≠ pi.symm m := fun e => hmF (pi.symm.injective e)
    have := hmin _ h1
    exact lt_of_le_of_ne this (Ne.symm hmF)
  -- the orbit of `m`
  have hconst : ∀ k : ℕ, o.rP' ((pi.symm ^ k) m).val = o.rP' m.val := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : (pi.symm ^ (k + 1)) m = pi.symm ((pi.symm ^ k) m) := by
        rw [pow_succ']; rfl
      rw [this, hr, ih]
  have hdesc : ∃ k : ℕ, pi.symm ((pi.symm ^ k) m) < (pi.symm ^ k) m := by
    by_contra hnone
    push Not at hnone
    have hstep : ∀ k, (pi.symm ^ k) m ≤ pi.symm ((pi.symm ^ k) m) := hnone
    have hmono : ∀ k, pi.symm m ≤ (pi.symm ^ (k + 1)) m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have : (pi.symm ^ (k + 1 + 1)) m = pi.symm ((pi.symm ^ (k + 1)) m) := by
          rw [pow_succ']; rfl
        rw [this]
        exact le_trans ih (hstep (k + 1))
    have hn : 0 < orderOf pi.symm := orderOf_pos _
    have hpow : (pi.symm ^ orderOf pi.symm) m = m := by rw [pow_orderOf_eq_one]; rfl
    have := hmono (orderOf pi.symm - 1)
    rw [show orderOf pi.symm - 1 + 1 = orderOf pi.symm by omega, hpow] at this
    exact absurd hmlt (not_lt.mpr this)
  obtain ⟨k, hk⟩ := hdesc
  set b' := (pi.symm ^ k) m with hb'
  have hb'F : pi.symm b' ≠ b' := ne_of_lt hk
  have hmb' : m ≤ b' := hmin b' hb'F
  have h1 := (hdown b' hk).1
  have h2 := (hup m hmlt).1
  have h3 := hconst k
  have h4 := o.sP'_mono (show m.val ≤ b'.val from hmb') b'.2
  rw [← hb'] at h3
  omega

/-- **Lemma 8.40 of [MultOne]**: at an orbit of the second kind (`ϖ ≠ id`, i.e. `w₋ ≠ w₀`)
there is `ϱ` in the closed
cone with `⟨ϱ, ν_𝒞⟩ ≤ -1`. Trust: d/b* (`HCOrder` encodes Harish-Chandra's parametrization, a
cited [b] untracked entry; `nuB`, `ConeB` are the `(ν_𝒞)_b` display, derived from
Proposition 8.31 of [MultOne] (iii) and Lemma 8.34 of [MultOne]: untracked [d] entries of the
row; open gaps D-HCMultiplicityOne-32, fields of `HCOrder`, and D-HCMultiplicityOne-38). -/
theorem ggpkindb (hpi : pi ≠ 1) :
    ∃ ρ : Fin q → ℤ, o.ConeB pi ρ ∧ ∑ b, (ρ b : ℚ) * o.nuB pi b ≤ -1 := by
  classical
  by_cases hA : ∃ b0, b0 < pi.symm b0 ∧ o.delta2 pi b0 ≤ 0
  · obtain ⟨b0, h1, h2⟩ := hA
    exact kindb_caseA pi hg hi h1 h2
  · by_cases hB : ∃ b0, pi.symm b0 < b0 ∧ 1 ≤ o.delta2 pi b0
    · obtain ⟨b0, h1, h2⟩ := hB
      exact kindb_caseB pi hg hi h1 h2
    · exfalso
      apply hpi
      apply kindb_caseC pi hg hi
      · intro b hb
        by_contra hc
        exact hA ⟨b, hb, by omega⟩
      · intro b hb
        by_contra hc
        exact hB ⟨b, hb, by omega⟩

end Main

end HCOrder


end AutomorphicPeriods.HCMultiplicityOne.GGP
