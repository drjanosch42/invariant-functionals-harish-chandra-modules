module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Blocks

/-!
# The clamped cocharacter `ϱ(r,s)`, Lemmas 8.36 of [MultOne] and
Lemma 8.37 of [MultOne]

Paper labels: `ϱ(r,s) = max(lb(r,s), min(0, ub(r,s)))`
("Orbits of the first kind"), Lemma 8.36 of [MultOne], Lemma 8.37 of [MultOne].

Encoding. `lb(r,s) = max(φ(𝒫_{r,s}) ∪ {0 if ι_r = 1})` and `ub(r,s) = min(φ(𝒩_{r,s}) ∪ {0 if r > k₀, 𝖲 ∩ 𝒫_{r,s} = ∅})`
are the extremes of the finite sets `lbSet`, `ubSet` of `Orbits.lean`, `max ∅ = -∞`, `min ∅ = +∞`. Then
`min(0, ub)` is the minimum `m0` of `ubSet ∪ {0}` and `ϱ(r,s)` is the maximum of `lbSet ∪ {m0}`: both are finite
integers, as in the paper.

The weights pairing of `Z_y` in Lemma 8.36 of [MultOne]: by
Proposition 8.31 of [MultOne] (ii), `⟨ϱ, ·⟩` of the weights of
`Z^-_{[b]}` are `ϱ_b - β`, `β` running through the weights of `E_{r,s}` (the `φ_i`, `i ∈ 𝒫_{r,s}`, and `0` if
`ι_r = 1`), and those of `Z^+_{[b]}` are `φ_i - ϱ_b`, `i ∈ 𝒩_{r,s}`, and `-ϱ_b` if `r > k₀`, `𝖲 ∩ 𝒫_{r,s} = ∅`.
`Zpair` is that sum; (ii) itself (a statement on `T_𝒞⁺`-weights of explicit subspaces) is not formalized.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

namespace OrbitDatum

variable {p : ℕ} (d : OrbitDatum p)

/-! ### Pairing lemmas on finite sets -/

theorem sum_pair_le {A B : Finset ℕ} {f g : ℕ → ℤ} (hc : A.card = B.card)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, f a ≤ g b) : ∑ a ∈ A, f a ≤ ∑ b ∈ B, g b := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp at hc
    have : B = ∅ := Finset.card_eq_zero.mp hc.symm
    simp [this]
  · obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image A f hne
    have h1 : ∑ a ∈ A, f a ≤ A.card • f a0 := Finset.sum_le_card_nsmul _ _ _ hmax
    have h2 : B.card • f a0 ≤ ∑ b ∈ B, g b := Finset.card_nsmul_le_sum _ _ _ (fun b hb => hAB a0 ha0 b hb)
    rw [hc] at h1
    exact h1.trans h2

/-- Pairing with one distinguished pair. -/
theorem sum_pair_le_of_pair {A B : Finset ℕ} {f g : ℕ → ℤ} (hc : A.card = B.card)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, f a ≤ g b) {a0 b0 : ℕ} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) {c : ℤ}
    (hc0 : f a0 - g b0 ≤ c) : ∑ a ∈ A, f a - ∑ b ∈ B, g b ≤ c := by
  have e1 := Finset.add_sum_erase A f ha0
  have e2 := Finset.add_sum_erase B g hb0
  have hc' : (A.erase a0).card = (B.erase b0).card := by
    rw [Finset.card_erase_of_mem ha0, Finset.card_erase_of_mem hb0, hc]
  have := sum_pair_le (f := f) (g := g) hc'
    (fun a ha b hb => hAB a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
  linarith

/-! ### `ϱ` -/

/-- `min(0, ub(r,s))`, as the minimum of `ubSet ∪ {0}`. -/
noncomputable def mZero (r s : ℕ) : ℤ := (insert 0 (d.ubSet r s)).min' (Finset.insert_nonempty _ _)

/-- `ϱ(r,s) = max(lb(r,s), min(0, ub(r,s)))`, as the maximum of `lbSet ∪ {min(0,ub)}`. -/
noncomputable def rho (r s : ℕ) : ℤ := (insert (d.mZero r s) (d.lbSet r s)).max' (Finset.insert_nonempty _ _)

theorem mZero_le_zero (r s : ℕ) : d.mZero r s ≤ 0 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem mZero_le_ub {r s : ℕ} {y : ℤ} (hy : y ∈ d.ubSet r s) : d.mZero r s ≤ y :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem hy)

theorem mZero_cases (r s : ℕ) : d.mZero r s = 0 ∨ d.mZero r s ∈ d.ubSet r s := by
  have := Finset.min'_mem (insert 0 (d.ubSet r s)) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp this with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem rho_cases (r s : ℕ) : d.rho r s = d.mZero r s ∨ d.rho r s ∈ d.lbSet r s := by
  have := Finset.max'_mem (insert (d.mZero r s) (d.lbSet r s)) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp this with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem mZero_le_rho (r s : ℕ) : d.mZero r s ≤ d.rho r s :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- `lb(r,s) ≤ ϱ(r,s)`. -/
theorem lb_le_rho {r s : ℕ} {x : ℤ} (hx : x ∈ d.lbSet r s) : x ≤ d.rho r s :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem hx)

/-- `ϱ(r,s) ≤ ub(r,s)`. -/
theorem rho_le_ub {r s : ℕ} {y : ℤ} (hy : y ∈ d.ubSet r s) : d.rho r s ≤ y := by
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact d.mZero_le_ub hy
  · exact (ggplp_separation d r s z hz y hy).le

theorem rho_zero_le {r s : ℕ} (h : r ≤ d.k0) : 0 ≤ d.rho r s :=
  d.lb_le_rho ((mem_lbSet d).mpr (Or.inr ⟨h, rfl⟩))

theorem rho_le_zero {r s : ℕ} (hk : d.k0 < r) (hS : d.S ∩ d.Pset r s = ∅) : d.rho r s ≤ 0 :=
  d.rho_le_ub ((mem_ubSet d).mpr (Or.inr ⟨⟨hk, hS⟩, rfl⟩))

/-- `ϱ > 0` forces `ϱ = lb`: `ϱ ∈ lbSet`. -/
theorem rho_pos {r s : ℕ} (h : 0 < d.rho r s) : d.rho r s ∈ d.lbSet r s := by
  rcases d.rho_cases r s with e | e
  · have := d.mZero_le_zero r s; omega
  · exact e

/-- `ϱ < 0` forces `ϱ = ub`: `ϱ ∈ ubSet`. -/
theorem rho_neg {r s : ℕ} (h : d.rho r s < 0) : d.rho r s ∈ d.ubSet r s := by
  have hm := d.mZero_le_rho r s
  rcases d.mZero_cases r s with e | e
  · omega
  · rcases d.rho_cases r s with e' | e'
    · rw [e']; exact e
    · exfalso
      have := ggplp_separation d r s _ e' _ e
      omega

/-- `ϱ` is weakly decreasing in `r` and `s`. -/
theorem rho_mono {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s') : d.rho r' s' ≤ d.rho r s := by
  obtain ⟨hlb, hub⟩ := ggplp_monotone d hr hs
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · -- `m0(r',s') ≤ m0(r,s) ≤ ϱ(r,s)`
    refine le_trans ?_ (d.mZero_le_rho r s)
    rcases d.mZero_cases r s with e | e
    · rw [e]; exact d.mZero_le_zero r' s'
    · obtain ⟨y', hy', hle⟩ := hub _ e
      exact (d.mZero_le_ub hy').trans hle
  · obtain ⟨x', hx', hle⟩ := hlb _ hz
    exact hle.trans (d.lb_le_rho hx')

/-! ### `φ` signs -/

theorem mem_Iplus_or_Iminus_or_S {i : ℕ} (hi : i < p) : i ∈ d.Iplus ∨ i ∈ d.Iminus ∨ i ∈ d.S := by
  by_cases hS : i ∈ d.S
  · exact Or.inr (Or.inr hS)
  · have hA : i ∈ d.Iact := (mem_Iact d).mpr ⟨hi, hS⟩
    by_cases hP : i ∈ d.Iplus
    · exact Or.inl hP
    · exact Or.inr (Or.inl ((mem_Iminus d).mpr ⟨hA, hP⟩))

theorem phi_S {i : ℕ} (h : i ∈ d.S) : d.phi i = 0 := by
  apply phi_of_not_mem d
  · intro hk; exact ((mem_Iact d).mp ((mem_Iplus d).mp hk).1).2 h
  · intro hk; exact ((mem_Iact d).mp ((mem_Iminus d).mp hk).1).2 h

theorem phi_Iplus_pos {i : ℕ} (h : i ∈ d.Iplus) : 0 < d.phi i := by
  rw [phi_of_mem_Iplus d h]; exact pow_pos (by norm_num) _

theorem phi_Iminus_neg {i : ℕ} (h : i ∈ d.Iminus) : d.phi i < 0 := by
  rw [phi_of_mem_Iminus d h]
  have : (0:ℤ) < (2:ℤ) ^ d.posMinus i := pow_pos (by norm_num) _
  omega

theorem mem_Iplus_of_phi_pos {i : ℕ} (hi : i < p) (h : 0 < d.phi i) : i ∈ d.Iplus := by
  rcases d.mem_Iplus_or_Iminus_or_S hi with e | e | e
  · exact e
  · have := d.phi_Iminus_neg e; omega
  · have := d.phi_S e; omega

theorem mem_Iminus_of_phi_neg {i : ℕ} (hi : i < p) (h : d.phi i < 0) : i ∈ d.Iminus := by
  rcases d.mem_Iplus_or_Iminus_or_S hi with e | e | e
  · have := d.phi_Iplus_pos e; omega
  · exact e
  · have := d.phi_S e; omega

theorem prec_trans {i j l : ℕ} (h1 : d.prec i j) (h2 : d.prec j l) : d.prec i l :=
  ⟨lt_trans h1.1 h2.1, lt_trans h1.2 h2.2⟩

/-- For `i ∈ 𝒩_{r,s}`, `j ∈ 𝒫_{r,s}`: `i ≺ j`. -/
theorem prec_of_N_P {r s i j : ℕ} (hi : i ∈ d.Nset r s) (hj : j ∈ d.Pset r s) : d.prec i j := by
  obtain ⟨_, his, hri⟩ := (mem_Nset d).mp hi
  obtain ⟨_, hsj, hrj⟩ := (mem_Pset d).mp hj
  exact ⟨lt_of_lt_of_le his hsj, lt_of_lt_of_le hri hrj⟩

theorem phi_P_lt_N {r s i j : ℕ} (hi : i ∈ d.Nset r s) (hj : j ∈ d.Pset r s) : d.phi j < d.phi i :=
  (ggpphi d).2.1 i j ((mem_Nset d).mp hi).1 ((mem_Pset d).mp hj).1 (d.prec_of_N_P hi hj)

/-! ### Lemma 8.36 of [MultOne] -/

/-- `Σ_b` of the `ϱ`-pairing of the weights of `Z^±_{[b]}` at `(r,s)`, for one `b` and `ρ = ϱ_b`
(Proposition 8.31 of [MultOne] (ii)). -/
noncomputable def Zpair (r s : ℕ) (ρ : ℤ) : ℤ := by
  classical
  exact (∑ j ∈ d.Pset r s, (ρ - d.phi j)) + (if r ≤ d.k0 then ρ else 0)
    + (∑ i ∈ d.Nset r s, (d.phi i - ρ)) + (if d.k0 < r ∧ d.S ∩ d.Pset r s = ∅ then -ρ else 0)

/-- **Lemma 8.36 of [MultOne]**, at one `b` with `(r,s) = (r(b), s(b))`:
`⟨ϱ, Σ wt Z^±_{[b]}⟩ ≥ |ϱ_b|`. Trust: d* (Proposition 8.31 of [MultOne] (ii), not
stated in Lean (D-HCMultiplicityOne-36),
is an untracked [d] entry of the row; open gap D-HCMultiplicityOne-38: `Zpair` is Proposition ggpblocks (ii) built
into a definition; carrier `d`). -/
theorem ggpcancel (r s : ℕ) : |d.rho r s| ≤ d.Zpair r s (d.rho r s) := by
  classical
  set ρ := d.rho r s with hρ
  have hP : ∀ j ∈ d.Pset r s, 0 ≤ ρ - d.phi j := by
    intro j hj
    have := d.lb_le_rho (r := r) (s := s) ((mem_lbSet d).mpr (Or.inl ⟨j, hj, rfl⟩))
    omega
  have hN : ∀ i ∈ d.Nset r s, 0 ≤ d.phi i - ρ := by
    intro i hi
    have := d.rho_le_ub (r := r) (s := s) ((mem_ubSet d).mpr (Or.inl ⟨i, hi, rfl⟩))
    omega
  have sP : 0 ≤ ∑ j ∈ d.Pset r s, (ρ - d.phi j) := Finset.sum_nonneg hP
  have sN : 0 ≤ ∑ i ∈ d.Nset r s, (d.phi i - ρ) := Finset.sum_nonneg hN
  have t1 : 0 ≤ (if r ≤ d.k0 then ρ else 0) := by
    split_ifs with h
    · exact d.rho_zero_le h
    · exact le_refl _
  have t2 : 0 ≤ (if d.k0 < r ∧ d.S ∩ d.Pset r s = ∅ then -ρ else 0) := by
    split_ifs with h
    · have := d.rho_le_zero h.1 h.2; omega
    · exact le_refl _
  unfold Zpair
  rcases lt_trichotomy ρ 0 with hneg | hzero | hpos
  · -- `ρ = φ i*`, `i* ∈ 𝒩 ∩ I₋`
    rw [abs_of_neg hneg]
    obtain ⟨i, hiN, hi⟩ := (mem_ubSet d).mp (d.rho_neg hneg) |>.elim (fun h => h) (fun h => by
      exfalso; omega)
    have hip := ((mem_Nset d).mp hiN).1
    have hiM : i ∈ d.Iminus := d.mem_Iminus_of_phi_neg hip (by omega)
    have hk0 : d.k0 < d.sinv i := ((ggpphi d).2.2.2.2.2 i hiM).1
    have hri := ((mem_Nset d).mp hiN).2.2
    have hSP : d.S ∩ d.Pset r s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      obtain ⟨hlS, hlP⟩ := Finset.mem_inter.mp hl
      exact ((ggpphi d).2.2.2.2.2 i hiM).2 l hlS (d.prec_of_N_P hiN hlP)
    have hcond : d.k0 < r ∧ d.S ∩ d.Pset r s = ∅ := ⟨by omega, hSP⟩
    have e : (if d.k0 < r ∧ d.S ∩ d.Pset r s = ∅ then -ρ else 0) = -ρ := by simp [hcond]
    rw [e]
    linarith
  · rw [show |ρ| = 0 by simp [hzero]]; linarith
  · rw [abs_of_pos hpos]
    obtain ⟨j, hjP, hj⟩ := (mem_lbSet d).mp (d.rho_pos hpos) |>.elim (fun h => h) (fun h => by
      exfalso; omega)
    have hjp := ((mem_Pset d).mp hjP).1
    have hjI : j ∈ d.Iplus := d.mem_Iplus_of_phi_pos hjp (by omega)
    by_cases hr : r ≤ d.k0
    · simp only [hr, ↓reduceIte]; linarith
    · have hrj := ((mem_Pset d).mp hjP).2.2
      obtain ⟨l, hlS, hpre⟩ := (ggpphi d).2.2.2.2.1 j hjI (by omega)
      have hlP : l ∈ d.Pset r s := by
        obtain ⟨hlp, _⟩ := d.S_sub l hlS
        obtain ⟨hsj, _⟩ := (mem_Pset d).mp hjP |>.2
        rw [mem_Pset d]
        exact ⟨hlp, le_trans hsj hpre.1.le, le_trans hrj hpre.2.le⟩
      have hle : ρ - d.phi l ≤ ∑ j ∈ d.Pset r s, (ρ - d.phi j) :=
        Finset.single_le_sum (f := fun j => ρ - d.phi j) hP hlP
      rw [d.phi_S hlS] at hle
      linarith

/-! ### Lemma 8.37 of [MultOne] -/

/-- `Σ⁺(r,s) = Σ_{𝒫_{r,s}} φ - Σ_{𝒩_{r,s}} φ`. -/
noncomputable def SigPlus (r s : ℕ) : ℤ := ∑ j ∈ d.Pset r s, d.phi j - ∑ i ∈ d.Nset r s, d.phi i

theorem cross_P_N (r s : ℕ) : ∀ a ∈ d.Pset r s, ∀ b ∈ d.Nset r s, d.phi a ≤ d.phi b :=
  fun _ ha _ hb => (d.phi_P_lt_N hb ha).le

/-- **Lemma 8.37 of [MultOne]**: for `r ≤ p+1`, `s ≤ p`, with `ϱ* = ϱ(r,s)`: if `r + s = p`
then `Σ⁺(r,s) ≤ -max(0, ϱ*)`; if `r + s = p + 1` then `Σ⁺(r,s) ≤ min(0, ϱ*)`.
Trust: a* (open gap D-HCMultiplicityOne-33: `hr` is not printed, and redundant). -/
theorem ggpsigmaplus {r s : ℕ} (hr : r ≤ p + 1) (hs : s ≤ p) :
    (r + s = p → d.SigPlus r s ≤ -max 0 (d.rho r s)) ∧
    (r + s = p + 1 → d.SigPlus r s ≤ min 0 (d.rho r s)) := by
  classical
  have hcard := d.card_Pset_add hr hs
  have cross := d.cross_P_N r s
  unfold SigPlus
  constructor
  · intro hrs
    by_cases hι : r ≤ d.k0
    · -- case `r + s = p`, `ι = 1`
      simp only [hι, ↓reduceIte] at hcard
      have hc : (d.Pset r s).card = (d.Nset r s).card := by omega
      by_cases hpos : 0 < d.rho r s
      · obtain ⟨j, hjP, hj⟩ := (mem_lbSet d).mp (d.rho_pos hpos) |>.elim (fun h => h) (fun h => by
          exfalso; omega)
        have hjp := ((mem_Pset d).mp hjP).1
        have hjI : j ∈ d.Iplus := d.mem_Iplus_of_phi_pos hjp (by omega)
        have hNne : (d.Nset r s).Nonempty := by
          apply Finset.card_pos.mp; rw [← hc]; exact Finset.card_pos.mpr ⟨j, hjP⟩
        obtain ⟨i0, hi0⟩ := hNne
        have hi0I : i0 ∈ d.Iplus := by
          have hip := ((mem_Nset d).mp hi0).1
          have hiS : i0 ∉ d.S := by
            intro h; have := (d.S_sub i0 h).2; have := ((mem_Nset d).mp hi0).2.2; omega
          exact (mem_Iplus d).mpr ⟨(mem_Iact d).mpr ⟨hip, hiS⟩,
            Or.inl (lt_of_lt_of_le ((mem_Nset d).mp hi0).2.2 hι)⟩
        have h2 := (ggpphi d).2.2.1 i0 j hi0I hjI (d.prec_of_N_P hi0 hjP)
        have := sum_pair_le_of_pair hc cross hjP hi0 (c := -d.rho r s) (by omega)
        rw [max_eq_right hpos.le]; exact this
      · have := sum_pair_le hc cross
        rw [max_eq_left (by omega)]; omega
    · -- `r + s = p`, `ι = 0`
      simp only [hι, ↓reduceIte] at hcard
      have hc : (d.Pset r s).card = (d.Nset r s).card + 1 := by omega
      have hk : d.k0 < r := by omega
      by_cases hpos : 0 < d.rho r s
      · obtain ⟨j, hjP, hj⟩ := (mem_lbSet d).mp (d.rho_pos hpos) |>.elim (fun h => h) (fun h => by
          exfalso; omega)
        have hjp := ((mem_Pset d).mp hjP).1
        have hjI : j ∈ d.Iplus := d.mem_Iplus_of_phi_pos hjp (by omega)
        obtain ⟨l, hlS, hpre⟩ := (ggpphi d).2.2.2.2.1 j hjI (by have := ((mem_Pset d).mp hjP).2.2; omega)
        have hlP : l ∈ d.Pset r s := by
          obtain ⟨hlp, _⟩ := d.S_sub l hlS
          obtain ⟨hsj, hrj⟩ := (mem_Pset d).mp hjP |>.2
          rw [mem_Pset d]
          exact ⟨hlp, le_trans hsj hpre.1.le, le_trans hrj hpre.2.le⟩
        have hjl : j ∈ (d.Pset r s).erase l := by
          rw [Finset.mem_erase]; exact ⟨fun h => by have := hpre.1; omega, hjP⟩
        have hc' : ((d.Pset r s).erase l).card = (d.Nset r s).card := by
          rw [Finset.card_erase_of_mem hlP]; omega
        have hNne : (d.Nset r s).Nonempty := by
          apply Finset.card_pos.mp; rw [← hc']; exact Finset.card_pos.mpr ⟨j, hjl⟩
        obtain ⟨i0, hi0⟩ := hNne
        have hi0P : d.prec i0 j := d.prec_of_N_P hi0 hjP
        have hi0S : i0 ∉ d.S := by
          intro h
          exact d.S_anti i0 h l hlS (d.prec_trans hi0P hpre)
        have hi0I : i0 ∈ d.Iplus :=
          (ggpphi d).1 i0 j hi0P hjI ((mem_Iact d).mpr ⟨((mem_Nset d).mp hi0).1, hi0S⟩)
        have h2 := (ggpphi d).2.2.1 i0 j hi0I hjI hi0P
        have cross' : ∀ a ∈ (d.Pset r s).erase l, ∀ b ∈ d.Nset r s, d.phi a ≤ d.phi b :=
          fun a ha b hb => cross a (Finset.mem_of_mem_erase ha) b hb
        have key := sum_pair_le_of_pair hc' cross' hjl hi0 (c := -d.rho r s) (by omega)
        have e := Finset.add_sum_erase (d.Pset r s) d.phi hlP
        rw [d.phi_S hlS] at e
        rw [max_eq_right hpos.le]; linarith
      · -- `ϱ ≤ 0`, so `φ ≤ 0` on `𝒫`
        have hle : ∀ j ∈ d.Pset r s, d.phi j ≤ 0 := by
          intro j hj
          have := d.lb_le_rho (r := r) (s := s) ((mem_lbSet d).mpr (Or.inl ⟨j, hj, rfl⟩))
          omega
        have hPne : (d.Pset r s).Nonempty := by
          apply Finset.card_pos.mp; omega
        obtain ⟨l0, hl0⟩ := hPne
        have hc' : ((d.Pset r s).erase l0).card = (d.Nset r s).card := by
          rw [Finset.card_erase_of_mem hl0]; omega
        have cross' : ∀ a ∈ (d.Pset r s).erase l0, ∀ b ∈ d.Nset r s, d.phi a ≤ d.phi b :=
          fun a ha b hb => cross a (Finset.mem_of_mem_erase ha) b hb
        have key := sum_pair_le hc' cross'
        have e := Finset.add_sum_erase (d.Pset r s) d.phi hl0
        have := hle l0 hl0
        rw [max_eq_left (by omega)]; linarith
  · intro hrs
    by_cases hι : r ≤ d.k0
    · -- `r + s = p+1`, `ι = 1`
      simp only [hι, ↓reduceIte] at hcard
      have hc : (d.Nset r s).card = (d.Pset r s).card + 1 := by omega
      have hr0 : 0 ≤ d.rho r s := d.rho_zero_le hι
      obtain ⟨i0, hi0⟩ : (d.Nset r s).Nonempty := Finset.card_pos.mp (by omega)
      have hi0I : i0 ∈ d.Iplus := by
        have hip := ((mem_Nset d).mp hi0).1
        have hiS : i0 ∉ d.S := by
          intro h; have := (d.S_sub i0 h).2; have := ((mem_Nset d).mp hi0).2.2; omega
        exact (mem_Iplus d).mpr ⟨(mem_Iact d).mpr ⟨hip, hiS⟩,
          Or.inl (lt_of_lt_of_le ((mem_Nset d).mp hi0).2.2 hι)⟩
      have hpos := d.phi_Iplus_pos hi0I
      have hc' : (d.Pset r s).card = ((d.Nset r s).erase i0).card := by
        rw [Finset.card_erase_of_mem hi0]; omega
      have cross' : ∀ a ∈ d.Pset r s, ∀ b ∈ (d.Nset r s).erase i0, d.phi a ≤ d.phi b :=
        fun a ha b hb => cross a ha b (Finset.mem_of_mem_erase hb)
      have key := sum_pair_le hc' cross'
      have e := Finset.add_sum_erase (d.Nset r s) d.phi hi0
      rw [min_eq_left hr0]; linarith
    · -- `r + s = p+1`, `ι = 0`
      simp only [hι, ↓reduceIte] at hcard
      have hc : (d.Pset r s).card = (d.Nset r s).card := by omega
      by_cases hneg : d.rho r s < 0
      · obtain ⟨i, hiN, hi⟩ := (mem_ubSet d).mp (d.rho_neg hneg) |>.elim (fun h => h) (fun h => by
          exfalso; omega)
        have hip := ((mem_Nset d).mp hiN).1
        have hiM : i ∈ d.Iminus := d.mem_Iminus_of_phi_neg hip (by omega)
        obtain ⟨j0, hj0⟩ : (d.Pset r s).Nonempty :=
          Finset.card_pos.mp (by rw [hc]; exact Finset.card_pos.mpr ⟨i, hiN⟩)
        have hij := d.prec_of_N_P hiN hj0
        have hj0p := ((mem_Pset d).mp hj0).1
        have hj0S : j0 ∉ d.S := fun h => ((ggpphi d).2.2.2.2.2 i hiM).2 j0 h hij
        have hj0A : j0 ∈ d.Iact := (mem_Iact d).mpr ⟨hj0p, hj0S⟩
        have hj0P : j0 ∉ d.Iplus := by
          intro h
          exact ((mem_Iminus d).mp hiM).2 ((ggpphi d).1 i j0 hij h ((mem_Iminus d).mp hiM).1)
        have hj0M : j0 ∈ d.Iminus := (mem_Iminus d).mpr ⟨hj0A, hj0P⟩
        have h2 := (ggpphi d).2.2.2.1 i j0 hiM hj0M hij
        have := sum_pair_le_of_pair hc cross hj0 hiN (c := d.rho r s) (by omega)
        rw [min_eq_right hneg.le]; exact this
      · have := sum_pair_le hc cross
        rw [min_eq_left (by omega)]; omega

end OrbitDatum

end AutomorphicPeriods.HCMultiplicityOne.GGP
