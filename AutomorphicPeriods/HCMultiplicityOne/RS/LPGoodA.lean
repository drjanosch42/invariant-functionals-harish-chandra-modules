module

public import AutomorphicPeriods.HCMultiplicityOne.RS.LPCaseA

/-!
# Theorem 8.10 of [MultOne]: case (A), assembly

`φ = (S+1)H + φ'`, `S = dim T_{C'}`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

section GoodA

variable {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool) (p' : Rep m)

lemma c0A_ne_sig : c0A a pos ≠ sig (m + 2) (c0A a pos) := by
  intro h
  have h1 := congrArg Fin.val h
  rw [sig_c0A_val] at h1
  have := a.isLt
  rcases c0A_val a pos with h2 | h2 <;> omega

lemma pair_psiA (S : ℤ) (x : Fin (m + 2 + 1)) :
    pair (m + 2) (psiA a pos S) x =
      if x = c0A a pos then S + 1 else if x = sig (m + 2) (c0A a pos) then -(S + 1) else 0 := by
  unfold psiA
  rw [pair_single]
  have ha := a.isLt
  have hx := x.isLt
  have hw1 : (x : ℕ) = (a : ℕ) + 1 → wt (m + 2) x (aA m a) = 1 := fun h => by
    unfold wt; split_ifs <;> simp only [aA] at * <;> omega
  have hw2 : (x : ℕ) = m + 2 - (a : ℕ) → wt (m + 2) x (aA m a) = -1 := fun h => by
    unfold wt; split_ifs <;> simp only [aA] at * <;> omega
  have hw3 : (x : ℕ) ≠ (a : ℕ) + 1 → (x : ℕ) ≠ m + 2 - (a : ℕ) → wt (m + 2) x (aA m a) = 0 :=
    fun h h' => by unfold wt; split_ifs <;> simp only [aA] at * <;> omega
  have hc : ((c0A a pos : Fin (m + 2 + 1)) : ℕ) = if pos then (a : ℕ) + 1 else m + 2 - (a : ℕ) := by
    simp only [c0A, fidx]; split_ifs <;> omega
  have hs := sig_c0A_val a pos
  rw [hc] at hs
  by_cases e1 : x = c0A a pos
  · rw [ite_eq_left e1]
    have e1' := congrArg Fin.val e1
    rw [hc] at e1'
    cases pos
    · rw [hw2 (by simpa using e1')]; simp
    · rw [hw1 (by simpa using e1')]; simp
  rw [ite_eq_right e1]
  have e1' : (x : ℕ) ≠ (c0A a pos : ℕ) := fun h => e1 (Fin.ext h)
  rw [hc] at e1'
  by_cases e2 : x = sig (m + 2) (c0A a pos)
  · rw [ite_eq_left e2]
    have e2' := congrArg Fin.val e2
    rw [hs] at e2'
    cases pos
    · simp only [Bool.false_eq_true, ite_false] at e2' ⊢
      rw [hw1 (by omega)]; simp
    · simp only [ite_true] at e2' ⊢
      rw [hw2 (by omega)]; simp
  rw [ite_eq_right e2]
  have e2' : (x : ℕ) ≠ (sig (m + 2) (c0A a pos) : ℕ) := fun h => e2 (Fin.ext h)
  rw [hs] at e2'
  cases pos <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e1' e2' <;>
    rw [hw3 (by omega) (by omega), mul_zero]

lemma psiA_diff_neg (S : ℤ) (hS : 0 ≤ S) (x y : Fin (m + 2 + 1))
    (h : pair (m + 2) (psiA a pos S) x - pair (m + 2) (psiA a pos S) y < 0) :
    (x = sig (m + 2) (c0A a pos) ∧ y ≠ sig (m + 2) (c0A a pos)) ∨
      (y = c0A a pos ∧ x ≠ c0A a pos) := by
  rw [pair_psiA, pair_psiA] at h
  split_ifs at h <;> omega

lemma psiA_nonneg_bp (S : ℤ) (hS : 0 ≤ S) (X : Mat (m + 2)) (hX : X ∈ bp (Rep.A a pos p'))
    (x y : Fin (m + 2 + 1)) (hne : X x y ≠ 0) :
    0 ≤ pair (m + 2) (psiA a pos S) x - pair (m + 2) (psiA a pos S) y := by
  by_contra hlt
  rcases psiA_diff_neg a pos S hS x y (by omega) with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
  · exact hne ((bp_A_colrow a pos p' X hX).2 y hy)
  · exact hne ((bp_A_colrow a pos p' X hX).1 x hx)

lemma psiA_nonneg_up (S : ℤ) (hS : 0 ≤ S) (X : Mat (m + 2)) (hX : X ∈ up (Rep.A a pos p'))
    (x y : Fin (m + 2 + 1)) (hne : X x y ≠ 0) :
    0 ≤ pair (m + 2) (psiA a pos S) x - pair (m + 2) (psiA a pos S) y := by
  by_contra hlt
  rcases psiA_diff_neg a pos S hS x y (by omega) with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hne ((up_A_colrow a pos p' X hX).2 y)
  · exact hne ((up_A_colrow a pos p' X hX).1 x)

/-- Coordinates other than those of `f_{±j}` are in the image of `skipA`. -/
lemma other_skipA (x : Fin (m + 2 + 1)) (h1 : x ≠ c0A a pos) (h2 : x ≠ sig (m + 2) (c0A a pos)) :
    ∃ q : Fin (m + 1), (x : ℕ) = skipA m ((a : ℕ) + 1) q := by
  have h1' : (x : ℕ) ≠ c0A a pos := fun e => h1 (Fin.ext e)
  have h2' : (x : ℕ) ≠ sig (m + 2) (c0A a pos) := fun e => h2 (Fin.ext e)
  rw [sig_c0A_val] at h2'
  have := a.isLt
  refine skipA_surj m _ (hkA a) (hkA' a) x x.isLt ?_ ?_ <;>
    rcases c0A_val a pos with h | h <;> omega

lemma skipA_ne_c0 (q : Fin (m + 1)) (x : Fin (m + 2 + 1)) (hx : (x : ℕ) = skipA m ((a : ℕ) + 1) q) :
    x ≠ c0A a pos ∧ x ≠ sig (m + 2) (c0A a pos) := by
  have h := skipA_ne m _ q (hkA a) (hkA' a) q.isLt
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := congrArg Fin.val e; rcases c0A_val a pos with h' | h' <;> omega
  · have := congrArg Fin.val e; rw [sig_c0A_val] at this
    rcases c0A_val a pos with h' | h' <;> omega

/-- `ψ`-weight `0`. -/
def W0A (S : ℤ) (Y : Mat (m + 2)) : Prop :=
  ∀ x y, Y x y ≠ 0 → pair (m + 2) (psiA a pos S) x - pair (m + 2) (psiA a pos S) y = 0

lemma W0A_entry (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2)) (hY : W0A a pos S Y) (x y : Fin (m + 2 + 1))
    (hne : Y x y ≠ 0) :
    (x = y ∧ (x = c0A a pos ∨ x = sig (m + 2) (c0A a pos))) ∨
      ∃ q q' : Fin (m + 1), (x : ℕ) = skipA m ((a : ℕ) + 1) q ∧ (y : ℕ) = skipA m ((a : ℕ) + 1) q' := by
  have h := hY x y hne
  rw [pair_psiA, pair_psiA] at h
  have hns := c0A_ne_sig a pos
  by_cases hx1 : x = c0A a pos
  · subst hx1
    rw [ite_eq_left rfl] at h
    split_ifs at h with h3 h4
    · exact Or.inl ⟨h3.symm, Or.inl rfl⟩
    · omega
    · omega
  by_cases hx2 : x = sig (m + 2) (c0A a pos)
  · rw [ite_eq_right hx1, ite_eq_left hx2] at h
    split_ifs at h with h3 h4
    · omega
    · exact Or.inl ⟨hx2.trans h4.symm, Or.inr hx2⟩
    · omega
  rw [ite_eq_right hx1, ite_eq_right hx2] at h
  split_ifs at h with h3 h4
  · omega
  · omega
  obtain ⟨q, hq⟩ := other_skipA a pos x hx1 hx2
  obtain ⟨q', hq'⟩ := other_skipA a pos y h3 h4
  exact Or.inr ⟨q, q', hq, hq'⟩

lemma YI_apply (Y : Mat (m + 2)) (x : Fin (m + 2 + 1)) (q' : Fin (m + 1)) :
    (Y * IA m ((a : ℕ) + 1)) x q'
      = Y x ⟨skipA m ((a : ℕ) + 1) q', skipA_lt m _ q' q'.isLt⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨skipA m ((a : ℕ) + 1) q', skipA_lt m _ q' q'.isLt⟩]
  · simp [IA]
  · intro b _ hb
    rw [IA, ite_eq_right (fun h => hb (Fin.ext h)), mul_zero]
  · simp

lemma W0A_comm (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2)) (hY : W0A a pos S Y) :
    Y * IA m ((a : ℕ) + 1) = IA m ((a : ℕ) + 1) * (RA m ((a : ℕ) + 1) * Y * IA m ((a : ℕ) + 1)) := by
  ext x q'
  rw [YI_apply]
  by_cases ho : x ≠ c0A a pos ∧ x ≠ sig (m + 2) (c0A a pos)
  · obtain ⟨q, hq⟩ := other_skipA a pos x ho.1 ho.2
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · rw [IA, ite_eq_left hq, one_mul, RYI_apply]
      congr 1
      exact Fin.ext hq
    · intro b _ hb
      rw [IA, ite_eq_right, zero_mul]
      intro e
      exact hb (Fin.ext (skipA_inj m _ q b (hq.symm.trans e)).symm)
    · simp
  · have hIA : ∀ q, IA m ((a : ℕ) + 1) x q = 0 := by
      intro q
      rw [IA, ite_eq_right]
      intro e
      exact ho (skipA_ne_c0 a pos q x e)
    rw [Matrix.mul_apply]
    simp only [hIA, zero_mul, Finset.sum_const_zero]
    by_contra hne
    rcases W0A_entry a pos S hS Y hY _ _ hne with ⟨e, -⟩ | ⟨q, q'', hq, -⟩
    · exact ho (skipA_ne_c0 a pos q' x (by rw [e]))
    · exact ho (skipA_ne_c0 a pos q x hq)

end GoodA

section GoodA2

variable {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool) (p' : Rep m)

lemma W0A_mulVec (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2)) (hY : W0A a pos S Y) (u : Vec m) :
    Y *ᵥ (IA m ((a : ℕ) + 1) *ᵥ u)
      = IA m ((a : ℕ) + 1) *ᵥ ((RA m ((a : ℕ) + 1) * Y * IA m ((a : ℕ) + 1)) *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, W0A_comm a pos S hS Y hY, ← Matrix.mulVec_mulVec]

lemma bL_embedA (W : Mat m) (h : W ∈ bL m) :
    IA m ((a : ℕ) + 1) * W * RA m ((a : ℕ) + 1) ∈ bL (m + 2) := by
  have hk := hkA a; have hk' := hkA' a
  have hb := IWR_bx m ((a : ℕ) + 1) W h.2
  refine ⟨⟨?_, hb.1⟩, hb⟩
  show adj _ _ = -_
  rw [adj_embed (IA m _) (RA m _) (hadjA m _ hk') W (-1)
    (by rw [show adj m W = -W from h.1.1, neg_one_smul]), neg_one_smul]

lemma psbx_embedA (W : Mat m) (h : W ∈ psmall m ∩ bx m) :
    IA m ((a : ℕ) + 1) * W * RA m ((a : ℕ) + 1) ∈ psmall (m + 2) ∩ bx (m + 2) := by
  have hk := hkA a; have hk' := hkA' a
  have hb := IWR_bx m ((a : ℕ) + 1) W h.2
  refine ⟨⟨?_, hb.1⟩, hb⟩
  show adj _ _ = _
  rw [adj_embed (IA m _) (RA m _) (hadjA m _ hk') W 1
    (by rw [show adj m W = W from h.1.1, one_smul]), one_smul]

lemma adjA_transfer (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2)) (hY : W0A a pos S Y) (ε : ℂ)
    (h : adj (m + 2) Y = ε • Y) :
    adj m (RA m ((a : ℕ) + 1) * Y * IA m ((a : ℕ) + 1))
      = ε • (RA m ((a : ℕ) + 1) * Y * IA m ((a : ℕ) + 1)) :=
  adj_transfer (IA m _) (RA m _) (hadjA m _ (hkA' a)) (RA_IA m _) Y
    (W0A_comm a pos S hS Y hY) ε h

lemma Nstar_A_zero (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2)) (hY : W0A a pos S Y)
    (h : Y ∈ Nstar (Rep.A a pos p')) :
    RA m ((a : ℕ) + 1) * Y * IA m ((a : ℕ) + 1) ∈ Nstar p' := by
  refine ⟨⟨up_transfer (IA m _) (Rep.A a pos p') p' (flag_A a pos p').2 Y _
    (W0A_mulVec a pos S hS Y hY) h.1.1, ?_⟩,
    trOrth_transfer (IA m _) (RA m _) Y _ _ (bL_embedA a) h.2⟩
  show adj _ _ = -_
  rw [adjA_transfer a pos S hS Y hY (-1) (by rw [show adj _ Y = -Y from h.1.2, neg_one_smul]),
    neg_one_smul]

lemma Zsp_A_zero (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2)) (hY : W0A a pos S Y)
    (h : Y ∈ Zsp (Rep.A a pos p')) :
    RA m ((a : ℕ) + 1) * Y * IA m ((a : ℕ) + 1) ∈ Zsp p' := by
  refine ⟨⟨up_transfer (IA m _) (Rep.A a pos p') p' (flag_A a pos p').2 Y _
    (W0A_mulVec a pos S hS Y hY) h.1.1, ?_⟩,
    trOrth_transfer (IA m _) (RA m _) Y _ _ (psbx_embedA a) h.2⟩
  show adj _ _ = _
  rw [adjA_transfer a pos S hS Y hY 1 (by rw [show adj _ Y = Y from h.1.2, one_smul]), one_smul]

lemma Rsp_A_zero (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2)) (hY : W0A a pos S Y)
    (h : Y ∈ Rsp (Rep.A a pos p')) :
    RA m ((a : ℕ) + 1) * Y * IA m ((a : ℕ) + 1) ∈ Rsp p' := by
  have hb := RYI_bx m ((a : ℕ) + 1) Y h.1.2
  refine ⟨⟨⟨?_, hb.1⟩, hb⟩, bp_transfer (IA m _) (Rep.A a pos p') p' (flag_A a pos p').1 Y _
    (W0A_mulVec a pos S hS Y hY) h.2⟩
  show adj _ _ = _
  rw [adjA_transfer a pos S hS Y hY 1 (by rw [show adj _ Y = Y from h.1.1.1, one_smul]),
    one_smul]

lemma uC_A_zero (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2)) (hY : W0A a pos S Y)
    (h : Y ∈ uC (Rep.A a pos p')) :
    RA m ((a : ℕ) + 1) * Y * IA m ((a : ℕ) + 1) ∈ uC p' := by
  have hb := RYI_ux m ((a : ℕ) + 1) Y h.1.2
  refine ⟨⟨⟨?_, hb.1⟩, hb⟩, bp_transfer (IA m _) (Rep.A a pos p') p' (flag_A a pos p').1 Y _
    (W0A_mulVec a pos S hS Y hY) h.2⟩
  show adj _ _ = -_
  rw [adjA_transfer a pos S hS Y hY (-1) (by rw [show adj _ Y = -Y from h.1.1.1, neg_one_smul]),
    neg_one_smul]

lemma phiA_sA (S : ℤ) (φ' : Fin (rk m) → ℤ) (b : Fin (rk m)) :
    (psiA a pos S + extA a φ') (sA m a b) = φ' b := by
  simp only [Pi.add_apply, psiA, extA_sA]
  rw [Pi.single_eq_of_ne (sA_ne m a b), zero_add]

lemma zero_part_A (S : ℤ) (hS : 0 ≤ S) (φ' : Fin (rk m) → ℤ) (c : ℤ)
    (Sp : Set (Mat (m + 2))) (Sp' : Set (Mat m))
    (hdiag : ∀ Y ∈ Sp, ∀ x, Y x x ≠ 0 → (x = c0A a pos ∨ x = sig (m + 2) (c0A a pos)) → c ≤ 0)
    (htr : ∀ Y ∈ Sp, W0A a pos S Y → RA m ((a : ℕ) + 1) * Y * IA m ((a : ℕ) + 1) ∈ Sp')
    (h' : PairsGE φ' Sp' c) :
    ∀ Y ∈ Sp, (∀ x y, Y x y ≠ 0 →
        pair (m + 2) (psiA a pos S) x - pair (m + 2) (psiA a pos S) y = 0) →
      ∀ x y, Y x y ≠ 0 → c ≤ pair (m + 2) (psiA a pos S + extA a φ') x
        - pair (m + 2) (psiA a pos S + extA a φ') y := by
  intro Y hY h0 x y hne
  rcases W0A_entry a pos S hS Y h0 x y hne with ⟨rfl, hxc⟩ | ⟨q, q', hq, hq'⟩
  · rw [sub_self]; exact hdiag Y hY x hne hxc
  · rw [pair_skipA a φ' _ (phiA_sA a pos S φ') q x hq,
      pair_skipA a φ' _ (phiA_sA a pos S φ') q' y hq']
    refine h' _ (htr Y hY h0) q q' ?_
    rw [RYI_apply]
    convert hne using 2 <;> exact Fin.ext (by simp [hq, hq'])

/-- **Case (A)** of Theorem 8.10 of [MultOne]: `φ = (S+1)H + φ'`. -/
theorem goodPhi_A (φ' : Fin (rk m) → ℤ) (h' : GoodPhi p' φ') :
    GoodPhi (Rep.A a pos p') (psiA a pos (Nat.card (TCcoords p')) + extA a φ') := by
  set S : ℕ := Nat.card (TCcoords p') with hSdef
  set ψ := psiA a pos (S : ℤ) with hψdef
  set χ := extA a φ' with hχdef
  have hS : (0 : ℤ) ≤ S := by positivity
  have hval_a : (ψ + χ) (aA m a) = if pos then (S : ℤ) + 1 else -((S : ℤ) + 1) := by
    simp only [hψdef, hχdef, Pi.add_apply, psiA, extA_aA, Pi.single_eq_same, add_zero]
  have hval_s : ∀ b, (ψ + χ) (sA m a b) = φ' b := phiA_sA a pos _ φ'
  have hsurj : ∀ c, c = aA m a ∨ ∃ b, sA m a b = c := fun c => by
    by_cases hc : c = aA m a
    · exact Or.inl hc
    · exact Or.inr (sA_surj m a c hc)
  have hsupp' : ∀ b, φ' b ≠ 0 ↔ b ∈ TCcoords p' := fun b => by
    rw [← h'.1]; rfl
  have hbij' := h'.2.1
  have hbd : ∀ b, -(S : ℤ) ≤ φ' b ∧ φ' b ≤ S := GoodPhi.bound h'
  -- support
  have hsupp : {c | (ψ + χ) c ≠ 0} = TCcoords (Rep.A a pos p') := by
    ext c
    simp only [Set.mem_ofPred_eq]
    rw [TC_A]
    rcases hsurj c with rfl | ⟨b, rfl⟩
    · rw [hval_a]
      simp only [true_or, iff_true]
      split_ifs <;> omega
    · rw [hval_s, hsupp']
      constructor
      · intro hb; exact Or.inr ⟨b, hb, rfl⟩
      · rintro (h | ⟨b', hb', e⟩)
        · exact absurd h (sA_ne m a b)
        · rwa [← sA_inj m a e]
  have habs_a : ((ψ + χ) (aA m a)).natAbs = S + 1 := by
    rw [hval_a]; split_ifs <;> omega
  -- bijection
  have hbij : Set.BijOn (fun c => ((ψ + χ) c).natAbs) (TCcoords (Rep.A a pos p'))
      (Set.Icc 1 (S + 1)) := by
    refine ⟨fun c hc => ?_, fun c hc c' hc' e => ?_, fun k hk => ?_⟩
    · rcases (TC_A a pos p' c).mp hc with rfl | ⟨b, hb, rfl⟩
      · simp only [habs_a, Set.mem_Icc]; omega
      · have := hbij'.mapsTo hb
        simp only [hval_s, Set.mem_Icc] at this ⊢
        omega
    · simp only at e
      rcases (TC_A a pos p' c).mp hc with rfl | ⟨b, hb, rfl⟩ <;>
        rcases (TC_A a pos p' c').mp hc' with rfl | ⟨b', hb', rfl⟩
      · rfl
      · have := (hbij'.mapsTo hb').2
        rw [habs_a, hval_s] at e; omega
      · have := (hbij'.mapsTo hb).2
        rw [habs_a, hval_s] at e; omega
      · rw [hval_s, hval_s] at e
        rw [hbij'.injOn hb hb' e]
    · simp only [Set.mem_Icc] at hk
      rcases eq_or_lt_of_le hk.2 with e | e
      · exact ⟨aA m a, (TC_A a pos p' _).mpr (Or.inl rfl), by simp only [habs_a, e]⟩
      · obtain ⟨b, hb, e'⟩ := hbij'.surjOn (show k ∈ Set.Icc 1 S from ⟨hk.1, by omega⟩)
        exact ⟨sA m a b, (TC_A a pos p' _).mpr (Or.inr ⟨b, hb, rfl⟩), by simp only [hval_s]; exact e'⟩
  have hcard : Nat.card (TCcoords (Rep.A a pos p')) = S + 1 := by
    rw [Nat.card_congr (hbij.equiv _), Nat.card_coe_set_eq, Set.ncard_Icc_nat]; omega
  -- the splitting cocharacter `ψ`
  have hψa : ∀ c, c ≠ aA m a → ψ c = 0 := fun c hc => by
    simp only [hψdef, psiA]; exact Pi.single_eq_of_ne hc _
  have hψstab : ∀ z : ℂˣ, Stabilizes (Rep.A a pos p') (cochar (m + 2) ψ z) :=
    stab_of_support _ ψ (fun c hc => hψa c (fun e => hc (by
      rw [e]; exact (TC_A a pos p' _).mpr (Or.inl rfl))))
  have hdis : ∀ c, ψ c = 0 ∨ χ c = 0 := fun c => by
    rcases hsurj c with rfl | ⟨b, rfl⟩
    · exact Or.inr (extA_aA a φ')
    · exact Or.inl (hψa _ (sA_ne m a b))
  have hχb : ∀ c, -(S : ℤ) ≤ χ c ∧ χ c ≤ S := fun c => by
    rcases hsurj c with rfl | ⟨b, rfl⟩
    · rw [hχdef, extA_aA]; omega
    · rw [hχdef, extA_sA]; exact hbd b
  have hψv : ∀ c, ψ c ≠ 0 → (S : ℤ) + 1 ≤ ψ c ∨ ψ c ≤ -((S : ℤ) + 1) := fun c hc => by
    by_cases e : c = aA m a
    · subst e
      simp only [hψdef, psiA, Pi.single_eq_same]
      split_ifs <;> omega
    · exact absurd (hψa c e) hc
  have hone : ∀ x y : Fin (m + 2 + 1), 1 ≤ pair (m + 2) ψ x - pair (m + 2) ψ y →
      1 ≤ pair (m + 2) (ψ + χ) x - pair (m + 2) (ψ + χ) y :=
    fun x y h => pair_combine ψ χ S hS hdis hχb hψv x y h
  refine ⟨hsupp, by rw [hcard]; exact hbij, ?_, ?_, ?_, ?_⟩
  · refine pairsGE_of_split _ ψ _ 1 (Nstar_comp _ ψ hψstab)
      (fun X hX => psiA_nonneg_up a pos p' S hS X hX.1.1) (fun X _ x y _ h => hone x y h)
      (zero_part_A a pos S hS φ' 1 _ _ (fun Y hY x hne hx => ?_)
        (fun Y hY h0 => Nstar_A_zero a pos p' S hS Y h0 hY) h'.2.2.1)
    exfalso
    rcases hx with rfl | rfl
    · exact hne ((up_A_colrow a pos p' Y hY.1.1).1 _)
    · exact hne ((up_A_colrow a pos p' Y hY.1.1).2 _)
  · refine pairsGE_of_split _ ψ _ 1 (Zsp_comp _ ψ hψstab)
      (fun X hX => psiA_nonneg_up a pos p' S hS X hX.1.1) (fun X _ x y _ h => hone x y h)
      (zero_part_A a pos S hS φ' 1 _ _ (fun Y hY x hne hx => ?_)
        (fun Y hY h0 => Zsp_A_zero a pos p' S hS Y h0 hY) h'.2.2.2.1)
    exfalso
    rcases hx with rfl | rfl
    · exact hne ((up_A_colrow a pos p' Y hY.1.1).1 _)
    · exact hne ((up_A_colrow a pos p' Y hY.1.1).2 _)
  · exact pairsGE_of_split _ ψ _ 0 (Rsp_comp _ ψ hψstab)
      (fun X hX => psiA_nonneg_bp a pos p' S hS X hX.2)
      (fun X _ x y _ h => le_trans zero_le_one (hone x y h))
      (zero_part_A a pos S hS φ' 0 _ _ (fun _ _ _ _ _ => le_rfl)
        (fun Y hY h0 => Rsp_A_zero a pos p' S hS Y h0 hY) h'.2.2.2.2.1)
  · exact pairsGE_of_split _ ψ _ 0 (uC_comp _ ψ hψstab)
      (fun X hX => psiA_nonneg_bp a pos p' S hS X hX.2)
      (fun X _ x y _ h => le_trans zero_le_one (hone x y h))
      (zero_part_A a pos S hS φ' 0 _ _ (fun _ _ _ _ _ => le_rfl)
        (fun Y hY h0 => uC_A_zero a pos p' S hS Y h0 hY) h'.2.2.2.2.2)

end GoodA2

end AutomorphicPeriods.HCMultiplicityOne.RS
