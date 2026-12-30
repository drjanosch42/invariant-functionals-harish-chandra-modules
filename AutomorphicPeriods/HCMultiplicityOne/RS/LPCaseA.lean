module

public import AutomorphicPeriods.HCMultiplicityOne.RS.LPTransport

/-!
# Theorem 8.10 of [MultOne]: case (A)

`φ = (S+1)H + φ'`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-! #### Coordinates of case (A) -/

lemma skipA_ne (m k q : ℕ) (hk : 1 ≤ k) (hk' : 2 * k ≤ m + 2) (hq : q < m + 1) :
    skipA m k q ≠ k ∧ skipA m k q ≠ m + 3 - k := by
  unfold skipA; split_ifs <;> omega

lemma skipA_surj (m k : ℕ) (hk : 1 ≤ k) (hk' : 2 * k ≤ m + 2) (x : ℕ) (hx : x < m + 3)
    (h1 : x ≠ k) (h2 : x ≠ m + 3 - k) : ∃ q : Fin (m + 1), x = skipA m k q := by
  by_cases h0 : x = 0
  · exact ⟨0, by simp [skipA, h0]⟩
  rcases lt_or_ge x k with h | h
  · exact ⟨⟨x, by omega⟩, by simp only [skipA]; rw [ite_eq_right h0, ite_eq_left h]⟩
  rcases le_or_gt x (m + 2 - k) with h' | h'
  · refine ⟨⟨x - 1, by omega⟩, ?_⟩
    simp only [skipA]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  · refine ⟨⟨x - 2, by omega⟩, ?_⟩
    simp only [skipA]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

lemma skipA_mono (m k q q' : ℕ) (h : q < q') :
    skipA m k q < skipA m k q' := by
  unfold skipA; split_ifs <;> omega

lemma skipA_zero_iff (m k q : ℕ) : skipA m k q = 0 ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    unfold skipA at h
    rw [ite_eq_right hq] at h
    split_ifs at h; omega
  · rintro rfl; simp [skipA]

/-- The matrix of `embedA`. -/
def IA (m k : ℕ) : Matrix (Fin (m + 2 + 1)) (Fin (m + 1)) ℂ :=
  fun x q => if (x : ℕ) = skipA m k q then 1 else 0

/-- Its adjoint, the restriction to the coordinates of `V'`. -/
def RA (m k : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 2 + 1)) ℂ := (IA m k)ᵀ

lemma IA_mulVec (m k : ℕ) (v : Vec m) : IA m k *ᵥ v = embedA m k v := by
  funext x
  simp only [Matrix.mulVec, dotProduct, IA, embedA, ite_mul, one_mul, zero_mul]

lemma RA_mulVec (m k : ℕ) (v : Vec (m + 2)) (q : Fin (m + 1)) :
    (RA m k *ᵥ v) q = v ⟨skipA m k q, skipA_lt m k q q.isLt⟩ := by
  simp only [Matrix.mulVec, dotProduct, RA, IA, Matrix.transpose_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single ⟨skipA m k q, skipA_lt m k q q.isLt⟩]
  · simp
  · intro b _ hb
    rw [ite_eq_right]
    exact fun h => hb (Fin.ext h)
  · simp

lemma RA_IA (m k : ℕ) : RA m k * IA m k = 1 := by
  refine mat_ext_mulVec _ _ fun v => ?_
  funext q
  rw [← Matrix.mulVec_mulVec, RA_mulVec, IA_mulVec, embedA_skip m k, Matrix.one_mulVec]

lemma hadjA (m k : ℕ) (hk' : 2 * k ≤ m + 2) (u : Vec m) (v : Vec (m + 2)) :
    form (m + 2) (IA m k *ᵥ u) v = form m u (RA m k *ᵥ v) := by
  rw [IA_mulVec, embedA_expand m k u, form_sum_left, form_eq m]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [form_smul_left, form_coord _ _ (skipA_lt m k q q.isLt), sig_skipA m k q hk' q.isLt,
    RA_mulVec]


lemma pair_single (n : ℕ) (c : Fin (rk n)) (v : ℤ) (x : Fin (n + 1)) :
    pair n (Pi.single c v) x = v * wt n x c := by
  unfold pair
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma RYI_apply (m k : ℕ) (Y : Mat (m + 2)) (q q' : Fin (m + 1)) :
    (RA m k * Y * IA m k) q q'
      = Y ⟨skipA m k q, skipA_lt m k q q.isLt⟩ ⟨skipA m k q', skipA_lt m k q' q'.isLt⟩ := by
  have h1 : ∀ x : Fin (m + 2 + 1), (Y * IA m k) x q' = Y x ⟨skipA m k q', skipA_lt m k q' q'.isLt⟩ := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨skipA m k q', skipA_lt m k q' q'.isLt⟩]
    · simp [IA]
    · intro b _ hb
      rw [IA, ite_eq_right (fun h => hb (Fin.ext h)), mul_zero]
    · simp
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single ⟨skipA m k q, skipA_lt m k q q.isLt⟩]
  · rw [h1]; simp [RA, IA]
  · intro b _ hb
    rw [RA, Matrix.transpose_apply, IA, ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]
  · simp

lemma IWR_entry (m k : ℕ) (W : Mat m) (x y : Fin (m + 2 + 1)) (h : (IA m k * W * RA m k) x y ≠ 0) :
    ∃ q q' : Fin (m + 1), (x : ℕ) = skipA m k q ∧ (y : ℕ) = skipA m k q' ∧ W q q' ≠ 0 := by
  obtain ⟨q, q', h1, h2, h3⟩ := entry_IYR (IA m k) (RA m k) W x y h
  refine ⟨q, q', ?_, ?_, h2⟩
  · by_contra hc; exact h1 (ite_eq_right hc)
  · by_contra hc; exact h3 (by simp only [RA, Matrix.transpose_apply, IA]; exact ite_eq_right hc)

lemma IWR_bx (m k : ℕ) (W : Mat m) (h : W ∈ bx m) :
    IA m k * W * RA m k ∈ bx (m + 2) := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun x y hxy => ?_⟩
  · by_contra hne
    obtain ⟨q, q', h1, h2, h3⟩ := IWR_entry m k W x 0 hne
    have : q' = 0 := Fin.ext ((skipA_zero_iff m k q').mp (by rw [← h2]; rfl))
    exact h3 (by rw [this]; exact (h.1 q).1)
  · by_contra hne
    obtain ⟨q, q', h1, h2, h3⟩ := IWR_entry m k W 0 x hne
    have : q = 0 := Fin.ext ((skipA_zero_iff m k q).mp (by rw [← h1]; rfl))
    exact h3 (by rw [this]; exact (h.1 q').2)
  · by_contra hne
    obtain ⟨q, q', h1, h2, h3⟩ := IWR_entry m k W x y hne
    have hq : q' < q := by
      by_contra hc
      rcases eq_or_lt_of_le (not_lt.mp hc) with e | e
      · subst e; rw [Fin.lt_def] at hxy; omega
      · have := skipA_mono m k q q' e; rw [Fin.lt_def] at hxy; omega
    exact h3 (h.2 q q' hq)

lemma e0A {m k : ℕ} (hh : skipA m k ((0 : Fin (m + 1)) : ℕ) < m + 2 + 1) :
    (⟨skipA m k ((0 : Fin (m + 1)) : ℕ), hh⟩ : Fin (m + 2 + 1)) = 0 := Fin.ext (by simp [skipA])

lemma RYI_bx (m k : ℕ) (Y : Mat (m + 2)) (h : Y ∈ bx (m + 2)) :
    RA m k * Y * IA m k ∈ bx m := by
  refine ⟨fun q => ⟨?_, ?_⟩, fun q q' hqq => ?_⟩ <;> rw [RYI_apply]
  · rw [e0A]; exact (h.1 _).1
  · rw [e0A]; exact (h.1 _).2
  · exact h.2 _ _ (by rw [Fin.lt_def]; exact skipA_mono m k _ _ hqq)

lemma RYI_ux (m k : ℕ) (Y : Mat (m + 2)) (h : Y ∈ ux (m + 2)) :
    RA m k * Y * IA m k ∈ ux m := by
  refine ⟨fun q => ⟨?_, ?_⟩, fun q q' hqq => ?_⟩ <;> rw [RYI_apply]
  · rw [e0A]; exact (h.1 _).1
  · rw [e0A]; exact (h.1 _).2
  · refine h.2 _ _ ?_
    rw [Fin.le_def]
    rcases eq_or_lt_of_le (Fin.le_def.mp hqq) with e | e
    · simp only; rw [show (q' : ℕ) = q from e]
    · exact (skipA_mono m k _ _ e).le

/-! #### The cocharacter of case (A) -/

section CaseA

variable {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool) (p' : Rep m)

/-- `χ`: the cocharacter `φ'` of `p'` transported to `T_L` (zero at `a`). -/
def extA (φ' : Fin (rk m) → ℤ) : Fin (rk (m + 2)) → ℤ := fun c =>
  if h : (c : ℕ) < a then φ' ⟨c, by have := c.isLt; have := a.isLt; simp only [rk] at *; omega⟩
  else if h' : (c : ℕ) = a then 0
  else φ' ⟨c - 1, by have := c.isLt; simp only [rk] at *; omega⟩

lemma extA_sA (φ' : Fin (rk m) → ℤ) (b : Fin (rk m)) : extA a φ' (sA m a b) = φ' b := by
  unfold extA sA
  simp only
  split_ifs with h1 h2 h3 <;> first | rfl | (congr 1; ext; simp; omega) | omega

lemma extA_aA (φ' : Fin (rk m) → ℤ) : extA a φ' (aA m a) = 0 := by
  unfold extA aA; simp

/-- `ψ = (S+1)H`. -/
def psiA (S : ℤ) : Fin (rk (m + 2)) → ℤ := Pi.single (aA m a) (if pos then S + 1 else -(S + 1))

lemma chi_two (n : ℕ) (φ : Fin (rk n) → ℤ) (x : Fin (n + 1)) :
    chi n (fun c => (Units.mk0 (2 : ℂ) two_ne_zero) ^ φ c) x
      = (Units.mk0 (2 : ℂ) two_ne_zero) ^ pair n φ x := by
  unfold chi pair
  simp only [← _root_.zpow_mul]
  exact (zpow_sum' _ _ _).symm

lemma pair_skipA (φ' : Fin (rk m) → ℤ) (χ : Fin (rk (m + 2)) → ℤ)
    (hχ : ∀ b, χ (sA m a b) = φ' b) (q : Fin (m + 1)) (x : Fin (m + 3))
    (hx : (x : ℕ) = skipA m (a + 1) q) : pair (m + 2) χ x = pair m φ' q := by
  have h := chi_skipA m a (fun c => (Units.mk0 (2 : ℂ) two_ne_zero) ^ χ c) q x hx
  have e : ((fun c => (Units.mk0 (2 : ℂ) two_ne_zero) ^ χ c) ∘ sA m a)
      = fun b => (Units.mk0 (2 : ℂ) two_ne_zero) ^ φ' b := by
    funext b; simp [hχ]
  rw [e, chi_two, chi_two] at h
  have h' := congrArg Units.val h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h'
  exact two_zpow_injective h'

end CaseA

section CaseAMain

variable {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool) (p' : Rep m)

lemma hkA : 1 ≤ (a : ℕ) + 1 := by omega
lemma hkA' : 2 * ((a : ℕ) + 1) ≤ m + 2 := by have := a.isLt; omega

/-- The coordinate of the first line `f_j`. -/
def c0A : Fin (m + 2 + 1) := ⟨fidx (m + 2) ((a : ℕ) + 1) pos, by
  have := a.isLt; unfold fidx; split_ifs <;> omega⟩

lemma c0A_val : ((c0A a pos : Fin (m + 2 + 1)) : ℕ) = (a : ℕ) + 1 ∨
    ((c0A a pos : Fin (m + 2 + 1)) : ℕ) = m + 3 - ((a : ℕ) + 1) := by
  simp only [c0A, fidx]; split_ifs <;> simp

lemma sig_c0A_val : ((sig (m + 2) (c0A a pos) : Fin (m + 2 + 1)) : ℕ)
    = m + 3 - ((c0A a pos : Fin (m + 2 + 1)) : ℕ) := by
  rw [sig_val _ _ (by rcases c0A_val a pos with h | h <;> omega)]

lemma flagVecs_A : flagVecs (Rep.A a pos p') =
    fvec (m + 2) ((a : ℕ) + 1) pos :: (flagVecs p').map (fun x => IA m ((a : ℕ) + 1) *ᵥ x) := by
  simp only [flagVecs, IA_mulVec]

lemma flag_A : (∀ k ≤ m + 1, ∃ ℓ ≤ m + 2 + 1,
      (∀ u ∈ fullFlag p' k, IA m ((a : ℕ) + 1) *ᵥ u ∈ fullFlag (Rep.A a pos p') ℓ) ∧
      (∀ u, IA m ((a : ℕ) + 1) *ᵥ u ∈ fullFlag (Rep.A a pos p') ℓ → u ∈ fullFlag p' k)) ∧
    (∀ k, 1 ≤ k → k ≤ m + 1 → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ m + 2 + 1 ∧
      (∀ u ∈ fullFlag p' k, IA m ((a : ℕ) + 1) *ᵥ u ∈ fullFlag (Rep.A a pos p') ℓ) ∧
      (∀ u, IA m ((a : ℕ) + 1) *ᵥ u ∈ fullFlag (Rep.A a pos p') (ℓ - 1) →
        u ∈ fullFlag p' (k - 1))) := by
  have hk := hkA a; have hk' := hkA' a
  refine flag_transport (IA m _) (RA m _) (hadjA m _ hk') (RA_IA m _) _ p'
    {fvec (m + 2) ((a : ℕ) + 1) pos} ?_ ?_ ?_ (by omega)
  · intro e he
    rw [Set.mem_singleton_iff.mp he]
    funext q
    rw [RA_mulVec, fvec_eq]
    simp only [coord, Pi.zero_apply]
    rw [ite_eq_right]
    have := skipA_ne m _ q hk hk' q.isLt
    simp only [fidx]; split_ifs <;> omega
  · intro e he u
    rw [Set.mem_singleton_iff.mp he, IA_mulVec]
    exact form_fvec_embedA m _ hk hk' pos u
  · rw [flagVecs_A]
    exact Interleave.junk _ rfl (interleave_map _ _ _)

lemma fullFlag_A_zero : fullFlag (Rep.A a pos p') 0 = ⊥ := by
  unfold fullFlag; simp

lemma fullFlag_A_one : fullFlag (Rep.A a pos p') 1 =
    Submodule.span ℂ {fvec (m + 2) ((a : ℕ) + 1) pos} := by
  unfold fullFlag
  rw [ite_eq_left (by simp only [dd]; omega), flagVecs_A]
  simp

lemma fullFlag_A_top (v : Vec (m + 2)) : v ∈ fullFlag (Rep.A a pos p') (m + 2 + 1) := by
  unfold fullFlag
  rw [ite_eq_right (by simp only [dd]; omega), mem_orth_span]
  simp

lemma mem_fullFlag_A_n (v : Vec (m + 2)) :
    v ∈ fullFlag (Rep.A a pos p') (m + 2) ↔ v (sig (m + 2) (c0A a pos)) = 0 := by
  unfold fullFlag
  rw [ite_eq_right (by simp only [dd]; omega), mem_orth_span, show m + 2 + 1 - (m + 2) = 1 by omega,
    flagVecs_A]
  simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_ofPred_eq, forall_eq]
  rw [fvec_eq, form_coord (m + 2) (fidx (m + 2) ((a : ℕ) + 1) pos) (c0A a pos).isLt]
  rfl

lemma up_A_colrow (X : Mat (m + 2)) (h : X ∈ up (Rep.A a pos p')) :
    (∀ x, X x (c0A a pos) = 0) ∧ (∀ y, X (sig (m + 2) (c0A a pos)) y = 0) := by
  constructor
  · intro x
    have h1 := h 1 le_rfl (by omega) (fvec (m + 2) ((a : ℕ) + 1) pos)
      (by rw [fullFlag_A_one]; exact Submodule.subset_span rfl)
    rw [Nat.sub_self, fullFlag_A_zero, Submodule.mem_bot] at h1
    have := congrFun h1 x
    rw [fvec_eq, show coord (m + 2) (fidx (m + 2) ((a : ℕ) + 1) pos) = Pi.single (c0A a pos) 1 by
      funext z; simp [coord, Pi.single_apply, Fin.ext_iff, c0A], Matrix.mulVec_single_one, Matrix.col_apply] at this
    exact this
  · intro y
    have h1 := h (m + 2 + 1) (by omega) le_rfl (Pi.single y 1) (fullFlag_A_top a pos p' _)
    rw [show m + 2 + 1 - 1 = m + 2 by omega, mem_fullFlag_A_n, Matrix.mulVec_single_one, Matrix.col_apply] at h1
    exact h1

lemma bp_A_colrow (X : Mat (m + 2)) (h : X ∈ bp (Rep.A a pos p')) :
    (∀ x, x ≠ c0A a pos → X x (c0A a pos) = 0) ∧
    (∀ y, y ≠ sig (m + 2) (c0A a pos) → X (sig (m + 2) (c0A a pos)) y = 0) := by
  have hf : fvec (m + 2) ((a : ℕ) + 1) pos = Pi.single (c0A a pos) 1 := by
    funext z; simp [fvec_eq, coord, Pi.single_apply, Fin.ext_iff, c0A]
  constructor
  · intro x hx
    have h1 := h 1 (by omega) (fvec (m + 2) ((a : ℕ) + 1) pos)
      (by rw [fullFlag_A_one]; exact Submodule.subset_span rfl)
    rw [fullFlag_A_one, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have := congrFun hc x
    rw [hf, Matrix.mulVec_single_one, Matrix.col_apply] at this
    rw [← this]
    simp [hx]
  · intro y hy
    have h1 := h (m + 2) (by omega) (Pi.single y 1) (by
      rw [mem_fullFlag_A_n]; simp [Ne.symm hy])
    rw [mem_fullFlag_A_n, Matrix.mulVec_single_one, Matrix.col_apply] at h1
    exact h1

end CaseAMain

end AutomorphicPeriods.HCMultiplicityOne.RS
