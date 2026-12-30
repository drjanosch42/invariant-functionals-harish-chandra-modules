module

public import AutomorphicPeriods.HCMultiplicityOne.RS.LPGoodA

/-!
# Theorem 8.10 of [MultOne]: case (B2)

`φ = φ_top + φ_mid`, `φ_top = ∑_{a<j}(S+j-a)e_a^∨`, including `j = 1`
(Lemma 8.9 of [MultOne], where `φ_top = 0`). Lean's `j` is `j_tex - 1`,
`jj = j + 1 = j_tex`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

section MatB

variable (m j : ℕ)

/-- The matrix of `embedB2` (`jj = j + 1`). -/
def IB : Matrix (Fin (m + 2 * (j + 1) + 1)) (Fin (m + 1)) ℂ := fun x q => cB m (j + 1) q x

/-- Its adjoint: `(Rv)₀ = v₀ - v_{-jj}`, `(Rv)_q = v_{jj+q}`. -/
def RB : Matrix (Fin (m + 1)) (Fin (m + 2 * (j + 1) + 1)) ℂ := fun q =>
  if (q : ℕ) = 0 then Pi.single 0 1 - Pi.single ⟨m + (j + 1) + 1, by omega⟩ 1
  else Pi.single ⟨j + 1 + q, by have := q.isLt; omega⟩ 1

lemma IB_mulVec (v : Vec m) : IB m j *ᵥ v = embedB2 m (j + 1) v := by
  rw [embedB2_expand]
  funext x
  simp [Matrix.mulVec, dotProduct, IB, Finset.sum_apply, mul_comm]

lemma RB_mulVec_zero (v : Vec (m + 2 * (j + 1))) :
    (RB m j *ᵥ v) 0 = v 0 - v ⟨m + (j + 1) + 1, by omega⟩ := by
  simp [Matrix.mulVec, RB, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

lemma RB_mulVec_pos (v : Vec (m + 2 * (j + 1))) (q : Fin (m + 1)) (hq : (q : ℕ) ≠ 0) :
    (RB m j *ᵥ v) q = v ⟨j + 1 + q, by have := q.isLt; omega⟩ := by
  simp [Matrix.mulVec, RB, hq, single_dotProduct]

lemma IB_ne (x : Fin (m + 2 * (j + 1) + 1)) (q : Fin (m + 1)) (h : IB m j x q ≠ 0) :
    ((q : ℕ) = 0 ∧ ((x : ℕ) = 0 ∨ (x : ℕ) = j + 1)) ∨ ((q : ℕ) ≠ 0 ∧ (x : ℕ) = j + 1 + q) := by
  unfold IB cB at h
  by_cases hq : (q : ℕ) = 0
  · rw [ite_eq_left hq] at h
    simp only [Pi.sub_apply, coord] at h
    left
    refine ⟨hq, ?_⟩
    by_contra hc
    push Not at hc
    apply h
    rw [ite_eq_right hc.1, ite_eq_right hc.2]
    simp
  · rw [ite_eq_right hq] at h
    simp only [coord] at h
    right
    refine ⟨hq, ?_⟩
    by_contra hc
    exact h (ite_eq_right hc)

lemma RB_ne (q : Fin (m + 1)) (y : Fin (m + 2 * (j + 1) + 1)) (h : RB m j q y ≠ 0) :
    ((q : ℕ) = 0 ∧ ((y : ℕ) = 0 ∨ (y : ℕ) = m + (j + 1) + 1)) ∨
      ((q : ℕ) ≠ 0 ∧ (y : ℕ) = j + 1 + q) := by
  simp only [RB] at h
  split_ifs at h with h0
  · left
    refine ⟨h0, ?_⟩
    by_contra hc
    push Not at hc
    apply h
    simp only [Pi.sub_apply]
    rw [Pi.single_eq_of_ne (fun e => hc.1 (by rw [e]; rfl)),
      Pi.single_eq_of_ne (fun e => hc.2 (by rw [e]))]
    simp
  · right
    refine ⟨h0, ?_⟩
    by_contra hc
    exact h (Pi.single_eq_of_ne (fun e => hc (by rw [e])) _)

lemma RB_IB : RB m j * IB m j = 1 := by
  refine mat_ext_mulVec _ _ fun v => ?_
  funext q
  rw [← Matrix.mulVec_mulVec, IB_mulVec, Matrix.one_mulVec]
  by_cases hq : (q : ℕ) = 0
  · have e : q = 0 := Fin.ext hq
    subst e
    rw [RB_mulVec_zero, embedB2_zero m _ (by omega) v _ rfl,
      embedB2_out m _ v _ (by simp) (by simp only; omega), sub_zero]
  · rw [RB_mulVec_pos m j _ q hq, embedB2_shift m _ (by omega) v _ q hq rfl]

lemma hadjB (u : Vec m) (v : Vec (m + 2 * (j + 1))) :
    form (m + 2 * (j + 1)) (IB m j *ᵥ u) v = form m u (RB m j *ᵥ v) := by
  rw [IB_mulVec, embedB2_expand, form_sum_left, form_eq m]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [form_smul_left]
  congr 1
  have hq := q.isLt
  unfold cB
  split_ifs with h
  · have e : q = 0 := Fin.ext h
    subst e
    have hs : sig m (0 : Fin (m + 1)) = 0 := by ext; simp [sig]
    have key : form (m + 2 * (j + 1)) (coord _ 0 - coord _ (j + 1)) v
        = form (m + 2 * (j + 1)) (coord _ 0) v - form (m + 2 * (j + 1)) (coord _ (j + 1)) v := by
      simp only [form, sub_dotProduct]
    rw [key, form_coord _ _ (by omega : 0 < m + 2 * (j + 1) + 1),
      form_coord _ _ (by omega : j + 1 < m + 2 * (j + 1) + 1), hs, RB_mulVec_zero]
    congr 2
    all_goals (ext; simp [sig]; try omega)
  · have hs : (sig m q : ℕ) ≠ 0 := sig_ne_zero m q h
    rw [form_coord _ _ (by omega : j + 1 + (q : ℕ) < m + 2 * (j + 1) + 1),
      RB_mulVec_pos m j _ _ hs]
    congr 1
    ext
    simp only [sig]
    split_ifs <;> omega

end MatB

section FlagB

variable {m j : ℕ} (ins : Fin j → ℕ × Bool)
  (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2) (pmid : Rep m)

/-- The vectors of the flag of `p` outside the image of `embedB2`: `w_jj` and the `f_{±c}`. -/
def JB (m j : ℕ) : Set (Vec (m + 2 * (j + 1))) :=
  {e | e = wvec (m + 2 * (j + 1)) (j + 1) ∨
    ∃ c pos, 1 ≤ c ∧ c < j + 1 ∧ e = fvec (m + 2 * (j + 1)) c pos}

lemma interleave_B2 :
    Interleave (JB m j) (fun x => IB m j *ᵥ x) (flagVecs pmid)
      (flagVecs (Rep.B2 j ins hins pmid)) := by
  simp only [flagVecs]
  refine Interleave.junk _ (Or.inl rfl) ?_
  have base : Interleave (JB m j) (fun x => IB m j *ᵥ x) (flagVecs pmid)
      ((flagVecs pmid).map (embedB2 m (j + 1))) := by
    have : (flagVecs pmid).map (embedB2 m (j + 1))
        = (flagVecs pmid).map (fun x => IB m j *ᵥ x) := by
      simp only [IB_mulVec]
    rw [this]; exact interleave_map _ _ _
  generalize List.finRange j = l
  induction l with
  | nil => exact base
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact interleave_insertIdx ih _
      (Or.inr ⟨(a : ℕ) + 1, (ins a).2, by omega, by have := a.isLt; omega, rfl⟩) _

omit ins hins pmid in
lemma JB_R (e : Vec (m + 2 * (j + 1))) (he : e ∈ JB m j) : RB m j *ᵥ e = 0 := by
  funext q
  have hq := q.isLt
  by_cases h0 : (q : ℕ) = 0
  · have e : q = 0 := Fin.ext h0
    subst e
    rw [RB_mulVec_zero]
    rcases he with rfl | ⟨c, pos, hc1, hc2, rfl⟩
    · have a1 : ¬ (m + (j + 1) + 1 = j + 1) := by omega
      have a2 : ¬ (m + (j + 1) + 1 = 0) := by omega
      have a3 : m + (j + 1) + 1 = m + 2 * (j + 1) + 1 - (j + 1) := by omega
      have a4 : ¬ (0 = j + 1) := by omega
      have a5 : ¬ (0 = m + 2 * (j + 1) + 1 - (j + 1)) := by omega
      simp only [wvec, fvec, e0, coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.val_zero, ite_true, Bool.false_eq_true, ite_false, a1, a2, a4, ← a3]
      norm_num
    · have a1 : ¬ (m + (j + 1) + 1 = c) := by omega
      have a2 : ¬ (m + (j + 1) + 1 = m + 2 * (j + 1) + 1 - c) := by omega
      have a4 : ¬ (0 = c) := by omega
      have a5 : ¬ (0 = m + 2 * (j + 1) + 1 - c) := by omega
      cases pos <;> simp [fvec, coord, a1, a2, a4, a5]
  · rw [RB_mulVec_pos m j _ q h0]
    rcases he with rfl | ⟨c, pos, hc1, hc2, rfl⟩
    · have a1 : ¬ (j + 1 + (q : ℕ) = j + 1) := by omega
      have a2 : ¬ (j + 1 + (q : ℕ) = 0) := by omega
      have a3 : ¬ (j + 1 + (q : ℕ) = m + 2 * (j + 1) + 1 - (j + 1)) := by omega
      have a3' : ¬ (j + 1 + (q : ℕ) = m + 2 * (j + 1) - j) := by omega
      have a4 : q ≠ 0 := fun e => h0 (by rw [e]; rfl)
      simp [wvec, fvec, e0, coord, a3', a4]
    · have a1 : ¬ (j + 1 + (q : ℕ) = c) := by omega
      have a2 : ¬ (j + 1 + (q : ℕ) = m + 2 * (j + 1) + 1 - c) := by omega
      cases pos <;> simp [fvec, coord, a1, a2]

omit ins hins pmid in
lemma JB_form (e : Vec (m + 2 * (j + 1))) (he : e ∈ JB m j) (u : Vec m) :
    form (m + 2 * (j + 1)) e (IB m j *ᵥ u) = 0 := by
  rw [IB_mulVec]
  rcases he with rfl | ⟨c, pos, hc1, hc2, rfl⟩
  · exact form_wvec_embedB2 m _ (by omega) u
  · exact form_fvec_embedB2 m _ c hc1 hc2 pos u

lemma flag_B2 : (∀ k ≤ m + 1, ∃ ℓ ≤ m + 2 * (j + 1) + 1,
      (∀ u ∈ fullFlag pmid k, IB m j *ᵥ u ∈ fullFlag (Rep.B2 j ins hins pmid) ℓ) ∧
      (∀ u, IB m j *ᵥ u ∈ fullFlag (Rep.B2 j ins hins pmid) ℓ → u ∈ fullFlag pmid k)) ∧
    (∀ k, 1 ≤ k → k ≤ m + 1 → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ m + 2 * (j + 1) + 1 ∧
      (∀ u ∈ fullFlag pmid k, IB m j *ᵥ u ∈ fullFlag (Rep.B2 j ins hins pmid) ℓ) ∧
      (∀ u, IB m j *ᵥ u ∈ fullFlag (Rep.B2 j ins hins pmid) (ℓ - 1) →
        u ∈ fullFlag pmid (k - 1))) :=
  flag_transport (IB m j) (RB m j) (hadjB m j) (RB_IB m j) _ pmid (JB m j) JB_R JB_form
    (interleave_B2 ins hins pmid) (by omega)

lemma fullFlag_B2_zero : fullFlag (Rep.B2 j ins hins pmid) 0 = ⊥ := by
  unfold fullFlag; simp

lemma fullFlag_B2_one : fullFlag (Rep.B2 j ins hins pmid) 1 =
    Submodule.span ℂ {wvec (m + 2 * (j + 1)) (j + 1)} := by
  unfold fullFlag
  rw [ite_eq_left (by simp only [dd]; omega)]
  simp [flagVecs]

end FlagB

section WeightB

variable {m j : ℕ}

/-- Coordinates of `V_top = ⟨f_{±a} : a < jj⟩`. -/
def TopB (m j : ℕ) (x : Fin (m + 2 * (j + 1) + 1)) : Prop :=
  (1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ j) ∨ m + 2 * (j + 1) + 1 - j ≤ (x : ℕ)

/-- `φ_top = ∑_{a<jj} (S + jj - a) e_a^∨` (0-based `c = a - 1`). -/
def phiTop (m j : ℕ) (S : ℤ) : Fin (rk (m + 2 * (j + 1))) → ℤ :=
  fun c => if (c : ℕ) < j then S + j - c else 0

/-- `φ_mid` transported to `T_L`. -/
def extB (m j : ℕ) (φ' : Fin (rk m) → ℤ) : Fin (rk (m + 2 * (j + 1))) → ℤ := fun c =>
  if h : j + 1 ≤ (c : ℕ) then
    φ' ⟨c - (j + 1), by have := c.isLt; simp only [rk] at *; omega⟩
  else 0

lemma extB_sB (φ' : Fin (rk m) → ℤ) (b : Fin (rk m)) : extB m j φ' (sB m j b) = φ' b := by
  unfold extB sB
  simp only
  rw [dite_eq_left (by omega)]
  congr 1; ext; simp

lemma pair_phiTop_pos (S : ℤ) (x : Fin (m + 2 * (j + 1) + 1)) (h1 : 1 ≤ (x : ℕ))
    (h2 : (x : ℕ) ≤ j) : pair _ (phiTop m j S) x = S + j + 1 - (x : ℕ) := by
  rw [pair_pos _ _ x ⟨(x : ℕ) - 1, by show _ < (m + 2 * (j + 1)) / 2; omega⟩
    (by show (x : ℕ) = (x : ℕ) - 1 + 1; omega)]
  simp only [phiTop]
  rw [ite_eq_left (by show (x : ℕ) - 1 < j; omega)]
  show S + j - (((x : ℕ) - 1 : ℕ) : ℤ) = _
  omega

lemma pair_phiTop_neg (S : ℤ) (x : Fin (m + 2 * (j + 1) + 1))
    (h : m + 2 * (j + 1) + 1 - j ≤ (x : ℕ)) :
    pair _ (phiTop m j S) x = ((m + 2 * (j + 1) : ℕ) : ℤ) - (x : ℕ) - S - j := by
  have hx := x.isLt
  rw [pair_neg _ _ x ⟨m + 2 * (j + 1) - (x : ℕ), by show _ < (m + 2 * (j + 1)) / 2; omega⟩
    (by show (x : ℕ) = m + 2 * (j + 1) - (m + 2 * (j + 1) - (x : ℕ)); omega)]
  simp only [phiTop]
  rw [ite_eq_left (by show m + 2 * (j + 1) - (x : ℕ) < j; omega)]
  show -(S + j - ((m + 2 * (j + 1) - (x : ℕ) : ℕ) : ℤ)) = _
  omega

lemma pair_phiTop_bot (S : ℤ) (x : Fin (m + 2 * (j + 1) + 1)) (h : ¬ TopB m j x) :
    pair _ (phiTop m j S) x = 0 := by
  unfold pair
  refine Finset.sum_eq_zero fun c _ => ?_
  unfold TopB at h
  have hc := c.isLt
  simp only [rk] at hc
  by_cases hcj : (c : ℕ) < j
  · have : wt (m + 2 * (j + 1)) x c = 0 := by
      unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this, mul_zero]
  · simp only [phiTop, ite_eq_right hcj, zero_mul]

lemma phiTop_val (S : ℤ) (x : Fin (m + 2 * (j + 1) + 1)) :
    (TopB m j x → S + 1 ≤ pair _ (phiTop m j S) x ∨ pair _ (phiTop m j S) x ≤ -(S + 1)) ∧
    (¬ TopB m j x → pair _ (phiTop m j S) x = 0) := by
  refine ⟨fun h => ?_, pair_phiTop_bot S x⟩
  have hx := x.isLt
  rcases h with h | h
  · rw [pair_phiTop_pos S x h.1 h.2]; left; omega
  · rw [pair_phiTop_neg S x h]; right; omega

/-- `φ_top`-weight `0`. -/
def W0B (m j : ℕ) (S : ℤ) (Y : Mat (m + 2 * (j + 1))) : Prop :=
  ∀ x y, Y x y ≠ 0 → pair _ (phiTop m j S) x - pair _ (phiTop m j S) y = 0

lemma W0B_entry (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2 * (j + 1))) (hY : W0B m j S Y)
    (x y : Fin (m + 2 * (j + 1) + 1)) (hne : Y x y ≠ 0) :
    (x = y ∧ TopB m j x) ∨ (¬ TopB m j x ∧ ¬ TopB m j y) := by
  have h := hY x y hne
  have hx := x.isLt
  have hy := y.isLt
  by_cases tx : TopB m j x <;> by_cases ty : TopB m j y
  · left
    refine ⟨Fin.ext ?_, tx⟩
    rcases tx with tx | tx <;> rcases ty with ty | ty
    · rw [pair_phiTop_pos S x tx.1 tx.2, pair_phiTop_pos S y ty.1 ty.2] at h; omega
    · rw [pair_phiTop_pos S x tx.1 tx.2, pair_phiTop_neg S y ty] at h; omega
    · rw [pair_phiTop_neg S x tx, pair_phiTop_pos S y ty.1 ty.2] at h; omega
    · rw [pair_phiTop_neg S x tx, pair_phiTop_neg S y ty] at h; omega
  · exfalso
    rw [pair_phiTop_bot S y ty] at h
    rcases (phiTop_val S x).1 tx with h' | h' <;> omega
  · exfalso
    rw [pair_phiTop_bot S x tx] at h
    rcases (phiTop_val S y).1 ty with h' | h' <;> omega
  · exact Or.inr ⟨tx, ty⟩

lemma pair_shiftB (φ' : Fin (rk m) → ℤ) (χ : Fin (rk (m + 2 * (j + 1))) → ℤ)
    (hχ : ∀ b, χ (sB m j b) = φ' b) (q : Fin (m + 1)) (hq0 : (q : ℕ) ≠ 0)
    (x : Fin (m + 2 * (j + 1) + 1)) (hx : (x : ℕ) = j + 1 + q) :
    pair _ χ x = pair m φ' q := by
  have h := chi_shift m j (fun c => (Units.mk0 (2 : ℂ) two_ne_zero) ^ χ c) q hq0 x hx
  have e : ((fun c => (Units.mk0 (2 : ℂ) two_ne_zero) ^ χ c) ∘ sB m j)
      = fun b => (Units.mk0 (2 : ℂ) two_ne_zero) ^ φ' b := by
    funext b; simp [hχ]
  rw [e, chi_two, chi_two] at h
  have h' := congrArg Units.val h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h'
  exact two_zpow_injective h'

lemma phiB_sB (S : ℤ) (φ' : Fin (rk m) → ℤ) (b : Fin (rk m)) :
    (phiTop m j S + extB m j φ') (sB m j b) = φ' b := by
  rw [Pi.add_apply, extB_sB]
  have : ¬ ((sB m j b : ℕ) < j) := by simp only [sB]; omega
  simp only [phiTop, this, ite_false, zero_add]

lemma phiB_j (S : ℤ) (φ' : Fin (rk m) → ℤ) (hj : j < rk (m + 2 * (j + 1))) :
    (phiTop m j S + extB m j φ') ⟨j, hj⟩ = 0 := by
  simp only [Pi.add_apply, phiTop, extB, lt_irrefl, ite_false]
  rw [dite_eq_right (by omega)]; rfl

lemma pair_IB (S : ℤ) (φ' : Fin (rk m) → ℤ) (x : Fin (m + 2 * (j + 1) + 1)) (q : Fin (m + 1))
    (h : IB m j x q ≠ 0) : pair _ (phiTop m j S + extB m j φ') x = pair m φ' q := by
  have hj : j < rk (m + 2 * (j + 1)) := by simp only [rk]; omega
  rcases IB_ne m j x q h with ⟨hq, hx | hx⟩ | ⟨hq, hx⟩
  · rw [show x = 0 from Fin.ext hx, show q = 0 from Fin.ext hq, pair_zero, pair_zero]
  · rw [pair_pos _ _ x ⟨j, hj⟩ hx, phiB_j S φ' hj, show q = 0 from Fin.ext hq, pair_zero]
  · exact pair_shiftB φ' _ (phiB_sB S φ') q hq x hx

lemma pair_RB (S : ℤ) (φ' : Fin (rk m) → ℤ) (q : Fin (m + 1)) (y : Fin (m + 2 * (j + 1) + 1))
    (h : RB m j q y ≠ 0) : pair _ (phiTop m j S + extB m j φ') y = pair m φ' q := by
  have hj : j < rk (m + 2 * (j + 1)) := by simp only [rk]; omega
  rcases RB_ne m j q y h with ⟨hq, hy | hy⟩ | ⟨hq, hy⟩
  · rw [show y = 0 from Fin.ext hy, show q = 0 from Fin.ext hq, pair_zero, pair_zero]
  · rw [pair_neg _ _ y ⟨j, hj⟩ (by simp only; omega), phiB_j S φ' hj,
      show q = 0 from Fin.ext hq, pair_zero, neg_zero]
  · exact pair_shiftB φ' _ (phiB_sB S φ') q hq y hy

end WeightB

section DecompB

variable {m j : ℕ}

lemma wvec_apply (x : Fin (m + 2 * (j + 1) + 1)) :
    wvec (m + 2 * (j + 1)) (j + 1) x = (if (x : ℕ) = j + 1 then -(1 / 2 : ℂ) else 0)
      + (if (x : ℕ) = 0 then 1 else 0) + (if (x : ℕ) = m + (j + 1) + 1 then 1 else 0) := by
  have e : m + 2 * (j + 1) + 1 - (j + 1) = m + (j + 1) + 1 := by omega
  simp only [wvec, fvec, e0, coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_true,
    Bool.false_eq_true, ite_false, mul_ite, mul_one, mul_zero, e]

lemma fvecT_apply (x : Fin (m + 2 * (j + 1) + 1)) :
    fvec (m + 2 * (j + 1)) (j + 1) true x = if (x : ℕ) = j + 1 then 1 else 0 := by
  simp [fvec, coord]

lemma IB_top (u : Vec m) (x : Fin (m + 2 * (j + 1) + 1)) (hx : TopB m j x) :
    (IB m j *ᵥ u) x = 0 := by
  rw [IB_mulVec]
  unfold TopB at hx
  exact embedB2_out m _ u x (by omega) (by omega)

/-- `v = I R v + v_{-jj} w + (v_{jj} + v₀ - ½ v_{-jj}) f_{jj}` for `v` with no `V_top`-part. -/
lemma decompB (v : Vec (m + 2 * (j + 1))) (hv : ∀ x, TopB m j x → v x = 0) :
    v = IB m j *ᵥ (RB m j *ᵥ v) + v ⟨m + (j + 1) + 1, by omega⟩ • wvec _ (j + 1)
      + (v ⟨j + 1, by omega⟩ + v 0 - (1 / 2 : ℂ) * v ⟨m + (j + 1) + 1, by omega⟩) •
        fvec _ (j + 1) true := by
  funext x
  have hxl := x.isLt
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wvec_apply, fvecT_apply, IB_mulVec]
  by_cases h0 : (x : ℕ) = 0
  · obtain rfl : x = 0 := Fin.ext h0
    rw [embedB2_zero _ _ (by omega) _ _ rfl, RB_mulVec_zero]
    simp only [Fin.val_zero, show ¬ (0 = j + 1) by omega, show ¬ (0 = m + (j + 1) + 1) by omega,
      ite_true, ite_false]
    ring
  by_cases hjj : (x : ℕ) = j + 1
  · rw [embedB2_jj _ _ (by omega) _ _ hjj, RB_mulVec_zero]
    simp only [hjj, show ¬ (j + 1 = 0) by omega, show ¬ (j + 1 = m + (j + 1) + 1) by omega,
      ite_true, ite_false]
    rw [show x = ⟨j + 1, by omega⟩ from Fin.ext hjj]
    ring
  by_cases hmid : j + 1 < (x : ℕ) ∧ (x : ℕ) ≤ m + (j + 1)
  · have hq : (x : ℕ) - (j + 1) < m + 1 := by omega
    rw [embedB2_shift _ _ (by omega) _ _ ⟨(x : ℕ) - (j + 1), hq⟩ (by simp only; omega)
      (by simp only; omega), RB_mulVec_pos _ _ _ _ (by simp only; omega)]
    simp only [hjj, h0, show ¬ ((x : ℕ) = m + (j + 1) + 1) by omega, ite_false]
    have : (⟨j + 1 + ((x : ℕ) - (j + 1)), by omega⟩ : Fin (m + 2 * (j + 1) + 1)) = x :=
      Fin.ext (by simp only; omega)
    rw [this]
    ring
  by_cases hm : (x : ℕ) = m + (j + 1) + 1
  · rw [embedB2_out _ _ _ _ (by omega) (by omega)]
    simp only [hm, show ¬ (m + (j + 1) + 1 = j + 1) by omega,
      show ¬ (m + (j + 1) + 1 = 0) by omega, ite_true, ite_false]
    rw [show x = ⟨m + (j + 1) + 1, by omega⟩ from Fin.ext hm]
    ring
  · rw [embedB2_out _ _ _ _ h0 (by omega), hv x (by unfold TopB; omega)]
    simp only [h0, hjj, hm, ite_false]
    ring

lemma form_f_right (v : Vec (m + 2 * (j + 1))) :
    form _ (fvec _ (j + 1) true) v = v ⟨m + (j + 1) + 1, by omega⟩ := by
  rw [fvec_eq, show fidx (m + 2 * (j + 1)) (j + 1) true = j + 1 from rfl,
    form_coord _ _ (show j + 1 < m + 2 * (j + 1) + 1 by omega)]
  congr 1
  ext
  simp only [sig]
  split_ifs <;> omega

lemma form_w_right (v : Vec (m + 2 * (j + 1))) :
    form _ (wvec _ (j + 1)) v = (-(1 / 2 : ℂ)) * v ⟨m + (j + 1) + 1, by omega⟩ + v 0
      + v ⟨j + 1, by omega⟩ := by
  rw [wvec_form _ _ (by omega) (by omega)]
  have e1 : sig (m + 2 * (j + 1)) ⟨j + 1, by omega⟩ = ⟨m + (j + 1) + 1, by omega⟩ := by
    ext; simp only [sig]; split_ifs <;> omega
  have e2 : sig (m + 2 * (j + 1)) ⟨0, by omega⟩ = 0 := by ext; simp [sig]
  have e3 : sig (m + 2 * (j + 1)) ⟨m + 2 * (j + 1) + 1 - (j + 1), by omega⟩ = ⟨j + 1, by omega⟩ := by
    ext; simp only [sig]; split_ifs <;> omega
  rw [e1, e2, e3]

/-- The conditions of Lemma 8.9 of [MultOne] for a `φ_top`-weight-`0` element: `X^† = εX`,
`X w = 0`, `X f_{jj} = 0`. -/
structure KillB (m j : ℕ) (S : ℤ) (Y : Mat (m + 2 * (j + 1))) : Prop where
  w0 : W0B m j S Y
  hadj : ∃ ε : ℂ, adj _ Y = ε • Y
  kw : Y *ᵥ wvec _ (j + 1) = 0
  kf : Y *ᵥ fvec _ (j + 1) true = 0

lemma KillB.orth {S : ℤ} {Y : Mat (m + 2 * (j + 1))} (h : KillB m j S Y) (e u : Vec _)
    (he : Y *ᵥ e = 0) : form _ e (Y *ᵥ u) = 0 := by
  obtain ⟨ε, hε⟩ := h.hadj
  rw [form_comm, form_adj, hε, Matrix.smul_mulVec, he, smul_zero]
  simp [form]

lemma KillB.top {S : ℤ} (hS : 0 ≤ S) {Y : Mat (m + 2 * (j + 1))} (h : KillB m j S Y)
    (u : Vec _) (hu : ∀ x, TopB m j x → u x = 0) (x : Fin _) (hx : TopB m j x) :
    (Y *ᵥ u) x = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hne : Y x y = 0
  · rw [hne, zero_mul]
  rcases W0B_entry S hS Y h.w0 x y hne with ⟨rfl, -⟩ | ⟨hx', -⟩
  · rw [hu x hx, mul_zero]
  · exact absurd hx hx'

lemma KillB.fix {S : ℤ} (hS : 0 ≤ S) {Y : Mat (m + 2 * (j + 1))} (h : KillB m j S Y)
    (u : Vec _) (hu : ∀ x, TopB m j x → u x = 0) :
    Y *ᵥ u = IB m j *ᵥ (RB m j *ᵥ (Y *ᵥ u)) := by
  have h1 := h.orth _ u h.kf
  have h2 := h.orth _ u h.kw
  rw [form_f_right] at h1
  rw [form_w_right, h1] at h2
  conv_lhs => rw [decompB (Y *ᵥ u) (h.top hS u hu)]
  rw [h1, zero_smul, add_zero, mul_zero, sub_zero,
    show (Y *ᵥ u) ⟨j + 1, by omega⟩ + (Y *ᵥ u) 0 = 0 by linear_combination h2, zero_smul,
    add_zero]

lemma KillB.comm {S : ℤ} (hS : 0 ≤ S) {Y : Mat (m + 2 * (j + 1))} (h : KillB m j S Y) :
    Y * IB m j = IB m j * (RB m j * Y * IB m j) := by
  refine mat_ext_mulVec _ _ fun u => ?_
  rw [← Matrix.mulVec_mulVec, h.fix hS _ (IB_top u), ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma KillB.entry {S : ℤ} (hS : 0 ≤ S) {Y : Mat (m + 2 * (j + 1))} (h : KillB m j S Y)
    (x y : Fin _) (hy : ¬ TopB m j y) :
    Y x y = (IB m j * (RB m j * Y * IB m j) * RB m j) x y := by
  have hu : ∀ z, TopB m j z → (Pi.single y 1 : Vec _) z = 0 := fun z hz =>
    Pi.single_eq_of_ne (fun e : z = y => hy (e ▸ hz)) _
  have hd := decompB _ hu
  have e1 : Y *ᵥ (Pi.single y 1) = Y *ᵥ (IB m j *ᵥ (RB m j *ᵥ Pi.single y 1)) := by
    conv_lhs => rw [hd]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h.kw, h.kf,
      smul_zero, smul_zero, add_zero, add_zero]
  have e2 := congrFun e1 x
  rw [h.fix hS _ (IB_top _)] at e2
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] at e2
  rw [e2, ← Matrix.mulVec_single_one (RB m j) y, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
    Matrix.col_apply]
  simp only [Matrix.mul_assoc]

end DecompB

section KillB

variable {m j : ℕ} (ins : Fin j → ℕ × Bool)
  (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2) (pmid : Rep m)

omit ins hins pmid in
lemma fvecT_single : fvec (m + 2 * (j + 1)) (j + 1) true = Pi.single ⟨j + 1, by omega⟩ 1 := by
  funext z; simp [fvec, coord, Pi.single_apply, Fin.ext_iff]

omit ins hins pmid in
lemma w_zero : wvec (m + 2 * (j + 1)) (j + 1) 0 = 1 := by
  rw [wvec_apply]; simp

omit ins hins pmid in
lemma vec_zero_of (v : Vec (m + 2 * (j + 1)))
    (hv : ∀ x : Fin _, (x : ℕ) ≠ 0 → (x : ℕ) ≠ j + 1 → v x = 0)
    (h0 : v 0 = 0 ∨ v ⟨j + 1, by omega⟩ = 0) (hw : form _ (wvec _ (j + 1)) v = 0) : v = 0 := by
  rw [form_w_right, hv ⟨m + (j + 1) + 1, by omega⟩ (by simp only; omega) (by simp only; omega)]
    at hw
  have h0' : v 0 = 0 ∧ v ⟨j + 1, by omega⟩ = 0 := by
    rcases h0 with h | h
    · refine ⟨h, ?_⟩; rw [h] at hw; linear_combination hw
    · refine ⟨?_, h⟩; rw [h] at hw; linear_combination hw
  funext x
  by_cases hx0 : (x : ℕ) = 0
  · rw [show x = 0 from Fin.ext hx0, h0'.1]; rfl
  by_cases hxj : (x : ℕ) = j + 1
  · rw [show x = ⟨j + 1, by omega⟩ from Fin.ext hxj, h0'.2]; rfl
  · exact hv x hx0 hxj

omit ins hins pmid in
lemma form_w_Y {Y : Mat (m + 2 * (j + 1))} (ε : ℂ) (hε : adj _ Y = ε • Y)
    (hw : Y *ᵥ wvec _ (j + 1) = 0) (u : Vec _) : form _ (wvec _ (j + 1)) (Y *ᵥ u) = 0 := by
  rw [form_comm, form_adj, hε, Matrix.smul_mulVec, hw, smul_zero]
  simp [form]

omit ins hins pmid in
lemma col_jj_top (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2 * (j + 1))) (hY : W0B m j S Y)
    (x : Fin _) (hx : TopB m j x) : Y x ⟨j + 1, by omega⟩ = 0 := by
  by_contra hne
  rcases W0B_entry S hS Y hY _ _ hne with ⟨e, -⟩ | ⟨h, -⟩
  · rw [e] at hx; unfold TopB at hx; simp only at hx; omega
  · exact h hx

-- binder kept: printed hypothesis
set_option linter.unusedVariables false in
/-- Lemma 8.9 of [MultOne], first part: elements of `N^*(p)`, `Z(p)` of `φ_top`-weight `0` kill
`w_jj`, `f_jj`. Not mapped: the first step of the printed proof, for `j + 1`
in place of `1`; the row of the lemma is `omitted`. -/
lemma killB_up (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2 * (j + 1))) (hY : W0B m j S Y)
    (hup : Y ∈ up (Rep.B2 j ins hins pmid)) (ε : ℂ) (hε : ε * ε = 1) (hadj : adj _ Y = ε • Y)
    (hcomp : ∀ x y : Fin _, (x : ℕ) ≠ 0 → (y : ℕ) ≠ 0 → y ≤ x → Y x y = 0) :
    KillB m j S Y := by
  have kw : Y *ᵥ wvec _ (j + 1) = 0 := by
    have h1 := hup 1 le_rfl (by omega) (wvec _ (j + 1))
      (by rw [fullFlag_B2_one]; exact Submodule.subset_span rfl)
    rwa [Nat.sub_self, fullFlag_B2_zero, Submodule.mem_bot] at h1
  refine ⟨hY, ⟨ε, hadj⟩, kw, ?_⟩
  refine vec_zero_of _ (fun x hx0 hxj => ?_) (Or.inr ?_) (form_w_Y ε hadj kw _)
  · rw [fvecT_single, Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hx : TopB m j x
    · exact col_jj_top S hS Y hY x hx
    · unfold TopB at hx
      exact hcomp _ _ hx0 (by simp only; omega) (by rw [Fin.le_def]; simp only; omega)
  · rw [fvecT_single, Matrix.mulVec_single_one, Matrix.col_apply]
    exact hcomp _ _ (by simp only; omega) (by simp only; omega) le_rfl

/-- Lemma 8.9 of [MultOne], second part: elements of `R(p)`, `𝔲_C(p)` of `φ_top`-weight `0` kill
`w_jj`, `f_jj`. -/
lemma killB_bp (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2 * (j + 1))) (hY : W0B m j S Y)
    (hbp : Y ∈ bp (Rep.B2 j ins hins pmid)) (hbx : Y ∈ bx _) (ε : ℂ)
    (hadj : adj _ Y = ε • Y) : KillB m j S Y := by
  have kw : Y *ᵥ wvec _ (j + 1) = 0 := by
    have h1 := hbp 1 (by omega) (wvec _ (j + 1))
      (by rw [fullFlag_B2_one]; exact Submodule.subset_span rfl)
    rw [fullFlag_B2_one, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have h0 := congrFun hc 0
    have hr : (Y *ᵥ wvec _ (j + 1)) 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, (hbx.1 _).2, zero_mul, Finset.sum_const_zero]
    rw [Pi.smul_apply, smul_eq_mul, w_zero, mul_one, hr] at h0
    rw [← hc, h0, zero_smul]
  refine ⟨hY, ⟨ε, hadj⟩, kw, ?_⟩
  refine vec_zero_of _ (fun x hx0 hxj => ?_) (Or.inl ?_) (form_w_Y ε hadj kw _)
  · rw [fvecT_single, Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hx : TopB m j x
    · exact col_jj_top S hS Y hY x hx
    · unfold TopB at hx
      exact hbx.2 _ _ (by rw [Fin.lt_def]; simp only; omega)
  · rw [fvecT_single, Matrix.mulVec_single_one, Matrix.col_apply]
    exact (hbx.1 _).2

/-! #### Transfer to `p_mid` -/

omit ins hins pmid in
lemma IWR_bxB (W : Mat m) (h : W ∈ bx m) : IB m j * W * RB m j ∈ bx (m + 2 * (j + 1)) := by
  have key : ∀ x y, (IB m j * W * RB m j) x y ≠ 0 →
      ∃ q q' : Fin (m + 1), (q : ℕ) ≠ 0 ∧ (q' : ℕ) ≠ 0 ∧ (x : ℕ) = j + 1 + q ∧
        (y : ℕ) = j + 1 + q' ∧ W q q' ≠ 0 := by
    intro x y hne
    obtain ⟨q, q', h1, h2, h3⟩ := entry_IYR (IB m j) (RB m j) W x y hne
    have hq : (q : ℕ) ≠ 0 := fun e => h2 (by rw [show q = 0 from Fin.ext e]; exact (h.1 q').2)
    have hq' : (q' : ℕ) ≠ 0 := fun e => h2 (by rw [show q' = 0 from Fin.ext e]; exact (h.1 q).1)
    rcases IB_ne m j x q h1 with ⟨e, -⟩ | ⟨-, hx⟩
    · exact absurd e hq
    rcases RB_ne m j q' y h3 with ⟨e, -⟩ | ⟨-, hy⟩
    · exact absurd e hq'
    exact ⟨q, q', hq, hq', hx, hy, h2⟩
  refine ⟨fun x => ⟨?_, ?_⟩, fun x y hxy => ?_⟩
  · by_contra hne
    obtain ⟨q, q', -, -, -, hy, -⟩ := key _ _ hne
    simp at hy; omega
  · by_contra hne
    obtain ⟨q, q', -, -, hx, -, -⟩ := key _ _ hne
    simp at hx; omega
  · by_contra hne
    obtain ⟨q, q', -, -, hx, hy, h2⟩ := key _ _ hne
    exact h2 (h.2 q q' (by rw [Fin.lt_def] at hxy ⊢; omega))

omit ins hins pmid in
lemma bL_embedB (W : Mat m) (h : W ∈ bL m) : IB m j * W * RB m j ∈ bL (m + 2 * (j + 1)) := by
  have hb := IWR_bxB (j := j) W h.2
  refine ⟨⟨?_, hb.1⟩, hb⟩
  show adj _ _ = -_
  rw [adj_embed (IB m j) (RB m j) (hadjB m j) W (-1)
    (by rw [show adj m W = -W from h.1.1, neg_one_smul]), neg_one_smul]

omit ins hins pmid in
lemma psbx_embedB (W : Mat m) (h : W ∈ psmall m ∩ bx m) :
    IB m j * W * RB m j ∈ psmall (m + 2 * (j + 1)) ∩ bx (m + 2 * (j + 1)) := by
  have hb := IWR_bxB (j := j) W h.2
  refine ⟨⟨?_, hb.1⟩, hb⟩
  show adj _ _ = _
  rw [adj_embed (IB m j) (RB m j) (hadjB m j) W 1
    (by rw [show adj m W = W from h.1.1, one_smul]), one_smul]

omit ins hins pmid in
lemma KillB.mulVec {S : ℤ} (hS : 0 ≤ S) {Y : Mat (m + 2 * (j + 1))} (h : KillB m j S Y)
    (u : Vec m) : Y *ᵥ (IB m j *ᵥ u) = IB m j *ᵥ ((RB m j * Y * IB m j) *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, h.comm hS, ← Matrix.mulVec_mulVec]

omit ins hins pmid in
lemma KillB.adjT {S : ℤ} (hS : 0 ≤ S) {Y : Mat (m + 2 * (j + 1))} (h : KillB m j S Y) (ε : ℂ)
    (hε : adj _ Y = ε • Y) : adj m (RB m j * Y * IB m j) = ε • (RB m j * Y * IB m j) :=
  adj_transfer (IB m j) (RB m j) (hadjB m j) (RB_IB m j) Y (h.comm hS) ε hε

omit ins hins pmid in
lemma RYIB_apply (Y : Mat (m + 2 * (j + 1))) (q q' : Fin (m + 1)) :
    (RB m j * Y * IB m j) q q' = (RB m j *ᵥ (Y *ᵥ cB m (j + 1) q')) q := by
  rw [← Matrix.col_apply (RB m j * Y * IB m j) q' q, ← Matrix.mulVec_single_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

omit ins hins pmid in
lemma RYIB_pos (Y : Mat (m + 2 * (j + 1))) (q q' : Fin (m + 1)) (hq : (q : ℕ) ≠ 0)
    (hq' : (q' : ℕ) ≠ 0) :
    (RB m j * Y * IB m j) q q' =
      Y ⟨j + 1 + q, by have := q.isLt; omega⟩ ⟨j + 1 + q', by have := q'.isLt; omega⟩ := by
  rw [RYIB_apply, RB_mulVec_pos m j _ q hq]
  have : cB m (j + 1) q' = Pi.single ⟨j + 1 + q', by have := q'.isLt; omega⟩ 1 := by
    funext z; simp [cB, hq', coord, Pi.single_apply, Fin.ext_iff]
  rw [this, Matrix.mulVec_single_one, Matrix.col_apply]

omit ins hins pmid in
/-- The transferred element lies in `𝔤𝔩(V_n^{mid})` (case of `R(p)`, `𝔲_C(p)`). -/
lemma KillB.mid_glVn {S : ℤ} {Y : Mat (m + 2 * (j + 1))} (h : KillB m j S Y)
    (hgl : Y ∈ glVn _) : RB m j * Y * IB m j ∈ glVn m := by
  intro q
  constructor
  · rw [RYIB_apply]
    have hc0 : Y *ᵥ coord _ 0 = 0 := by
      funext z
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [coord]
      split_ifs with hy
      · rw [show y = 0 from Fin.ext hy, (hgl z).1, zero_mul]
      · rw [mul_zero]
    have e : cB m (j + 1) 0 = coord _ 0 - coord _ (j + 1) := ite_eq_left rfl
    have : Y *ᵥ cB m (j + 1) 0 = 0 := by
      rw [e, Matrix.mulVec_sub, hc0, show coord (m + 2 * (j + 1)) (j + 1)
        = fvec _ (j + 1) true from rfl, h.kf, sub_zero]
    rw [Fin.val_zero, this, Matrix.mulVec_zero]; rfl
  · rw [RYIB_apply, RB_mulVec_zero]
    have h1 := h.orth _ (cB m (j + 1) q) h.kf
    rw [form_f_right] at h1
    rw [h1, sub_zero]
    simp only [Matrix.mulVec, dotProduct, (hgl _).2, zero_mul, Finset.sum_const_zero]

end KillB

/-! #### Compression (Lemma 8.7 of [MultOne]) for `N^*`, `Z` -/

lemma Nstar_lower {n : ℕ} {p : Rep n} (X : Mat n) (hX : X ∈ Nstar p) (x y : Fin (n + 1))
    (hx : (x : ℕ) ≠ 0) (hy : (y : ℕ) ≠ 0) (hyx : y ≤ x) : X x y = 0 := by
  have hadj : adj n X = (-1 : ℂ) • X := by rw [neg_one_smul]; exact hX.1.2
  refine compression_zero n X (-1) (by ring) hadj (bL n) hX.2 (fun W hW hWa => ?_) x y hx hy hyx
  refine ⟨⟨?_, hW.1⟩, hW⟩
  show adj n W = -W
  rw [hWa, neg_one_smul]

lemma Zsp_lower {n : ℕ} {p : Rep n} (X : Mat n) (hX : X ∈ Zsp p) (x y : Fin (n + 1))
    (hx : (x : ℕ) ≠ 0) (hy : (y : ℕ) ≠ 0) (hyx : y ≤ x) : X x y = 0 := by
  have hadj : adj n X = (1 : ℂ) • X := by rw [one_smul]; exact hX.1.2
  refine compression_zero n X 1 (by ring) hadj (psmall n ∩ bx n) hX.2 (fun W hW hWa => ?_)
    x y hx hy hyx
  refine ⟨⟨?_, hW.1⟩, hW⟩
  show adj n W = W
  rw [hWa, one_smul]

section SpacesB

variable {m j : ℕ} (ins : Fin j → ℕ × Bool)
  (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2) (pmid : Rep m)

lemma Nstar_B_zero (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2 * (j + 1))) (hY : W0B m j S Y)
    (h : Y ∈ Nstar (Rep.B2 j ins hins pmid)) : RB m j * Y * IB m j ∈ Nstar pmid := by
  have K := killB_up ins hins pmid S hS Y hY h.1.1 (-1) (by ring)
    (by rw [neg_one_smul]; exact h.1.2) (Nstar_lower Y h)
  refine ⟨⟨up_transfer (IB m j) (Rep.B2 j ins hins pmid) pmid (flag_B2 ins hins pmid).2 Y _
    (K.mulVec hS) h.1.1, ?_⟩, trOrth_transfer (IB m j) (RB m j) Y _ _ bL_embedB h.2⟩
  show adj _ _ = -_
  rw [K.adjT hS (-1) (by rw [show adj _ Y = -Y from h.1.2, neg_one_smul]), neg_one_smul]

lemma Zsp_B_zero (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2 * (j + 1))) (hY : W0B m j S Y)
    (h : Y ∈ Zsp (Rep.B2 j ins hins pmid)) : RB m j * Y * IB m j ∈ Zsp pmid := by
  have K := killB_up ins hins pmid S hS Y hY h.1.1 1 (by ring)
    (by rw [one_smul]; exact h.1.2) (Zsp_lower Y h)
  refine ⟨⟨up_transfer (IB m j) (Rep.B2 j ins hins pmid) pmid (flag_B2 ins hins pmid).2 Y _
    (K.mulVec hS) h.1.1, ?_⟩, trOrth_transfer (IB m j) (RB m j) Y _ _ psbx_embedB h.2⟩
  show adj _ _ = _
  rw [K.adjT hS 1 (by rw [show adj _ Y = Y from h.1.2, one_smul]), one_smul]

lemma Rsp_B_zero (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2 * (j + 1))) (hY : W0B m j S Y)
    (h : Y ∈ Rsp (Rep.B2 j ins hins pmid)) : RB m j * Y * IB m j ∈ Rsp pmid := by
  have K := killB_bp ins hins pmid S hS Y hY h.2 h.1.2 1 (by rw [one_smul]; exact h.1.1.1)
  have hgl := K.mid_glVn h.1.1.2
  refine ⟨⟨⟨?_, hgl⟩, hgl, fun q q' hqq => ?_⟩, bp_transfer (IB m j) (Rep.B2 j ins hins pmid)
    pmid (flag_B2 ins hins pmid).1 Y _ (K.mulVec hS) h.2⟩
  · show adj _ _ = _
    rw [K.adjT hS 1 (by rw [show adj _ Y = Y from h.1.1.1, one_smul]), one_smul]
  · by_cases hq' : (q' : ℕ) = 0
    · rw [show q' = 0 from Fin.ext hq']; exact (hgl q).1
    · rw [RYIB_pos Y q q' (by rw [Fin.lt_def] at hqq; omega) hq']
      exact h.1.2.2 _ _ (by rw [Fin.lt_def] at hqq ⊢; simp only; omega)

lemma uC_B_zero (S : ℤ) (hS : 0 ≤ S) (Y : Mat (m + 2 * (j + 1))) (hY : W0B m j S Y)
    (h : Y ∈ uC (Rep.B2 j ins hins pmid)) : RB m j * Y * IB m j ∈ uC pmid := by
  have hbx : Y ∈ bx _ := ⟨h.1.2.1, fun x y hxy => h.1.2.2 x y hxy.le⟩
  have K := killB_bp ins hins pmid S hS Y hY h.2 hbx (-1)
    (by rw [neg_one_smul]; exact h.1.1.1)
  have hgl := K.mid_glVn h.1.1.2
  refine ⟨⟨⟨?_, hgl⟩, hgl, fun q q' hqq => ?_⟩, bp_transfer (IB m j) (Rep.B2 j ins hins pmid)
    pmid (flag_B2 ins hins pmid).1 Y _ (K.mulVec hS) h.2⟩
  · show adj _ _ = -_
    rw [K.adjT hS (-1) (by rw [show adj _ Y = -Y from h.1.1.1, neg_one_smul]), neg_one_smul]
  · by_cases hq' : (q' : ℕ) = 0
    · rw [show q' = 0 from Fin.ext hq']; exact (hgl q).1
    · rw [RYIB_pos Y q q' (by rw [Fin.le_def] at hqq; omega) hq']
      exact h.1.2.2 _ _ (by rw [Fin.le_def] at hqq ⊢; simp only; omega)

omit ins hins pmid in
lemma zero_part_B (S : ℤ) (hS : 0 ≤ S) (φ' : Fin (rk m) → ℤ) (c : ℤ)
    (Sp : Set (Mat (m + 2 * (j + 1)))) (Sp' : Set (Mat m))
    (hdiag : ∀ Y ∈ Sp, ∀ x, Y x x ≠ 0 → TopB m j x → c ≤ 0)
    (hK : ∀ Y ∈ Sp, W0B m j S Y → KillB m j S Y)
    (htr : ∀ Y ∈ Sp, W0B m j S Y → RB m j * Y * IB m j ∈ Sp')
    (h' : PairsGE φ' Sp' c) :
    ∀ Y ∈ Sp, (∀ x y, Y x y ≠ 0 → pair _ (phiTop m j S) x - pair _ (phiTop m j S) y = 0) →
      ∀ x y, Y x y ≠ 0 → c ≤ pair _ (phiTop m j S + extB m j φ') x
        - pair _ (phiTop m j S + extB m j φ') y := by
  intro Y hY h0 x y hne
  rcases W0B_entry S hS Y h0 x y hne with ⟨rfl, hx⟩ | ⟨-, hy⟩
  · rw [sub_self]; exact hdiag Y hY x hne hx
  · rw [(hK Y hY h0).entry hS x y hy] at hne
    obtain ⟨q, q', h1, h2, h3⟩ := entry_IYR (IB m j) (RB m j) _ x y hne
    rw [pair_IB S φ' x q h1, pair_RB S φ' q' y h3]
    exact h' _ (htr Y hY h0) q q' h2

end SpacesB

section GoodB2

variable {m j : ℕ} (ins : Fin j → ℕ × Bool)
  (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2) (pmid : Rep m)

omit ins hins pmid in
lemma pair_phiTop_cases (S : ℤ) (x : Fin (m + 2 * (j + 1) + 1)) :
    (1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ j ∧ pair _ (phiTop m j S) x = S + j + 1 - (x : ℕ)) ∨
    (m + 2 * (j + 1) + 1 - j ≤ (x : ℕ) ∧
      pair _ (phiTop m j S) x = ((m + 2 * (j + 1) : ℕ) : ℤ) - (x : ℕ) - S - j) ∨
    ((x : ℕ) = 0 ∨ (j + 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ m + (j + 1) + 1)) ∧
      pair _ (phiTop m j S) x = 0 := by
  have hx := x.isLt
  by_cases h1 : 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ j
  · exact Or.inl ⟨h1.1, h1.2, pair_phiTop_pos S x h1.1 h1.2⟩
  by_cases h2 : m + 2 * (j + 1) + 1 - j ≤ (x : ℕ)
  · exact Or.inr (Or.inl ⟨h2, pair_phiTop_neg S x h2⟩)
  refine Or.inr (Or.inr ⟨by omega, pair_phiTop_bot S x ?_⟩)
  unfold TopB; omega

/-- **Case (B2)** of Theorem 8.10 of [MultOne], with Lemma 8.9 of [MultOne] for `j_tex = 1`). -/
theorem goodPhi_B2 (φ' : Fin (rk m) → ℤ) (h' : GoodPhi pmid φ') :
    GoodPhi (Rep.B2 j ins hins pmid) (phiTop m j (Nat.card (TCcoords pmid)) + extB m j φ') := by
  set S : ℕ := Nat.card (TCcoords pmid) with hSdef
  set ψ := phiTop m j (S : ℤ) with hψdef
  set χ := extB m j φ' with hχdef
  have hS : (0 : ℤ) ≤ S := by positivity
  have hrk : rk (m + 2 * (j + 1)) = m / 2 + (j + 1) := by simp only [rk]; omega
  have hval_lt : ∀ c : Fin (rk (m + 2 * (j + 1))), (c : ℕ) < j → (ψ + χ) c = S + j - c := by
    intro c hc
    simp only [hψdef, hχdef, Pi.add_apply, phiTop, extB, ite_eq_left hc]
    rw [dite_eq_right (by omega), add_zero]
  have hval_s : ∀ b, (ψ + χ) (sB m j b) = φ' b := phiB_sB _ φ'
  have hjr : j < rk (m + 2 * (j + 1)) := by omega
  have hval_j : (ψ + χ) ⟨j, hjr⟩ = 0 := phiB_j _ φ' hjr
  have hsurj : ∀ c : Fin (rk (m + 2 * (j + 1))), (c : ℕ) < j ∨ c = ⟨j, hjr⟩ ∨ ∃ b, sB m j b = c := by
    intro c
    rcases lt_trichotomy (c : ℕ) j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Fin.ext h))
    · have := c.isLt
      refine Or.inr (Or.inr ⟨⟨(c : ℕ) - (j + 1), by simp only [rk] at this ⊢; omega⟩, Fin.ext ?_⟩)
      simp only [sB]; omega
  have hsupp' : ∀ b, φ' b ≠ 0 ↔ b ∈ TCcoords pmid := fun b => by rw [← h'.1]; rfl
  have hbij' := h'.2.1
  have hbd : ∀ b, -(S : ℤ) ≤ φ' b ∧ φ' b ≤ S := GoodPhi.bound h'
  have hsB : ∀ b, ¬ ((sB m j b : ℕ) < j) := fun b => by simp only [sB]; omega
  have hsBj : ∀ b, sB m j b ≠ ⟨j, hjr⟩ := fun b e => by
    have := congrArg Fin.val e; simp only [sB] at this; omega
  -- support
  have hsupp : {c | (ψ + χ) c ≠ 0} = TCcoords (Rep.B2 j ins hins pmid) := by
    ext c
    simp only [Set.mem_ofPred_eq]
    rw [TC_B2]
    rcases hsurj c with h | rfl | ⟨b, rfl⟩
    · rw [hval_lt c h]; simp only [h, true_or, iff_true]; omega
    · rw [hval_j]
      simp only [ne_eq, not_true_eq_false, lt_irrefl, false_or, false_iff, not_exists, not_and]
      intro b _ e; exact hsBj b e
    · rw [hval_s, hsupp']
      constructor
      · intro hb; exact Or.inr ⟨b, hb, rfl⟩
      · rintro (h | ⟨b', hb', e⟩)
        · exact absurd h (hsB b)
        · rwa [← sB_inj m j e]
  -- bijection
  have hbij : Set.BijOn (fun c => ((ψ + χ) c).natAbs) (TCcoords (Rep.B2 j ins hins pmid))
      (Set.Icc 1 (S + j)) := by
    refine ⟨fun c hc => ?_, fun c hc c' hc' e => ?_, fun k hk => ?_⟩
    · rcases (TC_B2 ins hins pmid c).mp hc with h | ⟨b, hb, rfl⟩
      · simp only [hval_lt c h, Set.mem_Icc]; omega
      · have := hbij'.mapsTo hb
        simp only [hval_s, Set.mem_Icc] at this ⊢
        omega
    · simp only at e
      rcases (TC_B2 ins hins pmid c).mp hc with h | ⟨b, hb, rfl⟩ <;>
        rcases (TC_B2 ins hins pmid c').mp hc' with h' | ⟨b', hb', rfl⟩
      · rw [hval_lt c h, hval_lt c' h'] at e; exact Fin.ext (by omega)
      · have := (hbij'.mapsTo hb').2
        rw [hval_lt c h, hval_s] at e; omega
      · have := (hbij'.mapsTo hb).2
        rw [hval_lt c' h', hval_s] at e; omega
      · rw [hval_s, hval_s] at e
        rw [hbij'.injOn hb hb' e]
    · simp only [Set.mem_Icc] at hk
      by_cases hkS : S < k
      · refine ⟨⟨S + j - k, by omega⟩, (TC_B2 ins hins pmid _).mpr (Or.inl (by simp only; omega)),
          ?_⟩
        simp only
        rw [hval_lt _ (by simp only; omega)]
        simp only
        omega
      · obtain ⟨b, hb, e'⟩ := hbij'.surjOn (show k ∈ Set.Icc 1 S from ⟨hk.1, by omega⟩)
        exact ⟨sB m j b, (TC_B2 ins hins pmid _).mpr (Or.inr ⟨b, hb, rfl⟩),
          by simp only [hval_s]; exact e'⟩
  have hcard : Nat.card (TCcoords (Rep.B2 j ins hins pmid)) = S + j := by
    rw [Nat.card_congr (hbij.equiv _), Nat.card_coe_set_eq, Set.ncard_Icc_nat]; omega
  -- `ψ = φ_top`
  have hψ0 : ∀ c : Fin (rk (m + 2 * (j + 1))), ¬ ((c : ℕ) < j) → ψ c = 0 := fun c hc => by
    simp only [hψdef, phiTop, ite_eq_right hc]
  have hψstab : ∀ z : ℂˣ, Stabilizes (Rep.B2 j ins hins pmid) (cochar _ ψ z) :=
    stab_of_support _ ψ (fun c hc => hψ0 c (fun h => hc ((TC_B2 ins hins pmid c).mpr (Or.inl h))))
  have hdis : ∀ c, ψ c = 0 ∨ χ c = 0 := fun c => by
    by_cases h : (c : ℕ) < j
    · right; simp only [hχdef, extB]; rw [dite_eq_right (by omega)]
    · exact Or.inl (hψ0 c h)
  have hχb : ∀ c, -(S : ℤ) ≤ χ c ∧ χ c ≤ S := fun c => by
    simp only [hχdef, extB]
    split_ifs
    · exact hbd _
    · omega
  have hψv : ∀ c, ψ c ≠ 0 → (S : ℤ) + 1 ≤ ψ c ∨ ψ c ≤ -((S : ℤ) + 1) := fun c hc => by
    by_cases h : (c : ℕ) < j
    · left; simp only [hψdef, phiTop, ite_eq_left h]; omega
    · exact absurd (hψ0 c h) hc
  have hone : ∀ x y : Fin (m + 2 * (j + 1) + 1), 1 ≤ pair _ ψ x - pair _ ψ y →
      1 ≤ pair _ (ψ + χ) x - pair _ (ψ + χ) y :=
    fun x y h => pair_combine ψ χ S hS hdis hχb hψv x y h
  -- Lemma 8.8 of [MultOne] for `φ_top`
  set u : Vec (m + 2 * (j + 1)) :=
    (-(1 / 2 : ℂ)) • fvec _ (j + 1) true + fvec _ (j + 1) false with hu
  have hu0 : u 0 = 0 := by
    simp only [hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fvec, coord, Fin.val_zero]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  have hfirst : (flagVecs (Rep.B2 j ins hins pmid)).head? = some (u + e0 _) := by
    simp only [flagVecs, List.head?_cons, Option.some.injEq, hu, wvec]
    abel
  have hneg := rsnegative (Rep.B2 j ins hins pmid) u hu0 hfirst ψ hψstab (fun i k hi hik => by
    have hik' : (i : ℕ) ≤ k := hik
    rcases pair_phiTop_cases (S : ℤ) i with ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a3⟩ <;>
      rcases pair_phiTop_cases (S : ℤ) k with ⟨b1, b2, b3⟩ | ⟨b1, b3⟩ | ⟨b1, b3⟩ <;>
      rw [a3, b3] <;> omega)
  refine ⟨hsupp, by rw [hcard]; exact hbij, ?_, ?_, ?_, ?_⟩
  · refine pairsGE_of_split _ ψ _ 1 (Nstar_comp _ ψ hψstab) hneg.1
      (fun X _ x y _ h => hone x y h)
      (zero_part_B S hS φ' 1 _ _ (fun Y hY x hne hx => ?_)
        (fun Y hY h0 => killB_up ins hins pmid _ hS Y h0 hY.1.1 (-1) (by ring)
          (by rw [neg_one_smul]; exact hY.1.2) (Nstar_lower Y hY))
        (fun Y hY h0 => Nstar_B_zero ins hins pmid _ hS Y h0 hY) h'.2.2.1)
    exfalso
    unfold TopB at hx
    exact hne (Nstar_lower Y hY x x (by omega) (by omega) le_rfl)
  · refine pairsGE_of_split _ ψ _ 1 (Zsp_comp _ ψ hψstab) hneg.2.1
      (fun X _ x y _ h => hone x y h)
      (zero_part_B S hS φ' 1 _ _ (fun Y hY x hne hx => ?_)
        (fun Y hY h0 => killB_up ins hins pmid _ hS Y h0 hY.1.1 1 (by ring)
          (by rw [one_smul]; exact hY.1.2) (Zsp_lower Y hY))
        (fun Y hY h0 => Zsp_B_zero ins hins pmid _ hS Y h0 hY) h'.2.2.2.1)
    exfalso
    unfold TopB at hx
    exact hne (Zsp_lower Y hY x x (by omega) (by omega) le_rfl)
  · exact pairsGE_of_split _ ψ _ 0 (Rsp_comp _ ψ hψstab) hneg.2.2.1
      (fun X _ x y _ h => le_trans zero_le_one (hone x y h))
      (zero_part_B S hS φ' 0 _ _ (fun _ _ _ _ _ => le_rfl)
        (fun Y hY h0 => killB_bp ins hins pmid _ hS Y h0 hY.2 hY.1.2 1
          (by rw [one_smul]; exact hY.1.1.1))
        (fun Y hY h0 => Rsp_B_zero ins hins pmid _ hS Y h0 hY) h'.2.2.2.2.1)
  · exact pairsGE_of_split _ ψ _ 0 (uC_comp _ ψ hψstab) hneg.2.2.2.1
      (fun X _ x y _ h => le_trans zero_le_one (hone x y h))
      (zero_part_B S hS φ' 0 _ _ (fun _ _ _ _ _ => le_rfl)
        (fun Y hY h0 => killB_bp ins hins pmid _ hS Y h0 hY.2
          ⟨hY.1.2.1, fun x y hxy => hY.1.2.2 x y hxy.le⟩ (-1)
          (by rw [neg_one_smul]; exact hY.1.1.1))
        (fun Y hY h0 => uC_B_zero ins hins pmid _ hS Y h0 hY) h'.2.2.2.2.2)

end GoodB2

end AutomorphicPeriods.HCMultiplicityOne.RS
