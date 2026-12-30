module

public import AutomorphicPeriods.HCMultiplicityOne.RS.OrbitBasic

/-!
# Lemma 8.3 of [MultOne]: the `B_L`-orbits of isotropic lines

Source: Lemma 8.3 of [MultOne].

The unipotent elements of the proof (products of `exp X^±_{ab}`, `exp X^0_a`) are replaced by
Siegel transformations `E(e,v) x = x + (e,x) v − (v,x) e − ½ (v,v)(e,x) e` (`e` isotropic, `e ⟂ v`),
one per case; `siegel_mem_BL` gives a support condition for `E(e,v) ∈ B_L`. The torus step of the
proof (normalizing the coefficient of `f_{-j}`) is `dmat`.
* `line_normal` (proved in `RS/OrbitLineNormal.lean`): every isotropic line is `B_L`-conjugate to a
  line `IsNormalLine` (A), (B1), (B2);
* `line_unique`: two normal lines in one `B_L`-orbit are equal (invariants: the `e₀`-coordinate,
  the index of the last nonzero coordinate, and for (B1) the coefficient of `f₀`, on which
  `B_L` acts trivially, `BL_mid`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

lemma form_sub_left (n : ℕ) (a b v : Vec n) : form n (a - b) v = form n a v - form n b v := by
  simp only [form, sub_dotProduct]

/-! ### Supports -/

/-- `u` is supported on the coordinates `a ≤ x ≤ b`. -/
def Supp {n : ℕ} (u : Vec n) (a b : ℕ) : Prop := ∀ x : Fin (n + 1), u x ≠ 0 → a ≤ (x : ℕ) ∧ (x : ℕ) ≤ b

lemma supp_coord (n i : ℕ) : Supp (coord n i) i i := by
  intro x hx
  simp only [coord] at hx
  split_ifs at hx with h
  · omega
  · exact absurd rfl hx

lemma Supp.mono {n : ℕ} {u : Vec n} {a b a' b' : ℕ} (h : Supp u a b) (ha : a' ≤ a) (hb : b ≤ b') :
    Supp u a' b' := fun x hx => by have := h x hx; omega

lemma Supp.add {n : ℕ} {u w : Vec n} {a b : ℕ} (hu : Supp u a b) (hw : Supp w a b) : Supp (u + w) a b := by
  intro x hx
  by_cases h : u x = 0
  · exact hw x (by simpa [h] using hx)
  · exact hu x h

lemma Supp.smul {n : ℕ} {u : Vec n} {a b : ℕ} (hu : Supp u a b) (c : ℂ) : Supp (c • u) a b := by
  intro x hx
  exact hu x (by intro h; apply hx; simp [h])

lemma Supp.neg {n : ℕ} {u : Vec n} {a b : ℕ} (hu : Supp u a b) : Supp (-u) a b := by
  intro x hx
  exact hu x (by intro h; apply hx; simp [h])

lemma Supp.sub {n : ℕ} {u w : Vec n} {a b : ℕ} (hu : Supp u a b) (hw : Supp w a b) : Supp (u - w) a b := by
  rw [sub_eq_add_neg]; exact hu.add hw.neg

lemma Supp.eq_zero {n : ℕ} {u : Vec n} {a b : ℕ} (hu : Supp u a b) (x : Fin (n + 1))
    (hx : (x : ℕ) < a ∨ b < (x : ℕ)) : u x = 0 := by
  by_contra h; have := hu x h; omega

lemma sig_val' (n : ℕ) (x : Fin (n + 1)) :
    ((sig n x : Fin (n + 1)) : ℕ) = if (x : ℕ) = 0 then 0 else n + 1 - x := rfl

/-- The form vanishes on vectors with supports `[1,a]` and `[0,b]`, `a + b ≤ n`. -/
lemma form_supp {n : ℕ} {u w : Vec n} {a b : ℕ} (hu : Supp u 1 a) (hw : Supp w 0 b) (hab : a + b ≤ n) :
    form n u w = 0 := by
  rw [form_eq]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : u x = 0
  · rw [h, zero_mul]
  · have := hu x h
    rw [hw.eq_zero (sig n x) (by rw [sig_val']; split_ifs <;> omega), mul_zero]

lemma form_supp' {n : ℕ} {u w : Vec n} {a b : ℕ} (hu : Supp u 0 a) (hw : Supp w 1 b) (hab : a + b ≤ n) :
    form n u w = 0 := by
  rw [form_comm]; exact form_supp hw hu (by omega)

lemma coord_apply (n i : ℕ) (x : Fin (n + 1)) : coord n i x = if (x : ℕ) = i then 1 else 0 := rfl

lemma form_coord' (n i : ℕ) (hi : i < n + 1) (v : Vec n) :
    form n v (coord n i) = v (sig n ⟨i, hi⟩) := by
  rw [form_comm, form_coord]

lemma coord_sig (n i : ℕ) (hi : i < n + 1) (j : ℕ) :
    coord n j (sig n ⟨i, hi⟩) = if (if i = 0 then 0 else n + 1 - i) = j then 1 else 0 := rfl

/-! ### Siegel transformations -/

/-- `E(e,v) x = x + (e,x) v − (v,x) e − ½ (v,v)(e,x) e`. -/
noncomputable def siegel (n : ℕ) (e v : Vec n) : Mat n :=
  1 + vecMulVec v (fun y => e (sig n y)) - vecMulVec e (fun y => v (sig n y)) -
    (form n v v / 2) • vecMulVec e (fun y => e (sig n y))

lemma dot_sig (n : ℕ) (e u : Vec n) : (fun y => e (sig n y)) ⬝ᵥ u = form n e u := by
  rw [form_comm, form_eq]
  simp only [dotProduct, mul_comm]

lemma siegel_mulVec (n : ℕ) (e v u : Vec n) :
    siegel n e v *ᵥ u = u + form n e u • v - form n v u • e - (form n v v / 2 * form n e u) • e := by
  simp only [siegel, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    vecMulVec_mulVec, dot_sig, op_smul_eq_smul, smul_smul]

lemma siegel_apply (n : ℕ) (e v : Vec n) (x y : Fin (n + 1)) :
    siegel n e v x y = (1 : Mat n) x y + v x * e (sig n y) - e x * v (sig n y) -
      form n v v / 2 * (e x * e (sig n y)) := by
  simp [siegel, vecMulVec_apply]

lemma form_siegel {n : ℕ} (e v : Vec n) (hee : form n e e = 0) (hev : form n e v = 0) (x y : Vec n) :
    form n (siegel n e v *ᵥ x) (siegel n e v *ᵥ y) = form n x y := by
  have hve : form n v e = 0 := by rw [form_comm]; exact hev
  rw [siegel_mulVec, siegel_mulVec]
  simp only [form_add_left, form_add_right, form_sub_left, form_sub_right, form_smul_left,
    form_smul_right, hee, hev, hve]
  rw [form_comm n x v, form_comm n x e]
  ring

section SiegelBL

variable {n : ℕ} (e v : Vec n) (a b : ℕ) (he : Supp e 1 a) (hv : Supp v 1 b) (hab : 2 * a ≤ n)
  (hab' : a + b ≤ n)
include he hv hab hab'

lemma siegel_entry (x y : Fin (n + 1)) (hxy : (y : ℕ) ≤ x) :
    siegel n e v x y = (1 : Mat n) x y := by
  rw [siegel_apply]
  have key : ∀ (p q : Vec n) (a' b' : ℕ), Supp p 1 a' → Supp q 1 b' → b' + a' ≤ n →
      p x * q (sig n y) = 0 := by
    intro p q a' b' hp hq hpq
    by_cases h1 : p x = 0
    · rw [h1, zero_mul]
    by_cases h2 : q (sig n y) = 0
    · rw [h2, mul_zero]
    exfalso
    have := hp x h1
    have h3 := hq _ h2
    rw [sig_val'] at h3
    split_ifs at h3 <;> omega
  rw [key v e b a hv he (by omega), key e v a b he hv (by omega), key e e a a he he (by omega)]
  ring

lemma siegel_mem_BL (hee : form n e e = 0) (hev : form n e v = 0) : siegel n e v ∈ BL n := by
  have hlow : ∀ x y : Fin (n + 1), y < x → siegel n e v x y = 0 := by
    intro x y hxy
    rw [siegel_entry e v a b he hv hab hab' x y (le_of_lt hxy), Matrix.one_apply_ne (ne_of_gt hxy)]
  refine ⟨?_, ?_, ?_, ?_, hlow⟩
  · have ht : (siegel n e v).IsUpperTriangular := fun x y hxy => hlow x y hxy
    rw [Matrix.det_of_isUpperTriangular ht]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [siegel_entry e v a b he hv hab hab' x x le_rfl, Matrix.one_apply_eq]
  · rw [orth_iff]
    exact adj_mul_of_form (form_siegel e v hee hev)
  · have h1 : form n e (e0 n) = 0 := form_supp he (supp_coord n 0) (by omega)
    have h2 : form n v (e0 n) = 0 := form_supp hv (supp_coord n 0) (by omega)
    rw [siegel_mulVec, h1, h2]
    simp
  · intro y hy
    rw [siegel_apply, he.eq_zero 0 (by simp), hv.eq_zero 0 (by simp), Matrix.one_apply_ne]
    · ring
    · intro h; apply hy; rw [← h]; rfl

end SiegelBL

/-! ### The torus step -/

/-- `diag` with `λ⁻¹` at `f_k`, `λ` at `f_{-k}` (`1 ≤ k`, `2k ≤ n`). -/
noncomputable def dmat (n k : ℕ) (l : ℂ) : Mat n :=
  Matrix.diagonal fun x => if (x : ℕ) = k then l⁻¹ else if (x : ℕ) = n + 1 - k then l else 1

lemma dmat_mem_BL (n k : ℕ) (hk : 1 ≤ k) (hk' : 2 * k ≤ n) (l : ℂ) (hl : l ≠ 0) : dmat n k l ∈ BL n := by
  set d : Fin (n + 1) → ℂ := fun x => if (x : ℕ) = k then l⁻¹ else if (x : ℕ) = n + 1 - k then l else 1
  have hd : ∀ x, d x * d (sig n x) = 1 := by
    intro x
    have hx := x.isLt
    simp only [d, sig_val']
    split_ifs <;> first | omega | simp [hl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dmat, Matrix.det_diagonal]
    have hK : (⟨k, by omega⟩ : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hK]
    have hK' : (⟨n + 1 - k, by omega⟩ : Fin (n + 1)) ∈ Finset.univ \ {(⟨k, by omega⟩ : Fin (n + 1))} := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and, Fin.ext_iff]
      omega
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hK', Finset.prod_eq_one]
    · simp [hl, show n + 1 - k ≠ k by omega]
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and, Fin.ext_iff] at hx
      show (if (x : ℕ) = k then l⁻¹ else if (x : ℕ) = n + 1 - k then l else 1) = 1
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [orth_iff]
    refine adj_mul_of_form fun u w => ?_
    rw [form_eq, form_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dmat, Matrix.mulVec_diagonal]
    have := hd x
    simp only [d] at this
    linear_combination (u x * w (sig n x)) * this
  · funext x
    simp only [dmat, Matrix.mulVec_diagonal, e0, coord]
    split_ifs <;> first | omega | simp
  · intro y hy
    simp only [dmat]
    rw [Matrix.diagonal_apply_ne]
    intro h; apply hy; rw [← h]; rfl
  · intro x y hxy
    simp only [dmat]
    rw [Matrix.diagonal_apply_ne _ (ne_of_gt hxy)]

/-! ### Entries of elements of `B_L` -/

lemma BL_row0 {n : ℕ} {g : Mat n} (hg : g ∈ BL n) (y : Fin (n + 1)) : g 0 y = if y = 0 then 1 else 0 := by
  by_cases h : y = 0
  · subst h; rw [BL_col0 hg]
  · rw [ite_eq_right h]; exact hg.2.2.2.1 y (fun e => h (Fin.ext e))

lemma BL_mulVec_zero {n : ℕ} {g : Mat n} (hg : g ∈ BL n) (u : Vec n) : (g *ᵥ u) 0 = u 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single 0]
  · rw [BL_row0 hg, ite_eq_left rfl, one_mul]
  · intro y _ hy; rw [BL_row0 hg, ite_eq_right hy, zero_mul]
  · simp

lemma BL_mulVec_top {n : ℕ} {g : Mat n} (hg : g ∈ BL n) (u : Vec n) (M : Fin (n + 1))
    (hu : ∀ y, M < y → u y = 0) :
    (∀ x, M < x → (g *ᵥ u) x = 0) ∧ (g *ᵥ u) M = g M M * u M := by
  simp only [Matrix.mulVec, dotProduct]
  constructor
  · intro x hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases lt_or_ge y x with h | h
    · rw [hg.2.2.2.2 x y h, zero_mul]
    · rw [hu y (lt_of_lt_of_le hx h), mul_zero]
  · refine Finset.sum_eq_single M (fun y _ hy => ?_) (by simp)
    rcases lt_or_gt_of_ne hy with h | h
    · rw [hg.2.2.2.2 M y h, zero_mul]
    · rw [hu y h, mul_zero]

lemma BL_upper {n : ℕ} {g : Mat n} (hg : g ∈ BL n) : g.IsUpperTriangular := fun x y h => hg.2.2.2.2 x y h

lemma BL_diag_ne_zero {n : ℕ} {g : Mat n} (hg : g ∈ BL n) (x : Fin (n + 1)) : g x x ≠ 0 := by
  have h := hg.1
  rw [Matrix.det_of_isUpperTriangular (BL_upper hg)] at h
  intro h0
  rw [Finset.prod_eq_zero (f := fun i => g i i) (Finset.mem_univ x) h0] at h
  exact zero_ne_one h

lemma BL_diag_mul {n : ℕ} {g : Mat n} (hg : g ∈ BL n) (x : Fin (n + 1)) :
    g (sig n x) (sig n x) * g x x = 1 := by
  have h := congrFun (congrFun ((orth_iff n g).mp hg.2.1) x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h, Finset.sum_eq_single x]
  · rw [adj_apply]
  · intro y _ hy
    rw [adj_apply]
    rcases lt_or_gt_of_ne hy with h1 | h1
    · by_cases hy0 : (y : ℕ) = 0
      · have : y = 0 := Fin.ext hy0
        subst this
        rw [sig_zero, BL_row0 hg, ite_eq_right, zero_mul]
        intro e
        have hx0 : (x : ℕ) ≠ 0 := by have : (0 : ℕ) < x := h1; omega
        exact sig_ne_zero n x hx0 (by rw [e]; rfl)
      · rw [hg.2.2.2.2 (sig n y) (sig n x), zero_mul]
        show ((sig n x : Fin (n + 1)) : ℕ) < sig n y
        have hx0 : (x : ℕ) ≠ 0 := by have : (y : ℕ) < x := h1; omega
        rw [sig_val n x hx0, sig_val n y hy0]
        have : (y : ℕ) < x := h1
        have := x.isLt
        omega
    · rw [hg.2.2.2.2 y x h1, mul_zero]
  · simp

/-- For `n` odd, `B_L` acts trivially on `V_{r+1}/V_r` (determinant `1`). -/
lemma BL_mid {n : ℕ} {g : Mat n} (hg : g ∈ BL n) (hn : n % 2 = 1) :
    g ⟨rk n + 1, by simp only [rk]; omega⟩ ⟨rk n + 1, by simp only [rk]; omega⟩ = 1 := by
  set m : Fin (n + 1) := ⟨rk n + 1, by simp only [rk]; omega⟩
  have hsm : sig n m = m := by ext; simp only [sig_val', m, rk]; split_ifs <;> omega
  have h := hg.1
  rw [Matrix.det_of_isUpperTriangular (BL_upper hg)] at h
  let f : Fin (n + 1) → ℂ := fun x => if x = m then 1 else g x x
  have hf : ∏ x, f x = 1 := by
    refine Finset.prod_ninvolution (sig n) (fun x => ?_) (fun x hx => ?_) (fun _ => Finset.mem_univ _)
      (sig_sig n)
    · simp only [f]
      by_cases hx : x = m
      · rw [ite_eq_left hx, ite_eq_left (by rw [hx, hsm]), mul_one]
      · rw [ite_eq_right hx, ite_eq_right (fun e => hx (by rw [← sig_sig n x, e, hsm])), mul_comm]
        exact BL_diag_mul hg x
    · intro e
      apply hx
      simp only [f]
      by_cases hxm : x = m
      · rw [ite_eq_left hxm]
      · rw [ite_eq_right hxm]
        by_cases hx0 : (x : ℕ) = 0
        · have : x = 0 := Fin.ext hx0
          subst this
          rw [BL_col0 hg, ite_eq_left rfl]
        · exfalso
          apply hxm
          have := congrArg Fin.val e
          rw [sig_val n x hx0] at this
          ext; simp only [m, rk]; omega
  have hsplit : ∀ x, g x x = f x * (if x = m then g m m else 1) := by
    intro x
    simp only [f]
    split_ifs with h1
    · rw [h1, one_mul]
    · rw [mul_one]
  rw [Finset.prod_congr rfl (fun x _ => hsplit x)] at h
  rw [Finset.prod_mul_distrib, hf, one_mul, Finset.prod_ite_eq'] at h
  simpa using h

/-! ### The normal lines -/

/-- The lines of Lemma 8.3 of [MultOne]: (A) `ℂ f_{±k}`, (B1) `ℂ(±i f₀ + e₀)` (`n` odd), (B2)
`ℂ w_k`, `1 ≤ k ≤ r`. -/
inductive IsNormalLine (n : ℕ) : Vec n → Prop
  | A (k : ℕ) (pos : Bool) (hk : 1 ≤ k) (hk' : 2 * k ≤ n) : IsNormalLine n (fvec n k pos)
  | B1 (α : Bool) (hn : n % 2 = 1) : IsNormalLine n (sgnI α • f0 n + e0 n)
  | B2 (k : ℕ) (hk : 1 ≤ k) (hk' : 2 * k ≤ n) : IsNormalLine n (wvec n k)

lemma sgnI_ne_zero (α : Bool) : sgnI α ≠ 0 := by
  cases α <;> simp [sgnI, Complex.I_ne_zero]

lemma sgnI_inj {α β : Bool} (h : sgnI α = sgnI β) : α = β := by
  cases α <;> cases β <;> simp_all [sgnI] <;>
    (have := congrArg Complex.im h; simp at this; norm_num at this)

lemma fvec_apply (n k : ℕ) (pos : Bool) (x : Fin (n + 1)) :
    fvec n k pos x = if (x : ℕ) = fidx n k pos then 1 else 0 := rfl

lemma b1vec_apply (n : ℕ) (α : Bool) (x : Fin (n + 1)) :
    (sgnI α • f0 n + e0 n) x = (if (x : ℕ) = rk n + 1 then sgnI α else 0) + if (x : ℕ) = 0 then 1 else 0 := by
  simp only [f0, e0, coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

lemma wvec_apply3 (n k : ℕ) (x : Fin (n + 1)) :
    wvec n k x = (if (x : ℕ) = k then -(1 / 2 : ℂ) else 0) + (if (x : ℕ) = 0 then 1 else 0) +
      if (x : ℕ) = n + 1 - k then 1 else 0 := by
  simp only [wvec, fvec_eq, fidx, e0, coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, ite_true, Bool.false_eq_true, ite_false]

/-- The `e₀`-coordinate and the last nonzero coordinate of a normal line. -/
lemma normal_data {n : ℕ} {ℓ : Vec n} (h : IsNormalLine n ℓ) :
    ∃ T : Fin (n + 1), ℓ T ≠ 0 ∧ (∀ y, T < y → ℓ y = 0) ∧
      ((∃ k pos, 1 ≤ k ∧ 2 * k ≤ n ∧ ℓ = fvec n k pos ∧ ℓ 0 = 0 ∧ (T : ℕ) = fidx n k pos) ∨
       (∃ α, n % 2 = 1 ∧ ℓ = sgnI α • f0 n + e0 n ∧ ℓ 0 = 1 ∧ (T : ℕ) = rk n + 1 ∧ ℓ T = sgnI α) ∨
       (∃ k, 1 ≤ k ∧ 2 * k ≤ n ∧ ℓ = wvec n k ∧ ℓ 0 = 1 ∧ (T : ℕ) = n + 1 - k)) := by
  cases h with
  | A k pos hk hk' =>
    have hf : fidx n k pos < n + 1 ∧ fidx n k pos ≠ 0 := by cases pos <;> simp [fidx] <;> omega
    refine ⟨⟨fidx n k pos, hf.1⟩, ?_, ?_, Or.inl ⟨k, pos, hk, hk', rfl, ?_, rfl⟩⟩
    · rw [fvec_apply, ite_eq_left rfl]; exact one_ne_zero
    · intro y hy
      have : fidx n k pos < (y : ℕ) := hy
      rw [fvec_apply, ite_eq_right (by omega)]
    · rw [fvec_apply, ite_eq_right (by simp only [Fin.val_zero]; omega)]
  | B1 α hn =>
    have hr : rk n + 1 < n + 1 := by simp only [rk]; omega
    refine ⟨⟨rk n + 1, hr⟩, ?_, ?_, Or.inr (Or.inl ⟨α, hn, rfl, ?_, rfl, ?_⟩)⟩
    · rw [b1vec_apply, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero _), add_zero]; exact sgnI_ne_zero α
    · intro y hy
      have : rk n + 1 < (y : ℕ) := hy
      rw [b1vec_apply, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · rw [b1vec_apply, ite_eq_right (by simp), ite_eq_left (by simp), zero_add]
    · rw [b1vec_apply, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero _), add_zero]
  | B2 k hk hk' =>
    refine ⟨⟨n + 1 - k, by omega⟩, ?_, ?_, Or.inr (Or.inr ⟨k, hk, hk', rfl, ?_, rfl⟩)⟩
    · rw [wvec_apply3, ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega), ite_eq_left rfl]
      norm_num
    · intro y hy
      have : n + 1 - k < (y : ℕ) := hy
      rw [wvec_apply3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      norm_num
    · rw [wvec_apply3, ite_eq_right (by simp only [Fin.val_zero]; omega), ite_eq_left (by simp),
        ite_eq_right (by simp only [Fin.val_zero]; omega)]
      norm_num

/-- Lemma 8.3 of [MultOne], uniqueness: normal lines in one `B_L`-orbit are equal. -/
lemma line_unique {n : ℕ} {g : Mat n} (hg : g ∈ BL n) {ℓ ℓ' : Vec n} (h : IsNormalLine n ℓ)
    (h' : IsNormalLine n ℓ') (c : ℂ) (hc : g *ᵥ ℓ = c • ℓ') : ℓ = ℓ' := by
  obtain ⟨T, hT, hTy, hd⟩ := normal_data h
  obtain ⟨T', hT', hTy', hd'⟩ := normal_data h'
  obtain ⟨h1, h2⟩ := BL_mulVec_top hg ℓ T hTy
  have h0 := BL_mulVec_zero hg ℓ
  rw [hc] at h1 h2 h0
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h0
  have hgT := BL_diag_ne_zero hg T
  have hc0 : c ≠ 0 := by
    intro e; rw [e, zero_mul] at h2; exact mul_ne_zero hgT hT h2.symm
  have hℓ'T : ℓ' T ≠ 0 := by
    intro e; rw [e, mul_zero] at h2; exact mul_ne_zero hgT hT h2.symm
  have hTT : T = T' := by
    rcases lt_trichotomy T T' with l | l | l
    · exact absurd ((mul_eq_zero.mp (h1 T' l)).resolve_left hc0) hT'
    · exact l
    · exact absurd (hTy' T l) hℓ'T
  subst hTT
  rcases hd with ⟨k, pos, hk, hk', rfl, hz, hTv⟩ | ⟨α, hn, rfl, hz, hTv, hα⟩ | ⟨k, hk, hk', rfl, hz, hTv⟩ <;>
  rcases hd' with ⟨k', pos', hk2, hk2', rfl, hz', hTv'⟩ | ⟨α', hn', rfl, hz', hTv', hα'⟩ |
    ⟨k', hk2, hk2', rfl, hz', hTv'⟩
  · -- A, A
    have : k = k' ∧ pos = pos' := by
      cases pos <;> cases pos' <;> simp only [fidx, Bool.false_eq_true, ↓reduceIte] at hTv hTv' <;>
        refine ⟨by omega, ?_⟩ <;> first | rfl | (exfalso; omega)
    rw [this.1, this.2]
  · exfalso; rw [hz, hz', mul_one] at h0; exact hc0 h0
  · exfalso; rw [hz, hz', mul_one] at h0; exact hc0 h0
  · exfalso; rw [hz, hz', mul_zero] at h0; exact one_ne_zero h0.symm
  · -- B1, B1
    have hc1 : c = 1 := by rw [hz, hz', mul_one] at h0; exact h0
    have hm := BL_mid hg hn
    have hTm : T = ⟨rk n + 1, by simp only [rk]; omega⟩ := by ext; exact hTv
    rw [hTm] at h2 hα hα'
    rw [hm, hα, hα', hc1, one_mul, one_mul] at h2
    rw [sgnI_inj h2]
  · exfalso; simp only [rk] at hTv; omega
  · exfalso; rw [hz, hz', mul_zero] at h0; exact one_ne_zero h0.symm
  · exfalso; simp only [rk] at hTv'; omega
  · -- B2, B2
    have : k = k' := by omega
    rw [this]

/-! ### Existence of the normal form -/

lemma exists_top {n : ℕ} (u : Vec n) (hu : u ≠ 0) : ∃ T : Fin (n + 1), u T ≠ 0 ∧ ∀ y, T < y → u y = 0 := by
  have hne : (Finset.univ.filter fun x => u x ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hu (funext fun x => by simpa using h (Finset.mem_univ x))
  refine ⟨_, (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, fun y hy => ?_⟩
  by_contra h
  exact absurd (Finset.le_max' _ y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (not_le.mpr hy)

lemma supp_of_top {n : ℕ} (u : Vec n) (T : Fin (n + 1)) (hT : ∀ y, T < y → u y = 0) :
    Supp u 0 T := by
  intro x hx
  refine ⟨Nat.zero_le _, ?_⟩
  by_contra h
  exact hx (hT x (show (T : ℕ) < x by omega))

end AutomorphicPeriods.HCMultiplicityOne.RS
