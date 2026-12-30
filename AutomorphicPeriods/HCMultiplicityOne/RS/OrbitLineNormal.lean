module

public import AutomorphicPeriods.HCMultiplicityOne.RS.OrbitLine

/-!
# Lemma 8.3 of [MultOne], existence of the normal form

Source: Lemma 8.3 of [MultOne] ("Conversely, …").
Write the isotropic vector as `u = c₀ e₀ + μ b_M + y`, `b_M` its last nonzero coordinate, `y ∈ V_{M-1}`.
* `2M ≤ n` (`m ≤ r`): `c₀ = 0` and `E(−μ⁻¹y, f_{-M}) f_M = μ⁻¹ u`;
* `n` odd, `M = r+1`: `c₀ ≠ 0`, `α = μ/c₀ = ±i`, `E(c₀⁻¹y, −α⁻¹f₀)(αf₀+e₀) = c₀⁻¹u`;
* `M = n+1−k`: `E(f_k, μ⁻¹y) f_{-k} = μ⁻¹u` (`c₀ = 0`), resp.
  `E(f_k, (c₀λ)⁻¹y) d_λ w_k = c₀⁻¹u` with `λ = μ/c₀` and the torus element `d_λ` (`c₀ ≠ 0`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

lemma form_cc (n i j : ℕ) (hi : i < n + 1) :
    form n (coord n i) (coord n j) = if (if i = 0 then 0 else n + 1 - i) = j then 1 else 0 := by
  rw [form_coord _ _ hi]; rfl

lemma form_cc_one (n i j : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (hij : i + j = n + 1) :
    form n (coord n i) (coord n j) = 1 := by
  rw [form_cc _ _ _ (by omega), ite_eq_right (show i ≠ 0 by omega), ite_eq_left (show n + 1 - i = j by omega)]

lemma form_cc_zero (n i j : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (hij : i + j ≠ n + 1) :
    form n (coord n i) (coord n j) = 0 := by
  rw [form_cc _ _ _ (by omega), ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show n + 1 - i ≠ j by omega)]

lemma line_normal_of {n : ℕ} {g : Mat n} (hg : g ∈ BL n) {u ℓ : Vec n} {c : ℂ} (hc : c ≠ 0)
    (hℓ : IsNormalLine n ℓ) (h : g *ᵥ ℓ = c⁻¹ • u) :
    ∃ g ∈ BL n, ∃ ℓ, IsNormalLine n ℓ ∧ ∃ c : ℂ, c ≠ 0 ∧ g *ᵥ u = c • ℓ := by
  refine ⟨BLinv n g, BLinv_mem hg, ℓ, hℓ, c, hc, ?_⟩
  have hu : u = c • (g *ᵥ ℓ) := by rw [h, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec, BLinv_mul hg.2.1, Matrix.one_mulVec]

/-- `u − c₀ e₀ − μ b_T` is supported on `[1, T−1]`. -/
lemma decomp_top {n : ℕ} (u : Vec n) (T : Fin (n + 1)) (hT0 : (T : ℕ) ≠ 0)
    (hTy : ∀ y, T < y → u y = 0) : Supp (u - u 0 • e0 n - u T • coord n T) 1 ((T : ℕ) - 1) := by
  intro x hx
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e0, coord_apply] at hx
  by_cases hx0 : (x : ℕ) = 0
  · exfalso
    have : x = 0 := Fin.ext hx0
    subst this
    apply hx
    have h0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
    rw [h0, ite_eq_left rfl, ite_eq_right (Ne.symm hT0)]
    ring
  by_cases hxT : (x : ℕ) = T
  · exfalso
    have : x = T := Fin.ext hxT
    subst this
    apply hx
    rw [ite_eq_right hT0, ite_eq_left rfl]
    ring
  by_cases hlt : (T : ℕ) < x
  · exfalso
    apply hx
    rw [hTy x hlt, ite_eq_right hx0, ite_eq_right hxT]
    ring
  omega

lemma form_expand3 (n : ℕ) (a b : ℂ) (p q y : Vec n) :
    form n (a • p + b • q + y) (a • p + b • q + y) = a * a * form n p p + 2 * a * b * form n p q +
      2 * a * form n p y + b * b * form n q q + 2 * b * form n q y + form n y y := by
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right]
  rw [form_comm n q p, form_comm n y p, form_comm n y q]
  ring

lemma sq_eq_neg_one {α : ℂ} (h : α * α = -1) : ∃ b : Bool, sgnI b = α := by
  have : (α - Complex.I) * (α + Complex.I) = 0 := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination h - hI
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ⟨true, by simp [sgnI]; linear_combination -h1⟩
  · exact ⟨false, by simp [sgnI]; linear_combination -h1⟩

/-- Lemma 8.3 of [MultOne], existence: every isotropic line is `B_L`-conjugate to a normal
line. Uniqueness: `line_unique`. Trust: a. -/
theorem line_normal {n : ℕ} (u : Vec n) (hu : u ≠ 0) (hiso : form n u u = 0) :
    ∃ g ∈ BL n, ∃ ℓ, IsNormalLine n ℓ ∧ ∃ c : ℂ, c ≠ 0 ∧ g *ᵥ u = c • ℓ := by
  obtain ⟨T, hT, hTy⟩ := exists_top u hu
  have hTn := T.isLt
  have hM0 : (T : ℕ) ≠ 0 := by
    intro hM
    have hT0 : T = 0 := Fin.ext hM
    apply hT
    rw [hT0]
    have h1 : form n u u = u 0 * u 0 := by
      rw [form_eq, Finset.sum_eq_single 0]
      · rw [sig_zero]
      · intro x _ hx
        rw [hTy x (by rw [hT0]; exact Fin.pos_iff_ne_zero.mpr hx), zero_mul]
      · simp
    rw [h1] at hiso
    exact mul_self_eq_zero.mp hiso
  have hy := decomp_top u T hM0 hTy
  generalize hMdef : (T : ℕ) = M at hy hM0 hTn
  generalize hydef : u - u 0 • e0 n - u T • coord n M = y at hy
  have hu_eq : u = u 0 • e0 n + u T • coord n M + y := by rw [← hydef]; abel
  have hμ : u T ≠ 0 := hT
  generalize u T = μ at hu_eq hμ
  generalize u 0 = c0 at hu_eq
  subst hu_eq
  have hiso' := hiso
  rw [form_expand3] at hiso'
  have hcM : form n (e0 n) (coord n M) = 0 := form_supp' (supp_coord n 0) ((supp_coord n M).mono
    (by omega) le_rfl) (by omega)
  have hcy : form n (e0 n) y = 0 := form_supp' (supp_coord n 0) hy (by omega)
  have hee : form n (e0 n) (e0 n) = 1 := by rw [e0, form_cc _ _ _ (by omega)]; simp
  rw [hcM, hcy, hee] at hiso'
  have hk0 : rk n = n / 2 := rfl
  rcases (show 2 * M ≤ n ∨ (n % 2 = 1 ∧ M = rk n + 1) ∨ (∃ k, 1 ≤ k ∧ 2 * k ≤ n ∧ M = n + 1 - k) by
      by_cases h1 : 2 * M ≤ n
      · exact Or.inl h1
      by_cases h2 : n % 2 = 1 ∧ M = rk n + 1
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨n + 1 - M, by omega, by omega, by omega⟩)) with
    hA | ⟨hn, hB1⟩ | ⟨k, hk, hk', hMk⟩
  · /- case (A), `f_M` -/
    have hMM : form n (coord n M) (coord n M) = 0 := form_supp ((supp_coord n M).mono (by omega) le_rfl)
      ((supp_coord n M).mono (by omega) le_rfl) (by omega)
    have hMy : form n (coord n M) y = 0 := form_supp ((supp_coord n M).mono (by omega) le_rfl)
      (hy.mono (by omega) le_rfl) (by omega)
    have hyy : form n y y = 0 := form_supp hy (hy.mono (by omega) le_rfl) (by omega)
    rw [hMM, hMy, hyy] at hiso'
    have hc00 : c0 = 0 := by
      have : c0 * c0 = 0 := by linear_combination hiso'
      exact mul_self_eq_zero.mp this
    subst hc00
    set e : Vec n := -(μ⁻¹ • y)
    set v : Vec n := coord n (n + 1 - M)
    have he : Supp e 1 (M - 1) := (hy.smul _).neg
    have hv : Supp v 1 (n + 1 - M) := (supp_coord n _).mono (by omega) le_rfl
    have hg := siegel_mem_BL e v (M - 1) (n + 1 - M) he hv (by omega) (by omega)
      (form_supp he (he.mono (by omega) le_rfl) (by omega))
      (form_supp he (hv.mono (by omega) le_rfl) (by omega))
    refine line_normal_of hg hμ (IsNormalLine.A M true (by omega) hA) ?_
    have h1 : form n e (coord n M) = 0 :=
      form_supp he ((supp_coord n M).mono (by omega) le_rfl) (by omega)
    have h2 : form n v (coord n M) = 1 := form_cc_one n _ _ (by omega) (by omega) (by omega)
    have hf : fvec n M true = coord n M := rfl
    rw [hf, siegel_mulVec, h1, h2]
    simp only [e, zero_smul, mul_zero, add_zero, one_smul, sub_neg_eq_add, smul_add, smul_smul,
      inv_mul_cancel₀ hμ, zero_add, sub_zero]
  · /- case (B1) -/
    have hr : M + (M - 1) = n := by simp only [rk] at hB1; omega
    have hMM : form n (coord n M) (coord n M) = 1 := form_cc_one n _ _ (by omega) (by omega) (by omega)
    have hMy : form n (coord n M) y = 0 := form_supp ((supp_coord n M).mono (by omega) le_rfl)
      (hy.mono (by omega) le_rfl) (by omega)
    have hyy : form n y y = 0 := form_supp hy (hy.mono (by omega) le_rfl) (by omega)
    rw [hMM, hMy, hyy] at hiso'
    have hc00 : c0 ≠ 0 := by
      intro h; rw [h] at hiso'
      have : μ * μ = 0 := by linear_combination hiso'
      exact hμ (mul_self_eq_zero.mp this)
    set α : ℂ := c0⁻¹ * μ with hαdef
    have hα : α * α = -1 := by
      rw [hαdef]
      field_simp
      linear_combination hiso'
    have hα0 : α ≠ 0 := mul_ne_zero (inv_ne_zero hc00) hμ
    obtain ⟨b, hb⟩ := sq_eq_neg_one hα
    set e : Vec n := c0⁻¹ • y
    set v : Vec n := (-α⁻¹) • coord n M
    have he : Supp e 1 (M - 1) := hy.smul _
    have hv : Supp v 1 M := ((supp_coord n M).mono (by omega) le_rfl).smul _
    have hg := siegel_mem_BL e v (M - 1) M he hv (by omega) (by omega)
      (form_supp he (he.mono (by omega) le_rfl) (by omega))
      (form_supp he (hv.mono (by omega) le_rfl) (by omega))
    refine line_normal_of hg hc00 (IsNormalLine.B1 b hn) ?_
    have hf0 : f0 n = coord n M := by rw [f0, hB1]
    have hℓ : sgnI b • f0 n + e0 n = α • coord n M + e0 n := by rw [hb, hf0]
    have hsℓ : Supp (sgnI b • f0 n + e0 n) 0 M := by
      rw [hℓ]
      exact (((supp_coord n M).smul _).mono (Nat.zero_le _) le_rfl).add
        ((supp_coord n 0).mono le_rfl (Nat.zero_le _))
    have h1 : form n e (sgnI b • f0 n + e0 n) = 0 := form_supp he hsℓ (by omega)
    have h2 : form n v (sgnI b • f0 n + e0 n) = -1 := by
      rw [hℓ]
      simp only [v, form_add_right, form_smul_left, form_smul_right, hMM]
      rw [form_comm n (coord n M) (e0 n), hcM]
      field_simp
      try ring
    rw [siegel_mulVec, h1, h2, hℓ]
    simp only [e, α, zero_smul, mul_zero, zero_mul, add_zero, sub_zero, smul_add, smul_smul,
      inv_mul_cancel₀ hc00, one_smul]
    module
  · /- case (B2) / (A) with `f_{-k}` -/
    have hMM : form n (coord n M) (coord n M) = 0 := form_cc_zero n _ _ (by omega) (by omega) (by omega)
    have hkM : form n (coord n k) (coord n M) = 1 := form_cc_one n _ _ (by omega) (by omega) (by omega)
    have hMy : ∀ z : Vec n, form n (coord n M) z = z ⟨k, by omega⟩ := by
      intro z
      rw [form_coord _ _ (by omega)]
      congr 1; ext; rw [sig_val']; simp only; rw [ite_eq_right (by omega)]; omega
    have hky : ∀ z : Vec n, Supp z 0 (n - k) → form n (coord n k) z = 0 := fun z hz =>
      form_supp ((supp_coord n k).mono hk le_rfl) hz (by omega)
    have hkk : form n (coord n k) (coord n k) = 0 := form_cc_zero n _ _ (by omega) (by omega) (by omega)
    have hfk : fvec n k false = coord n M := by rw [fvec_eq, fidx, hMk]; rfl
    rw [hMM, hMy] at hiso'
    by_cases hc00 : c0 = 0
    · /- `f_{-k}` -/
      subst hc00
      set e : Vec n := coord n k
      set v : Vec n := μ⁻¹ • y
      have he : Supp e 1 k := (supp_coord n k).mono hk le_rfl
      have hv : Supp v 1 (n - k) := (hy.smul _).mono le_rfl (by omega)
      have hg := siegel_mem_BL e v k (n - k) he hv hk' (by omega) hkk (hky v (hv.mono (by omega) le_rfl))
      refine line_normal_of hg hμ (IsNormalLine.A k false hk hk') ?_
      have h2 : form n v (coord n M) = v ⟨k, by omega⟩ := by rw [form_comm, hMy]
      have hco : v ⟨k, by omega⟩ + form n v v / 2 * 1 = 0 := by
        have h3 : form n v v = μ⁻¹ * μ⁻¹ * form n y y := by
          simp only [v, form_smul_left, form_smul_right]; ring
        have h4 : v ⟨k, by omega⟩ = μ⁻¹ * y ⟨k, by omega⟩ := rfl
        rw [h3, h4]
        have hinv : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ
        linear_combination (μ⁻¹ * μ⁻¹ / 2) * hiso' + (-(μ⁻¹ * y ⟨k, by omega⟩)) * hinv
      rw [hfk, siegel_mulVec, hkM, h2]
      have hyv : μ⁻¹ • ((0 : ℂ) • e0 n + μ • coord n M + y) = coord n M + v := by
        simp only [v, zero_smul, zero_add, smul_add, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      refine Eq.trans ?_ hyv.symm
      linear_combination (norm := module) -(hco • e)
    · /- `w_k` -/
      set l : ℂ := c0⁻¹ * μ with hldef
      have hl : l ≠ 0 := mul_ne_zero (inv_ne_zero hc00) hμ
      have hd := dmat_mem_BL n k hk hk' l hl
      set y' : Vec n := c0⁻¹ • y
      set e : Vec n := coord n k
      set v : Vec n := l⁻¹ • y'
      have hy' : Supp y' 1 (n - k) := (hy.smul _).mono le_rfl (by omega)
      have he : Supp e 1 k := (supp_coord n k).mono hk le_rfl
      have hv : Supp v 1 (n - k) := hy'.smul _
      have hS := siegel_mem_BL e v k (n - k) he hv hk' (by omega) hkk (hky v (hv.mono (by omega) le_rfl))
      refine line_normal_of (mul_mem_BL hS hd) hc00 (IsNormalLine.B2 k hk hk') ?_
      have hdw : dmat n k l *ᵥ wvec n k = (-(1 / 2 : ℂ) * l⁻¹) • coord n k + e0 n + l • coord n M := by
        funext x
        simp only [dmat, Matrix.mulVec_diagonal, wvec_apply3, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, e0, coord_apply]
        split_ifs <;> first | omega | ring
      have hk0' : form n (coord n k) (e0 n) = 0 := by
        rw [form_comm]; exact form_supp' (supp_coord n 0) he (by omega)
      have h1 : form n e (dmat n k l *ᵥ wvec n k) = l := by
        rw [hdw]
        simp only [e, form_add_right, form_smul_right, hkk, hkM, hk0']
        ring
      have hvk : form n v (coord n k) = 0 := by
        rw [form_comm]; exact hky v (hv.mono (by omega) le_rfl)
      have hv0 : form n v (e0 n) = 0 := by
        rw [form_comm]; exact form_supp' (supp_coord n 0) hv (by omega)
      have h2 : form n v (dmat n k l *ᵥ wvec n k) = y' ⟨k, by omega⟩ := by
        rw [hdw]
        simp only [form_add_right, form_smul_right, hvk, hv0]
        rw [form_comm n v, hMy]
        simp only [v, Pi.smul_apply, smul_eq_mul]
        field_simp
        try ring
      have hlv : l • v = y' := by simp only [v, smul_smul, mul_inv_cancel₀ hl, one_smul]
      have hiso2 : 1 + 2 * l * y' ⟨k, by omega⟩ + form n y' y' = 0 := by
        have h3 : form n y' y' = c0⁻¹ * c0⁻¹ * form n y y := by
          simp only [y', form_smul_left, form_smul_right]; ring
        have h4 : y' ⟨k, by omega⟩ = c0⁻¹ * y ⟨k, by omega⟩ := rfl
        rw [h3, h4, hldef]
        have hinv : c0⁻¹ * c0 = 1 := inv_mul_cancel₀ hc00
        linear_combination (c0⁻¹ * c0⁻¹) * hiso' - (1 + c0⁻¹ * c0) * hinv
      have hco : (-(1 / 2 : ℂ) * l⁻¹) - y' ⟨k, by omega⟩ - form n v v / 2 * l = 0 := by
        have h3 : form n v v = l⁻¹ * l⁻¹ * form n y' y' := by
          simp only [v, form_smul_left, form_smul_right]; ring
        rw [h3]
        have hinv : l⁻¹ * l = 1 := inv_mul_cancel₀ hl
        linear_combination (-(l⁻¹ / 2)) * hiso2 + (y' ⟨k, by omega⟩ - l⁻¹ / 2 * form n y' y') * hinv
      rw [← Matrix.mulVec_mulVec, siegel_mulVec, h1, h2, hdw, hlv]
      have hu' : c0⁻¹ • (c0 • e0 n + μ • coord n M + y) = e0 n + l • coord n M + y' := by
        simp only [y', l, smul_add, smul_smul, inv_mul_cancel₀ hc00, one_smul]
      rw [hu']
      linear_combination (norm := module) hco • e

end AutomorphicPeriods.HCMultiplicityOne.RS
