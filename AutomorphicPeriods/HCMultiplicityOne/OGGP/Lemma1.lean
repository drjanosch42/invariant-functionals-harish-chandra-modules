module

public import AutomorphicPeriods.HCMultiplicityOne.OGGP.Lemma3

/-!
# Lemma 8.74 of [MultOne] (isotropy collapse) and Proposition 8.76 of [MultOne]

Paper label: Lemma 8.74 of [MultOne] and Proposition 8.76 of [MultOne] (`oggp_theorem2`).

Lemma 8.74 of [MultOne]: `Z_y = R_y = E_top(p) ∩ E_top(x′)` at every `y = (p, x′)`
(`Zy_eq`, `Ry_eq`), and Proposition 8.76 of [MultOne] (`oggp_theorem2`): the cocharacter `φ(p)` of
Theorem 8.10 of [MultOne] has `⟨φ, β⟩ ≥ 1` on the `T_C`-weights of `Z_y` and `R_y` at every non-open
orbit, and
`Z_{y₀} = R_{y₀} = 0` at the open orbit(s). Restrictions: only `x′ = V_•` is treated, and `Z_y`, `R_y`
are the displayed definitions of Proposition 8.76 of [MultOne] (see the docstring of `oggp_theorem2`).

Lemma 8.74 of [MultOne] is proved as in the paper: `Z_y = E_top ∩ V_r` by isotropy of
`E_top(p)` (the `e₀`-coefficient
`c` of `ξ ∈ Z_y` has `c² = (ξ, ξ) = 0`); `R_y ⊇ E_top ∩ V_r` by isotropy, and `R_y ⊆ E_top ∩ V_r`
by maximality of `E_top(p)` (for `m` odd `E_top^⟂ = E_top`, RS `orth_span_flag`; for `m` even an
isotropic subspace has dimension `≤ ⌊(m+1)/2⌋ = dim E_top`) instead of the dimension count of the
paper `dim R_y − dim Z_y = 0` (F4); same statement.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.OGGP

open AutomorphicPeriods.HCMultiplicityOne.RS Matrix

/-! ### Isotropy -/

lemma Etop_le_orth {n : ℕ} (p : Rep n) : Etop p ≤ orth n (Etop p) := by
  intro u hu
  rw [Etop, mem_orth_span]
  intro w hw
  have : Etop p ≤ LinearMap.ker ((formB n) w) := by
    rw [Etop, Submodule.span_le]
    intro x hx
    simp only [SetLike.mem_coe, LinearMap.mem_ker, formB_apply]
    exact flagVecs_isotropic p w hw x hx
  simpa [formB_apply] using this hu

lemma Etop_isotropic {n : ℕ} (p : Rep n) {u v : Vec n} (hu : u ∈ Etop p) (hv : v ∈ Etop p) :
    form n u v = 0 :=
  Etop_le_orth p hv u hu

lemma sig_val (n : ℕ) (x : Fin (n + 1)) :
    ((sig n x : Fin (n + 1)) : ℕ) = if (x : ℕ) = 0 then 0 else n + 1 - (x : ℕ) := rfl

lemma form_self_eq {n : ℕ} (v : Vec n) (x₀ : Fin (n + 1))
    (h : ∀ x, x ≠ x₀ → v x * v (sig n x) = 0) : form n v v = v x₀ * v (sig n x₀) := by
  rw [form_eq, Finset.sum_eq_single x₀ (fun x _ hx => h x hx) (by simp)]

/-! ### Lemma 1 -/

/-- **Lemma 8.74 of [MultOne]**, `Z`-part:
`Z_y = {ξ ∈ E_top(p) : pr ξ ∈ V_r} = E_top(p) ∩ V_r`. Trust: d* (Theorem U (1), (2) as
`T_𝒞`-modules is an untracked [d] entry of the row; open gap D-HCMultiplicityOne-38: `Zy` is the display derived by
Theorem U (1), (2); carrier `p`). -/
theorem Zy_eq {n : ℕ} (p : Rep n) : Zy p = ((Etop p ⊓ Vr n : Submodule ℂ (Vec n)) : Set (Vec n)) := by
  ext ξ
  simp only [Zy, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_inf]
  constructor
  · rintro ⟨hE, hV⟩
    have hpr : ∀ x : Fin (n + 1), (x : ℕ) ≠ 0 → prV n ξ x = ξ x := fun x hx => ite_eq_right hx
    have hiso := Etop_isotropic p hE hE
    rw [form_self_eq ξ 0 (fun x hx => ?_)] at hiso
    · have h0 : ξ 0 = 0 := by
        have e : sig n 0 = 0 := Fin.ext (by simp [sig_val])
        rw [e] at hiso
        exact mul_self_eq_zero.1 hiso
      refine ⟨hE, fun x hx => ?_⟩
      have hx0 : (x : ℕ) ≠ 0 := fun e => hx (by rw [show x = 0 from Fin.ext e]; exact h0)
      exact hV x (by rw [hpr x hx0]; exact hx)
    · have hx0 : (x : ℕ) ≠ 0 := fun e => hx (Fin.ext e)
      by_cases h1 : ξ x = 0
      · rw [h1, zero_mul]
      by_cases h2 : ξ (sig n x) = 0
      · rw [h2, mul_zero]
      exfalso
      have b1 := hV x (by rw [hpr x hx0]; exact h1)
      have hs0 : ((sig n x : Fin (n + 1)) : ℕ) ≠ 0 := by
        rw [sig_val, ite_eq_right hx0]; have := x.isLt; omega
      have b2 := hV _ (by rw [hpr _ hs0]; exact h2)
      rw [sig_val, ite_eq_right hx0] at b2
      simp only [rk] at b1 b2
      omega
  · rintro ⟨hE, hV⟩
    refine ⟨hE, ?_⟩
    have : prV n ξ = ξ := by
      funext x
      unfold prV
      split_ifs with h
      · rw [show x = 0 from Fin.ext h, Vr_zero hV]
      · rfl
    rw [this]; exact hV

lemma finrank_Etop {n : ℕ} (p : Rep n) : Module.finrank ℂ (Etop p) = dd n := by
  have hW : Etop p = Submodule.span ℂ (Set.range (flagVecs p).get) := by
    rw [Etop, Set.range_list_get]
  rw [hW, finrank_span_eq_card (flagVecs_linearIndependent p), Fintype.card_fin, flagVecs_length]

/-- An isotropic subspace of `V` (dimension `n + 1`) has dimension `≤ (n+1)/2`. -/
lemma finrank_isotropic_le {n : ℕ} (U : Submodule ℂ (Vec n)) (hU : U ≤ orth n U) :
    2 * Module.finrank ℂ U ≤ n + 1 := by
  have h1 := Submodule.finrank_mono hU
  rw [orth_eq_orthogonal, LinearMap.BilinForm.finrank_orthogonal (formB_nondegenerate n),
    Module.finrank_fin_fun] at h1
  have h2 := Submodule.finrank_le U
  rw [Module.finrank_fin_fun] at h2
  omega

/-- **Lemma 8.74 of [MultOne]**, `R`-part:
`R_y = V_m ∩ E_top(p)^⟂ ∩ V_{m−r} = E_top(p) ∩ V_r`. -/
theorem Ry_eq {n : ℕ} (p : Rep n) : Ry p = ((Etop p ⊓ Vr n : Submodule ℂ (Vec n)) : Set (Vec n)) := by
  ext v
  simp only [Ry, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_inf]
  constructor
  · rintro ⟨hM, hO⟩
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- `n = 2r`: `v ∈ V_r` is isotropic and `⟂ E_top`; maximality of `E_top`
      have hV : v ∈ Vr n := by
        intro x hx; have := hM x hx; simp only [rk] at this ⊢; omega
      have hvv : form n v v = 0 := by
        rw [form_eq]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : v x = 0
        · rw [h1, zero_mul]
        by_cases h2 : v (sig n x) = 0
        · rw [h2, mul_zero]
        exfalso
        have b1 := hV x h1
        have b2 := hV _ h2
        rw [sig_val, ite_eq_right (by omega)] at b2
        simp only [rk] at b1 b2
        omega
      set U := Etop p ⊔ Submodule.span ℂ {v} with hUdef
      have hU : U ≤ orth n U := by
        intro u hu w hw
        obtain ⟨e₁, he₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.1 hu
        obtain ⟨e₂, he₂, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hw
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 hy₁
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
        have h12 := Etop_isotropic p he₂ he₁
        have hv1 : form n v e₁ = 0 := by rw [form_comm]; exact hO e₁ he₁
        have hv2 : form n e₂ v = 0 := hO e₂ he₂
        simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, h12, hv1, hv2,
          hvv, mul_zero, add_zero]
      have hle : Etop p ≤ U := le_sup_left
      have hfin := finrank_isotropic_le U hU
      have heq : Etop p = U := Submodule.eq_of_le_of_finrank_le hle (by
        rw [finrank_Etop]; simp only [dd]; omega)
      have hvU : v ∈ U := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
      exact ⟨heq ▸ hvU, hV⟩
    · -- `n = 2r+1`: `E_top^⟂ = E_top`, then the `f₀`-coordinate vanishes by isotropy
      have hE : v ∈ Etop p := by
        have := orth_span_flag p (by simp only [dd]; omega)
        rw [Etop, ← this]; exact hO
      have hiso := Etop_isotropic p hE hE
      have hr1 : r + 1 < n + 1 := by omega
      rw [form_self_eq v ⟨r + 1, hr1⟩ (fun x hx => ?_)] at hiso
      · have e : sig n ⟨r + 1, hr1⟩ = ⟨r + 1, hr1⟩ := Fin.ext (by rw [sig_val]; simp; omega)
        rw [e] at hiso
        have h0 := mul_self_eq_zero.1 hiso
        refine ⟨hE, fun x hx => ?_⟩
        have := hM x hx
        have hxr : (x : ℕ) ≠ r + 1 := fun e' => hx (by rw [show x = ⟨r + 1, hr1⟩ from Fin.ext e']; exact h0)
        simp only [rk] at this ⊢; omega
      · by_cases h1 : v x = 0
        · rw [h1, zero_mul]
        by_cases h2 : v (sig n x) = 0
        · rw [h2, mul_zero]
        exfalso
        have hx' : (x : ℕ) ≠ r + 1 := fun e => hx (Fin.ext e)
        have b1 := hM x h1
        have b2 := hM _ h2
        rw [sig_val, ite_eq_right (by omega)] at b2
        simp only [rk] at b1 b2
        omega
  · rintro ⟨hE, hV⟩
    refine ⟨fun x hx => ?_, Etop_le_orth p hE⟩
    have := hV x hx; simp only [rk] at this ⊢; omega

/-! ### Theorem 2 -/

lemma pair_of_mem_Pspan {n : ℕ} (p : Rep n) (φ : Fin (rk n) → ℤ) (c : ℤ)
    (hφ : ∀ a ∈ Pset p, c ≤ φ a) (ξ : Vec n) (hξ : ξ ∈ Etop p ⊓ Vr n) :
    ∀ x, ξ x ≠ 0 → c ≤ pair n φ x := by
  intro x hx
  obtain ⟨hE, hV⟩ := Submodule.mem_inf.1 hξ
  obtain ⟨a, ha, hxa⟩ := Etop_Vr_support p ξ hE hV x hx
  rw [pair_pos n φ x a hxa]
  exact hφ a ha

/-- **Proposition 8.76 of [MultOne]** (orthogonal GGP `SO(m+1,1) × SO(m,1)`, RS size `m = n` here),
**restricted to `x′ = V_•`** (the second component of `Q_σ`, `m` even, is not covered) and with
`Z_y`, `R_y` **taken as the displayed definitions** (their identification with Theorem 7.1 of [MultOne]
(3) is not formalized). Let `p` be any representative `RS.Rep n` of Theorem 8.6 of [MultOne] and
`φ = phiRS p` the cocharacter of the proof of Theorem 8.10 of [MultOne]. Then
* `φ` is as in Theorem 8.10 of [MultOne] (`GoodPhi`: support `T_C`, signed permutation of
  `1, …, dim T_C`,
  (a) `≥ 1` on `N_C^*`, `≥ 1` on the RS space `Z(p)`, `≥ 0` on `R(p)`, (d) `≥ 0` on `𝔲_C`);
* (1) if the orbit is open (`dim T_C = 0`, Theorem 8.6 of [MultOne] (iii)), then
  `Z_y = R_y = 0`;
* (2) `⟨φ, β⟩ ≥ 1` for every `T_C`-weight `β` of `Z_y` and of `R_y` (support form `VecPairsGE`, as
  `RS.PairsGE`; trivially true at the open orbit), i.e. (LP′)(b) and the strict form of (c).
Here `Z_y = Zy p`, `R_y = Ry p` (display of Proposition 8.76 of [MultOne], from Theorem 7.1 of [MultOne]
(3)). "Open" is encoded as `TCcoords p = ∅`
(⇔ `IsOpenType`); that these are the open orbits is Theorem 8.6 of [MultOne] (iii), used,
not formalized. Of the
"together with Theorem 8.10 of [MultOne]" sentence only (a), (d) are stated (`GoodPhi`), not `S₀ = 1`
and (O). Trust: d* (Theorem U (1), (2) and Theorem rsorbits (iii) are untracked [d] entries of the
row; open gap D-HCMultiplicityOne-38: `Zy`, `Ry` and "open" encode printed results; carrier `p`). -/
theorem oggp_theorem2 {n : ℕ} (p : Rep n) :
    GoodPhi p (phiRS p) ∧
    (TCcoords p = ∅ → (∀ ξ ∈ Zy p, ξ = 0) ∧ (∀ ξ ∈ Ry p, ξ = 0)) ∧
    VecPairsGE (phiRS p) (Zy p) 1 ∧ VecPairsGE (phiRS p) (Ry p) 1 := by
  have hZ : VecPairsGE (phiRS p) (Zy p) 1 := by
    intro ξ hξ
    rw [Zy_eq] at hξ
    exact pair_of_mem_Pspan p _ 1 (phiRS_ge_one p) ξ hξ
  have hR : VecPairsGE (phiRS p) (Ry p) 1 := by
    intro ξ hξ
    rw [Ry_eq] at hξ
    exact pair_of_mem_Pspan p _ 1 (phiRS_ge_one p) ξ hξ
  refine ⟨goodPhi_phiRS p, fun hT => ?_, hZ, hR⟩
  have hP : Pset p = ∅ := Pset_eq_empty_of_open p ((TCcoords_eq_empty_iff p).1 hT)
  have hzero : ∀ ξ ∈ ((Etop p ⊓ Vr n : Submodule ℂ (Vec n)) : Set (Vec n)), ξ = 0 := by
    intro ξ hξ
    rw [SetLike.mem_coe, Etop_inf_Vr, Pspan, hP, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot] at hξ
    exact hξ
  exact ⟨fun ξ hξ => hzero ξ (Zy_eq p ▸ hξ), fun ξ hξ => hzero ξ (Ry_eq p ▸ hξ)⟩

end AutomorphicPeriods.HCMultiplicityOne.OGGP
