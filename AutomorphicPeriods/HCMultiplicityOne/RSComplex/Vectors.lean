module

public import AutomorphicPeriods.HCMultiplicityOne.RSComplex.Inclusion

/-!
# The quotient `N^{+,*}_𝒞 / 𝔲_𝒞` has at least `dim T_𝒞` weights

Paper labels: Proposition 8.27 of [MultOne] (ii)
(the dimension count `dim N_𝒞^* = dim S_𝒞`), Lemma 8.16 of [MultOne] (iii), (iv),
Corollary 8.30 of [MultOne].

For each `i ∈ I_act` there is a weight `β_i = ±e_i` (`+` on `I₊`, `-` on `I₋`) and an explicit element `v_i` of
`N^{+,*} ∩ (weight β_i)` outside `incl(𝔲_𝒞)`; hence `mult_𝔲(β_i) + 1 ≤ mult_{N^{+,*}}(β_i)`. The three kinds of
vectors: `i ∈ I₋`: `c_{k₀} ⊗ c_i^* - Σ_{l∈𝖲, l>i} c_l ⊗ c_i^*`; `i ∈ I₊`, `ς⁻¹ i < k₀`: `c_i ⊗ c_{k₀}^*`;
`i ∈ I₊`, `ς⁻¹ i > k₀`: `c_i ⊗ c_{l_*}^*` with `i ≺ l_*`, `l_* ∈ 𝖲`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RSComplex

open AutomorphicPeriods.HCMultiplicityOne.GGP

variable {p : ℕ} (d : OrbitDatum p) (K : Type*) [Field K]

/-- A vector of `N^{+,*}` of weight `β` outside the image of `incl` on `Ustar` gives
`mult_𝔲(β) + 1 ≤ mult_{N^{+,*}}(β)` (Proposition 8.27 of [MultOne] (ii)).
Source: Proposition 8.27 of [MultOne] (ii). -/
theorem succ_le_of_vector {β : Wt p} {v : Coef p K} (hv : v ∈ Nstar d K) (hw : v ∈ Wsp d K β)
    (hn : ∀ X ∈ Ustar d K, incl d K X ≠ v) : multU d K β + 1 ≤ multN d K β := by
  unfold multU multN
  let g : ↥(Ustar d K ⊓ WspU d K β) →ₗ[K] ↥(Nstar d K ⊓ Wsp d K β) :=
    (incl d K).restrict (fun X hX => ⟨incl_mem_Nstar d K hX.1, incl_mem_Wsp d K hX.2⟩)
  have hg : Function.Injective g := by
    intro X Y h
    apply Subtype.ext
    apply incl_injective d K
    exact congrArg Subtype.val h
  have hlt : LinearMap.range g < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, LinearMap.range_eq_top]
    intro hs
    obtain ⟨⟨X, hX⟩, hXe⟩ := hs ⟨v, ⟨hv, hw⟩⟩
    exact hn X hX.1 (congrArg Subtype.val hXe)
  have := Submodule.finrank_lt hlt.ne
  rw [LinearMap.finrank_range_of_inj hg] at this
  omega

theorem ev_of_mem_S {l : Fin p} (h : (l : ℕ) ∈ d.S) : ev d l = 0 := by simp [ev, h]

theorem not_mem_S_of_Iact {i : ℕ} (h : i ∈ d.Iact) : i ∉ d.S := ((OrbitDatum.mem_Iact d).mp h).2

/-- `i ∈ I₋`, `l ∈ 𝖲`, `i < l` give `ς⁻¹ l < ς⁻¹ i` (Lemma 8.16 of [MultOne] (iv)). Source:
Lemma 8.16 of [MultOne] (iv). -/
theorem sinv_lt_of_Iminus {i : Fin p} (hM : (i : ℕ) ∈ d.Iminus) {l : Fin p} (hl : (l : ℕ) ∈ d.S)
    (hil : (i : ℕ) < l) : d.sinv l < d.sinv i := by
  have h := ((OrbitDatum.ggpphi d).2.2.2.2.2 i hM).2 l hl
  by_contra hc
  apply h
  refine ⟨hil, ?_⟩
  have hne : d.sinv i ≠ d.sinv l := fun e => by
    have := d.sinv_inj i l i.2 l.2 e
    omega
  omega

/-- The vector for `i ∈ I₋`. -/
def vMinus (i : Fin p) : Coef p K := fun a b =>
  match a, b with
  | _, none => 0
  | none, some j => if j = i then 1 else 0
  | some l, some j => if j = i ∧ (l : ℕ) ∈ d.S ∧ (i : ℕ) < l then -1 else 0

theorem vMinus_mem_Nstar {i : Fin p} (hM : (i : ℕ) ∈ d.Iminus) : vMinus d K i ∈ Nstar d K := by
  have hk := ((OrbitDatum.ggpphi d).2.2.2.2.2 i hM).1
  have hiS : (i : ℕ) ∉ d.S := not_mem_S_of_Iact d ((OrbitDatum.mem_Iminus d).mp hM).1
  refine ⟨fun a b hlt => ?_, fun i' j' hj => ?_⟩
  · cases b with
    | none => cases a <;> rfl
    | some j =>
      cases a with
      | none =>
        simp only [vMinus]
        split_ifs with h
        · subst h
          simp only [posn] at hlt
          omega
        · rfl
      | some l =>
        simp only [vMinus]
        split_ifs with h
        · obtain ⟨rfl, hl, hil⟩ := h
          simp only [posn] at hlt
          have := sinv_lt_of_Iminus d hM hl hil
          omega
        · rfl
  · unfold eqN
    by_cases hji : j' = i
    · rw [hji] at hj ⊢
      by_cases hS : (i' : ℕ) ∈ d.S
      · have hii : (i : ℕ) < i' := by
          have : (i : ℕ) ≤ i' := hj
          have : (i : ℕ) ≠ i' := fun e => hiS (e ▸ hS)
          omega
        have hlt := sinv_lt_of_Iminus d hM hS hii
        simp [vMinus, hS, hlt, hk, hii]
      · simp [vMinus, hS]
    · simp [vMinus, hji]

theorem vMinus_mem_Wsp {i : Fin p} : vMinus d K i ∈ Wsp d K (-ev d i) := by
  intro a b hab
  cases b with
  | none => exact absurd rfl hab
  | some j =>
    cases a with
    | none =>
      simp only [vMinus] at hab
      split_ifs at hab with h
      · subst h; simp [wpos]
      · exact absurd rfl hab
    | some l =>
      simp only [vMinus] at hab
      split_ifs at hab with h
      · obtain ⟨rfl, hl, _⟩ := h
        simp [wpos, ev_of_mem_S d hl]
      · exact absurd rfl hab

/-- For `i ∈ I₋`: `mult_𝔲(-e_i) + 1 ≤ mult_{N^{+,*}}(-e_i)`. -/
theorem succ_le_Iminus {i : Fin p} (hM : (i : ℕ) ∈ d.Iminus) :
    multU d K (-ev d i) + 1 ≤ multN d K (-ev d i) :=
  succ_le_of_vector d K (vMinus_mem_Nstar d K hM) (vMinus_mem_Wsp d K) (by
    intro X _ h
    have := congrFun (congrFun h none) (some i)
    simp [incl, inclFun, vMinus] at this)

/-- The vector for `i ∈ I₊`, `ς⁻¹ i < k₀`: `c_i ⊗ c_{k₀}^*`. -/
def vPlusLow (i : Fin p) : Coef p K := fun a b => if a = some i ∧ b = none then 1 else 0

theorem succ_le_IplusLow {i : Fin p} (hlow : d.sinv i < d.k0) :
    multU d K (ev d i) + 1 ≤ multN d K (ev d i) := by
  refine succ_le_of_vector d K (v := vPlusLow K i) ⟨fun a b hlt => ?_, fun i' j' _ => ?_⟩ (fun a b hab => ?_) ?_
  · by_cases h : a = some i ∧ b = none
    · obtain ⟨rfl, rfl⟩ := h
      simp [posn] at hlt
      omega
    · simp [vPlusLow, h]
  · simp [eqN, vPlusLow]
  · by_cases h : a = some i ∧ b = none
    · obtain ⟨rfl, rfl⟩ := h
      simp [wpos]
    · simp [vPlusLow, h] at hab
  · intro X _ h
    have h1 : ∀ j, X i j = 0 := fun j => by
      have := congrFun (congrFun h (some i)) (some j)
      simpa [incl, inclFun, vPlusLow] using this
    have := congrFun (congrFun h (some i)) none
    simp [incl, inclFun, vPlusLow, h1] at this

/-- The vector for `i ∈ I₊`, `ς⁻¹ i > k₀`: `c_i ⊗ c_l^*`, `l ∈ 𝖲`, `i ≺ l`. -/
def vPlusHigh (i l : Fin p) : Coef p K := fun a b => if a = some i ∧ b = some l then 1 else 0

theorem succ_le_IplusHigh {i l : Fin p} (hk : d.k0 < d.sinv i) (hiS : (i : ℕ) ∉ d.S) (hl : (l : ℕ) ∈ d.S)
    (hil : d.prec i l) : multU d K (ev d i) + 1 ≤ multN d K (ev d i) := by
  refine succ_le_of_vector d K (v := vPlusHigh K i l) ⟨fun a b hlt => ?_, fun i' j' hj => ?_⟩
    (fun a b hab => ?_) ?_
  · by_cases h : a = some i ∧ b = some l
    · obtain ⟨rfl, rfl⟩ := h
      simp only [posn] at hlt
      exact absurd hil.2 hlt
    · simp [vPlusHigh, h]
  · unfold eqN
    have h1 : ¬ (i' = i ∧ j' = l) := by
      rintro ⟨rfl, rfl⟩
      have := hil.1
      rw [Fin.le_def] at hj
      omega
    simp [vPlusHigh, h1]
  · by_cases h : a = some i ∧ b = some l
    · obtain ⟨rfl, rfl⟩ := h
      simp [wpos, ev_of_mem_S d hl]
    · simp [vPlusHigh, h] at hab
  · intro X hX h
    have h1 : ∀ j, X i j = if j = l then 1 else 0 := fun j => by
      have := congrFun (congrFun h (some i)) (some j)
      simpa [incl, inclFun, vPlusHigh] using this
    have hs := hX.2 i hk hiS
    rw [Finset.sum_eq_single l] at hs
    · rw [h1 l] at hs; simp at hs
    · intro j _ hj; rw [h1 j]; simp [hj]
    · intro hn; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hil⟩) hn

/-- The weight `β_i = ±e_i` (`+` for `i ∈ I₊`, `-` for `i ∈ I₋`). -/
noncomputable def betaOf (i : Fin p) : Wt p := by
  classical
  exact if (i : ℕ) ∈ d.Iplus then ev d i else -ev d i

/-- **One extra weight per active index**: for `i ∈ I_act`, `mult_𝔲(β_i) + 1 ≤ mult_{N^{+,*}}(β_i)`
(Proposition 8.27 of [MultOne] (ii), Lemma 8.16 of [MultOne] (iii), (iv)).
Source: Lemma 8.16 of [MultOne] (iii),(iv). -/
theorem succ_le_betaOf {i : Fin p} (hi : (i : ℕ) ∈ d.Iact) :
    multU d K (betaOf d i) + 1 ≤ multN d K (betaOf d i) := by
  classical
  have hiS := not_mem_S_of_Iact d hi
  by_cases hP : (i : ℕ) ∈ d.Iplus
  · have : betaOf d i = ev d i := by simp [betaOf, hP]
    rw [this]
    by_cases hlow : d.sinv i < d.k0
    · exact succ_le_IplusLow d K hlow
    · have hk : d.k0 < d.sinv i := by
        have := d.sinv_ne i i.2
        omega
      obtain ⟨l, hl, hil⟩ := (OrbitDatum.ggpphi d).2.2.2.2.1 i hP hk
      exact succ_le_IplusHigh d K hk hiS (l := ⟨l, (d.S_sub l hl).1⟩) hl hil
  · have : betaOf d i = -ev d i := by simp [betaOf, hP]
    rw [this]
    exact succ_le_Iminus d K ((OrbitDatum.mem_Iminus d).mpr ⟨hi, hP⟩)

/-- `i ↦ β_i` is injective on `I_act`. -/
theorem betaOf_injOn {i j : Fin p} (hi : (i : ℕ) ∈ d.Iact) (hj : (j : ℕ) ∈ d.Iact)
    (h : betaOf d i = betaOf d j) : i = j := by
  classical
  have hiS := not_mem_S_of_Iact d hi
  have hjS := not_mem_S_of_Iact d hj
  by_contra hne
  have := congrFun h i
  unfold betaOf at this
  by_cases h1 : (i : ℕ) ∈ d.Iplus <;> by_cases h2 : (j : ℕ) ∈ d.Iplus <;>
    simp [h1, h2, ev, hiS, hjS, hne] at this

end AutomorphicPeriods.HCMultiplicityOne.RSComplex
