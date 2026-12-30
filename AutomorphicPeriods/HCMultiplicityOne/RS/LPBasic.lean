module

public import AutomorphicPeriods.HCMultiplicityOne.RS.Torus

/-!
# Theorem 8.10 of [MultOne]: general lemmas

Pairings, weight components, the torus `T_C` of the recursive cases, and the base cases.
Source: Theorem 8.10 of [MultOne].
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-! #### Pairings -/

lemma pair_add (n : ℕ) (φ ψ : Fin (rk n) → ℤ) (x : Fin (n + 1)) :
    pair n (φ + ψ) x = pair n φ x + pair n ψ x := by
  simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma pair_pos (n : ℕ) (φ : Fin (rk n) → ℤ) (x : Fin (n + 1)) (a : Fin (rk n))
    (h : (x : ℕ) = a + 1) : pair n φ x = φ a := by
  unfold pair
  rw [Finset.sum_eq_single a]
  · simp [wt, h]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ a := fun e => hb (Fin.ext e)
    have := b.isLt; have := a.isLt
    simp only [rk] at *
    simp only [wt]; split_ifs <;> first | (exfalso; omega) | simp
  · simp

lemma pair_neg (n : ℕ) (φ : Fin (rk n) → ℤ) (x : Fin (n + 1)) (a : Fin (rk n))
    (h : (x : ℕ) = n - a) : pair n φ x = - φ a := by
  unfold pair
  have := a.isLt
  simp only [rk] at *
  rw [Finset.sum_eq_single a]
  · simp only [wt, h]; rw [ite_eq_right (by omega)]; simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ a := fun e => hb (Fin.ext e)
    have := b.isLt
    simp only [rk] at *
    simp only [wt]; split_ifs <;> first | (exfalso; omega) | simp
  · simp

lemma pair_mid (n : ℕ) (φ : Fin (rk n) → ℤ) (x : Fin (n + 1))
    (h : ∀ a : Fin (rk n), (x : ℕ) ≠ a + 1 ∧ (x : ℕ) ≠ n - a) : pair n φ x = 0 := by
  unfold pair
  refine Finset.sum_eq_zero fun a _ => ?_
  simp [wt, (h a).1, (h a).2]

/-- Every coordinate pairs with at most one coordinate of `φ`. -/
lemma pair_shape (n : ℕ) (x : Fin (n + 1)) :
    (∃ a : Fin (rk n), ∀ φ, pair n φ x = φ a) ∨ (∃ a : Fin (rk n), ∀ φ, pair n φ x = - φ a) ∨
      (∀ φ, pair n φ x = 0) := by
  by_cases h1 : ∃ a : Fin (rk n), (x : ℕ) = a + 1
  · obtain ⟨a, ha⟩ := h1
    exact Or.inl ⟨a, fun φ => pair_pos n φ x a ha⟩
  by_cases h2 : ∃ a : Fin (rk n), (x : ℕ) = n - a
  · obtain ⟨a, ha⟩ := h2
    exact Or.inr (Or.inl ⟨a, fun φ => pair_neg n φ x a ha⟩)
  push Not at h1 h2
  exact Or.inr (Or.inr fun φ => pair_mid n φ x fun a => ⟨h1 a, h2 a⟩)

/-- The combination step of cases (A) and (B2). -/
lemma pair_combine {n : ℕ} (ψ χ : Fin (rk n) → ℤ) (S : ℤ)
    (hS : 0 ≤ S) (hdis : ∀ a, ψ a = 0 ∨ χ a = 0) (hχ : ∀ a, -S ≤ χ a ∧ χ a ≤ S)
    (hψ : ∀ a, ψ a ≠ 0 → S + 1 ≤ ψ a ∨ ψ a ≤ -(S + 1)) (x y : Fin (n + 1))
    (h : 1 ≤ pair n ψ x - pair n ψ y) : 1 ≤ pair n (ψ + χ) x - pair n (ψ + χ) y := by
  rw [pair_add, pair_add]
  have key : ∀ z : Fin (n + 1), (pair n ψ z = 0 ∨ pair n χ z = 0) ∧
      (-S ≤ pair n χ z ∧ pair n χ z ≤ S) ∧
      (pair n ψ z ≠ 0 → S + 1 ≤ pair n ψ z ∨ pair n ψ z ≤ -(S + 1)) := by
    intro z
    rcases pair_shape n z with ⟨a, ha⟩ | ⟨a, ha⟩ | ha
    · rw [ha, ha]
      exact ⟨hdis a, hχ a, hψ a⟩
    · rw [ha, ha]
      have := hdis a; have := hχ a
      refine ⟨by omega, by omega, fun h' => ?_⟩
      rcases hψ a (by omega) with h'' | h'' <;> omega
    · rw [ha, ha]
      exact ⟨Or.inl rfl, ⟨by omega, hS⟩, fun h => absurd rfl h⟩
  obtain ⟨a1, a2, a3⟩ := key x
  obtain ⟨b1, b2, b3⟩ := key y
  by_cases hx : pair n ψ x = 0 <;> by_cases hy : pair n ψ y = 0
  · omega
  · rcases b3 hy with h' | h' <;> rcases a1 with h'' | h'' <;> rcases b1 with h''' | h''' <;> omega
  · rcases a3 hx with h' | h' <;> rcases a1 with h'' | h'' <;> rcases b1 with h''' | h''' <;> omega
  · rcases a1 with h'' | h'' <;> rcases b1 with h''' | h''' <;> omega

/-! #### `cochar` and the torus -/

lemma zpow_sum' {G : Type*} [CommGroup G] {ι : Type*} [DecidableEq ι] (z : G) (s : Finset ι)
    (f : ι → ℤ) : z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, _root_.zpow_add, ih]

lemma cochar_eq_torusElt (n : ℕ) (φ : Fin (rk n) → ℤ) (z : ℂˣ) :
    cochar n φ z = torusElt n (fun a => z ^ φ a) := by
  unfold cochar torusElt
  congr 1
  funext x
  congr 1
  simp only [pair, ← _root_.zpow_mul]
  exact zpow_sum' z _ _

lemma cochar_zero (n : ℕ) (z : ℂˣ) : cochar n 0 z = 1 := by
  unfold cochar
  simp [pair]

lemma good_iff_TC {n : ℕ} (p : Rep n) (t : Fin (rk n) → ℂˣ) :
    Good (torusElt n t) (flagVecs p) ↔ ∀ a, a ∉ TCcoords p → t a = 1 := by
  obtain ⟨J, hJ, _⟩ := torus_structure p
  have e : TCcoords p = J := by
    ext a
    constructor
    · intro h
      by_contra ha
      have := (hJ _).mp ((stabilizes_iff_good p _).mp (cochar_single n a (-1) ▸ h (-1))) a ha
      rw [Pi.mulSingle_eq_same] at this
      have h' := congrArg Units.val this
      norm_num at h'
    · intro ha z
      rw [cochar_single, stabilizes_iff_good, hJ]
      intro b hb
      have hne : b ≠ a := fun h => hb (by rw [h]; exact ha)
      simp [hne]
  rw [e]
  exact hJ t

lemma stab_of_support {n : ℕ} (p : Rep n) (φ : Fin (rk n) → ℤ)
    (h : ∀ a, a ∉ TCcoords p → φ a = 0) (z : ℂˣ) : Stabilizes p (cochar n φ z) := by
  rw [cochar_eq_torusElt, stabilizes_iff_good, good_iff_TC]
  intro a ha
  simp [h a ha]

lemma mem_TC_iff {n : ℕ} (p : Rep n) (a : Fin (rk n)) :
    a ∈ TCcoords p ↔ ∀ z : ℂˣ, Good (torusElt n (Pi.mulSingle a z)) (flagVecs p) := by
  unfold TCcoords
  simp only [Set.mem_ofPred_eq, cochar_single, stabilizes_iff_good]

/-! #### Weight components of the four spaces -/

lemma comp_apply (n : ℕ) (ψ : Fin (rk n) → ℤ) (β : ℤ) (X : Mat n) (x y : Fin (n + 1)) :
    comp n ψ β X x y = if pair n ψ x - pair n ψ y = β then X x y else 0 := rfl

lemma comp_adj (n : ℕ) (ψ : Fin (rk n) → ℤ) (β : ℤ) (X : Mat n) :
    adj n (comp n ψ β X) = comp n ψ β (adj n X) := by
  ext x y
  rw [adj_apply, comp_apply, comp_apply, adj_apply, pair_sig, pair_sig]
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

lemma comp_kpi (n : ℕ) (ψ : Fin (rk n) → ℤ) (β : ℤ) (X : Mat n) (h : X ∈ kpi n) :
    comp n ψ β X ∈ kpi n := by
  show adj n _ = _
  rw [comp_adj, show adj n X = -X from h]
  ext x y
  simp only [comp_apply, Matrix.neg_apply]
  split_ifs <;> simp

lemma comp_pbig (n : ℕ) (ψ : Fin (rk n) → ℤ) (β : ℤ) (X : Mat n) (h : X ∈ pbig n) :
    comp n ψ β X ∈ pbig n := by
  show adj n _ = _
  rw [comp_adj, show adj n X = X from h]

lemma comp_glVn (n : ℕ) (ψ : Fin (rk n) → ℤ) (β : ℤ) (X : Mat n) (h : X ∈ glVn n) :
    comp n ψ β X ∈ glVn n := by
  intro x
  simp only [comp_apply, (h x).1, (h x).2, ite_self, and_self]

lemma comp_bx (n : ℕ) (ψ : Fin (rk n) → ℤ) (β : ℤ) (X : Mat n) (h : X ∈ bx n) :
    comp n ψ β X ∈ bx n :=
  ⟨comp_glVn n ψ β X h.1, fun x y hxy => by simp only [comp_apply, h.2 x y hxy, ite_self]⟩

lemma comp_ux (n : ℕ) (ψ : Fin (rk n) → ℤ) (β : ℤ) (X : Mat n) (h : X ∈ ux n) :
    comp n ψ β X ∈ ux n :=
  ⟨comp_glVn n ψ β X h.1, fun x y hxy => by simp only [comp_apply, h.2 x y hxy, ite_self]⟩

lemma trace_comp0 (n : ℕ) (ψ : Fin (rk n) → ℤ) (X W : Mat n) :
    Matrix.trace (comp n ψ 0 X * W) = Matrix.trace (X * comp n ψ 0 W) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, comp_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : pair n ψ x - pair n ψ y = 0
  · rw [ite_eq_left h, ite_eq_left (by linarith)]
  · rw [ite_eq_right h, ite_eq_right (by intro h'; apply h; linarith)]; simp

lemma comp_trOrth (n : ℕ) (ψ : Fin (rk n) → ℤ) (S : Set (Mat n))
    (hS : ∀ W ∈ S, comp n ψ 0 W ∈ S) (X : Mat n) (h : X ∈ trOrth n S) :
    comp n ψ 0 X ∈ trOrth n S := by
  intro W hW
  rw [trace_comp0]
  exact h _ (hS W hW)

/-- A subspace stable under conjugation by `ψ(z)` is stable under weight components. -/
lemma comp_mem_of_conj {n : ℕ} (P : Mat n → Prop) (ψ : Fin (rk n) → ℤ)
    (hadd : ∀ X Y, P X → P Y → P (X + Y)) (hsmul : ∀ (c : ℂ) X, P X → P (c • X))
    (hconj : ∀ (z : ℂˣ) X, P X → P (cochar n ψ z * X * cochar n ψ z⁻¹))
    (β : ℤ) (X : Mat n) (hX : P X) : P (comp n ψ β X) := by
  suffices ∀ s : Finset ℤ, ∀ X, P X →
      (∀ x y, X x y ≠ 0 → pair n ψ x - pair n ψ y = β ∨ pair n ψ x - pair n ψ y ∈ s) →
      P (comp n ψ β X) by
    exact this (Finset.univ.image fun q : Fin (n + 1) × Fin (n + 1) =>
      pair n ψ q.1 - pair n ψ q.2) X hX
      (fun x y _ => Or.inr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩))
  intro s
  induction s using Finset.induction with
  | empty =>
    intro X hX h
    have : comp n ψ β X = X := by
      ext x y
      unfold comp
      split_ifs with hd
      · rfl
      · by_contra hne
        rcases h x y (Ne.symm hne) with h | h
        · exact hd h
        · simp at h
    rwa [this]
  | insert γ s hγ ih =>
    intro X hX h
    by_cases hγβ : γ = β
    · refine ih X hX fun x y hxy => ?_
      rcases h x y hxy with h | h
      · exact Or.inl h
      · rcases Finset.mem_insert.mp h with h | h
        · exact Or.inl (h.trans hγβ)
        · exact Or.inr h
    let z : ℂˣ := Units.mk0 2 two_ne_zero
    set X' := cochar n ψ z * X * cochar n ψ z⁻¹ + (-((2 : ℂ) ^ γ)) • X with hX'
    have happ : ∀ x y, X' x y = ((2 : ℂ) ^ (pair n ψ x - pair n ψ y) - 2 ^ γ) * X x y := by
      intro x y
      rw [hX', Matrix.add_apply, Matrix.smul_apply, cochar_conj_apply]
      simp only [z, Units.val_mk0, smul_eq_mul]
      ring
    have hX'P : P X' := hadd _ _ (hconj z X hX) (hsmul _ X hX)
    have h' := ih X' hX'P (fun x y hxy => by
      rw [happ] at hxy
      have h1 := left_ne_zero_of_mul hxy
      rcases h x y (right_ne_zero_of_mul hxy) with h | h
      · exact Or.inl h
      · rcases Finset.mem_insert.mp h with h | h
        · rw [h, sub_self] at h1; exact absurd rfl h1
        · exact Or.inr h)
    have hne : (2 : ℂ) ^ β - 2 ^ γ ≠ 0 := by
      rw [sub_ne_zero]
      exact fun e => hγβ (two_zpow_injective e).symm
    have e : comp n ψ β X = ((2 : ℂ) ^ β - 2 ^ γ)⁻¹ • comp n ψ β X' := by
      ext x y
      rw [Matrix.smul_apply]
      unfold comp
      split_ifs with hd
      · rw [happ, hd, smul_eq_mul, inv_mul_cancel_left₀ hne]
      · rw [smul_zero]
    rw [e]
    exact hsmul _ _ h'

lemma bp_comp {n : ℕ} (p : Rep n) (ψ : Fin (rk n) → ℤ) (hψ : ∀ z : ℂˣ, Stabilizes p (cochar n ψ z))
    (β : ℤ) (X : Mat n) (hX : X ∈ bp p) : comp n ψ β X ∈ bp p := by
  refine comp_mem_of_conj (fun X => X ∈ bp p) ψ ?_ ?_ ?_ β X hX
  · intro X Y hX hY k hk v hv
    rw [Matrix.add_mulVec]
    exact add_mem (hX k hk v hv) (hY k hk v hv)
  · intro c X hX k hk v hv
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (hX k hk v hv)
  · intro z X hX k hk v hv
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hψ z k hk _ (hX k hk _ (hψ z⁻¹ k hk v hv))

lemma bL_comp (n : ℕ) (ψ : Fin (rk n) → ℤ) (W : Mat n) (h : W ∈ bL n) : comp n ψ 0 W ∈ bL n :=
  ⟨⟨comp_kpi n ψ 0 W h.1.1, comp_glVn n ψ 0 W h.1.2⟩, comp_bx n ψ 0 W h.2⟩

lemma psbx_comp (n : ℕ) (ψ : Fin (rk n) → ℤ) (W : Mat n) (h : W ∈ psmall n ∩ bx n) :
    comp n ψ 0 W ∈ psmall n ∩ bx n :=
  ⟨⟨comp_pbig n ψ 0 W h.1.1, comp_glVn n ψ 0 W h.1.2⟩, comp_bx n ψ 0 W h.2⟩

lemma Nstar_comp {n : ℕ} (p : Rep n) (ψ : Fin (rk n) → ℤ)
    (hψ : ∀ z : ℂˣ, Stabilizes p (cochar n ψ z)) (X : Mat n) (h : X ∈ Nstar p) :
    comp n ψ 0 X ∈ Nstar p :=
  ⟨⟨up_comp p ψ hψ 0 X h.1.1, comp_kpi n ψ 0 X h.1.2⟩,
    comp_trOrth n ψ _ (bL_comp n ψ) X h.2⟩

lemma Zsp_comp {n : ℕ} (p : Rep n) (ψ : Fin (rk n) → ℤ)
    (hψ : ∀ z : ℂˣ, Stabilizes p (cochar n ψ z)) (X : Mat n) (h : X ∈ Zsp p) :
    comp n ψ 0 X ∈ Zsp p :=
  ⟨⟨up_comp p ψ hψ 0 X h.1.1, comp_pbig n ψ 0 X h.1.2⟩,
    comp_trOrth n ψ _ (psbx_comp n ψ) X h.2⟩

lemma Rsp_comp {n : ℕ} (p : Rep n) (ψ : Fin (rk n) → ℤ)
    (hψ : ∀ z : ℂˣ, Stabilizes p (cochar n ψ z)) (X : Mat n) (h : X ∈ Rsp p) :
    comp n ψ 0 X ∈ Rsp p :=
  ⟨⟨⟨comp_pbig n ψ 0 X h.1.1.1, comp_glVn n ψ 0 X h.1.1.2⟩, comp_bx n ψ 0 X h.1.2⟩,
    bp_comp p ψ hψ 0 X h.2⟩

lemma uC_comp {n : ℕ} (p : Rep n) (ψ : Fin (rk n) → ℤ)
    (hψ : ∀ z : ℂˣ, Stabilizes p (cochar n ψ z)) (X : Mat n) (h : X ∈ uC p) :
    comp n ψ 0 X ∈ uC p :=
  ⟨⟨⟨comp_kpi n ψ 0 X h.1.1.1, comp_glVn n ψ 0 X h.1.1.2⟩, comp_ux n ψ 0 X h.1.2⟩,
    bp_comp p ψ hψ 0 X h.2⟩

/-- Reduction to the weight-`0` part: if `ψ ≥ 0` on a component-stable space, `ψ ≥ 1` implies
`φ ≥ c`, and `φ ≥ c` holds on the weight-`0` part, then `φ ≥ c` holds. -/
lemma pairsGE_of_split {n : ℕ} (S : Set (Mat n)) (ψ φ : Fin (rk n) → ℤ) (c : ℤ)
    (hcomp : ∀ X ∈ S, comp n ψ 0 X ∈ S)
    (hpos : ∀ X ∈ S, ∀ x y, X x y ≠ 0 → 0 ≤ pair n ψ x - pair n ψ y)
    (hone : ∀ X ∈ S, ∀ x y, X x y ≠ 0 → 1 ≤ pair n ψ x - pair n ψ y →
      c ≤ pair n φ x - pair n φ y)
    (hzero : ∀ Y ∈ S, (∀ x y, Y x y ≠ 0 → pair n ψ x - pair n ψ y = 0) →
      ∀ x y, Y x y ≠ 0 → c ≤ pair n φ x - pair n φ y) :
    PairsGE φ S c := by
  intro X hX x y hne
  have h0 := hpos X hX x y hne
  rcases lt_or_eq_of_le h0 with h | h
  · exact hone X hX x y hne (by omega)
  · refine hzero _ (hcomp X hX) (fun x' y' h' => ?_) x y ?_
    · rw [comp_apply] at h'
      by_contra hc
      exact h' (ite_eq_right hc)
    · rw [comp_apply, ite_eq_left h.symm]; exact hne

/-! #### The goal predicate -/

/-- The conclusion of Theorem 8.10 of [MultOne] for one representative, with `φ(z)` stabilizing `p`
replaced by the support condition (equivalent by `stab_of_support`). -/
def GoodPhi {n : ℕ} (p : Rep n) (φ : Fin (rk n) → ℤ) : Prop :=
  {a | φ a ≠ 0} = TCcoords p ∧
  Set.BijOn (fun a => (φ a).natAbs) (TCcoords p) (Set.Icc 1 (Nat.card (TCcoords p))) ∧
  PairsGE φ (Nstar p) 1 ∧ PairsGE φ (Zsp p) 1 ∧ PairsGE φ (Rsp p) 0 ∧ PairsGE φ (uC p) 0

lemma GoodPhi.stab {n : ℕ} {p : Rep n} {φ : Fin (rk n) → ℤ} (h : GoodPhi p φ) (z : ℂˣ) :
    Stabilizes p (cochar n φ z) := by
  refine stab_of_support p φ (fun a ha => ?_) z
  by_contra hne
  exact ha (h.1 ▸ hne)

lemma GoodPhi.bound {n : ℕ} {p : Rep n} {φ : Fin (rk n) → ℤ} (h : GoodPhi p φ) (a : Fin (rk n)) :
    -(Nat.card (TCcoords p) : ℤ) ≤ φ a ∧ φ a ≤ Nat.card (TCcoords p) := by
  by_cases ha : φ a = 0
  · rw [ha]; omega
  have hm : a ∈ TCcoords p := h.1 ▸ ha
  have := (h.2.1.mapsTo hm).2
  have e : ((φ a).natAbs : ℤ) ≤ Nat.card (TCcoords p) := by exact_mod_cast this
  omega

end AutomorphicPeriods.HCMultiplicityOne.RS
