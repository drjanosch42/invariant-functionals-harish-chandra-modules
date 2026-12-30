module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Words

/-!
# Non-vacuity of the Harish-Chandra order combinatorics (`U(2,1) × U(1,1)`, `p = q = 1`, `n = 2`)

Four orders `(𝔒, γ)` of length `5`, GGP with `+`-interlacing, with the pair of minus marks of both shapes and
both `d₀ = 0` and `d₀ = 1`:

* `ex1`: `v⁺ w⁺ v⁺ v⁻ w⁻`, values `3, 5/2, 2, 1, 1/2`: pair `(v⁻ w⁻)`, `δ⁰ = 0`, `d₀ = 0`;
* `ex2`: `v⁺ w⁺ v⁺ v⁻ w⁻`, values `3, 5/2, 2, 1, -1/2`: `d₀ = 1`;
* `ex3`: `w⁻ v⁻ v⁺ w⁺ v⁺`, values `5/2, 2, 1, 1/2, 0`: pair `(w⁻ v⁻)`, `δ⁰ = 1`, `d₀ = 0`;
* `ex4`: `w⁻ v⁻ v⁺ w⁺ v⁺`, values `7/2, 2, 1, 1/2, 0`: `d₀ = 1`.
In each case `IsGGP`, `PlusInterlacing` and (by `hedictionary`) He's relation hold, and `d₀`, `δ⁰`, `W₀` are
computed.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP.NV

open Mark HCOrder

/-- Builds an order of type `(1,1)` from a list of marks and a list of values. -/
def mk11 (ms : List Mark) (vs : List ℚ)
    (anti : ∀ i j, i < j → j < 5 → vs.getD j 0 < vs.getD i 0)
    (coset : ∀ i, i < 5 → ∃ z : ℤ, vs.getD i 0 =
      z + (if ms.getD i vp = vp ∨ ms.getD i vp = vm then (((1 + 1 : ℕ) : ℚ)) / 2 else ((((1 + 1 : ℕ) : ℚ)) - 1) / 2))
    (c1 : Nat.count (fun i => i < 5 ∧ ms.getD i vp = vp) 5 = 2)
    (c2 : Nat.count (fun i => i < 5 ∧ ms.getD i vp = vm) 5 = 1)
    (c3 : Nat.count (fun i => i < 5 ∧ ms.getD i vp = wp) 5 = 1)
    (c4 : Nat.count (fun i => i < 5 ∧ ms.getD i vp = wm) 5 = 1) : HCOrder 1 1 where
  mark := fun i => ms.getD i vp
  val := fun i => vs.getD i 0
  anti := anti
  coset := coset
  nvp := c1
  nvm := c2
  nwp := c3
  nwm := c4

def ms12 : List Mark := [vp, wp, vp, vm, wm]
def ms34 : List Mark := [wm, vm, vp, wp, vp]

theorem anti_aux (vs : List ℚ) (h : vs.Pairwise (· > ·)) (hl : vs.length = 5) :
    ∀ i j, i < j → j < 5 → vs.getD j 0 < vs.getD i 0 := by
  intro i j hij hj
  have := List.pairwise_iff_getElem.mp h i j (by omega) (by omega) hij
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < vs.length),
    List.getElem?_eq_getElem (by omega : j < vs.length)] using this

def ex1 : HCOrder 1 1 := mk11 ms12 [3, 5/2, 2, 1, 1/2]
  (anti_aux _ (by norm_num [List.pairwise_cons]) rfl)
  (by
    intro i hi
    interval_cases i
    · exact ⟨2, by norm_num [ms12]⟩
    · exact ⟨2, by norm_num [ms12]⟩
    · exact ⟨1, by norm_num [ms12]⟩
    · exact ⟨0, by norm_num [ms12]⟩
    · exact ⟨0, by norm_num [ms12]⟩)
  (by decide) (by decide) (by decide) (by decide)

def ex2 : HCOrder 1 1 := mk11 ms12 [3, 5/2, 2, 1, -1/2]
  (anti_aux _ (by norm_num [List.pairwise_cons]) rfl)
  (by
    intro i hi
    interval_cases i
    · exact ⟨2, by norm_num [ms12]⟩
    · exact ⟨2, by norm_num [ms12]⟩
    · exact ⟨1, by norm_num [ms12]⟩
    · exact ⟨0, by norm_num [ms12]⟩
    · exact ⟨-1, by norm_num [ms12]⟩)
  (by decide) (by decide) (by decide) (by decide)

def ex3 : HCOrder 1 1 := mk11 ms34 [5/2, 2, 1, 1/2, 0]
  (anti_aux _ (by norm_num [List.pairwise_cons]) rfl)
  (by
    intro i hi
    interval_cases i
    · exact ⟨2, by norm_num [ms34]⟩
    · exact ⟨1, by norm_num [ms34]⟩
    · exact ⟨0, by norm_num [ms34]⟩
    · exact ⟨0, by norm_num [ms34]⟩
    · exact ⟨-1, by norm_num [ms34]⟩)
  (by decide) (by decide) (by decide) (by decide)

def ex4 : HCOrder 1 1 := mk11 ms34 [7/2, 2, 1, 1/2, 0]
  (anti_aux _ (by norm_num [List.pairwise_cons]) rfl)
  (by
    intro i hi
    interval_cases i
    · exact ⟨3, by norm_num [ms34]⟩
    · exact ⟨1, by norm_num [ms34]⟩
    · exact ⟨0, by norm_num [ms34]⟩
    · exact ⟨0, by norm_num [ms34]⟩
    · exact ⟨-1, by norm_num [ms34]⟩)
  (by decide) (by decide) (by decide) (by decide)

theorem ggp12 (o : HCOrder 1 1) (h : o.mark = fun i => ms12.getD i vp) : o.IsGGP ∧ o.PlusInterlacing := by
  constructor
  · intro i hi
    have : i < 5 := hi
    interval_cases i <;> simp [h, ms12, Mark.inA, Mark.inB]
  · intro i hi
    have : i < 5 := hi
    interval_cases i <;> simp [h, ms12, HCOrder.cnt, Nat.count_succ, N]

theorem ggp34 (o : HCOrder 1 1) (h : o.mark = fun i => ms34.getD i vp) : o.IsGGP ∧ o.PlusInterlacing := by
  constructor
  · intro i hi
    have : i < 5 := hi
    interval_cases i <;> simp [h, ms34, Mark.inA, Mark.inB]
  · intro i hi
    have : i < 5 := hi
    interval_cases i <;> simp [h, ms34, HCOrder.cnt, Nat.count_succ, N]

theorem ex1_ggp : ex1.IsGGP ∧ ex1.PlusInterlacing := ggp12 ex1 rfl
theorem ex2_ggp : ex2.IsGGP ∧ ex2.PlusInterlacing := ggp12 ex2 rfl
theorem ex3_ggp : ex3.IsGGP ∧ ex3.PlusInterlacing := ggp34 ex3 rfl
theorem ex4_ggp : ex4.IsGGP ∧ ex4.PlusInterlacing := ggp34 ex4 rfl

/-- He's relation holds in all four (by `hedictionary`). -/
theorem ex1_he : ex1.HeRelation := (hedictionary ex1).mpr ex1_ggp.1
theorem ex4_he : ex4.HeRelation := (hedictionary ex4).mpr ex4_ggp.1

theorem pos12 (o : HCOrder 1 1) (h : o.mark = fun i => ms12.getD i vp) :
    o.posOf vm 0 = 3 ∧ o.posOf wm 0 = 4 := by
  constructor
  · have := o.posOf_cnt vm (t := 3) (by decide) (by simp [h, ms12])
    rwa [show o.cnt vm 3 = 0 by simp [HCOrder.cnt, h, ms12, Nat.count_succ, N]] at this
  · have := o.posOf_cnt wm (t := 4) (by decide) (by simp [h, ms12])
    rwa [show o.cnt wm 4 = 0 by simp [HCOrder.cnt, h, ms12, Nat.count_succ, N]] at this

theorem pos34 (o : HCOrder 1 1) (h : o.mark = fun i => ms34.getD i vp) :
    o.posOf vm 0 = 1 ∧ o.posOf wm 0 = 0 := by
  constructor
  · have := o.posOf_cnt vm (t := 1) (by decide) (by simp [h, ms34])
    rwa [show o.cnt vm 1 = 0 by simp [HCOrder.cnt, h, ms34, Nat.count_succ, N]] at this
  · have := o.posOf_cnt wm (t := 0) (by decide) (by simp [h, ms34])
    rwa [show o.cnt wm 0 = 0 by simp [HCOrder.cnt]] at this

/-- `ex1`: `δ⁰ = 0`, `d₀ = 0`, `W₀ = 0`. -/
theorem ex1_d0 : ex1.delta0 0 = 0 ∧ ex1.d0 = 0 ∧ ex1.muPi 0 - ex1.muSig 0 = 0 := by
  obtain ⟨a, b⟩ := pos12 ex1 rfl
  have hv : ex1.gPi 0 = 1 := by unfold HCOrder.gPi; rw [a]; simp [ex1, mk11]
  have hw : ex1.gSig 0 = 1 / 2 := by unfold HCOrder.gSig; rw [b]; simp [ex1, mk11]
  have hr : ex1.cnt vp 3 = 2 := by simp [HCOrder.cnt, ex1, mk11, ms12, Nat.count_succ, N]
  have hs : ex1.cnt wp 4 = 1 := by simp [HCOrder.cnt, ex1, mk11, ms12, Nat.count_succ, N]
  have hd : ex1.delta0 0 = 0 := by simp [HCOrder.delta0, a, b, hr, hs]
  refine ⟨hd, ?_, ?_⟩
  · simp [HCOrder.d0, hv, hw]; norm_num
  · rw [HCOrder.muPi_sub_muSig, hv, hw, hd]; norm_num

/-- `ex2`: `δ⁰ = 0`, `d₀ = 1`, `W₀ = 1`. -/
theorem ex2_d0 : ex2.delta0 0 = 0 ∧ ex2.d0 = 1 ∧ ex2.muPi 0 - ex2.muSig 0 = 1 := by
  obtain ⟨a, b⟩ := pos12 ex2 rfl
  have hv : ex2.gPi 0 = 1 := by unfold HCOrder.gPi; rw [a]; simp [ex2, mk11]
  have hw : ex2.gSig 0 = -1 / 2 := by unfold HCOrder.gSig; rw [b]; simp [ex2, mk11]
  have hr : ex2.cnt vp 3 = 2 := by simp [HCOrder.cnt, ex2, mk11, ms12, Nat.count_succ, N]
  have hs : ex2.cnt wp 4 = 1 := by simp [HCOrder.cnt, ex2, mk11, ms12, Nat.count_succ, N]
  have hd : ex2.delta0 0 = 0 := by simp [HCOrder.delta0, a, b, hr, hs]
  refine ⟨hd, ?_, ?_⟩
  · simp [HCOrder.d0, hv, hw]; norm_num
  · rw [HCOrder.muPi_sub_muSig, hv, hw, hd]; norm_num

/-- `ex3`: pair `(w⁻ v⁻)`, `δ⁰ = 1`, `d₀ = 0`, `W₀ = 0`. -/
theorem ex3_d0 : ex3.delta0 0 = 1 ∧ ex3.d0 = 0 ∧ ex3.muPi 0 - ex3.muSig 0 = 0 := by
  obtain ⟨a, b⟩ := pos34 ex3 rfl
  have hv : ex3.gPi 0 = 2 := by unfold HCOrder.gPi; rw [a]; simp [ex3, mk11]
  have hw : ex3.gSig 0 = 5 / 2 := by unfold HCOrder.gSig; rw [b]; simp [ex3, mk11]
  have hr : ex3.cnt vp 1 = 0 := by simp [HCOrder.cnt, ex3, mk11, ms34, Nat.count_succ, N]
  have hs : ex3.cnt wp 0 = 0 := by simp [HCOrder.cnt]
  have hd : ex3.delta0 0 = 1 := by simp [HCOrder.delta0, a, b, hr, hs]
  refine ⟨hd, ?_, ?_⟩
  · simp [HCOrder.d0, hv, hw]; norm_num
  · rw [HCOrder.muPi_sub_muSig, hv, hw, hd]; norm_num

/-- `ex4`: `δ⁰ = 1`, `d₀ = 1`, `W₀ = -1`. -/
theorem ex4_d0 : ex4.delta0 0 = 1 ∧ ex4.d0 = 1 ∧ ex4.muPi 0 - ex4.muSig 0 = -1 := by
  obtain ⟨a, b⟩ := pos34 ex4 rfl
  have hv : ex4.gPi 0 = 2 := by unfold HCOrder.gPi; rw [a]; simp [ex4, mk11]
  have hw : ex4.gSig 0 = 7 / 2 := by unfold HCOrder.gSig; rw [b]; simp [ex4, mk11]
  have hr : ex4.cnt vp 1 = 0 := by simp [HCOrder.cnt, ex4, mk11, ms34, Nat.count_succ, N]
  have hs : ex4.cnt wp 0 = 0 := by simp [HCOrder.cnt]
  have hd : ex4.delta0 0 = 1 := by simp [HCOrder.delta0, a, b, hr, hs]
  refine ⟨hd, ?_, ?_⟩
  · simp [HCOrder.d0, hv, hw]; norm_num
  · rw [HCOrder.muPi_sub_muSig, hv, hw, hd]; norm_num

end AutomorphicPeriods.HCMultiplicityOne.GGP.NV
