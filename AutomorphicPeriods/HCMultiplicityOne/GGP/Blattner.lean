module

public import Mathlib

/-!
# The interlacing determinant in the proof of Proposition 8.80 of [MultOne]

In the proof of Proposition 8.80 of [MultOne] ("Odd `n = 2k + 1`"), Blattner's formula for a
discrete series of `SO_0(2k,1)` with lowest `K`-type `Λ` reduces, for `ν` with `ν_k > 0`, to the determinant
`det(1[x_j ≥ y_i])_{i,j}` of a `0/1` matrix, with `x = ν + ρ_c`, `y = Λ + ρ_c` strictly decreasing, and the paper
asserts that it is `1` if `x_i ≥ y_i > x_{i+1}` for all `i` and `0` otherwise. This file proves that
combinatorial assertion for strictly decreasing integer sequences (`det_interlace`). Blattner's formula itself
(Hecht–Schmid, Invent. Math. 1975, Theorem (1.3)) is not formalized.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

open Finset

/-- The `0/1` matrix `(1[x_j ≥ y_i])_{i,j}`. -/
def blattnerMat {k : ℕ} (x y : Fin k → ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if y i ≤ x j then 1 else 0

/-- `x_i ≥ y_i > x_{i+1}` for all `i` (with no condition `x_{k+1}`). -/
def Interlaces {k : ℕ} (x y : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, y i ≤ x i ∧ ∀ h : i.val + 1 < k, x ⟨i.val + 1, h⟩ < y i

variable {k : ℕ} {x y : Fin k → ℤ}

lemma det_blattner_of_interlaces (hx : StrictAnti x) (h : Interlaces x y) :
    (blattnerMat x y).det = 1 := by
  have hM : ∀ i j : Fin k, blattnerMat x y i j = if j ≤ i then 1 else 0 := by
    intro i j
    unfold blattnerMat
    simp only [Matrix.of_apply]
    by_cases hji : j ≤ i
    · have : y i ≤ x j := (h i).1.trans (hx.antitone hji)
      simp [hji, this]
    · have hlt : i < j := not_le.mp hji
      have hk : i.val + 1 < k := by have := j.2; have := Fin.lt_def.mp hlt; omega
      have h1 : x j ≤ x ⟨i.val + 1, hk⟩ := hx.antitone (by rw [Fin.le_def]; exact hlt)
      have h2 := (h i).2 hk
      have : ¬ y i ≤ x j := by omega
      simp [hji, this]
  have htri : (blattnerMat x y).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    rw [hM]
    simp [not_le.mpr hij']
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp [hM]

lemma det_blattner_of_not_interlaces (hx : StrictAnti x) (hy : StrictAnti y) (h : ¬ Interlaces x y) :
    (blattnerMat x y).det = 0 := by
  by_contra hdet
  -- rows are non-zero and pairwise distinct
  have hnz : ∀ i, ∃ j, y i ≤ x j := by
    intro i
    by_contra hc
    push Not at hc
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [blattnerMat, not_le.mpr (hc j)])
  set c : Fin k → ℕ := fun i => #(univ.filter fun j => y i ≤ x j) with hc
  have hsub : ∀ i i', i < i' → (univ.filter fun j => y i ≤ x j) ⊆ (univ.filter fun j => y i' ≤ x j) := by
    intro i i' hii' j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact (hy hii').le.trans hj
  have hne : ∀ i i', i < i' → ∃ j, y i' ≤ x j ∧ ¬ y i ≤ x j := by
    intro i i' hii'
    by_contra hc'
    push Not at hc'
    apply hdet
    refine Matrix.det_zero_of_row_eq (ne_of_lt hii') ?_
    ext j
    simp only [blattnerMat, Matrix.of_apply]
    by_cases h1 : y i ≤ x j
    · simp [h1, (hy hii').le.trans h1]
    · have : ¬ y i' ≤ x j := fun h2 => h1 (hc' j h2)
      simp [h1, this]
  have hcs : StrictMono c := by
    intro i i' hii'
    apply Finset.card_lt_card
    refine ⟨hsub i i' hii', fun hsup => ?_⟩
    obtain ⟨j, hj1, hj2⟩ := hne i i' hii'
    exact hj2 (by simpa using hsup (by simpa using hj1))
  have hc1 : ∀ i, 1 ≤ c i := fun i => by
    obtain ⟨j, hj⟩ := hnz i
    exact Finset.card_pos.mpr ⟨j, by simpa using hj⟩
  have hck : ∀ i, c i ≤ k := fun i => by
    simpa using Finset.card_le_univ (univ.filter fun j => y i ≤ x j)
  -- c i = i + 1
  have hlow : ∀ i : Fin k, i.val + 1 ≤ c i := by
    intro i
    have : #(Finset.Iic i) ≤ #(Finset.Icc 1 (c i)) := by
      refine Finset.card_le_card_of_injOn c (fun a ha => ?_) (hcs.injective.injOn)
      simp only [Finset.coe_Iic, Set.mem_Iic] at ha
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨hc1 a, hcs.monotone ha⟩
    simpa using this
  have hup : ∀ i : Fin k, c i ≤ i.val + 1 := by
    intro i
    have : #(Finset.Ici i) ≤ #(Finset.Icc (c i) k) := by
      refine Finset.card_le_card_of_injOn c (fun a ha => ?_) (hcs.injective.injOn)
      simp only [Finset.coe_Ici, Set.mem_Ici] at ha
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨hcs.monotone ha, hck a⟩
    simp only [Fin.card_Ici, Nat.card_Icc] at this
    have := hck i
    have := i.2
    omega
  -- hence the interlacing, contradicting `h`
  apply h
  intro i
  have hi : c i = i.val + 1 := le_antisymm (hup i) (hlow i)
  have hi' : #(univ.filter fun j => y i ≤ x j) = i.val + 1 := hi
  have hdown : ∀ a b : Fin k, a ≤ b → y i ≤ x b → y i ≤ x a := fun a b hab hb =>
    hb.trans (hx.antitone hab)
  constructor
  · by_contra hlt
    push Not at hlt
    -- the set is contained in `{j < i}`
    have hsubset : (univ.filter fun j => y i ≤ x j) ⊆ Finset.Iio i := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hji
      exact absurd (hdown i j (not_lt.mp hji) hj) (not_le.mpr hlt)
    have := Finset.card_le_card hsubset
    simp only [Fin.card_Iio] at this
    omega
  · intro hk
    by_contra hge
    push Not at hge
    have hsupset : (Finset.Iic (⟨i.val + 1, hk⟩ : Fin k)) ⊆ (univ.filter fun j => y i ≤ x j) := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp only [mem_filter, mem_univ, true_and]
      exact hdown j _ hj hge
    have := Finset.card_le_card hsupset
    simp only [Fin.card_Iic] at this
    omega

open scoped Classical in
/-- **The interlacing determinant** (Proposition 8.80 of [MultOne], odd case): for strictly
decreasing
`x, y`, `det(1[x_j ≥ y_i]) = 1` if `x_i ≥ y_i > x_{i+1}` for all `i`, and `0` otherwise.
Not mapped: a step of the printed proof of Proposition 8.80 of [MultOne]; the row of the
proposition
is `omitted` (D-HCMultiplicityOne-34, withdrawn). -/
theorem det_interlace (hx : StrictAnti x) (hy : StrictAnti y) :
    (blattnerMat x y).det = if Interlaces x y then 1 else 0 := by
  by_cases h : Interlaces x y
  · simp only [h, ↓reduceIte]; exact det_blattner_of_interlaces hx h
  · simp only [h, ↓reduceIte]; exact det_blattner_of_not_interlaces hx hy h

end AutomorphicPeriods.HCMultiplicityOne.GGP
