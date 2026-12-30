module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# `S_0 = ∏ O(I_j, ℂ)` and the parity bound (Lemma 8.66 of [MultOne] (ii),
(iii))

Paper label: Lemma 8.66 of [MultOne], the Iverson bracket of
Theorem 8.67 of [MultOne].

* `blockDiag_orth_iff`: a block diagonal matrix is orthogonal iff its blocks are (ii).
* `character_trivial_iff`: for blocks `O(n_j, ℂ)`, `n_j ≥ 1`, the character `∏_j det_j^{m_j}` is trivial iff every
  `m_j` is even.
* `finrank_fixedLine`: the invariants of a character on a line have dimension `[χ ≡ 1]`.
* `invDim_spopen`: `dim (𝓛 ⊗ det^{-e})^{S_0} = [μ^{(j)} + e even for all j]` (iii), and `parity_bracket`: this is
  `[k_1 ≡ ⋯ ≡ k_n ≡ e mod 2]` when the coordinates `k_i` of the bottom layer agree mod 2 with the block values
  `μ^{(j)}` (Lemma 8.62 of [MultOne], last assertion).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremAq

open Matrix Module

/-- The Iverson bracket `[p] ∈ ℕ` (classical). -/
noncomputable def iverson (p : Prop) : ℕ := @ite _ p (Classical.propDecidable p) 1 0

theorem iverson_of_true {p : Prop} (h : p) : iverson p = 1 := by simp [iverson, h]

theorem iverson_of_false {p : Prop} (h : ¬p) : iverson p = 0 := by simp [iverson, h]

theorem iverson_le_one (p : Prop) : iverson p ≤ 1 := by
  by_cases h : p <;> simp [iverson, h]

theorem iverson_eq_zero_iff (p : Prop) : iverson p = 0 ↔ ¬p := by
  by_cases h : p <;> simp [iverson, h]

/-- `[k_1 ≡ ⋯ ≡ k_n ≡ e mod 2]`. -/
noncomputable def parityInd {N : ℕ} (k : Fin N → ℤ) (e : ℤ) : ℕ := iverson (∀ i, k i % 2 = e % 2)

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ j, Fintype (m j)]
  [∀ j, DecidableEq (m j)]

/-- Lemma 8.66 of [MultOne] (ii): a block diagonal matrix is orthogonal iff its blocks are. -/
theorem blockDiag_orth_iff (M : ∀ j, Matrix (m j) (m j) ℂ) :
    (blockDiagonal' M)ᵀ * blockDiagonal' M = 1 ↔ ∀ j, (M j)ᵀ * M j = 1 := by
  rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
  constructor
  · intro h j
    exact congrFun (blockDiagonal'_injective h) j
  · intro h
    congr 1
    funext j
    exact h j

end Blocks

section Character

/-- The orthogonal group `O(n, ℂ)` as a set of matrices. -/
def OrthC (n : ℕ) : Type := {A : Matrix (Fin n) (Fin n) ℂ // Aᵀ * A = 1}

theorem det_orth {n : ℕ} (A : OrthC n) : A.1.det = 1 ∨ A.1.det = -1 := by
  have h := congrArg Matrix.det A.2
  rw [det_mul, det_transpose, det_one] at h
  have : (A.1.det - 1) * (A.1.det + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

/-- The reflection `diag(-1, 1, …, 1)` at the first coordinate of block `j` (`n ≥ 1`). -/
def refl (n : ℕ) (hn : 0 < n) : OrthC n :=
  ⟨Matrix.diagonal (Function.update (fun _ => (1 : ℂ)) ⟨0, hn⟩ (-1)), by
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases h : i = ⟨0, hn⟩
    · subst h; simp
    · simp [Function.update_of_ne h]⟩

theorem det_refl (n : ℕ) (hn : 0 < n) : (refl n hn).1.det = -1 := by
  show (Matrix.diagonal (Function.update (fun _ => (1 : ℂ)) (⟨0, hn⟩ : Fin n) (-1))).det = -1
  rw [det_diagonal, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro b _ hb
    simp [Function.update_of_ne hb]
  · simp

/-- The identity. -/
def idO (n : ℕ) : OrthC n := ⟨1, by simp⟩

theorem det_idO (n : ℕ) : (idO n).1.det = 1 := by simp [idO]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 8.66 of [MultOne] (iii), the character.** `∏_j det_j^{m_j}` is trivial on
`∏_j O(n_j, ℂ)` iff all `m_j`
are even (all `n_j ≥ 1`). Not mapped: a step of the printed proof of (iii); the row of the lemma is
`omitted`. -/
theorem character_trivial_iff (n : ι → ℕ) (hn : ∀ j, 0 < n j) (m : ι → ℤ) :
    (∀ g : ∀ j, OrthC (n j), ∏ j, (g j).1.det ^ (m j) = 1) ↔ ∀ j, Even (m j) := by
  constructor
  · intro h j0
    have := h (Function.update (fun j => idO (n j)) j0 (refl (n j0) (hn j0)))
    rw [Finset.prod_eq_single j0] at this
    · rw [Function.update_self, det_refl] at this
      by_contra hne
      rw [neg_one_zpow_eq_ite, ite_eq_right hne] at this
      norm_num at this
    · intro b _ hb
      rw [Function.update_of_ne hb, det_idO, one_zpow]
    · simp
  · intro h g
    refine Finset.prod_eq_one fun j _ => ?_
    rcases det_orth (g j) with h1 | h1 <;> rw [h1]
    · simp
    · exact (h j).neg_one_zpow

end Character

section Fixed

/-- The fixed vectors of the line `ℂ` under the character `χ`. -/
def fixedLine {G : Type*} (χ : G → ℂ) : Submodule ℂ ℂ where
  carrier := {v | ∀ g, χ g * v = v}
  add_mem' {a b} ha hb g := by simp [mul_add, ha g, hb g]
  zero_mem' g := by simp
  smul_mem' c v hv g := by
    simp only [smul_eq_mul, Set.mem_ofPred_eq] at hv ⊢
    rw [mul_left_comm, hv g]

/-- Invariants of a character on a line: `dim = [χ ≡ 1]`. -/
theorem finrank_fixedLine {G : Type*} (χ : G → ℂ) :
    Module.finrank ℂ (fixedLine χ) = iverson (∀ g, χ g = 1) := by
  by_cases h : ∀ g, χ g = 1
  · have : fixedLine χ = ⊤ := by
      refine eq_top_iff.mpr fun v _ g => ?_
      rw [h g, one_mul]
    rw [iverson_of_true h, this, finrank_top]
    exact Module.finrank_self ℂ
  · have hne : ¬ ∀ g, χ g = 1 := h
    push Not at h
    obtain ⟨g, hg⟩ := h
    have : fixedLine χ = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
      have := hv g
      have h2 : (χ g - 1) * v = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd (sub_eq_zero.mp h3) hg
      · exact h3
    rw [this, iverson_of_false hne]
    simp

/-- **Lemma 8.66 of [MultOne] (iii), the dimension.** `S_0 = ∏ O(n_j, ℂ)` acts on
`𝓛_{μ_K,x} ⊗ det^{-e}` by
`∏ det_j^{μ^{(j)} + e}`; its invariants have dimension `[μ^{(j)} + e even for all j]`. -/
theorem invDim_spopen {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ j, 0 < n j)
    (μ : ι → ℤ) (e : ℤ) :
    Module.finrank ℂ (fixedLine (fun g : ∀ j, OrthC (n j) => ∏ j, (g j).1.det ^ (μ j + e))) =
      iverson (∀ j, Even (μ j + e)) := by
  rw [finrank_fixedLine]
  exact congrArg iverson (propext (character_trivial_iff n hn (fun j => μ j + e)))

theorem even_add_iff_mod (a b : ℤ) : Even (a + b) ↔ a % 2 = b % 2 := by
  rw [Int.even_iff]; omega

/-- **`[k_1 ≡ ⋯ ≡ k_n ≡ e mod 2]` is the block bracket.** If the coordinates `k_i` agree mod `2` with the block
values `μ^{(j(i))}` and every block is non-empty, the two brackets coincide
(Lemma 8.66 of [MultOne] (iii), last
sentence of the proof). -/
theorem parity_bracket {ι : Type*} {N : ℕ} (blk : Fin N → ι) (hblk : Function.Surjective blk)
    (μ : ι → ℤ) (k : Fin N → ℤ) (hk : ∀ i, k i % 2 = μ (blk i) % 2) (e : ℤ) :
    (∀ i, k i % 2 = e % 2) ↔ ∀ j, Even (μ j + e) := by
  constructor
  · intro h j
    obtain ⟨i, rfl⟩ := hblk j
    rw [even_add_iff_mod, ← hk]
    exact h i
  · intro h i
    have := (even_add_iff_mod _ _).mp (h (blk i))
    rw [hk, this]

/-- `dim (𝓛 ⊗ det^{-e})^{S_0} = [k_1 ≡ ⋯ ≡ k_n ≡ e mod 2]` (Lemma 8.66 of [MultOne] (iii)). -/
theorem invDim_eq_parityInd {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → ℕ) (hn : ∀ j, 0 < n j)
    (blk : Fin N → ι) (hblk : Function.Surjective blk) (μ : ι → ℤ) (k : Fin N → ℤ)
    (hk : ∀ i, k i % 2 = μ (blk i) % 2) (e : ℤ) :
    Module.finrank ℂ (fixedLine (fun g : ∀ j, OrthC (n j) => ∏ j, (g j).1.det ^ (μ j + e))) =
      parityInd k e := by
  rw [invDim_spopen n hn]
  exact congrArg iverson (propext (parity_bracket blk hblk μ k hk e).symm)

end Fixed

end AutomorphicPeriods.HCMultiplicityOne.TheoremAq
