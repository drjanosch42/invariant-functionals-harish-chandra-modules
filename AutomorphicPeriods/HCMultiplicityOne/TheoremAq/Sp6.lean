module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremAq.Parity

/-!
# The `Sp_6(ℝ)` consequences (Corollary 8.68 of [MultOne])

Paper label: Corollary 8.68 of [MultOne].

`n = 3`, weights in `ℤ³` (coordinates `e_1, e_2, e_3` of `𝔱`). The roots of `𝔰` are `±(e_i + e_j)`, `i ≤ j`; those
of `𝔨` are `e_i - e_j`, `i ≠ j`. For `ξ ∈ ℤ³` (the three cases `(1,1,-1)`, `(1,-1,-1)`, `(1,0,-1)`):
* `uS ξ` = the weights of `𝔲 ∩ 𝔰` (roots of `𝔰` with `⟨ξ, α⟩ > 0`), `twoRhoS ξ = 2ρ(𝔲 ∩ 𝔰)` their sum;
* `lS ξ`, `lK ξ` = the non-compact, compact roots of `𝔩_𝔮` (`⟨ξ, α⟩ = 0`);
* `bottomK t ξ = tξ + 2ρ(𝔲 ∩ 𝔰)`, the highest weight `k` of the bottom layer
  (Lemma 8.62 of [MultOne]).
Proved: the three lists of weights and `2ρ(𝔲 ∩ 𝔰)` as displayed in the proof of the corollary; the non-compact and
compact root counts of `𝔩_𝔮` (`U(2,1)`: 4 and 2; `U(1,1) × Sp_2(ℝ)`: 4 and 0); `λ ⊥ Δ(𝔩_𝔮)`, `⟨λ, 2e_1⟩ ≥ 0` give
`λ = tξ`, `t ≥ 0` (admissible integral `λ`); the parities: `[k_1 ≡ k_2 ≡ k_3 ≡ e]` is `0` for the two `U(2,1)` cases
and `[t odd][e even]` for `U(1,1) × Sp_2(ℝ)`. The identification of `L_𝔮` with `U(2,1)`,
`U(1,1) × Sp_2(ℝ)` is by these root counts only.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremAq

/-- Weights `(a_1, a_2, a_3)` in the coordinates `e_1, e_2, e_3`. -/
abbrev Wt : Type := ℤ × ℤ × ℤ

def addW (a b : Wt) : Wt := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def negW (a : Wt) : Wt := (-a.1, -a.2.1, -a.2.2)

def smulW (t : ℤ) (a : Wt) : Wt := (t * a.1, t * a.2.1, t * a.2.2)

def dotW (a b : Wt) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The weights `e_i + e_j`, `i ≤ j`, of `𝔭⁺ ≅ Sym² ℂ³`. -/
def sPlus : List Wt := [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]

/-- The roots of `𝔰 = 𝔭⁺ ⊕ 𝔭⁻`. -/
def sRoots : List Wt := sPlus ++ sPlus.map negW

/-- The roots `e_i - e_j`, `i ≠ j`, of `𝔨`. -/
def kRoots : List Wt := [(1, -1, 0), (-1, 1, 0), (1, 0, -1), (-1, 0, 1), (0, 1, -1), (0, -1, 1)]

/-- Weights of `𝔲 ∩ 𝔰` for `ξ`. -/
def uS (ξ : Wt) : List Wt := sRoots.filter fun α => 0 < dotW ξ α

/-- `2ρ(𝔲 ∩ 𝔰)`. -/
def twoRhoS (ξ : Wt) : Wt := (uS ξ).foldl addW (0, 0, 0)

/-- Non-compact roots of `𝔩_𝔮`. -/
def lS (ξ : Wt) : List Wt := sRoots.filter fun α => dotW ξ α = 0

/-- Compact roots of `𝔩_𝔮`. -/
def lK (ξ : Wt) : List Wt := kRoots.filter fun α => dotW ξ α = 0

/-- Highest weight `k = λ + 2ρ(𝔲 ∩ 𝔰)` of the bottom layer, for `λ = tξ`. -/
def bottomK (t : ℤ) (ξ : Wt) : Wt := addW (smulW t ξ) (twoRhoS ξ)

/-- The three cases of Corollary 8.68 of [MultOne]. -/
def ξ₁ : Wt := (1, 1, -1)
def ξ₂ : Wt := (1, -1, -1)
def ξ₃ : Wt := (1, 0, -1)

/-- `Δ(𝔲 ∩ 𝔨) ⊆ Δ_K^+` iff `ξ` is weakly decreasing. -/
theorem ξ_decreasing : (ξ₁.1 ≥ ξ₁.2.1 ∧ ξ₁.2.1 ≥ ξ₁.2.2) ∧ (ξ₂.1 ≥ ξ₂.2.1 ∧ ξ₂.2.1 ≥ ξ₂.2.2) ∧
    (ξ₃.1 ≥ ξ₃.2.1 ∧ ξ₃.2.1 ≥ ξ₃.2.2) := by decide

/-! ### Roots of `𝔩_𝔮` and weights of `𝔲 ∩ 𝔰` (proof of Corollary 8.68 of [MultOne]) -/

theorem lS_ξ₁ : lS ξ₁ = [(1, 0, 1), (0, 1, 1), (-1, 0, -1), (0, -1, -1)] := by decide
theorem lK_ξ₁ : lK ξ₁ = [(1, -1, 0), (-1, 1, 0)] := by decide
theorem lS_ξ₂ : lS ξ₂ = [(1, 1, 0), (1, 0, 1), (-1, -1, 0), (-1, 0, -1)] := by decide
theorem lK_ξ₂ : lK ξ₂ = [(0, 1, -1), (0, -1, 1)] := by decide
theorem lS_ξ₃ : lS ξ₃ = [(1, 0, 1), (0, 2, 0), (-1, 0, -1), (0, -2, 0)] := by decide
theorem lK_ξ₃ : lK ξ₃ = [] := by decide

theorem uS_ξ₁ : uS ξ₁ = [(2, 0, 0), (1, 1, 0), (0, 2, 0), (0, 0, -2)] := by decide
theorem uS_ξ₂ : uS ξ₂ = [(2, 0, 0), (0, -2, 0), (0, -1, -1), (0, 0, -2)] := by decide
theorem uS_ξ₃ : uS ξ₃ = [(2, 0, 0), (1, 1, 0), (0, -1, -1), (0, 0, -2)] := by decide

theorem twoRhoS_ξ₁ : twoRhoS ξ₁ = (3, 3, -2) := by decide
theorem twoRhoS_ξ₂ : twoRhoS ξ₂ = (2, -3, -3) := by decide
theorem twoRhoS_ξ₃ : twoRhoS ξ₃ = (3, 0, -3) := by decide

/-- Root counts of `𝔩_𝔮`: `(non-compact, compact) = (4, 2), (4, 2), (4, 0)`. -/
theorem root_counts : ((lS ξ₁).length = 4 ∧ (lK ξ₁).length = 2) ∧ ((lS ξ₂).length = 4 ∧ (lK ξ₂).length = 2) ∧
    ((lS ξ₃).length = 4 ∧ (lK ξ₃).length = 0) := by decide

theorem bottomK_ξ₁ (t : ℤ) : bottomK t ξ₁ = (3 + t, 3 + t, -2 - t) := by
  unfold bottomK; rw [twoRhoS_ξ₁]; simp only [smulW, addW, ξ₁, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega

theorem bottomK_ξ₂ (t : ℤ) : bottomK t ξ₂ = (2 + t, -3 - t, -3 - t) := by
  unfold bottomK; rw [twoRhoS_ξ₂]; simp only [smulW, addW, ξ₂, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega

theorem bottomK_ξ₃ (t : ℤ) : bottomK t ξ₃ = (3 + t, 0, -3 - t) := by
  unfold bottomK; rw [twoRhoS_ξ₃]; simp only [smulW, addW, ξ₃, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ### Admissible integral `λ` are `t ξ`, `t ≥ 0` -/

/-- `λ ⊥ Δ(𝔩_𝔮)` and `⟨λ, 2e_1⟩ ≥ 0` (`2e_1 ∈ Δ(𝔲)`; the coroot of `2e_1` is `e_1`, so `λ_1 ≥ 0` for integral
`λ`) give `λ = tξ`, `t ≥ 0`. -/
theorem lam_ξ₁ (l : Wt) (hK : ∀ α ∈ lK ξ₁, dotW l α = 0) (hS : ∀ α ∈ lS ξ₁, dotW l α = 0)
    (h1 : 0 ≤ l.1) : ∃ t : ℤ, 0 ≤ t ∧ l = smulW t ξ₁ := by
  have a := hK (1, -1, 0) (by decide)
  have b := hS (1, 0, 1) (by decide)
  obtain ⟨x, y, z⟩ := l
  simp only [dotW] at a b
  refine ⟨x, h1, ?_⟩
  simp only [smulW, ξ₁, Prod.mk.injEq]
  omega

theorem lam_ξ₂ (l : Wt) (hK : ∀ α ∈ lK ξ₂, dotW l α = 0) (hS : ∀ α ∈ lS ξ₂, dotW l α = 0)
    (h1 : 0 ≤ l.1) : ∃ t : ℤ, 0 ≤ t ∧ l = smulW t ξ₂ := by
  have a := hK (0, 1, -1) (by decide)
  have b := hS (1, 1, 0) (by decide)
  obtain ⟨x, y, z⟩ := l
  simp only [dotW] at a b
  refine ⟨x, h1, ?_⟩
  simp only [smulW, ξ₂, Prod.mk.injEq]
  omega

theorem lam_ξ₃ (l : Wt) (hS : ∀ α ∈ lS ξ₃, dotW l α = 0)
    (h1 : 0 ≤ l.1) : ∃ t : ℤ, 0 ≤ t ∧ l = smulW t ξ₃ := by
  have b := hS (1, 0, 1) (by decide)
  have c := hS (0, 2, 0) (by decide)
  obtain ⟨x, y, z⟩ := l
  simp only [dotW] at b c
  refine ⟨x, h1, ?_⟩
  simp only [smulW, ξ₃, Prod.mk.injEq]
  omega

/-! ### The parity brackets -/

/-- The coordinates of a weight as a function `Fin 3 → ℤ`. -/
def coordsW (a : Wt) : Fin 3 → ℤ := ![a.1, a.2.1, a.2.2]

/-- `U(2,1)`, `ξ = (1,1,-1)`: `[k_1 ≡ k_2 ≡ k_3 ≡ e] = 0` for every `e` (the coordinates of `k` do not all have
the same parity). -/
theorem parity_ξ₁ (t e : ℤ) : parityInd (coordsW (bottomK t ξ₁)) e = 0 := by
  rw [bottomK_ξ₁, parityInd, iverson_eq_zero_iff]
  intro h
  have h0 := h 0
  have h2 := h 2
  simp only [coordsW, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
  omega

/-- `U(2,1)`, `ξ = (1,-1,-1)`: the same. -/
theorem parity_ξ₂ (t e : ℤ) : parityInd (coordsW (bottomK t ξ₂)) e = 0 := by
  rw [bottomK_ξ₂, parityInd, iverson_eq_zero_iff]
  intro h
  have h0 := h 0
  have h2 := h 2
  simp only [coordsW, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
  omega

theorem iverson_and (p q : Prop) : iverson (p ∧ q) = iverson p * iverson q := by
  by_cases hp : p <;> by_cases hq : q
  · rw [iverson_of_true ⟨hp, hq⟩, iverson_of_true hp, iverson_of_true hq]
  · rw [iverson_of_false (fun h => hq h.2), iverson_of_false hq]; simp
  · rw [iverson_of_false (fun h => hp h.1), iverson_of_false hp]; simp
  · rw [iverson_of_false (fun h => hp h.1), iverson_of_false hp]; simp

/-- `U(1,1) × Sp_2(ℝ)`, `ξ = (1,0,-1)`: `[k_1 ≡ k_2 ≡ k_3 ≡ e] = [t odd][e even]`. -/
theorem parity_ξ₃ (t e : ℤ) :
    parityInd (coordsW (bottomK t ξ₃)) e = iverson (Odd t) * iverson (Even e) := by
  rw [bottomK_ξ₃, parityInd, ← iverson_and]
  refine congrArg iverson (propext ?_)
  rw [Int.odd_iff, Int.even_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [coordsW, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    omega
  · rintro ⟨h1, h2⟩ i
    fin_cases i <;> simp [coordsW] <;> omega

end AutomorphicPeriods.HCMultiplicityOne.TheoremAq
