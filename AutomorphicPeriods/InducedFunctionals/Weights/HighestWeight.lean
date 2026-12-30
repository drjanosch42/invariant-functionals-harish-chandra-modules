module

public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Complex.Basic

/-!
# Highest weights of a module over a Lie algebra, in coordinates

The definition used to tie the weights of Corollary 5.8 of [IndFunct] (d), (e) to the bottom layer
`B°` (Proposition 2.27 of [IndFunct]): a weight is given by its coordinates `w 0, …, w (m - 1)`
with respect to fixed elements `H 0, …, H (m - 1)` of a Cartan subalgebra, and it is a highest
weight with respect to a nilpotent subalgebra `𝔫` if some non-zero vector annihilated by `𝔫` has
this weight. Weights are sequences `ℕ → ℤ` (`0`-based), as in `Weights/Branching.lean`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Weights

variable {𝔨 : Type*} [LieRing 𝔨] [LieAlgebra ℂ 𝔨] (W : Type*) [AddCommGroup W] [Module ℂ W]
  [LieRingModule 𝔨 W]

/-- `w` is a highest weight of `W` with respect to `𝔫`, in the coordinates given by `H`: some
`v ≠ 0` in `W` is annihilated by `𝔫` and satisfies `H i · v = w i v` for `i < m`. -/
def IsHighestWeight (𝔫 : LieSubalgebra ℂ 𝔨) (H : ℕ → 𝔨) (m : ℕ) (w : ℕ → ℤ) : Prop :=
  ∃ v : W, v ≠ 0 ∧ (∀ x ∈ 𝔫, ⁅x, v⁆ = 0) ∧ ∀ i < m, ⁅H i, v⁆ = ((w i : ℤ) : ℂ) • v

/-- The weight of `U(n + 1) × U(n)` with coordinates `a 0, …, a n` on the first factor and
`b 0, …, b (n - 1)` on the second, as one sequence of length `2n + 1`. -/
def pairWeight (n : ℕ) (a b : ℕ → ℤ) (i : ℕ) : ℤ := if i < n + 1 then a i else b (i - (n + 1))

end AutomorphicPeriods.InducedFunctionals.Weights
