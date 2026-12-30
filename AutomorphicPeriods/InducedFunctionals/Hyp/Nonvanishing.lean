module

public import AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaP
public import Mathlib.Analysis.Complex.Basic

/-!
# Input of Theorem N: the Borel–Bott–Weil line (Section 5 of [IndFunct])

Trust-(c) input of Theorem 5.5 of [IndFunct], a `Prop` structure carried as a named explicit binder
(conventions §4 (c) 2). The results of [IndFunct] used in Theorem N are in `Deferred/Nonvanishing.lean`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Hyp

open TheoremN

variable {𝔨 : Type*} [LieRing 𝔨] [LieAlgebra ℂ 𝔨]

variable (W : Type*) [AddCommGroup W] [Module ℂ W] [LieRingModule 𝔨 W] [LieModule ℂ 𝔨 W]

/-- `H₀(𝔲̄ ∩ 𝔨; B°) = W/𝔫W` has dimension at most one: Theorem 2.11 of [IndFunct]
(Borel–Bott–Weil) for `K′`, where it is a line if `B° ≠ 0`.
Trust: c. Source: A. W. Knapp, D. A. Vogan, *Cohomological induction and unitary representations*,
Princeton University Press (1995), Ch. IV, Prop. 4.173, as cited in [IndFunct]. Print-checked: no (becomes
`Cited` after the print check; the Lean statement is the consequence `dim ≤ 1`, not the printed
proposition; D-InducedFunctionals-08).
Mark: c* (Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at `theoremN_i`,
`theoremN`; the mark passes to the free uses only; open `omitted hypothesis`
D-InducedFunctionals-37: the hypotheses of Theorem 2.11 of [IndFunct] dropped). -/
structure BorelBottWeilLine (𝔫 : LieSubalgebra ℂ 𝔨) : Prop where
  rank_le_one : Module.rank ℂ (W ⧸ nW (W := W) 𝔫) ≤ 1

end AutomorphicPeriods.InducedFunctionals.Hyp
