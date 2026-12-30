module

public import Mathlib.Algebra.Order.Group.Int

/-!
# Input: the interlacing given by the branching rule for `GL_{n+1} ⊇ GL_n`

Trust-(c) input of Lemma 3.13 of [IndFunct] and Lemma 7.1 of [IndFunct],
a `Prop` structure carried as a named explicit binder (conventions §4 (c) 2). Weights are sequences
`ℕ → ℤ` (`0`-based), as in `Weights/Branching.lean`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Hyp

/-- The interlacing `μ_i ≥ a − ν_{n−1−i} ≥ μ_{i+1}` (`i < n`, `0`-based) given by the branching rule
(Br) for `GL_{n+1} ⊇ GL_n`: from (Bal_ℝ) in the proof of Lemma 3.13 of [IndFunct], from
(D4) in the proof of Lemma 7.1 of [IndFunct].
Trust: c. Source: W. Fulton, J. Harris, *Representation theory. A first course*, GTM 129, Springer
(1991), (25.34), (25.35), p. 426, Exercise 6.12, p. 80, as cited in [IndFunct]; applied on paper in [IndFunct].
Print-checked: no (becomes `Cited` after the print check). The sequences are free (encoding,
D-InducedFunctionals-06).
Mark: c* (Q2 (`omitted hypothesis`, D-InducedFunctionals-06), per use: free at `il_of_interlacing`,
`antitone_of_interlacing`, `antitone_nu_of_interlacing`, `balanced_real`, `balanced_real_hom`,
`balanced_real_homLres`; the mark passes to the free uses only). -/
structure BranchingInterlacing (n : ℕ) (μ ν : ℕ → ℤ) (a : ℤ) : Prop where
  interlace : ∀ i < n, a - ν (n - 1 - i) ≤ μ i ∧ μ (i + 1) ≤ a - ν (n - 1 - i)

end AutomorphicPeriods.InducedFunctionals.Hyp
