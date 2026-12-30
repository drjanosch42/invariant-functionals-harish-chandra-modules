module

public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fin.Basic

/-!
# A result of [MultOne] used as input of the bound of Theorem sp

Trust-(d) input of Theorem 8.67 of [MultOne] as formalized in `TheoremAq/Core.lean` (`theoremSp`): a
result proved in [MultOne], not yet formalized, a `Prop` structure carried as a named explicit binder
(conventions §4 (d)). It is stated on free integers, i.e. it is a hypothesis on the supplied data,
the printed result only for the data of [MultOne] (D-HCMultiplicityOne-05). Tracking ids refer to
`DEFERRED.md`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.Deferred

/-- Lemma 8.62 of [MultOne], last sentence: "The coordinates of `k` are those of
`μ_K`, up to order and sign". Here the coordinates of `μ_K` are `μ (blk j)`, `j < N`, with the
blocks `blk` of Lemma 8.66 of [MultOne] (`blk j` the block of the `j`-th coordinate of
`μ_K`, `μ` its value): there are a permutation `e` and signs `s_i = ±1` with `k_i = s_i μ_K(e i)`.
Trust: d. Proof: Lemma 8.62 of [MultOne]. Rests
on: no `lean_decl` constant. Untracked: see `DEFERRED.md`, T-HCMultiplicityOne-10.
Row value (`DEFERRED.md`): d/c* (omitted hypotheses, D-HCMultiplicityOne-49). Q2 (`omitted hypothesis`,
D-HCMultiplicityOne-12), per use: free at
`theoremSp`. Tracking: T-HCMultiplicityOne-10. -/
structure SpBottomCoordinates {ι : Type*} {N : ℕ} (blk : Fin N → ι) (μ : ι → ℤ) (k : Fin N → ℤ) :
    Prop where
  coord : ∃ (e : Fin N ≃ Fin N) (s : Fin N → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ i, k i = s i * μ (blk (e i))

end AutomorphicPeriods.HCMultiplicityOne.Deferred
