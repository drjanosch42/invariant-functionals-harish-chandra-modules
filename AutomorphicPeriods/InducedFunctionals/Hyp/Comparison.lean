module

public import AutomorphicPeriods.InducedFunctionals.BC.Concentrated

/-!
# Input of the comparison `ρ` versus `ρ_geo`: placement in one degree ([IndFunct],
Section 6.8.3 of [IndFunct])

Trust-(c) input of Proposition 6.21 of [IndFunct], a `Prop` structure carried as a named explicit
binder (conventions §4 (c) 2). The data (`ConcentratedData`) are in `BC/`; the results of [IndFunct] used in
the comparison are in `Deferred/Comparison.lean`.
-/

@[expose] public section

open CategoryTheory

namespace AutomorphicPeriods.InducedFunctionals.Hyp

open BC

universe v u

section Derived

variable {Mod D : Type u} [Category.{v} Mod] [Category.{v} D]

/-- The functor placing a module in degree `S_𝔮` is fully faithful (proof of
Proposition 6.21 of [IndFunct], second paragraph: "the truncations of an equivariant complex being
equivariant complexes").
Trust: c. Source: P. Pandžić, Trans. Amer. Math. Soc. 359 (2007), 2191–2220, §2.3, as cited in [IndFunct].
Print-checked: no (becomes `Cited` after the print check).
Mark: c* (Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`rhononzero`, `bc_scalar`, `bc_end_to_end`, `rho_ne_zero_iff`, `RhoData.rho_eq_smul`, and at `c.ι` in `map_eq_zero_iff`,
`ne_zero_iff` (only the conclusion counts); the mark passes to the free uses only). -/
structure PlacementFullyFaithful (c : ConcentratedData Mod D) : Prop where
  full : c.ι.Full
  faithful : c.ι.Faithful

end Derived

end AutomorphicPeriods.InducedFunctionals.Hyp
