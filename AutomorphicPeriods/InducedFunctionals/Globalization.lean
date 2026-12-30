module

public import AutomorphicPeriods.InducedFunctionals.Datum

/-!
# The Casselman–Wallach globalization

The standing assumption of Section 6.1 of [IndFunct] ("Let $V$ be
a $(\lieg,K)$-module with Casselman--Wallach globalization $V^\infty$") introduces `V^∞`. The Lean
datum does not construct `V^∞`: it is a topological vector space `Vinf`, with a linear map
`j : V → V^∞`, and the structure `CWGlobalization` records the property through which `Vinf`
stands for the Casselman–Wallach globalization in the proofs of [IndFunct]: `V` is dense in `V^∞`. This is
an encoding property (conventions §4.0, tie-break item 1; class `i-enc`), recorded as
D-InducedFunctionals-09; it is not an input of the proofs, and carries no trust level. [MultOne]
imports this structure for the same standing assumption of Section 3 of [MultOne].
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals

/-- The Casselman–Wallach globalization `V^∞` of `V` (Section 6.1 of [IndFunct], standing
assumption), encoded: `V^∞` is the type `Vinf`, `j : V → V^∞` the inclusion, and `dense` the density
of `V` in `V^∞`, part of the theorem of Casselman and Wallach as recalled in
Section 2.2 of [IndFunct]: W. Casselman, Canad. J. Math. 41 (1989), 385–438; N. R. Wallach,
*Real reductive groups II* (1992), Ch. 11; J. Bernstein, B. Krötz, Israel J. Math. 199 (2014),
45–111, Thm 1.1. The density is cited there to Wallach, *Real reductive groups II*, 11.5.6 and
Theorem 11.6.7 (1): the globalization of moderate growth is constructed in 11.5.6 as a completion
of `V`, and 11.6.7 (1) identifies every globalization of moderate growth with it (print-checked).
Encoding property, class `i-enc` (D-InducedFunctionals-09). -/
structure CWGlobalization (V : Type*) [AddCommGroup V] [Module ℂ V] (Vinf : Type*)
    [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf] where
  /-- the inclusion `V → V^∞` -/
  j : V →ₗ[ℂ] Vinf
  /-- `V` is dense in `V^∞` -/
  dense : DenseRange j

end AutomorphicPeriods.InducedFunctionals
