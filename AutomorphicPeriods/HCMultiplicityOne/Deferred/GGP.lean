module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Hypotheses

/-!
# Deferred input of Theorem G: the analytic hypothesis for the unitary GGP pair

Proposition 7.10 of [MultOne] of [MultOne], not formalized (trust d, T-HCMultiplicityOne-02), used by
Theorem 7.11 of [MultOne] (and `GGP.theoremG_of_order`, `Localization.theoremG_of_geometry`) and carried as a
named explicit binder (conventions §4 (c) 2, (d) 2). The constant is the statement `def` `TheoremA.An`
applied (conventions §4.0).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.Deferred

open AutomorphicPeriods.HCMultiplicityOne.TheoremA

variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf] {H : Type*}

/-- (An) for `V = π ⊗ σ` and `ψ` trivial: there is a non-zero continuous `H`-invariant functional on
`V^∞ = π^∞ ⊗̂ σ^∞` (Proposition 7.10 of [MultOne], for a GGP order).
Trust: d. Result and printed proof: Proposition 7.10 of [MultOne] of [MultOne]; tracking
T-HCMultiplicityOne-02. The proof rests on Theorem 7.8 of [MultOne] = H. He, Invent. Math. 209 (2017),
837–884, Theorem 1.1, p. 840 (published), on Lemma 7.9 of [MultOne] (formalized:
`GGP.HCOrder.hedictionary`), whose identification of He's parameters `(χ, z)` was compared with the
journal version (pp. 838, 854–855, 873), and on the formulation of W. T. Gan, B. H. Gross, D. Prasad,
Astérisque 346 (2012), 1–109, §2 (the group `G(W)` of a non-degenerate subspace `W ⊂ V`, acting trivially
on `W^⊥`), cited after Theorem 7.8 of [MultOne] for the embedding `U(p-1,q) ⊂ U(p,q)`; this locator
is checked on arXiv:0909.2999v1, not in print. The smooth vectors of the unitary completions rest on
N. R. Wallach, *Real reductive groups II* (1992), Chapter 11 (no exact locator, not print-checked). The row
has the effective trust d/c*: `c` from each of these two sources, and the mark `*` from
D-HCMultiplicityOne-30 (below), which no print check removes (after both print checks: d/b*).
Print-checked: He 2017 yes (2026-12-15 and 2026-12-16: Theorem 1.1, Definition 1, §§4.2, 7.2);
Gan–Gross–Prasad no (arXiv v1 only); Wallach no. The representation `σ` is free: the wrapper is a hypothesis on the
supplied data (D-HCMultiplicityOne-05).
Mark: * (open `omitted hypothesis` D-HCMultiplicityOne-30: the condition "GGP order" of
Proposition 7.10 of [MultOne] dropped). -/
def AnUnitary (σ : H → Vinf →L[ℂ] Vinf) : Prop :=
  ∃ Λ, An σ (fun _ : H => (1 : ℂ)) Λ

end AutomorphicPeriods.HCMultiplicityOne.Deferred
