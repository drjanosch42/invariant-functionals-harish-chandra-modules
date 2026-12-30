module

public import AutomorphicPeriods.InducedFunctionals.Globalization
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The analytic hypotheses (An), (An′) of [MultOne]

Statement `def`s of the named hypotheses (An) and (An′) of Section 5.6 of [MultOne],
conventions §4.0, class (i): they occur, applied, in the types
of the binders of the statements that print them as hypotheses (Proposition 3.1 of [MultOne] (b), Corollary 3.2 of [MultOne], Theorem 6.2 of [MultOne]
(2)–(5), Corollary 6.4 of [MultOne], Theorem 8.81 of [MultOne] (3), (4)). Trust `-`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Datum Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf] {H : Type*}

/-- (An) ((An) in Section 5.6 of [MultOne], "Analytic hypothesis"): `Λ : V^∞ → ℂ_ψ` is a non-zero
continuous `H`-equivariant
functional (continuity by type). The printed (An) asserts that such a `Λ` exists; the statements
that assume it name the functional in their conclusions ("`Hom_{𝔥,L}(V,ψ)` is spanned by `Λ|_V`"),
so the statement `def` takes `Λ` as a parameter, and a statement that only assumes existence binds
`∃ Λ, An σ ψ Λ`. Statement `def` of a named hypothesis (conventions §4.0, class (i)); trust `-`. -/
def An (σ : H → Vinf →L[ℂ] Vinf) (ψ : H → ℂ) (Λ : Vinf →L[ℂ] ℂ) : Prop :=
  Λ ∈ homH σ ψ ∧ Λ ≠ 0

/-- (An′) ((An$'$) in Section 5.6 of [MultOne], "Family"), for a given family and vector:
`Λ_s ∈ Hom_H(V^∞, ψ_s)`
non-zero for every `s ∈ ℂ`, `s ↦ Λ_s(b₀)` a polynomial, and `λ(b₀) ≠ 0` for some
`λ ∈ Hom_L(B, ε)`. The condition `ψ_s|_L = ε` is built into the encoding (the characters `(dψ s, ε)`
of `(𝔥, L)` share `ε`). The family and `b₀` are parameters for the reason given at `An`. `hB` (`B` is
`L`-stable, the datum's bottom layer) is class (iii), D-HCMultiplicityOne-19.
Statement `def` of a named condition (class (i)); trust `-`. -/
def AnFamily (G : CWGlobalization V Vinf) (σ : H → Vinf →L[ℂ] Vinf) (ψ : ℂ → H → ℂ)
    (Λ : ℂ → Vinf →L[ℂ] ℂ) {ιL : Type*} {ρL : ιL → Module.End ℂ V} (ε : ιL → ℂ)
    (B : Submodule ℂ V) (hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B) (b₀ : B) : Prop :=
  (∀ s, Λ s ∈ homH σ (ψ s)) ∧ (∀ s, Λ s ≠ 0) ∧
    (∃ p : ℂ[X], ∀ s, Λ s (G.j b₀) = p.eval s) ∧
    ∃ φ ∈ homLB ε B hB, φ b₀ ≠ 0

end AutomorphicPeriods.HCMultiplicityOne.TheoremA
