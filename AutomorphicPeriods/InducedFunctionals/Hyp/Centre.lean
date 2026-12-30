module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Input of the centre dictionary (Lemma 6.17 of [IndFunct])

Trust-(c) input of `Centre.centre_acts`, `Centre.centre_acts_twist`, a `Prop` structure carried as
a named explicit binder (conventions §4 (c) 2); the action of `𝔷` by `ψ`, a result of [IndFunct], is in
`Deferred/Centre.lean`. Notation as in `Centre/Dictionary.lean`:
`𝔤 = 𝔷 ⊕ 𝔤′` is `Z × G'`, `ρ` a representation of `𝔤` on `W`.
-/

@[expose] public section

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AutomorphicPeriods.InducedFunctionals.Hyp

variable {k : Type*} [CommRing k] {Z G' W : Type*} [LieRing Z] [LieAlgebra k Z] [LieRing G']
  [LieAlgebra k G'] [AddCommGroup W] [Module k W]

/-- The centre `Z(𝔤′)` of `U(𝔤′)` acts on `W` by the character `χ′`: every central `c ∈ U(𝔤′)` acts,
through `𝔤′ ⊆ 𝔤`, by the scalar `χ′(c)` (Lemma 6.17 of [IndFunct] (i), for `𝔤′` and `χ_{ν′}`).
Trust: c. Source: R. Hotta, K. Takeuchi, T. Tanisaki, *D-modules, perverse sheaves, and
representation theory*, Progr. Math. 236, Birkhäuser (2008), Thm 11.2.2, as cited in [IndFunct].
Print-checked: no (becomes `Cited` after the print check).
Mark: c* (Q2 (`omitted hypothesis`, D-InducedFunctionals-39), per use: free at `centre_acts`; the
mark passes to the free uses only). -/
structure CentreActsByCharacter (ρ : Z × G' →ₗ⁅k⁆ Module.End k W)
    (χ' : UniversalEnvelopingAlgebra k G' → k) : Prop where
  acts : ∀ c, (∀ b, b * c = c * b) →
    lift k (ρ.comp (LieHom.inr k Z G')) c = algebraMap k _ (χ' c)

end AutomorphicPeriods.InducedFunctionals.Hyp
