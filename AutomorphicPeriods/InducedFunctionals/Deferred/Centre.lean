module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Result of [IndFunct] used as an input of the centre dictionary (Lemma 6.17 of [IndFunct])

Trust-(d) input of `Centre.centre_acts`, `Centre.centre_acts_twist`: a result proved in [IndFunct], not yet
formalized, a `Prop` structure carried as a named explicit binder (conventions §4 (d)). Notation as
in `Centre/Dictionary.lean`. Tracking ids refer to `DEFERRED.md`.
-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AutomorphicPeriods.InducedFunctionals.Deferred

variable {k : Type*} [CommRing k] {Z G' W : Type*} [LieRing Z] [LieAlgebra k Z] [LieRing G']
  [LieAlgebra k G'] [AddCommGroup W] [Module k W]

/-- The centre `𝔷` acts on `W` by the character `ψ` (Lemma 6.17 of [IndFunct] (i): `𝔷` acts on the
global sections of `D_{(ν′,ψ)}`-modules by `ψ`).
Trust: d. Proof: Lemma 6.17 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Hotta–Takeuchi–Tanisaki 2008, (9.4.7), (9.11.1), (11.1.7) [c].
Tracking: T-InducedFunctionals-21. -/
structure CentreActsByPsi (ρ : Z × G' →ₗ⁅k⁆ Module.End k W) (ψ : Z →ₗ[k] k) : Prop where
  acts : ∀ z, ρ (z, 0) = algebraMap k _ (ψ z)

end AutomorphicPeriods.InducedFunctionals.Deferred
