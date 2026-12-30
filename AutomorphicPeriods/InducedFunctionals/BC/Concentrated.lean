module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Morphisms between objects with cohomology in one degree

Source: Proposition 6.21 of [IndFunct], second
paragraph of the proof: "The functor from `ℳ(A,H)` to `D^b(A,H)` which places a module in degree zero is
fully faithful, the truncations of an equivariant complex being equivariant complexes
[Pandžić 2007, §2.3]. So an object with cohomology in the single degree `S_𝔮` is isomorphic to its
cohomology placed in that degree, and a morphism between two such objects vanishes if and only if its
cohomology in degree `S_𝔮` does."

The derived-category plumbing (equivariant derived categories, truncation) is not formalized. It is the
datum `ConcentratedData` (a functor `ι : Mod ⥤ D` placing a module in degree `S_𝔮`, i.e. in degree
zero followed by the shift, and the cohomology functor `Hs : D ⥤ Mod` in degree `S_𝔮`) with the
inputs `Hyp.PlacementFullyFaithful` (`ι` fully faithful) and `Deferred.ConcentratedIso`
(isomorphisms `X ≅ ι (Hs X)`, natural, for `X` with cohomology concentrated in degree `S_𝔮`). An
object has its cohomology concentrated in degree `S_𝔮` if it lies in the essential image of `ι`;
there is no separate predicate (the lemmas
`ConcentratedData.map_eq_zero_iff`, `ne_zero_iff` are in `BC/RhoNonzero.lean`). Source of the input:
Pandžić 2007, §2.3, p. 2204 (stated there with a proof by analogy with the classical case). `ConcentratedIso` is the
paper's inference from truncations; `full` is carried for fidelity to §2.3 and unused.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AutomorphicPeriods.InducedFunctionals.BC

universe v u

/-- The data of the passage from `D` to modules for objects with cohomology in one degree
(Pandžić 2007, §2.3): the functor `ι` placing a module in degree `S_𝔮`, the cohomology functor `Hs`
in degree `S_𝔮`. The properties used are the inputs `Hyp.PlacementFullyFaithful` and
`Deferred.ConcentratedIso`. -/
structure ConcentratedData (Mod D : Type u) [Category.{v} Mod] [Category.{v} D] where
  /-- places a module in degree `S_𝔮` -/
  ι : Mod ⥤ D
  /-- cohomology in degree `S_𝔮` -/
  Hs : D ⥤ Mod

end AutomorphicPeriods.InducedFunctionals.BC
