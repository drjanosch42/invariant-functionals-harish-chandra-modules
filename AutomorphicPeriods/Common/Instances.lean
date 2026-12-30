module

public import Mathlib.Analysis.Complex.Basic

/-!
# Named instances of closed `Prop` classes

Instance search finds compound proof terms for the classes below. Inside the body of a definition the
elaborator moves such a term into an auxiliary theorem `<definition>._proof_<n>`, and it reuses one
auxiliary theorem for equal types within one file, not across files. A one-file restatement of
definitions from several files (the `Challenge.lean` of a Palomar entry) would therefore refer to other
auxiliary theorems than the library, and the Comparator would reject it. Stated as named theorems,
these instances are found as constants applied to variables, and no auxiliary theorem arises.

The four instances on `ℂ` are global, with high priority, in every file that imports this one
(`InducedFunctionals.Route2.Rigidity`, `InducedFunctionals.Deferred.Comparison`,
`HCMultiplicityOne.RS.Datum` and the files importing these). `normedCommRing_complex` also fixes the
term found for `NormedCommRing ℂ`, which otherwise depends on whether the C⋆-algebra classes are
imported. `isScalarTower_complex`, `neZero_succ` and `submonoidClass_subgroup` are local instances only
at the definitions that need them (`attribute [local instance high] … in`).
-/

@[expose] public section

namespace AutomorphicPeriods.Common

theorem smulCommClass_complex : SMulCommClass ℂ ℂ ℂ := inferInstance

theorem continuousConstSMul_complex : ContinuousConstSMul ℂ ℂ := inferInstance

theorem continuousAdd_complex : ContinuousAdd ℂ := inferInstance

theorem isScalarTower_complex {B : Type*} [AddCommGroup B] [Module ℂ B] : IsScalarTower ℂ ℂ B :=
  inferInstance

theorem neZero_succ (n : ℕ) : NeZero (n + 1) := inferInstance

theorem submonoidClass_subgroup {K : Type*} [Group K] : SubmonoidClass (Subgroup K) K := inferInstance

/-- The normed commutative ring structure of `ℂ` (the one of the normed field). Without it, instance
search finds `ℂ` as a normed commutative ring through `NormedField ℂ` or, when the C⋆-algebra classes
are imported, through `CommCStarAlgebra ℂ`; the two terms are equal but not syntactically. -/
noncomputable abbrev normedCommRing_complex : NormedCommRing ℂ := NormedField.toNormedCommRing

attribute [instance high] smulCommClass_complex continuousConstSMul_complex continuousAdd_complex
  normedCommRing_complex

end AutomorphicPeriods.Common
