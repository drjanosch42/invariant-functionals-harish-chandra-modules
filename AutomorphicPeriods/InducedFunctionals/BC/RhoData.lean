module

public import AutomorphicPeriods.InducedFunctionals.BC.Mates
public import AutomorphicPeriods.InducedFunctionals.BC.Concentrated

/-!
# The datum `RhoData` of the proof of Proposition 6.21 of [IndFunct]

Separate from `BC/RhoNonzero.lean` so that its inputs (`Hyp/Comparison.lean`) can be
stated before the theorems. The properties `hsrc`, `htgt` (Lemma 6.16 of [IndFunct] (i))
and `hg` (Lemma 6.16 of [IndFunct] (ii), (iii)) are the inputs
`Deferred.ZuckermanSingleDegree` and `Deferred.DeltaAlphaFactorization`. The fields `resFaithful`,
`resZero` and `hρ` are encodings (properties of the restriction functor, the definition of `ρ`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AutomorphicPeriods.InducedFunctionals.BC

universe v u

/-- The data attached to one `μ` in the proof of Proposition 6.21 of [IndFunct].
* `S`: the square of equivariant derived categories `D(A,H)`, `H ∈ {K, C, L, 1}`, `A = U_θ`, with the
  forgetful functors and the Zuckerman functors (Pandžić 2007, 3.1.3, 3.1.5), and `M` the standard
  module `M_x` (`C` is the category `D(A, C)`);
* `cd`: the single-degree passage `D(A,L) → Mod` (Pandžić 2007, §2.3); the vanishing of
  Lemma 6.16 of [IndFunct](i) is the input `Deferred.ZuckermanSingleDegree`;
* `Res`: restriction from `(𝔤,L)`- to `(𝔥,L)`-modules (faithful, zero-preserving);
* `g = δ∘α₁` and `b` the base change isomorphism; `g = Res β ≫ b`
  (Lemma 6.16 of [IndFunct](ii), (iii))
  is the input `Deferred.DeltaAlphaFactorization`;
* `ρ = 𝒟⁻¹ ∘ g ∘ 𝒟` (the displayed formula in Section 6.8.3 of [IndFunct]), `𝒟 = D1, D2` Hard Duality
  isomorphisms. -/
structure RhoData (K C L T Mod Mod' : Type u) [Category.{v} K] [Category.{v} C] [Category.{v} L]
    [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T] [Category.{v} Mod]
    [HasZeroMorphisms Mod] [Category.{v} Mod'] [HasZeroMorphisms Mod'] where
  S : MateSquare K C L T
  M : C
  cd : ConcentratedData Mod L
  Res : Mod ⥤ Mod'
  resFaithful : Res.Faithful
  resZero : Res.PreservesZeroMorphisms
  V : Mod'
  I : Mod'
  Z : Mod'
  ρ : V ⟶ I
  g : Res.obj (cd.Hs.obj (S.fKL.obj (S.gKC.obj M))) ⟶ Z
  b : Res.obj (cd.Hs.obj (S.gLT.obj (S.fCT.obj M))) ≅ Z
  D1 : V ≅ Res.obj (cd.Hs.obj (S.fKL.obj (S.gKC.obj M)))
  D2 : I ≅ Z
  hρ : ρ = D1.hom ≫ g ≫ D2.inv

end AutomorphicPeriods.InducedFunctionals.BC
