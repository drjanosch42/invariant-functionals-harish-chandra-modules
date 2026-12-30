module

public import AutomorphicPeriods.InducedFunctionals.BC.RhoData
public import AutomorphicPeriods.InducedFunctionals.Hyp.Comparison
public import AutomorphicPeriods.InducedFunctionals.Deferred.Comparison

/-!
# The logic of Proposition 6.21 of [IndFunct] (`ρ ≠ 0`, equivalently `δ∘α₁ ≠ 0`)

Source: [IndFunct]:
Proposition 6.21 of [IndFunct], Lemma 6.16 of [IndFunct], the definition of `ρ` as
`𝒟⁻¹ ∘ δ∘α₁ ∘ 𝒟`, and Proposition 5.9 of [IndFunct] + Theorem 5.7 of [IndFunct] for `μ₀ = 0`.

The chain of the proof, each arrow a lemma below:
`η_{𝔥,0}|_B ≠ 0 ⇒ ρ_{μ₀} ≠ 0` (`ne_zero_of_eta`) `⇔ δα₁_{μ₀} ≠ 0 ⇔ β_{μ₀} ≠ 0`
(`RhoData.rho_ne_zero_iff`, Lemma 6.16 of [IndFunct](iii) and the single-degree lemma,
`ConcentratedData`)
`⇔ β^equi_{μ₀}(M_{x,μ₀}) ≠ 0 ⇒ β^equi_μ(Φ M_{x,μ₀}) ≠ 0` (transport of mates, `MateTransport.beta_ne_zero`)
`⇒ β^equi_μ(M_{x,μ}) ≠ 0` (a character twist `Ξ` and an isomorphism of objects)
`⇔ ρ_μ ≠ 0` (`RhoData.rho_ne_zero_iff` at `μ`). Proposition 6.21 of [IndFunct].

Every geometric input is a `Hyp` (c) or `Deferred` (d) structure:
`Hyp.PlacementFullyFaithful`, `Deferred.ConcentratedIso`, `Deferred.ZuckermanSingleDegree`,
`Deferred.DeltaAlphaFactorization` (`RhoData` in `BC/RhoData.lean`), `Deferred.TranslationEquivalence` and
`Deferred.RhoNonzeroAtZero`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AutomorphicPeriods.InducedFunctionals.BC

open Hyp Deferred

universe v u

section Bookkeeping

variable {𝒞 : Type u} [Category.{v} 𝒞] [HasZeroMorphisms 𝒞]

theorem comp_iso_ne_zero_iff {X X' Y Y' : 𝒞} (a : X ≅ X') (b : Y ≅ Y') (f : X' ⟶ Y') :
    a.hom ≫ f ≫ b.inv ≠ 0 ↔ f ≠ 0 := by
  constructor
  · intro h h0; apply h; rw [h0]; simp
  · intro h h0
    apply h
    have := congrArg (fun g => a.inv ≫ g ≫ b.hom) h0
    simpa using this

theorem comp_iso_ne_zero_iff' {X Y Y' : 𝒞} (f : X ⟶ Y) (b : Y ≅ Y') :
    f ≫ b.hom ≠ 0 ↔ f ≠ 0 := by
  constructor
  · intro h h0; apply h; rw [h0]; simp
  · intro h h0
    apply h
    have := congrArg (fun g => g ≫ b.inv) h0
    simpa using this

end Bookkeeping

namespace ConcentratedData

variable {Mod D : Type u} [Category.{v} Mod] [Category.{v} D] [HasZeroMorphisms Mod]
  [HasZeroMorphisms D] {c : ConcentratedData Mod D}

/-- A morphism between objects with cohomology in the single degree vanishes iff its cohomology in
that degree does (Proposition 6.21 of [IndFunct], proof). Trust:
d/c* (`c.ι` is free: it occurs only in the premises `hX`, `hY`, D-InducedFunctionals-13). `Hyp`
inputs: `PlacementFullyFaithful`. `Deferred` inputs: `ConcentratedIso` (T-InducedFunctionals-22).
-/
theorem map_eq_zero_iff (hff : PlacementFullyFaithful c) (hiso : ConcentratedIso c) {X Y : D}
    (hX : c.ι.essImage X) (hY : c.ι.essImage Y) (f : X ⟶ Y) :
    f = 0 ↔ c.Hs.map f = 0 := by
  have := hff.full
  have := hff.faithful
  obtain ⟨iso, natural⟩ := hiso.exists_iso
  have h := natural hX hY f
  constructor
  · intro h0
    have h' : (iso X hX).hom ≫ c.ι.map (c.Hs.map f) = 0 := by rw [← h, h0, zero_comp]
    have h1 : c.ι.map (c.Hs.map f) = 0 := (cancel_epi (iso X hX).hom).1 (h'.trans comp_zero.symm)
    exact Functor.zero_of_map_zero _ _ h1
  · intro h0
    rw [h0, Functor.map_zero, comp_zero] at h
    exact (cancel_mono (iso Y hY).hom).1 (h.trans zero_comp.symm)

/-- Trust: d/c* (`c.ι` free, D-InducedFunctionals-13). `Hyp` inputs: `PlacementFullyFaithful`.
`Deferred` inputs: `ConcentratedIso` (T-InducedFunctionals-22).
-/
theorem ne_zero_iff (hff : PlacementFullyFaithful c) (hiso : ConcentratedIso c) {X Y : D}
    (hX : c.ι.essImage X) (hY : c.ι.essImage Y) (f : X ⟶ Y) :
    f ≠ 0 ↔ c.Hs.map f ≠ 0 :=
  not_congr (map_eq_zero_iff hff hiso hX hY f)

end ConcentratedData

namespace RhoData

variable {K C L T Mod Mod' : Type u} [Category.{v} K] [Category.{v} C] [Category.{v} L]
  [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T] [Category.{v} Mod]
  [HasZeroMorphisms Mod] [Category.{v} Mod'] [HasZeroMorphisms Mod']
  (R : RhoData K C L T Mod Mod')

/-- `ρ ≠ 0 ⇔ β^equi(M_x) ≠ 0`: the first two equivalences of the proof of
Proposition 6.21 of [IndFunct].
Trust: d/c* (its uses of the inputs leave `R.cd.ι`, `R.b`, which
do not occur in the conclusion, free: Q2, D-InducedFunctionals-13). `Hyp` inputs:
`PlacementFullyFaithful`. `Deferred` inputs: `ConcentratedIso` (T-InducedFunctionals-22),
`ZuckermanSingleDegree` (T-InducedFunctionals-23), `DeltaAlphaFactorization`
(T-InducedFunctionals-24). -/
theorem rho_ne_zero_iff (hff : PlacementFullyFaithful R.cd) (hiso : ConcentratedIso R.cd)
    (hsd : ZuckermanSingleDegree R) (hg : DeltaAlphaFactorization R) :
    R.ρ ≠ 0 ↔ R.S.beta.app R.M ≠ 0 := by
  have := R.resFaithful
  have := R.resZero
  rw [R.hρ, comp_iso_ne_zero_iff, hg.eq, comp_iso_ne_zero_iff']
  rw [show (R.Res.map (R.cd.Hs.map (R.S.beta.app R.M)) ≠ 0) ↔ _ from
    not_congr ⟨fun h => R.Res.zero_of_map_zero _ h, fun h => by rw [h]; exact R.Res.map_zero _ _⟩]
  exact (ConcentratedData.ne_zero_iff hff hiso hsd.src hsd.tgt _).symm

end RhoData

/-- If `η_B = ι_B ≫ ρ ≫ aug` is non-zero, then `ρ ≠ 0` (`η_{𝔥,0}|_B ≠ 0 ⇒ ρ ≠ 0`: `η = aug ∘ ρ`,
Section 4 of [IndFunct]; and `η_{𝔥,0}|_B = η_{𝔩,0}`). -/
theorem ne_zero_of_eta {𝒞 : Type u} [Category.{v} 𝒞] [HasZeroMorphisms 𝒞] {B V I Ψ : 𝒞}
    (ιB : B ⟶ V) (ρ : V ⟶ I) (aug : I ⟶ Ψ) (η : B ⟶ Ψ) (hη : η = ιB ≫ ρ ≫ aug) (hne : η ≠ 0) :
    ρ ≠ 0 := by
  intro h0; apply hne; rw [hη, h0]; simp

/-- **Proposition 6.21 of [IndFunct], logic.** For `μ₀ = 0` and `μ`: with a transport `Φ` of
squares
(`Φ = Γ ∘ T_ϖ ∘ Δ`), a transport `Ξ` of the square of `μ` to itself (in the paper the twist by a
character of `K_ℂ/K⁰_ℂ`, or `MateTransport.refl` if none is needed; any `MateTransport R.S R.S` is
admitted) and an isomorphism `Ξ Φ M_{x,μ₀} ≅ M_{x,μ}` (the input `htr`): `ρ_{μ₀} ≠ 0 ⇒ ρ_μ ≠ 0`.
Trust: d/c* (free uses at `R₀` of `RhoNonzeroAtZero`,
`TranslationEquivalence` and the `RhoData` inputs, Q2, D-InducedFunctionals-13). `Hyp` inputs:
`PlacementFullyFaithful`. `Deferred` inputs: `ConcentratedIso` (T-InducedFunctionals-22),
`ZuckermanSingleDegree` (T-InducedFunctionals-23), `DeltaAlphaFactorization`
(T-InducedFunctionals-24), `TranslationEquivalence` (T-InducedFunctionals-26), `RhoNonzeroAtZero`
(T-InducedFunctionals-25). -/
theorem rhononzero {K C L T Mod Mod' K' C' L' T' Mod'' : Type u} [Category.{v} K] [Category.{v} C]
    [Category.{v} L] [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T]
    [Category.{v} Mod] [HasZeroMorphisms Mod] [Category.{v} Mod']
    [HasZeroMorphisms Mod'] [Category.{v} K'] [Category.{v} C'] [Category.{v} L'] [Category.{v} T']
    [HasZeroMorphisms L'] [HasZeroMorphisms T'] [Category.{v} Mod''] [HasZeroMorphisms Mod'']
    (R₀ : RhoData K C L T Mod Mod') (R : RhoData K' C' L' T' Mod'' Mod')
    (hff₀ : PlacementFullyFaithful R₀.cd) (hiso₀ : ConcentratedIso R₀.cd)
    (hsd₀ : ZuckermanSingleDegree R₀) (hg₀ : DeltaAlphaFactorization R₀)
    (hff : PlacementFullyFaithful R.cd) (hiso : ConcentratedIso R.cd)
    (hsd : ZuckermanSingleDegree R) (hg : DeltaAlphaFactorization R)
    (htr : TranslationEquivalence R₀ R) (h₀ : RhoNonzeroAtZero R₀) : R.ρ ≠ 0 := by
  obtain ⟨Φ, Ξ, ⟨e⟩⟩ := htr.exists_transport
  rw [R.rho_ne_zero_iff hff hiso hsd hg]
  have h₀' := (R₀.rho_ne_zero_iff hff₀ hiso₀ hsd₀ hg₀).1 h₀.ne_zero
  exact R.S.beta_ne_zero_of_iso e (Ξ.beta_ne_zero _ (Φ.beta_ne_zero _ h₀'))

end AutomorphicPeriods.InducedFunctionals.BC
