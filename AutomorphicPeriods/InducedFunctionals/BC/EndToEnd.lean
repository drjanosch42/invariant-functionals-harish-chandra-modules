module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import AutomorphicPeriods.InducedFunctionals.BC.Comparison

/-!
# The end-to-end chain of Corollary 6.23 of [IndFunct]

Source: Proposition 6.21 of [IndFunct], Theorem 6.22 of [IndFunct],
Lemma 6.12 of [IndFunct], Corollary 6.23 of [IndFunct].

`bc_end_to_end` composes, in `ModuleCat ℂ` for the target category `Mod'` of `RhoData` (the
`(𝔥,L)`-side) and a `ℂ`-linear `Mod''` (the `(𝔤,L)`-side),
`rhononzero` (`ρ_{μ₀} ≠ 0 ⇒ ρ_μ ≠ 0`) → `RhoData.rho_eq_smul` ((BC_mod) `ρ = c φ ρ_geo ι`, `c ≠ 0`: `bc_scalar`
in `Mod''` for `Θ_*⁻¹ ∘ β ∘ Θ_K`, with Lemma 6.20 of [IndFunct] on `(𝔤,L)`-morphisms, then `Res`)
→
`augScalar_const` (`k₀ ≠ 0`) → `bcfun_of_bcmod` ((BC_fun), `a = κ a'`, `κ ≠ 0`) → `cor_bc_ii`. The conclusion
is that of Corollary 6.23 of [IndFunct](ii), without the assertion on the bottom layer.

Corollary 6.23 of [IndFunct](i), the formal passage from Theorem bc to (BC_mod), is the equation of
`RhoData.rho_eq_smul`; `φ = 𝒟⁻¹ ∘ Θ_L` (`RhoData.phiGeo`) and `ρ_geo ∘ ι` with `ι = Θ_K⁻¹ ∘ 𝒟`
(`RhoData.rhoGeoIota`) are defined from `ΘK`, `Θs`, `ρgeo`, `b` and the Hard Duality isomorphisms `D1`,
`D2`. The identification of the binders `ΘK`, `Θs`, `ρgeo` with the geometric `Θ_K`, `Θ_*`, `ρ_geo` is not
formalized (it is by binder).

The inputs of `bc_end_to_end` are the `Hyp` (c) and
`Deferred` (d) structures listed in its docstring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AutomorphicPeriods.InducedFunctionals.BC

open Hyp Deferred

/-- `φ = 𝒟⁻¹ ∘ Θ_L : Res Γ(O_H,𝒩) ≃ I` (Corollary 6.23 of [IndFunct](i)), `Θ_L` = `Res Θ_*` followed by
base change `b`. -/
noncomputable def RhoData.phiGeo {K C L T Mod : Type 1} [Category.{0} K] [Category.{0} C]
    [Category.{0} L] [Category.{0} T] [HasZeroMorphisms L] [HasZeroMorphisms T] [Category.{0} Mod]
    [HasZeroMorphisms Mod] (R : RhoData K C L T Mod (ModuleCat.{0} ℂ)) {Ig : Mod}
    (Θs : Ig ≅ R.cd.Hs.obj (R.S.gLT.obj (R.S.fCT.obj R.M))) :
    ↥(R.Res.obj Ig) ≃ₗ[ℂ] ↥R.I :=
  (R.Res.mapIso Θs ≪≫ R.b ≪≫ R.D2.symm).toLinearEquiv

/-- `ρ_geo ∘ ι : V → Res Γ(O_H,𝒩)`, `ι = Θ_K⁻¹ ∘ 𝒟` (Corollary 6.23 of [IndFunct](i)). -/
noncomputable def RhoData.rhoGeoIota {K C L T Mod : Type 1} [Category.{0} K] [Category.{0} C]
    [Category.{0} L] [Category.{0} T] [HasZeroMorphisms L] [HasZeroMorphisms T] [Category.{0} Mod]
    [HasZeroMorphisms Mod] (R : RhoData K C L T Mod (ModuleCat.{0} ℂ)) {Vg Ig : Mod}
    (ΘK : Vg ≅ R.cd.Hs.obj (R.S.fKL.obj (R.S.gKC.obj R.M))) (ρgeo : Vg ⟶ Ig) :
    ↥R.V →ₗ[ℂ] ↥(R.Res.obj Ig) :=
  (R.D1.hom ≫ R.Res.map ΘK.inv ≫ R.Res.map ρgeo).hom

/-- **Corollary 6.23 of [IndFunct], part (ii)**, without its assertion on the bottom layer; part (i) is not asserted
(D-InducedFunctionals-45). The printed Hypothesis (T) is not expressible on these data and not a hypothesis
(D-InducedFunctionals-48). From `ρ_{μ₀} ≠ 0` at `μ₀` (input `h₀`) to `a = κ a'`,
`κ ≠ 0`,
the zeros of `a` in `E`, `a ≢ 0` and `η_s ≠ 0` for `s ∉ E`. `hline` is Lemma 6.20 of [IndFunct],
on morphisms of
the `(𝔤,L)`-category `Mod''` (`Hom(Vg, Ig) = ℂ ρgeo`); `hsmul`: `Res` is `ℂ`-linear; `φ = R.phiGeo Θs`
and `ρG = R.rhoGeoIota ΘK ρgeo` are derived. Proved from the data `RhoData` and the inputs.
Trust: d/c* (the class (iii) binders `hE`, `hΛ`, D-InducedFunctionals-02; free uses (Q2) of the
inputs at `R₀` and of `AugGeoLine`, `AugPolynomial`, `EtaProportionalToLambda`,
D-InducedFunctionals-06, -13). `Hyp` inputs: `PlacementFullyFaithful`. `Deferred` inputs:
`ConcentratedIso` (T-InducedFunctionals-22), `ZuckermanSingleDegree` (T-InducedFunctionals-23),
`DeltaAlphaFactorization` (T-InducedFunctionals-24), `TranslationEquivalence`
(T-InducedFunctionals-26), `RhoNonzeroAtZero` (T-InducedFunctionals-25), `HomLine`
(T-InducedFunctionals-27), `AugGeoLine` (T-InducedFunctionals-29), `AugPolynomial`
(T-InducedFunctionals-30), `EtaProportionalToLambda` (T-InducedFunctionals-31),
`GeometricImageNonvanishing` (T-InducedFunctionals-32). Formalization gaps: `hE`, `hΛ`, `E` untied
(D-InducedFunctionals-02, -07).
-/
theorem bc_end_to_end {K C L T Mod K' C' L' T' Mod'' : Type 1} [Category.{0} K] [Category.{0} C]
    [Category.{0} L] [Category.{0} T] [HasZeroMorphisms L] [HasZeroMorphisms T]
    [Category.{0} Mod] [HasZeroMorphisms Mod] [Category.{0} K'] [Category.{0} C'] [Category.{0} L']
    [Category.{0} T'] [HasZeroMorphisms L'] [HasZeroMorphisms T'] [Category.{0} Mod'']
    [Preadditive Mod''] [Linear ℂ Mod'']
    (R₀ : RhoData K C L T Mod (ModuleCat.{0} ℂ)) (R : RhoData K' C' L' T' Mod'' (ModuleCat.{0} ℂ))
    (hff₀ : PlacementFullyFaithful R₀.cd) (hiso₀ : ConcentratedIso R₀.cd)
    (hsd₀ : ZuckermanSingleDegree R₀) (hg₀ : DeltaAlphaFactorization R₀)
    (hff : PlacementFullyFaithful R.cd) (hiso : ConcentratedIso R.cd)
    (hsd : ZuckermanSingleDegree R) (hg : DeltaAlphaFactorization R)
    (htr : TranslationEquivalence R₀ R) (h₀ : RhoNonzeroAtZero R₀)
    (hsmul : ∀ {X Y : Mod''} (c : ℂ) (f : X ⟶ Y), R.Res.map (c • f) = c • R.Res.map f)
    {Vg Ig : Mod''}
    (ΘK : Vg ≅ R.cd.Hs.obj (R.S.fKL.obj (R.S.gKC.obj R.M)))
    (Θs : Ig ≅ R.cd.Hs.obj (R.S.gLT.obj (R.S.fCT.obj R.M)))
    (ρgeo : Vg ⟶ Ig) (hline : HomLine ρgeo)
    (aug : ℂ → Module.Dual ℂ R.I) (augG : ℂ → Module.Dual ℂ (R.Res.obj Ig)) (haug : ∀ s, aug s ≠ 0)
    (hlineaug : AugGeoLine (R.phiGeo Θs) aug augG)
    (w : R.Res.obj Ig) (ℓ : ℂ) (hℓ : ℓ ≠ 0) (hw : ∀ s, augG s w = ℓ) (p : Polynomial ℂ)
    (hp : AugPolynomial (R.phiGeo Θs) aug w p)
    {Λ : ℂ → Module.Dual ℂ R.V} (hΛ : ∀ s, Λ s ≠ 0) {a a' : ℂ → ℂ}
    (hprop : EtaProportionalToLambda R.ρ.hom (R.rhoGeoIota ΘK ρgeo) aug augG Λ a a')
    {E : Set ℂ} (hE : Dense Eᶜ) (ha'E : GeometricImageNonvanishing a' E)
    {η : ℂ → Module.Dual ℂ R.V} (hη : ∀ s, η s = a s • Λ s) :
    (∃ κ : ℂ, κ ≠ 0 ∧ ∀ s, a s = κ * a' s) ∧
      (∀ s, a s = 0 → s ∈ E) ∧ (∃ s, a s ≠ 0) ∧ ∀ s ∉ E, η s ≠ 0 := by
  have hρne : R.ρ ≠ 0 := rhononzero R₀ R hff₀ hiso₀ hsd₀ hg₀ hff hiso hsd hg htr h₀
  obtain ⟨c, hc, hcρ⟩ := R.rho_eq_smul hff hiso hsd hg hsmul ΘK Θs ρgeo hline hρne
  have hρ : R.ρ.hom = c • (R.phiGeo Θs : ↥(R.Res.obj Ig) →ₗ[ℂ] ↥R.I) ∘ₗ R.rhoGeoIota ΘK ρgeo := by
    have := congrArg ModuleCat.Hom.hom hcρ
    rw [this]
    ext x
    simp [RhoData.phiGeo, RhoData.rhoGeoIota, ModuleCat.hom_smul]
  obtain ⟨k₀, hk₀, hk⟩ := augScalar_const (R.phiGeo Θs) aug augG haug hlineaug w ℓ hℓ hw p hp
  obtain ⟨κ, hκ, hcomp⟩ := bcfun_of_bcmod (V := R.V) (ρ := R.ρ.hom) (ρG := R.rhoGeoIota ΘK ρgeo)
    (R.phiGeo Θs) ⟨c, hc, hρ⟩ hk₀ aug augG hk hΛ hprop
  exact ⟨⟨κ, hκ, hcomp⟩, cor_bc_ii hκ hcomp hE ha'E hΛ hη⟩

end AutomorphicPeriods.InducedFunctionals.BC
