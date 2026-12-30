module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import AutomorphicPeriods.InducedFunctionals.BC.RhoNonzero
public import AutomorphicPeriods.InducedFunctionals.Route2.Cosets

/-!
# Theorem 6.22 of [IndFunct] (the scalar `c`) and Corollary 6.23 of [IndFunct] (algebraic core)

Source: Theorem 6.22 of [IndFunct], proof,
last four sentences; Lemma 6.12 of [IndFunct] and Corollary 6.23 of [IndFunct] with
Corollary 6.15 of [IndFunct](i).

* `bc_scalar`: `Θ_*⁻¹ ∘ β ∘ Θ_K ∈ Hom_{(𝔤,L)}(Γ(𝒳,ℳ), Γ(O_H,𝒩))` lies in the line `ℂ ρ_geo`
  (Lemma 6.20 of [IndFunct], hypothesis `hline`), hence equals `c ρ_geo`, and `c ≠ 0` as `β ≠ 0`
  by Proposition 6.21 of [IndFunct] (`rhononzero`, applied inside the proof; the step for a free
  `β ≠ 0` is `bc_scalar_of_ne_zero`). `bc_scalar_change`: another choice of `Θ_K` changes `c`
  by a non-zero
  factor, `End V = ℂ` (Lemma 3.5 of [IndFunct]).
* `bcfun_of_bcmod`: (BC_mod) ⇒ (BC_fun) (Lemma 6.12 of [IndFunct]), including "a polynomial
  without zeros is
  constant".
* `cor_bc_ii`: Corollary 6.23 of [IndFunct](ii): `a = κ a'`, `κ ≠ 0`, zeros of `a` in `E`, `a ≠ 0`, and
  `η_s ≠ 0` for `s ∉ E`.

`hline` (Lemma 6.20 of [IndFunct]) is
`Deferred.HomLine`, `hEnd`
is `Deferred.EndomorphismsScalar`, the line of `aug_s ∘ φ` and the polynomiality `hp` are
`Deferred.AugGeoLine`, `Deferred.AugPolynomial`, `ha`, `ha'` ((28) of [IndFunct]) are
`Deferred.EtaProportionalToLambda`, `ha'` of `cor_bc_ii` (Corollary 6.15 of [IndFunct](i)) is
`Deferred.GeometricImageNonvanishing`; the inputs of `RhoData` are those of `BC/RhoNonzero.lean`.
`iso_eq_smul_one` keeps its own hypothesis `hEnd` raw (a general lemma).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Polynomial

namespace AutomorphicPeriods.InducedFunctionals.BC

open Hyp Deferred

universe v u

section ThmBC

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [Linear ℂ 𝒜]

/-- The scalar of Theorem 6.22 of [IndFunct] for a free non-zero `β`: if `Hom(Vg, Ig) = ℂ ρ_geo` and
`β ≠ 0`, then `β ∘ Θ_K = c · Θ_* ∘ ρ_geo` with `c ≠ 0`. -/
theorem bc_scalar_of_ne_zero {Vg RK Ig RL : 𝒜} (ΘK : Vg ≅ RK) (Θs : Ig ≅ RL) (β : RK ⟶ RL)
    (ρgeo : Vg ⟶ Ig) (hline : HomLine ρgeo) (hβ : β ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ΘK.hom ≫ β = c • (ρgeo ≫ Θs.hom) := by
  have hf : ΘK.hom ≫ β ≫ Θs.inv ≠ 0 := (comp_iso_ne_zero_iff ΘK Θs β).2 hβ
  obtain ⟨c, hc⟩ := hline.exists_smul (ΘK.hom ≫ β ≫ Θs.inv)
  refine ⟨c, ?_, ?_⟩
  · rintro rfl; apply hf; rw [hc]; simp
  · have := congrArg (· ≫ Θs.hom) hc
    simpa [Linear.smul_comp] using this

end ThmBC

/-- **Theorem 6.22 of [IndFunct], the scalar**, for given isomorphisms `ΘK`, `Θs` (their existence is not
asserted, D-InducedFunctionals-47; the printed Hypothesis (T) is not a hypothesis, D-InducedFunctionals-48).
For the data `R₀` (at `μ₀ = 0`) and `R` (at `μ`) of
Proposition 6.21 of [IndFunct]: `ΘK : Γ(𝒳,ℳ) ≅ R^SΓ_{K,C}(M_x)` and `Θs : Γ(O_H,𝒩) ≅ R^SΓ_{L,1}(M_x)`
(composed with base change) are isomorphisms in the `(𝔤,L)`-category of `R`,
`β = H^S(β^equi(M_x))` is the `(𝔤,L)`-homomorphism of Lemma 6.16 of [IndFunct](iii) and
`hline` is Lemma 6.20 of [IndFunct] (`Hom = ℂ ρ_geo`). Then `β ∘ Θ_K = c · Θ_* ∘ ρ_geo` with
`c ≠ 0`; `β ≠ 0` is obtained from Proposition 6.21 of [IndFunct] (`rhononzero`), as in the
printed proof. Trust: d/c* (free uses at `R₀` of `RhoNonzeroAtZero`,
`TranslationEquivalence` and the `RhoData` inputs, and of `HomLine`, Q2,
D-InducedFunctionals-13). `Hyp` inputs: `PlacementFullyFaithful`. `Deferred` inputs:
`ConcentratedIso` (T-InducedFunctionals-22), `ZuckermanSingleDegree` (T-InducedFunctionals-23),
`DeltaAlphaFactorization` (T-InducedFunctionals-24), `TranslationEquivalence`
(T-InducedFunctionals-26), `RhoNonzeroAtZero` (T-InducedFunctionals-25), `HomLine`
(T-InducedFunctionals-27). -/
theorem bc_scalar {K C L T Mod K' C' L' T' Mod'' Mod' : Type u} [Category.{v} K] [Category.{v} C]
    [Category.{v} L] [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T]
    [Category.{v} Mod] [HasZeroMorphisms Mod] [Category.{v} Mod']
    [HasZeroMorphisms Mod'] [Category.{v} K'] [Category.{v} C'] [Category.{v} L'] [Category.{v} T']
    [HasZeroMorphisms L'] [HasZeroMorphisms T'] [Category.{v} Mod''] [Preadditive Mod'']
    [Linear ℂ Mod'']
    (R₀ : RhoData K C L T Mod Mod') (R : RhoData K' C' L' T' Mod'' Mod')
    (hff₀ : PlacementFullyFaithful R₀.cd) (hiso₀ : ConcentratedIso R₀.cd)
    (hsd₀ : ZuckermanSingleDegree R₀) (hg₀ : DeltaAlphaFactorization R₀)
    (hff : PlacementFullyFaithful R.cd) (hiso : ConcentratedIso R.cd)
    (hsd : ZuckermanSingleDegree R) (hg : DeltaAlphaFactorization R)
    (htr : TranslationEquivalence R₀ R) (h₀ : RhoNonzeroAtZero R₀) {Vg Ig : Mod''}
    (ΘK : Vg ≅ R.cd.Hs.obj (R.S.fKL.obj (R.S.gKC.obj R.M)))
    (Θs : Ig ≅ R.cd.Hs.obj (R.S.gLT.obj (R.S.fCT.obj R.M)))
    (ρgeo : Vg ⟶ Ig) (hline : HomLine ρgeo) :
    ∃ c : ℂ, c ≠ 0 ∧
      ΘK.hom ≫ R.cd.Hs.map (R.S.beta.app R.M) = c • (ρgeo ≫ Θs.hom) := by
  have hρ : R.ρ ≠ 0 := rhononzero R₀ R hff₀ hiso₀ hsd₀ hg₀ hff hiso hsd hg htr h₀
  have hβ : R.cd.Hs.map (R.S.beta.app R.M) ≠ 0 :=
    (ConcentratedData.ne_zero_iff hff hiso hsd.src hsd.tgt _).1
      ((R.rho_ne_zero_iff hff hiso hsd hg).1 hρ)
  exact bc_scalar_of_ne_zero ΘK Θs _ ρgeo hline hβ

section ThmBCChange

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [Linear ℂ 𝒜]

/-- An isomorphism of an object with `End = ℂ` is a non-zero scalar. -/
theorem iso_eq_smul_one {V : 𝒜} (hEnd : ∀ g : V ⟶ V, ∃ a : ℂ, g = a • 𝟙 V) (e : V ≅ V) :
    ∃ a : ℂ, a ≠ 0 ∧ e.hom = a • 𝟙 V := by
  obtain ⟨a, ha⟩ := hEnd e.hom
  by_cases h : a = 0
  · subst h
    have h1 : (𝟙 V : V ⟶ V) = 0 := by
      have := congrArg (· ≫ e.inv) ha
      simpa using this
    exact ⟨1, one_ne_zero, by rw [ha, h1]; simp⟩
  · exact ⟨a, h, ha⟩

/-- **Theorem 6.22 of [IndFunct], "another choice of `Θ_K` changes `c` by a non-zero factor"**: if
`End Vg = ℂ`,
`Θ_K'` is another isomorphism and `Θ_K ∘ β = c Θ_* ρ_geo`, then `Θ_K' ∘ β = (a c) Θ_* ρ_geo` with
`a ≠ 0`. Trust: d/c* (the `Deferred` inputs rest on (c) inputs, `DEFERRED.md`; mark
of `EndomorphismsScalar`, D-InducedFunctionals-38). `Deferred` inputs: `EndomorphismsScalar`
(T-InducedFunctionals-28). -/
theorem bc_scalar_change {Vg RK Ig RL : 𝒜} (hEnd : EndomorphismsScalar Vg)
    (ΘK ΘK' : Vg ≅ RK) (Θs : Ig ≅ RL) (β : RK ⟶ RL) (ρgeo : Vg ⟶ Ig) {c : ℂ}
    (hc : ΘK.hom ≫ β = c • (ρgeo ≫ Θs.hom)) :
    ∃ a : ℂ, a ≠ 0 ∧ ΘK'.hom ≫ β = (a * c) • (ρgeo ≫ Θs.hom) := by
  obtain ⟨a, ha, he⟩ := iso_eq_smul_one hEnd.exists_smul_id (ΘK' ≪≫ ΘK.symm)
  refine ⟨a, ha, ?_⟩
  have h1 : ΘK'.hom = (a • 𝟙 Vg) ≫ ΘK.hom := by
    have := congrArg (· ≫ ΘK.hom) he
    simpa using this
  rw [h1, Linear.smul_comp, Category.id_comp, Linear.smul_comp, hc, smul_smul]

end ThmBCChange

section BCForms

variable {V Ig I : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Ig] [Module ℂ Ig]
  [AddCommGroup I] [Module ℂ I]

/-- **Lemma 6.12 of [IndFunct], (BC_mod) ⇒ (BC_fun)**, first half: `aug_s ∘ φ` lies in the line
spanned by
`aug^geo_s` (`hline`; Lemma 6.11 of [IndFunct]), `aug^geo_s(w) = ℓ(w) ≠ 0` for one `w` and every
`s`, `aug_s ≠ 0`,
`φ` an isomorphism, and `s ↦ aug_s(φ w)` a polynomial. Then `aug_s ∘ φ = k₀ aug^geo_s` with a constant
`k₀ ≠ 0`. Trust: d/c* (free use of `AugPolynomial`, Q2,
D-InducedFunctionals-13). `Deferred` inputs: `AugGeoLine` (T-InducedFunctionals-29), `AugPolynomial`
(T-InducedFunctionals-30). -/
theorem augScalar_const (φ : Ig ≃ₗ[ℂ] I) (aug : ℂ → Module.Dual ℂ I) (augG : ℂ → Module.Dual ℂ Ig)
    (haug : ∀ s, aug s ≠ 0) (hline : AugGeoLine φ aug augG)
    (w : Ig) (ℓ : ℂ) (hℓ : ℓ ≠ 0) (hw : ∀ s, augG s w = ℓ) (p : ℂ[X])
    (hp : AugPolynomial φ aug w p) :
    ∃ k₀ : ℂ, k₀ ≠ 0 ∧ ∀ s x, aug s (φ x) = k₀ * augG s x := by
  choose k hk using hline.exists_scalar
  have hks : ∀ s, k s ≠ 0 := by
    intro s h0
    apply haug s
    ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp [hk s x, h0]
  have hpne : ∀ s, p.eval s ≠ 0 := fun s => by
    rw [← hp.eval_eq s, hk s w, hw s]; exact mul_ne_zero (hks s) hℓ
  obtain ⟨c, hc, hpc⟩ := Route2.exists_const_of_forall_eval_ne_zero hpne
  have hkc : ∀ s, k s = c / ℓ := fun s => by
    have : k s * ℓ = c := by rw [← hpc s, ← hp.eval_eq s, hk s w, hw s]
    rw [eq_div_iff hℓ]; exact this
  exact ⟨c / ℓ, div_ne_zero hc hℓ, fun s x => by rw [hk s x, hkc s]⟩

/-- (BC_mod) (Section 6.8.1 of [IndFunct], key
(BC$_{\rm mod}$) in Section 6.8.1 of [IndFunct]) for the isomorphism `φ : I_geo → I`: there is
`c ∈ ℂ^×` with `ρ = c · φ ∘ ρ_geo ∘ ι`, where `ρG = ρ_geo ∘ ι`. The printed condition asserts the
existence of `φ`; here `φ` is a parameter, so that the hypotheses of the proof of
Lemma 6.12 of [IndFunct] which concern `φ` can name it (a theorem for every `φ` assuming
`BCmod φ ρ ρG` is the theorem under `∃ φ, BCmod φ ρ ρG`). `φ` does not depend on `s` (there is no
`s` in its type). The print asks for an `(𝔥, L)`-isomorphism; `φ` is only `ℂ`-linear here, as
`I`, `I_geo` carry no `(𝔥, L)`-action (D-InducedFunctionals-33). Statement `def` of a named hypothesis (conventions §4.0); its carrier `hmod` of `bcfun_of_bcmod` is class (iii) (D-InducedFunctionals-33); trust `-`.
-/
def BCmod (φ : Ig ≃ₗ[ℂ] I) (ρ : V →ₗ[ℂ] I) (ρG : V →ₗ[ℂ] Ig) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ρ = c • (φ : Ig →ₗ[ℂ] I) ∘ₗ ρG

/-- **Lemma 6.12 of [IndFunct]** end: (BC_mod) `ρ = c φ ρ_geo ι` (`BCmod`) gives (BC_fun)
`a = κ a'` with `κ = c k₀ ≠ 0`.
`η_s = aug_s ∘ ρ = a(s) Λ_s|_V`, `η^geo_s = aug^geo_s ∘ ρ_geo ι = a'(s) Λ_s|_V`, `Λ_s ≠ 0`
(equation (28) of [IndFunct]). Trust: d/c* (free use of
`EtaProportionalToLambda`, Q2, D-InducedFunctionals-06; open gaps D-InducedFunctionals-27 and
D-InducedFunctionals-33, the latter of `hmod`: (BC_mod) with `φ` only `ℂ`-linear).
Conditional on: (BC_mod). `Deferred` inputs: `EtaProportionalToLambda` (T-InducedFunctionals-31). -/
theorem bcfun_of_bcmod {ρ : V →ₗ[ℂ] I} {ρG : V →ₗ[ℂ] Ig} (φ : Ig ≃ₗ[ℂ] I) {k₀ : ℂ}
    (hmod : BCmod φ ρ ρG) (hk₀ : k₀ ≠ 0)
    (aug : ℂ → Module.Dual ℂ I) (augG : ℂ → Module.Dual ℂ Ig)
    (hk : ∀ s x, aug s (φ x) = k₀ * augG s x)
    {Λ : ℂ → Module.Dual ℂ V} (hΛ : ∀ s, Λ s ≠ 0) {a a' : ℂ → ℂ}
    (hprop : EtaProportionalToLambda ρ ρG aug augG Λ a a') :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ s, a s = κ * a' s := by
  obtain ⟨c, hc, hρ⟩ := hmod
  refine ⟨c * k₀, mul_ne_zero hc hk₀, fun s => ?_⟩
  have h1 : a s • Λ s = (c * k₀ * a' s) • Λ s := by
    rw [← hprop.eta_eq s, mul_smul, mul_smul, ← hprop.etaGeo_eq s]
    ext v
    simp [hρ, hk s]
  have := sub_eq_zero.2 h1
  rw [← sub_smul, smul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_right (hΛ s))

end BCForms

section CorBC

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Corollary 6.23 of [IndFunct](ii)**: from (BC_fun) `a = κ a'`, `κ ≠ 0`, and
Corollary 6.15 of [IndFunct](i)
(`a'(s) ≠ 0` for `s ∉ E`), with `Eᶜ` non-empty (it is dense): the zeros of `a` lie in `E`, `a ≠ 0` (as a
function), and `η_s = a(s) Λ_s|_V ≠ 0` for every `s ∉ E`. Trust: d/c* (the
class (iii) binder `hE`, D-InducedFunctionals-02; the `Deferred` input is d/c, its use bound).
`Deferred` inputs: `GeometricImageNonvanishing` (T-InducedFunctionals-32). Formalization gaps: `hE`,
`E` untied (D-InducedFunctionals-07). -/
theorem cor_bc_ii {a a' : ℂ → ℂ} {κ : ℂ} (hκ : κ ≠ 0) (hcomp : ∀ s, a s = κ * a' s)
    {E : Set ℂ} (hE : Dense Eᶜ) (ha' : GeometricImageNonvanishing a' E)
    {Λ η : ℂ → Module.Dual ℂ V} (hΛ : ∀ s, Λ s ≠ 0) (hη : ∀ s, η s = a s • Λ s) :
    (∀ s, a s = 0 → s ∈ E) ∧ (∃ s, a s ≠ 0) ∧ ∀ s ∉ E, η s ≠ 0 := by
  have hnz : ∀ s ∉ E, a s ≠ 0 := fun s hs => by
    rw [hcomp s]; exact mul_ne_zero hκ (ha'.ne_zero s hs)
  refine ⟨fun s hs => by_contra fun h => hnz s h hs, ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs⟩ := hE.nonempty
    exact ⟨s, hnz s hs⟩
  · rw [hη s]; exact smul_ne_zero (hnz s hs) (hΛ s)

end CorBC


section EndToEnd

/-- **Theorem 6.22 of [IndFunct] for a `RhoData`, (BC_mod).** `ΘK : Γ(𝒳,ℳ) ≅ R^SΓ^𝔤_{K,C}(M_x)` and
`Θs : Γ(O_H,𝒩) ≅ R^SΓ^𝔤_{L,1}(M_x)` are isomorphisms in `Mod` (`(𝔤,L)`-modules), `ρgeo` the geometric
`ρ_geo`, `hline` is Lemma 6.20 of [IndFunct] (`Hom_{(𝔤,L)}(Γ(𝒳,ℳ), Γ(O_H,𝒩)) = ℂ ρ_geo`, on
`Mod`-morphisms) and
`hsmul` says that `Res` is `ℂ`-linear. As in the paper, `bc_scalar_of_ne_zero` is applied in `Mod` to
`Θ_*⁻¹ ∘ β ∘ Θ_K`, `β = H^S(β^equi(M_x))` the `(𝔤,L)`-homomorphism of
Lemma 6.16 of [IndFunct](iii)
(`β ≠ 0` from `ρ ≠ 0` by `RhoData.rho_ne_zero_iff`), and the result is transported to `Mod'` by `Res`.
The conclusion is (BC_mod) `ρ = c · φ ∘ ρ_geo ∘ ι`, `c ≠ 0`, with `ι = Θ_K⁻¹ ∘ 𝒟` (`D1.hom ≫ Res ΘK⁻¹`) and
`φ = 𝒟⁻¹ ∘ Θ_L` (`Res Θs ≫ b ≫ D2⁻¹`, `Θ_L` = `Θ_*` followed by base change `b`), the `φ`, `ι` of
Corollary 6.23 of [IndFunct](i). Proved from `hline`. Trust: d/c* (its uses of the `RhoData`
inputs leave `R.cd.ι` and `R.S.beta`, which do not occur in the conclusion, free: Q2,
D-InducedFunctionals-13; also through `rho_ne_zero_iff`). `Hyp` inputs: `PlacementFullyFaithful`.
`Deferred` inputs: `ConcentratedIso` (T-InducedFunctionals-22), `ZuckermanSingleDegree`
(T-InducedFunctionals-23), `DeltaAlphaFactorization` (T-InducedFunctionals-24), `HomLine`
(T-InducedFunctionals-27). -/
theorem RhoData.rho_eq_smul {K C L T Mod Mod' : Type u} [Category.{v} K] [Category.{v} C]
    [Category.{v} L] [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T]
    [Category.{v} Mod] [Preadditive Mod] [Linear ℂ Mod]
    [Category.{v} Mod'] [Preadditive Mod'] [Linear ℂ Mod']
    (R : RhoData K C L T Mod Mod')
    (hff : PlacementFullyFaithful R.cd) (hiso : ConcentratedIso R.cd)
    (hsd : ZuckermanSingleDegree R) (hg : DeltaAlphaFactorization R)
    (hsmul : ∀ {X Y : Mod} (c : ℂ) (f : X ⟶ Y), R.Res.map (c • f) = c • R.Res.map f)
    {Vg Ig : Mod}
    (ΘK : Vg ≅ R.cd.Hs.obj (R.S.fKL.obj (R.S.gKC.obj R.M)))
    (Θs : Ig ≅ R.cd.Hs.obj (R.S.gLT.obj (R.S.fCT.obj R.M)))
    (ρgeo : Vg ⟶ Ig)
    (hline : HomLine ρgeo)
    (hρ : R.ρ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      R.ρ = c • ((R.D1.hom ≫ R.Res.map ΘK.inv) ≫ R.Res.map ρgeo ≫
                 (R.Res.map Θs.hom ≫ R.b.hom ≫ R.D2.inv)) := by
  have hβ : R.cd.Hs.map (R.S.beta.app R.M) ≠ 0 :=
    (ConcentratedData.ne_zero_iff hff hiso hsd.src hsd.tgt _).1
      ((R.rho_ne_zero_iff hff hiso hsd hg).1 hρ)
  obtain ⟨c, hc, h⟩ := bc_scalar_of_ne_zero ΘK Θs (R.cd.Hs.map (R.S.beta.app R.M)) ρgeo hline hβ
  refine ⟨c, hc, ?_⟩
  have h' := congrArg R.Res.map h
  rw [hsmul, Functor.map_comp, Functor.map_comp] at h'
  -- `Res β = Res ΘK⁻¹ ≫ c • (Res ρgeo ≫ Res Θs)`
  have h'' : R.Res.map (R.cd.Hs.map (R.S.beta.app R.M)) =
      R.Res.map ΘK.inv ≫ (c • (R.Res.map ρgeo ≫ R.Res.map Θs.hom)) := by
    rw [← h', ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [R.hρ, hg.eq, h'']
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul]

end EndToEnd

end AutomorphicPeriods.InducedFunctionals.BC
