module

public import AutomorphicPeriods.InducedFunctionals.BC.RhoData
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import AutomorphicPeriods.Common.Instances

/-!
# Results of [IndFunct] used as inputs of the comparison `ρ` versus `ρ_geo` ([IndFunct],
Section 6.8.3 of [IndFunct])

Trust-(d) inputs of Proposition 6.21 of [IndFunct], Theorem 6.22 of [IndFunct],
Lemma 6.12 of [IndFunct] and Corollary 6.23 of [IndFunct]: results proved in [IndFunct], not yet formalized,
each a `Prop` structure carried as a named explicit binder (conventions §4 (d)). The data
(`ConcentratedData`, `RhoData`, `MateTransport`) are in `BC/`. "Cohomology concentrated in the
single degree `S_𝔮`" is stated as membership in the essential image of the placement functor `ι`
(D-InducedFunctionals-04).
Tracking ids refer to `DEFERRED.md`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Polynomial

namespace AutomorphicPeriods.InducedFunctionals.Deferred

open BC

universe v u

section Derived

variable {Mod D : Type u} [Category.{v} Mod] [Category.{v} D]

/-- An object with cohomology in the single degree `S_𝔮` (an object of the essential image of the
placement functor `ι`) is isomorphic to its cohomology placed in that degree, naturally for
morphisms between such objects (proof of Proposition 6.21 of [IndFunct], second paragraph).
Trust: d. Proof: Proposition 6.21 of [IndFunct]. Rests on: `Hyp.PlacementFullyFaithful` (Pandžić
2007, §2.3). Untracked: -.
Row value (`DEFERRED.md`): d/c. Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`rhononzero`, `bc_scalar`, `bc_end_to_end`, `rho_ne_zero_iff`, `RhoData.rho_eq_smul`, and at `c.ι` in `map_eq_zero_iff`,
`ne_zero_iff` (only the conclusion counts). Tracking: T-InducedFunctionals-22. -/
structure ConcentratedIso (c : ConcentratedData Mod D) : Prop where
  exists_iso : ∃ iso : ∀ X, c.ι.essImage X → (X ≅ c.ι.obj (c.Hs.obj X)),
    ∀ {X Y : D} (hX : c.ι.essImage X) (hY : c.ι.essImage Y) (f : X ⟶ Y),
      f ≫ (iso Y hY).hom = (iso X hX).hom ≫ c.ι.map (c.Hs.map f)

end Derived

section Rho

variable {K C L T Mod Mod' : Type u} [Category.{v} K] [Category.{v} C] [Category.{v} L]
  [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T] [Category.{v} Mod]
  [HasZeroMorphisms Mod] [Category.{v} Mod'] [HasZeroMorphisms Mod']

/-- Lemma 6.16 of [IndFunct] (i): source and target of `β^equi(M_x)` have their cohomology in
the single degree `S_𝔮`, i.e. are isomorphic to modules placed in that degree (essential image of
`ι`).
Trust: d. Proof: Lemma 6.16 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Knapp–Vogan 1995, Thms 5.35 (b), 5.99 (b) and the proof of Theorem 5.99, Cor. 3.6, (5.3b) [c] | Miličić–Pandžić, (1.6) [c] |
Pandžić 2007, (1.3.3) [c] | Lemma 2.28 of [IndFunct] [d], sources: Knapp–Vogan 1995
(Proposition 4.173; p. 183; Theorem
3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a); Chapter I, Definitions 1.94, 1.115 and Lemma 1.113) [c].
Row value (`DEFERRED.md`): d/c* (open gap
D-InducedFunctionals-25 of its class (iii) parameters). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`rhononzero`, `bc_scalar`, `bc_end_to_end`, `rho_ne_zero_iff`, `RhoData.rho_eq_smul`.
Tracking: T-InducedFunctionals-23. -/
structure ZuckermanSingleDegree (R : RhoData K C L T Mod Mod') : Prop where
  src : R.cd.ι.essImage (R.S.fKL.obj (R.S.gKC.obj R.M))
  tgt : R.cd.ι.essImage (R.S.gLT.obj (R.S.fCT.obj R.M))

/-- Lemma 6.16 of [IndFunct] (ii), (iii): `δ∘α₁` is `H^{S_𝔮}` of the mate `β^equi(M_x)`,
followed by the base change isomorphism `b`.
Trust: d. Proof: Lemma 6.16 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Pandžić 2007, 1.3.2, 1.3.3 [c] | Miličić–Pandžić, 1.3, 1.4, 1.6 [c] | Kelly–Street 1974,
Prop. 2.2 [c] | Grothendieck 1957, II.2.2.1 [c] | (6) of [IndFunct] [d], sources:
Sun 2019 (Lemma 3.3, Proposition 3.4; arXiv numbering, not checked in print) [c].
Row value (`DEFERRED.md`): d/c* (open gap
D-InducedFunctionals-25 of its class (iii) parameters). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`rhononzero`, `bc_scalar`, `bc_end_to_end`, `rho_ne_zero_iff`, `RhoData.rho_eq_smul`.
Tracking: T-InducedFunctionals-24. -/
structure DeltaAlphaFactorization (R : RhoData K C L T Mod Mod') : Prop where
  eq : R.g = R.Res.map (R.cd.Hs.map (R.S.beta.app R.M)) ≫ R.b.hom

/-- `ρ ≠ 0` at `μ₀ = 0`: `η_{𝔥,0}|_B = η_{𝔩,0} ≠ 0` by Proposition 5.9 of [IndFunct] and
Theorem 5.7 of [IndFunct], last sentence of the proof of Proposition 6.21 of [IndFunct].
Trust: d. Proof: Proposition 6.21 of [IndFunct]. Rests on: `Deferred.EtaBottomNonzero`
(Theorem 5.7 of [IndFunct]), `Weights.nzero_real`, `Weights.nzero_cx` (Proposition 5.9 of [IndFunct],
formalized). Untracked: -. Row value (`DEFERRED.md`): d/c* (open gap
D-InducedFunctionals-25 of its class (iii) parameters). Q2 (`omitted hypothesis`,
D-InducedFunctionals-13), per use: free at `rhononzero`, `bc_scalar`, `bc_end_to_end`. Tracking:
T-InducedFunctionals-25. -/
structure RhoNonzeroAtZero (R₀ : RhoData K C L T Mod Mod') : Prop where
  ne_zero : R₀.ρ ≠ 0

variable {K' C' L' T' Mod'' : Type u} [Category.{v} K'] [Category.{v} C'] [Category.{v} L']
  [Category.{v} T'] [HasZeroMorphisms L'] [HasZeroMorphisms T'] [Category.{v} Mod'']
  [HasZeroMorphisms Mod'']

/-- The equivalence `Φ = Γ ∘ T_ϖ ∘ Δ` from the square of `μ₀` to that of `μ`, commuting with the
forgetful functors, a twist `Ξ` of the square of `μ` by a character of `K_ℂ/K⁰_ℂ`, and `Ξ Φ M_{x,μ₀}
≅ M_{x,μ}` (proof of Proposition 6.21 of [IndFunct], third and fourth paragraphs).
Trust: d. Proof: Proposition 6.21 of [IndFunct]. Rests on: `Deferred.ZuckermanSingleDegree`,
`Deferred.DeltaAlphaFactorization` (Lemma 6.16 of [IndFunct]), `Deferred.CentreActsByPsi`,
`Hyp.CentreActsByCharacter` (Lemma 6.17 of [IndFunct]), `Hyp.PlacementFullyFaithful` (Pandžić
2007, §2.3). Untracked: Pandžić 2007, 1.1, 2.1, 3.1.3, 3.1.5 [c] | Miličić–Pandžić, 5.2 [c] |
Lemma 6.18 of [IndFunct] [d], sources: Grothendieck 1957 (II.2.2.1) [c];
Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.2.10); Theorem 11.2.2; (9.4.7); (9.11.1); (11.1.7),
Remark 11.1.1; Corollary 11.2.6 (ii)) [c]; Miličić–Pandžić (§1; 5.2) [c]; Pandžić 2007 (1.3) [c] |
Lemma 3.7 of [IndFunct] [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((11.2.1);
Chapter 10, preamble) [c]; Vogan–Zuckerman 1984 ((5.1)) [c].
Row value (`DEFERRED.md`): d/c* (open gap
D-InducedFunctionals-25 of its class (iii) parameters). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`rhononzero`, `bc_scalar`, `bc_end_to_end`. Tracking: T-InducedFunctionals-26. -/
structure TranslationEquivalence (R₀ : RhoData K C L T Mod Mod')
    (R : RhoData K' C' L' T' Mod'' Mod') : Prop where
  exists_transport : ∃ (Φ : MateTransport R₀.S R.S) (Ξ : MateTransport R.S R.S),
    Nonempty (Ξ.eC.functor.obj (Φ.eC.functor.obj R₀.M) ≅ R.M)

end Rho

section Linear

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [Linear ℂ 𝒜]

/-- Lemma 6.20 of [IndFunct], first assertion: `Hom_{(𝔤,L)}(Γ(𝒳,ℳ), Γ(O_H,𝒩)) = ℂ · ρ_geo`.
Trust: d. Proof: Lemma 6.20 of [IndFunct]. Rests on: `Deferred.CentreActsByPsi`,
`Hyp.CentreActsByCharacter` (Lemma 6.17 of [IndFunct]). Untracked:
Lemma 3.7 of [IndFunct] [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((11.2.1);
Chapter 10, preamble) [c]; Vogan–Zuckerman 1984 ((5.1)) [c] | Lemma 6.17 of [IndFunct], (iv) [d],
sources:
Hotta–Takeuchi–Tanisaki 2008 (Corollary 11.2.6 (ii)) [c] | Hotta–Takeuchi–Tanisaki 2008 (Theorem 1.6.1,
p. 48) [c] (Kashiwara's equivalence, (St2)) | Kashiwara 1989 (4.16, pp. 87–88) [c] |
Lemma 6.6 of [IndFunct] [d] (`L_ℂ` acts simply transitively on `Z`), sources: -.
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-48: Hypothesis (T)
of Section 2.9.2 of [IndFunct] dropped). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use:
free at
`bc_end_to_end`, `bc_scalar`, `RhoData.rho_eq_smul`. Tracking: T-InducedFunctionals-27. -/
structure HomLine {Vg Ig : 𝒜} (ρgeo : Vg ⟶ Ig) : Prop where
  exists_smul : ∀ f : Vg ⟶ Ig, ∃ c : ℂ, f = c • ρgeo

/-- `End_{(𝔤,K)}(V_g) = ℂ` for `V_g = Γ(𝒳,ℳ) ≅ V`: Lemma 3.5 of [IndFunct], as
used in the proof of Theorem 6.22 of [IndFunct] ("another choice of `Θ_K` changes `c` by a non-zero
factor, `End(V) = ℂ`").
Trust: d. Proof: Lemma 3.5 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Hotta–Takeuchi–Tanisaki 2008, Thms 1.4.10, 1.6.1, (11.1.4) [c].
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-38: the hypotheses
of Lemma 3.5 of [IndFunct] dropped). Tracking: T-InducedFunctionals-28. -/
structure EndomorphismsScalar (Vg : 𝒜) : Prop where
  exists_smul_id : ∀ g : Vg ⟶ Vg, ∃ a : ℂ, g = a • 𝟙 Vg

end Linear

section Functionals

variable {V Ig I : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Ig] [Module ℂ Ig]
  [AddCommGroup I] [Module ℂ I]

/-- `aug_s ∘ φ` lies in the line spanned by `aug^geo_s`, for every `s`: Lemma 6.11 of [IndFunct]
(`Hom_{𝔥,L}(I_geo, ψ_s ε_G)` is a line), as used in the proof of Lemma 6.12 of [IndFunct].
Trust: d. Proof: Lemma 6.11 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Lemma 6.10 of [IndFunct] [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((11.1.7),
Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof)
[c]; Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the
remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c] |
Lemma 6.2 of [IndFunct] [d] (its proof uses the standard facts of
Section 6.2 of [IndFunct]), sources: Mumford–Fogarty–Kirwan 1994
(Theorem 1.1, p. 27, Amplification 1.3, p. 30) [c]; Rinehart 1963 (Theorem 3.1, p. 198) [c].
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-48: Hypothesis (T)
of Section 2.9.2 of [IndFunct] dropped). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use:
free at
`bc_end_to_end`, `augScalar_const`. Tracking:
T-InducedFunctionals-29. -/
structure AugGeoLine (φ : Ig ≃ₗ[ℂ] I) (aug : ℂ → Module.Dual ℂ I) (augG : ℂ → Module.Dual ℂ Ig) :
    Prop where
  exists_scalar : ∀ s, ∃ k : ℂ, ∀ x, aug s (φ x) = k * augG s x

/-- `s ↦ aug_s(φ(w))` is a polynomial (proof of Lemma 6.12 of [IndFunct]: `s` enters only through
`ψ_s(u)`, `u ∈ U(𝔥)`).
Trust: d. Proof: Lemma 6.12 of [IndFunct]. Rests on: `Deferred.EtaFamilyPolynomial`
(Lemma 2.29 of [IndFunct]). Untracked: Lemma 4.2 of [IndFunct] [d], sources: - (through
Lemma 6.5 of [IndFunct] [d], sources: -; (18) of [IndFunct] [d], sources:
-) | Lemma 6.6 of [IndFunct] [d], sources: - | (26) of [IndFunct] [d], sources: -.
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-48: Hypothesis (T)
of Section 2.9.2 of [IndFunct] dropped). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use:
free at
`augScalar_const`, `bc_end_to_end`. Tracking: T-InducedFunctionals-30. -/
structure AugPolynomial (φ : Ig ≃ₗ[ℂ] I) (aug : ℂ → Module.Dual ℂ I) (w : Ig) (p : ℂ[X]) :
    Prop where
  eval_eq : ∀ s, aug s (φ w) = p.eval s

/-- (28) of [IndFunct]: `η_s = aug_s ∘ ρ = a(s) Λ_s|_V` and
`η^geo_s = aug^geo_s ∘ ρ_geo ∘ ι = a'(s) Λ_s|_V` for every `s` (by Theorem 6.4 of [IndFunct] and
Corollary 6.3 of [IndFunct]). The linear forms are not tied to the representations
(D-InducedFunctionals-06).
Trust: d. Proof: (28) of [IndFunct]. Rests on: `Route2.rigidity`
(Theorem 6.4 of [IndFunct], formalized), `Deferred.MultOneOffE`, `Hyp.JacquetRankinSelbergFunctionals`,
`Deferred.EtaEquivariant`, `Deferred.EtaFamilyPolynomial`, `Deferred.AugGeoLine` (the hypotheses of
Theorem 6.4 of [IndFunct] as verified in Section 6.6 of [IndFunct]). Untracked:
Lemma 6.10 of [IndFunct] [d] (one representation `ρ_geo(ιv) = Σ u_i w_i` for all `s`), sources: as in
`AugGeoLine` (Hotta–Takeuchi–Tanisaki 2008, Hartshorne 1977, Jantzen 2003, Lazarsfeld 2004) [c].
Row value (`DEFERRED.md`): d/c* (mark of `Deferred.MultOneOffE`, D-InducedFunctionals-35). Q2
(`omitted hypothesis`, D-InducedFunctionals-06), per use: free at `bcfun_of_bcmod`, `bc_end_to_end`.
Tracking: T-InducedFunctionals-31. -/
structure EtaProportionalToLambda (ρ : V →ₗ[ℂ] I) (ρG : V →ₗ[ℂ] Ig) (aug : ℂ → Module.Dual ℂ I)
    (augG : ℂ → Module.Dual ℂ Ig) (Λ : ℂ → Module.Dual ℂ V) (a a' : ℂ → ℂ) : Prop where
  eta_eq : ∀ s, (aug s) ∘ₗ ρ = a s • Λ s
  etaGeo_eq : ∀ s, (augG s) ∘ₗ ρG = a' s • Λ s

end Functionals

/-- Corollary 6.15 of [IndFunct] (i): `a'(s) ≠ 0` for `s ∉ E`, `E` the exceptional set of
Theorem 6.1 of [IndFunct]; `E` is not tied to that set here (D-InducedFunctionals-07).
Trust: d. Proof: Corollary 6.15 of [IndFunct]. Rests on: `Deferred.MultOneOffE`,
`Deferred.EtaBottomNonzero`, `Route2.rigidity`. Untracked: Theorem 6.14 of [IndFunct] [d],
sources: Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.1.4); Theorem 1.6.1; Theorem 1.4.10; (11.1.7),
Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof)
[c]; Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5
(a); Chapter I, Definitions 1.94, 1.115 and Lemma 1.113) [c]; Sun 2019 (Lemma 3.6) [c];
Vogan–Zuckerman 1984 (Theorem 5.5; Theorem 5.6; Theorem 5.6 (a); Theorem 5.6, Proposition 6.3 (c))
[c]; Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the
remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c].
Row value (`DEFERRED.md`): d/c* (mark of `Deferred.EtaBottomNonzero`, D-InducedFunctionals-03).
Tracking: T-InducedFunctionals-32. -/
structure GeometricImageNonvanishing (a' : ℂ → ℂ) (E : Set ℂ) : Prop where
  ne_zero : ∀ s ∉ E, a' s ≠ 0

end AutomorphicPeriods.InducedFunctionals.Deferred
