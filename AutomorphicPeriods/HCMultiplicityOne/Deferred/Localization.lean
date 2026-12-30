module

public import AutomorphicPeriods.HCMultiplicityOne.Localization.Data
public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Core

/-!
# Results of [MultOne] used as inputs of the localization and of the GGP numbers

Trust-(d) inputs of Proposition 5.16 of [MultOne], of the algebraic parts of Theorem 6.2 of [MultOne]
(1), (3) and of Proposition 8.41 of [MultOne], Theorem 7.11 of [MultOne] as formalized in
`Localization/Assembly.lean`: results proved in [MultOne], not yet formalized, each a `Prop` structure
carried as a named explicit binder (conventions §4 (d)). They are stated on the free data
`LocalizationData`, `OrbitInput` and the open-orbit coordinates, i.e. they are hypotheses on the
supplied data, the printed results only for the data of [MultOne] (D-HCMultiplicityOne-05). Tracking ids
refer to `DEFERRED.md`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.Deferred

open Module MvPolynomial AutomorphicPeriods.HCMultiplicityOne.Localization
    AutomorphicPeriods.HCMultiplicityOne.TheoremA

section Localization

variable {ι : Type} {O : ι → OrbitInput}

/-- Theorem 5.5 of [MultOne], `n = 0`, in dimensions: if every non-open orbit
satisfies (Sl_𝒞) (contraction by `φ_𝒞`, implied by (LP′)(a)) and (LV_𝒞) (no local weight is
`0`), restriction to the open orbit gives `dim ℍ^0(𝒳, 𝒦_d ⊗ ε'^{-1})^{G₀} = dim ℍ^0(S₀, 𝒦_d(y₀) ⊗
ε'^{-1})` for all `d`. The statement also absorbs the contraction clause of
Theorem 5.11 of [MultOne] and Lemma 5.12 of [MultOne], the paragraph "Twists" and (G1),
(S2), (G3), which have no Lean counterpart (`(O C).φ` positive on the twisted weights is taken as
(Sl_𝒞)); the hypotheses (S1′) = (G1) and (S2) of the theorem are dropped (D-HCMultiplicityOne-09).
Trust: d. Proof: Theorem 5.5 of [MultOne], which uses neither
Theorem 5.11 of [MultOne] nor Lemma 5.12 of [MultOne]; their contraction clauses enter
only through this statement (untracked entries). Rests on: no `lean_decl` constant. Untracked: see
`DEFERRED.md`, T-HCMultiplicityOne-03. Row value (`DEFERRED.md`): d/c* (`stronger statement`,
D-HCMultiplicityOne-09; `omitted hypothesis`, D-HCMultiplicityOne-29: the standing assumption on
`G_0` of §5). Q2 (`omitted hypothesis`, D-HCMultiplicityOne-05), per use: free at
`prop_axiomsG`, `prop_axiomsG_G6`, `numbers_of_geometry`, `prop_core_of_geometry`,
`theoremA_of_geometry`, `ggpNumbers_of_geometry`, `theoremG_of_geometry`.
Tracking: T-HCMultiplicityOne-03. -/
structure Localization (B : LocalizationData ι O) : Prop where
  iso : (∀ C, (∀ l, 0 < (O C).φ ((O C).W.tw l)) ∧ ∀ x ∈ B.localWeights C, x ≠ 0) →
    ∀ d, B.inv d = B.openTerm d

/-- Lemmas 5.8 of [MultOne] (iii) and Lemma 5.9 of [MultOne]: every `T_𝒞`-weight
of `Λ^a 𝔲_𝒞^* ⊗ ℍ^p_y(Σ, (𝒦_d ⊗ ε'^{-1})|_Σ)` is a displayed weight.
Trust: d. Proof: Lemma 5.9 of [MultOne]. Rests on:
no `lean_decl` constant. Untracked: Lemma 5.8 of [MultOne] [d], sources: -.
Row value (`DEFERRED.md`): d* (`omitted hypothesis`, D-HCMultiplicityOne-28: positivity of `φ`
on the weights of `N_𝒞^*`, and the standing (K), (Sl_𝒞), (Tr_𝒞) of
Section 5.3 of [MultOne]; D-HCMultiplicityOne-29: the standing assumption on `G_0` of §5).
Q2 (`omitted hypothesis`, D-HCMultiplicityOne-05), per use: free at
`prop_axiomsG`, `prop_axiomsG_G6`, `numbers_of_geometry`, `prop_core_of_geometry`,
`theoremA_of_geometry`, `ggpNumbers_of_geometry`, `theoremG_of_geometry`,
`lpweightbound_localWeights`, `mplus_localWeights`. Tracking: T-HCMultiplicityOne-04. -/
structure SliceLocalWeights (B : LocalizationData ι O) : Prop where
  sub : ∀ C, B.localWeights C ⊆ (O C).W.displayed

/-- Proposition 8.41 of [MultOne], assertion "(G2)–(G5) with (M⁺) hold" (the conditions at the
non-open orbits: the statement `def`s `G2`, `G4`, `G5`, the Schur minor and `c ≥ 1`), for the GGP
pair. Trust: d. Proof: Proposition 8.41 of [MultOne]. Rests on: no `lean_decl` constant. Untracked:
Corollary 8.30 of [MultOne] [d], sources: - | Theorem 8.32 of [MultOne] [d], sources: - |
Lemma 8.40 of [MultOne] [d], sources: - | Lemma 5.12 of [MultOne] [d], sources: - |
paragraph "Parameters" of Section 8.4.1 of [MultOne] [d] (Vogan–Zuckerman 1984 [c]), and
further entries as in `DEFERRED.md`.
Row value (`DEFERRED.md`): d/c* (`omitted hypothesis`, D-HCMultiplicityOne-31: `+`-interlacing
dropped). Q2 (`omitted hypothesis`, D-HCMultiplicityOne-05), per use: free at
`ggpNumbers_of_geometry`, `theoremG_of_geometry`. Tracking: T-HCMultiplicityOne-05. -/
structure GGPOrbitConditions (O : ι → OrbitInput) : Prop where
  G2 : Localization.G2 O
  schur : ∀ C, (O C).W.SchurMinor
  G4 : Localization.G4 O
  G5 : Localization.G5 O
  nonopen : ∀ C, 1 ≤ (O C).W.c

/-- Proposition 5.6 of [MultOne] at the GGP open orbit (`S₀ = T_q`, `ε'` trivial): the open
orbit term `dim ℍ^0(S₀, 𝒦_d(y₀))` is the dimension of the weight `-W` part of `H^0(𝒦_d(y₀))`,
`𝓛_{y₀}` having the weight `Σ_b W_b f_b` (paragraph "The open orbit" of Section 8.4.5 of [MultOne]).
Trust: d. Proof: Proposition 5.6 of [MultOne] and the paragraph "The open orbit" of
Section 8.4.5 of [MultOne]. Rests on: no `lean_decl` constant. Untracked: the definition of `𝓛_ν`
(Section 4.2 of [MultOne]), `μ' = -w_{0,K} μ_K` (Section 4.3 of [MultOne]) and the
Blattner parameter (paragraph "Parameters" of Section 8.4.1 of [MultOne], by (VZ)), with
the sources listed in `DEFERRED.md`, T-HCMultiplicityOne-07.
Row value (`DEFERRED.md`): d/c* (`omitted hypothesis`, D-HCMultiplicityOne-29: the standing
assumption on `G_0` of §5). Q2 (`omitted hypothesis`, D-HCMultiplicityOne-05), per use: free at
`ggpNumbers_of_geometry`, `theoremG_of_geometry`. Tracking: T-HCMultiplicityOne-07. -/
structure GGPOpenOrbitTerm (B : LocalizationData ι O) {q : ℕ} {σ ιF : Type}
    (f : ιF → MvPolynomial (σ ⊕ Fin q) ℂ) (wt : σ ⊕ Fin q → (Fin q → ℤ)) (W : Fin q → ℤ) : Prop
        where
  eq : ∀ d, B.openTerm d = Module.rank ℂ (H0 f wt d (-W))

end Localization

section OpenOrbit

variable {q : ℕ}

/-- Paragraph "The open orbit" of Section 8.4.5 of [MultOne]: `Z_{y₀}` has the weights `-f_b` for
`δ⁰_b = 1` and `f_b` for `δ⁰_b = 0`, i.e. the coordinates `z_b` of `Z_{y₀}^*` have the weights
`ggpZw δ`. Trust: d. Proof: Section 8.4.5 of [MultOne] (paragraph "The open orbit", from Proposition 8.31 of [MultOne] (iii) and Lemma 8.33 of [MultOne]). Rests on: no
`lean_decl` constant. Untracked: Proposition 8.31 of [MultOne] [d], sources: - |
Lemma 8.33 of [MultOne] [d], sources: - | paragraph "Parameters" of
Section 8.4.1 of [MultOne] [d] (Vogan–Zuckerman 1984 [c]) | lem:ggprealization [d].
Row value (`DEFERRED.md`): d/c* (`omitted hypothesis`, D-HCMultiplicityOne-31: `+`-interlacing
dropped). Q2 (`omitted hypothesis`, D-HCMultiplicityOne-05), per use: free at
`ggpNumbers_of_geometry`, `theoremG_of_geometry`. Tracking: T-HCMultiplicityOne-08. -/
structure GGPOpenOrbitWeights {σ : Type} (wt : σ ⊕ Fin q → (Fin q → ℤ)) (δ : Fin q → Bool) : Prop
    where
  eq : wt ∘ Sum.inr = ggpZw δ

/-- Paragraph "The open orbit" of Section 8.4.5 of [MultOne]: `W_b = μ'⁻_{π,b} - μ'⁻_{σ*,b}` is `≤ 0`
if `δ⁰_b = 1` and `≥ 0` if `δ⁰_b = 0`, by Lemma 8.33 of [MultOne].
Trust: d. Proof: Section 8.4.5 of [MultOne] (paragraph "The open orbit"). Rests on: no `lean_decl`
constant. Untracked: Lemma 8.33 of [MultOne] [d], sources: -; the formula for `W_b` from the
Blattner parameters, as for T-HCMultiplicityOne-07 (see `DEFERRED.md`).
Row value (`DEFERRED.md`): d/c* (`omitted hypothesis`, D-HCMultiplicityOne-31: `+`-interlacing
dropped). Q2 (`omitted hypothesis`, D-HCMultiplicityOne-05), per use: free at
`ggpNumbers_of_geometry`, `theoremG_of_geometry`. Tracking: T-HCMultiplicityOne-09. -/
structure GGPOpenOrbitSigns (δ : Fin q → Bool) (W : Fin q → ℤ) : Prop where
  nonpos : ∀ b, δ b = true → W b ≤ 0
  nonneg : ∀ b, δ b = false → 0 ≤ W b

end OpenOrbit

section Koszul

variable {ι : Type} {O : ι → OrbitInput} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {ρL : ιL → Module.End ℂ V} {S : Set ιh}
  {Fil : ℕ → Submodule ℂ V}

/-- Lemma 8.29 of [MultOne], (G7) with equality: `d_r(1) = dim ℍ^0(𝒳, 𝒦_r)^{G₀}` for
every `r ≥ 0`, for `V = π ⊗ σ` with the product of the Hodge filtrations.
Trust: d. Proof: Lemma 8.29 of [MultOne]. Rests on: no `lean_decl` constant. Untracked: see
`DEFERRED.md`, T-HCMultiplicityOne-06.
Row value (`DEFERRED.md`): d/c* (open gap
D-HCMultiplicityOne-18 of its class (iii) parameters). Q2 (`omitted hypothesis`,
D-HCMultiplicityOne-05), per use: free at
`ggpNumbers_of_geometry`, `theoremG_of_geometry`. Tracking: T-HCMultiplicityOne-06. -/
structure GGPKoszulEq (B : LocalizationData ι O) (hfil : GradedFiltration ρh ρL S Fil) : Prop where
  eq : ∀ r, Module.rank ℂ (homGr ρh ρL (fun _ : ιL => (1 : ℂ)) S Fil hfil.stable r) = B.inv r

end Koszul

section Numbers

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ιh ιL : Type*}

/-- Proposition 8.41 of [MultOne], the numbers: `d_r(1) = δ_{r,d₀}`, i.e.
`dim Hom_L((gr V/(𝔥∩𝔰) gr V)_r, 1)` is `1` at `r = d₀` and `0` otherwise (`ψ` trivial, `ε = 1`).
Trust: d. Proof: Proposition 8.41 of [MultOne]. Rests on: `Localization.prop_axiomsG`,
`Deferred.GGPOrbitConditions`, `Deferred.GGPKoszulEq`, `Deferred.GGPOpenOrbitTerm`,
`Deferred.GGPOpenOrbitWeights`, `Deferred.GGPOpenOrbitSigns`, `Localization.rank_H0_ggp`. Untracked:
see `DEFERRED.md`, T-HCMultiplicityOne-01.
Row value (`DEFERRED.md`): d/c* (open gap
D-HCMultiplicityOne-18 of its class (iii) parameters). Q2 (`omitted hypothesis`,
D-HCMultiplicityOne-05), per use: free at
`cor_ggpdzero`, `theoremG`, `theoremG_of_order`. Tracking: T-HCMultiplicityOne-01. -/
structure GGPInputNumbers (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V) (S : Set ιh)
    (Fil : ℕ → Submodule ℂ V) (hfil : GradedFiltration ρh ρL S Fil) (d₀ : ℕ) : Prop where
  off : ∀ r, r ≠ d₀ →
    Module.rank ℂ (homGr ρh ρL (fun _ : ιL => (1 : ℂ)) S Fil hfil.stable r) = 0
  at_d₀ : Module.rank ℂ (homGr ρh ρL (fun _ : ιL => (1 : ℂ)) S Fil hfil.stable d₀) = 1

end Numbers

end AutomorphicPeriods.HCMultiplicityOne.Deferred
