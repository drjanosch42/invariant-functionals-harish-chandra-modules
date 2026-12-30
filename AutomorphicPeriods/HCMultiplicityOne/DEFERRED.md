# DEFERRED — HCMultiplicityOne ([MultOne])

Results of [MultOne] used as inputs in Lean and not yet formalized (trust d, conventions §4 (d)). Each is a
`Prop` structure in `AutomorphicPeriods/HCMultiplicityOne/Deferred/`, carried as a named explicit binder. "Rests on"
lists the direct inputs of the printed proof that are `lean_decl` constants (§4 (d) 3); "untracked" lists
every source of the printed proof without a Lean constant, with its leaf level in brackets, in the format of
`InducedFunctionals/DEFERRED.md`: `[c]` published but not print-checked, preprints and statements proved
nowhere in print; an untracked intermediate result of [MultOne] (or [IndFunct]) is `[d]` and is followed by its own printed
sources (the citations in its proof and, recursively, in the proofs of the [MultOne]/[IndFunct] results it refers to;
extracted by script from the `.tex` source, displayed equations and sections by the
surrounding lines), or `-` if there are none. A published leaf is `[c]` unless print-checked (`[b]`),
and a row with one has the value `d/c`. Every `[d]` intermediate listed has a printed proof in [MultOne] (proof
environment, or the paragraph cited). Values: T-01, -06, -07, -09 d/c; T-10 d/c* (D-HCMultiplicityOne-49);
T-03 d/c* (the wrapper is stronger than the printed statement, D-HCMultiplicityOne-09; since 2026-12-12,
option (c)); T-02 d/c*; T-04, -05, -08 d. The wrappers are stated on the free
data of `Localization/`, `TheoremA/`, `TheoremAq/` and are hypotheses on the supplied data
(D-HCMultiplicityOne-05). Q1 (since 2026-12-12): no mark passes from a formalized declaration to a
`Deferred` row resting on it (the printed proof uses the printed result); between `Deferred` rows every mark
passes. T-01 reaches T-03 only through the formalized `prop_axiomsG`: d/c.
Q2 marks apply per use (conventions §4.0 item 4; since 2026-12-12): they land on the
Lean theorems whose use leaves the data free (D-HCMultiplicityOne-05, -12), not on the rows. Created 2026-12-12 (Unit 2 of the migration, conventions §4.0).

## T-HCMultiplicityOne-01

- result: Proposition 8.41 of [MultOne], the numbers `d_r(1) = δ_{r,d₀}`
- wrapper: `Deferred.GGPInputNumbers` (`Deferred/Localization.lean`); until 2026-12-12 `GGP.GGPNumbers` (binder `hn` of `GGP.theoremG`, `theoremG_of_order`, `cor_ggpdzero`)
- printed proof: Proposition 8.41 of [MultOne]
- rests on: `Localization.prop_axiomsG` (Proposition 5.16 of [MultOne]), `Deferred.GGPOrbitConditions` (T-HCMultiplicityOne-05), `Deferred.GGPKoszulEq` (T-06), `Deferred.GGPOpenOrbitTerm` (T-07), `Deferred.GGPOpenOrbitWeights` (T-08), `Deferred.GGPOpenOrbitSigns` (T-09), `Localization.rank_H0_ggp` (the computation at the open orbit)
- untracked: Corollary 8.30 of [MultOne] [d] ((G1): the orbits are finite in number), sources: -
- not formalized because: localization (equivariant local cohomology, Koszul complexes) not formalized; partially derived in `Localization.ggpNumbers_of_geometry` from the inputs T-03 … T-09
- date: 2026-12-12; status: open

## T-HCMultiplicityOne-02

- result: Proposition 7.10 of [MultOne]
- wrapper: `Deferred.AnUnitary` (`Deferred/GGP.lean`); binder `hAn` of `GGP.theoremG`, `theoremG_of_order`, `Localization.theoremG_of_geometry`
- printed proof: Proposition 7.10 of [MultOne]
- rests on: `GGP.HCOrder.hedictionary` (Lemma 7.9 of [MultOne])
- untracked: He 2017 (Theorem 1.1, p. 840) [b] | Gan–Gross–Prasad 2012 (§2) [c] (formulation of the embedding, checked on arXiv v1 only; with Witt's theorem) | Wallach 1992 (Chapter 11) [c] (smooth vectors of the unitary completions)
- not formalized because: Hilbert completions and the projective tensor product are not modelled; He's theorem is not in Lean
- date: 2026-12-16; status: open

## T-HCMultiplicityOne-03

- result: Theorem 5.5 of [MultOne] (`n = 0`, dimensions); the statement also absorbs the contraction
  clause of Theorem 5.11 of [MultOne], Lemma 5.12 of [MultOne], the paragraph "Twists" and (G1), (S2),
  (G3) (no Lean counterpart), and drops the hypotheses (S1′) = (G1) and (S2)
  (D-HCMultiplicityOne-09)
- wrapper: `Deferred.Localization` (`Deferred/Localization.lean`); until 2026-12-12 the field `localization` of `Localization.LocalizationBundle`
- printed proof: Theorem 5.5 of [MultOne]
- rests on: none (the printed proof of Theorem 5.5 of [MultOne] uses neither Theorem 5.11 of [MultOne] nor Lemma 5.12 of [MultOne]; their contraction clauses enter only through the wrapper's statement, which encodes (Sl_𝒞) as positivity of `φ_𝒞` (D-HCMultiplicityOne-09), and are listed as untracked; their weight parts, `Localization.SliceWeights.lpweightbound`, `mplus`, enter Proposition 5.16 of [MultOne]; corrected 2026-12-13, S-1)
- untracked: Grothendieck–Dieudonné 1965 (IV_2, 2.5.2) [c] | Hartshorne 1977 (III.2.9) [c] | Jantzen 2003 (I.3.9; I.5.8, I.5.9, I.5.12) [c] | Lemma 5.1 of [MultOne] [d], sources: Kempf 1978 (§§2, 10) [c] | Lemma 5.4 of [MultOne] [d], sources: - | Lemma 5.2 of [MultOne] [d], sources: Jantzen 2003 (I.4.5; I.5.8, I.5.9, I.5.12) [c] | Lemma 5.3 of [MultOne] [d], sources: Hochschild 1961 (Theorem 5.1, p. 510) [c] | Theorem 5.11 of [MultOne], contraction clause [d] (absorbed by the wrapper's statement, not used in the printed proof), sources: - | Lemma 5.12 of [MultOne], contraction clause [d] (absorbed by the wrapper's statement, not used in the printed proof), sources: - | Section 5.3 of [MultOne], paragraph "Twists" [d] ((8) of [MultOne]), sources: -
- not formalized because: equivariant local cohomology and the slice not formalized
- date: 2026-12-12; status: open

## T-HCMultiplicityOne-04

- result: Lemma 5.8 of [MultOne] (iii), Lemma 5.9 of [MultOne]
- wrapper: `Deferred.SliceLocalWeights` (`Deferred/Localization.lean`); until 2026-12-12 the field `local_sub` of `Localization.LocalizationBundle`
- printed proof: Lemma 5.9 of [MultOne]
- rests on: none
- untracked: Lemma 5.8 of [MultOne] [d], sources: -
- not formalized because: Koszul reduction and local cohomology of a polynomial ring not formalized
- date: 2026-12-12; status: open

## T-HCMultiplicityOne-05

- result: Proposition 8.41 of [MultOne], assertion "(G2)–(G5) with (M⁺) hold"
- wrapper: `Deferred.GGPOrbitConditions` (`Deferred/Localization.lean`); binder `hO` of `Localization.ggpNumbers_of_geometry`, `theoremG_of_geometry`
- printed proof: Proposition 8.41 of [MultOne]
- rests on: none
- untracked: Corollary 8.30 of [MultOne] [d], sources: - | Theorem 8.32 of [MultOne] [d], sources: - | Lemma 8.40 of [MultOne] [d], sources: - | Lemma 5.12 of [MultOne] [d], sources: - | Section 8.4.1 of [MultOne], paragraph "Parameters" [d] (`γ = λ′ + ρ(𝔟′)` by (VZ); used through the formula for `λ′` along `𝔒`, at orbits of both kinds), sources: Vogan–Zuckerman 1984 (Theorems 5.3, 5.6, and the remark following Theorem 2.5) [c] | Lemma 5.14 of [MultOne] [d] ((G2), (G3): the paragraph following Corollary ggporbits), sources: - | Section 8.4.5 of [MultOne], paragraph "Conclusion for the first kind" [d] ((G5) at orbits of the first kind), sources: - | Lemma 8.34 of [MultOne] [d], sources: -
- not formalized because: the GGP orbits and their slice data are not constructed in Lean (`GGP/` formalizes the combinatorics, not the identification with `OrbitInput`)
- date: 2026-12-12; status: open

## T-HCMultiplicityOne-06

- result: Lemma 8.29 of [MultOne], (G7) with equality
- wrapper: `Deferred.GGPKoszulEq` (`Deferred/Localization.lean`); binder `h7` of `Localization.ggpNumbers_of_geometry`, `theoremG_of_geometry`
- printed proof: Lemma 8.29 of [MultOne]
- rests on: none
- untracked: Lemma 8.28 of [MultOne] [d], sources: Hartshorne 1977 (III, Remark 7.15) [c]; Hotta–Takeuchi–Tanisaki 2008 ((11.1.7), Remark 11.1.1; (9.4.9); Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Knapp–Vogan 1995 (Proposition 4.173; Theorem 3.1; Theorem 3.5 (a); Theorem 3.5 (b), (c)) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c]; Vogan–Zuckerman 1984 (Theorem 5.5; Theorem 5.6; Theorem 5.6 (a); Theorem 5.6, Proposition 6.3 (c)) [c] | Lemma 4.2 of [MultOne] [d], sources: - | Section 5.6 of [MultOne] [d], sources: - | Lemma 6.3 of [MultOne] [d], sources: - | (7) of [MultOne] [d], sources: -
- not formalized because: Hodge filtrations and hypercohomology not formalized
- date: 2026-12-12; status: open

## T-HCMultiplicityOne-07

- result: Proposition 5.6 of [MultOne] at the GGP open orbit, with the weight `Σ_b W_b f_b` of `𝓛_{y₀}` (paragraph "The open orbit" of Section 8.4.5 of [MultOne])
- wrapper: `Deferred.GGPOpenOrbitTerm` (`Deferred/Localization.lean`); binder `hopen` of `Localization.ggpNumbers_of_geometry`, `theoremG_of_geometry`
- printed proof: Proposition 5.6 of [MultOne]; Section 8.4.5 of [MultOne] (paragraph "The open orbit")
- rests on: none
- untracked: Section 4.2 of [MultOne] [d] (definition of `𝓛_ν`), sources: - | Section 4.3 of [MultOne] [d] (`μ' = -w_{0,K} μ_K`), sources: Hotta–Takeuchi–Tanisaki 2008 (Theorems 11.2.2–11.2.4, Corollary 11.2.6; Theorem 1.6.1) [c]; Vogan–Zuckerman 1984 ((5.1); Theorem 5.3; Theorems 5.5, 5.6) [c] | Section 8.4.1 of [MultOne], paragraph "Parameters" [d] (Blattner parameter `μ' = γ + ρ_n - ρ_c`, by (VZ)), sources: Vogan–Zuckerman 1984 (Theorems 5.3, 5.6, and the remark following Theorem 2.5) [c]
- not formalized because: the fibre complex `𝒦_d(y₀)` and `S₀`-invariants are not formalized (only the weight count `rank_H0_ggp`)
- date: 2026-12-12; status: open

## T-HCMultiplicityOne-08

- result: Section 8.4.5 of [MultOne], paragraph "The open orbit" (Section key, conventions
  §7.1): the weights of `Z_{y₀}`
- wrapper: `Deferred.GGPOpenOrbitWeights` (`Deferred/Localization.lean`); binder `hwt` of `Localization.ggpNumbers_of_geometry`, `theoremG_of_geometry`
- printed proof: Section 8.4.5 of [MultOne] (paragraph "The open orbit")
- rests on: none
- untracked: Proposition 8.31 of [MultOne] [d], sources: - | Lemma 8.33 of [MultOne] [d], sources: - | Section 8.4.1 of [MultOne], paragraph "Parameters" [d] (`γ = λ′ + ρ(𝔟′)` by (VZ); used through `r(b) = p+1−r′_{ϖ⁻¹(b)}`, at `y₀`), sources: Vogan–Zuckerman 1984 (Theorems 5.3, 5.6, and the remark following Theorem 2.5) [c] | Lemma 8.28 of [MultOne] [d] (the word `z = rev(z′)`), sources: Hartshorne 1977 (III, Remark 7.15) [c]; Hotta–Takeuchi–Tanisaki 2008 ((11.1.7), Remark 11.1.1; (9.4.9); Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Knapp–Vogan 1995 (Proposition 4.173; Theorem 3.1; Theorem 3.5 (a); Theorem 3.5 (b), (c)) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c]; Vogan–Zuckerman 1984 (Theorem 5.5; Theorem 5.6; Theorem 5.6 (a); Theorem 5.6, Proposition 6.3 (c)) [c]
- not formalized because: the open orbit is not identified with the Lean coordinates
- date: 2026-12-12; status: open

## T-HCMultiplicityOne-09

- result: Section 8.4.5 of [MultOne], paragraph "The open orbit" (Section key, conventions
  §7.1): the signs of `W_b`
- wrapper: `Deferred.GGPOpenOrbitSigns` (`Deferred/Localization.lean`); binder `hW` (until 2026-12-12 `hW`, `hW'`) of `Localization.ggpNumbers_of_geometry`, `theoremG_of_geometry`
- printed proof: Section 8.4.5 of [MultOne] (paragraph "The open orbit", by Lemma 8.33 of [MultOne])
- rests on: none
- untracked: Lemma 8.33 of [MultOne] [d], sources: - | Section 4.2 of [MultOne] [d] (definition of `𝓛_ν`), sources: - | Section 4.3 of [MultOne] [d] (`μ' = -w_{0,K} μ_K`), sources: Hotta–Takeuchi–Tanisaki 2008 (Theorems 11.2.2–11.2.4, Corollary 11.2.6; Theorem 1.6.1) [c]; Vogan–Zuckerman 1984 ((5.1); Theorem 5.3; Theorems 5.5, 5.6) [c] | Section 8.4.1 of [MultOne], paragraph "Parameters" [d] (Blattner parameter `μ' = γ + ρ_n - ρ_c`, by (VZ)), sources: Vogan–Zuckerman 1984 (Theorems 5.3, 5.6, and the remark following Theorem 2.5) [c] (the formula `W_b = (γ⁻_{π,b} - γ⁻_{σ*,b}) + δ⁰_b - ½`)
- not formalized because: the Blattner parameters `μ'⁻` are not tied to `W` in Lean (`GGP/Words.lean` has the formulas, `HCOrder.muPi_sub_muSig`, not the identification with the weight of `𝓛_{y₀}`)
- date: 2026-12-12; status: open

## T-HCMultiplicityOne-10

- result: Lemma 8.62 of [MultOne] (last sentence: the coordinates of `k` are those of `μ_K`, up to order and sign), with the blocks of Lemma 8.66 of [MultOne]
- wrapper: `Deferred.SpBottomCoordinates` (`Deferred/Sp.lean`; until 2026-12-12 the index-wise parity `SpBottomParity`); binder `hk` of `TheoremAq.theoremSp`
- printed proof: Lemma 8.62 of [MultOne]
- rests on: none
- untracked: Theorem 4.4 of [MultOne] [d] (= Theorem 3.4 of [IndFunct]), sources: Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.1.4); Theorem 1.6.1; Theorem 1.4.10; (11.1.7), Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c] (as in T-InducedFunctionals-17) | Section 4.2 of [MultOne] [d], sources: - | Theorem 4.3 of [MultOne] [d], sources: Hartshorne 1977 (III, Remark 7.15) [c]; Hotta–Takeuchi–Tanisaki 2008 ((11.1.7), Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c] | Section 4.3 of [MultOne] [d], sources: Hotta–Takeuchi–Tanisaki 2008 (Theorems 11.2.2–11.2.4, Corollary 11.2.6; Theorem 1.6.1) [c]; Vogan–Zuckerman 1984 ((5.1); Theorem 5.3; Theorems 5.5, 5.6) [c] | Lemma 8.63 of [MultOne] [d], sources: - | Lemma 8.64 of [MultOne] [d], sources: -
- not formalized because: geometric realization of `A_𝔮(λ)` not formalized
- date: 2026-12-12; status: open
