# DEFERRED — InducedFunctionals ([IndFunct])

Results of [IndFunct] used as inputs in Lean and not yet formalized (trust d, conventions §4 (d)). Each
is a `Prop` structure (or, for a named hypothesis, the statement `def` applied) in
`AutomorphicPeriods/InducedFunctionals/Deferred/`, carried as a named explicit binder. "Rests on" lists the
direct inputs of the printed proof (§4 (d) 3); the effective trust of the wrapper (conventions §4.0) is
`d` if the closure contains no `Cited`/`Hyp` input, `d/c` if it contains a (c) input. Published sources
are (c) until print-checked (§4 (b) 1). "Rests on" names `lean_decl` constants only. "Untracked" lists every source of the printed proof
without a Lean constant, as a bibliographic reference or a [IndFunct] locator, with its leaf level in brackets (conventions
§4 (d) 3–4; since 2026-12-12): `[b]` refereed and print-checked, `[c]` published
but not print-checked, preprints and statements proved nowhere in print; an untracked intermediate
result of [IndFunct] is `[d]` and is followed by its own underlying printed sources (the citations in its
proof and, recursively, in the proofs of the [IndFunct] results it refers to; extracted from the `.tex`
source, displayed equations by the surrounding lines), or `-` if there are none. Entries are
separated by ` | `; the field is `-` if there is nothing untracked. Nothing is print-checked yet, so
every published leaf is `[c]`, and a row with one has the value `d/c`. Created 2026-12-12 (migration to `Hyp`
wrappers); T-01, T-02 withdrawn and T-33, T-34 added
the same day (reclassification after the amended conventions); T-19, T-20, T-33
withdrawn the same day.
Every `[d]` intermediate listed has a printed proof in [IndFunct] (proof environment, or for displayed
equations, `Corollary 2.17 of [IndFunct]` and sections the argument printed around them). The standard facts (St1)–(St10)
used in the proofs of Theorem 6.1 of [IndFunct] and Lemma 6.2 of [IndFunct] are listed in Section 6.2 of [IndFunct], with
references, and with proofs where no printed statement is known to us. (N2) (26) of [IndFunct] is the adjunction
of the induction `P^{(𝔥,L)}_{(0,C∩L)}` in degree 0.
Marks (conventions §4.0 items 3, 4): D-InducedFunctionals-12 is of kind
`omitted hypothesis`, whose mark passes through a formalized declaration of a "rests on" list (a class (iii)
mark of such a declaration is dropped). Q1 (since 2026-12-12): no mark passes from a formalized
declaration to a `Deferred` row resting on it (the printed proof uses the printed result); between `Deferred`
rows every mark passes. Q2 marks (`omitted hypothesis` of wrappers on supplied data) apply per use (conventions
§4.0 item 4; since 2026-12-12): they land on the Lean theorems whose use of the wrapper leaves the
data free (D-InducedFunctionals-05, -06, -11, -13), not on the rows; fidelity marks of `Hyp` wrappers do not
pass to rows. No row is marked.

## T-InducedFunctionals-01

- result: (3) of [IndFunct]
- wrapper: none (was `Deferred.RestrictionToV`)
- status: withdrawn (2026-12-12: the restriction step is not a separately stated result; it is the class (iii)
  binder `hdiff`, D-InducedFunctionals-10 (conventions §4.0, `LEAN_PROJECT.md` §2). The id is not reused)

## T-InducedFunctionals-02

- result: (3) of [IndFunct], for a family `ψ_s`
- wrapper: none (was `Deferred.RestrictionToVFamily`)
- status: withdrawn (2026-12-12, as T-InducedFunctionals-01 (D-InducedFunctionals-10). The id is not reused)

## T-InducedFunctionals-03

- result: Section 6.6 of [IndFunct], paragraph "Polynomiality" (Section key,
  conventions §7.1): "By construction $\eta_s\in\Hom_{\lieh,L}(V,\psi_s)$ for the full group $L$"
- wrapper: `Deferred.EtaEquivariant` (`Deferred/Generic.lean`)
- printed proof: Proposition 2.13 of [IndFunct]
- rests on: none
- untracked: Proposition 2.13 of [IndFunct] [d], sources: Knapp–Vogan 1995 (proof of Prop. 6.35, (6.43), (6.44), p. 417; Theorem 6.55 (b)) [c] | Knapp–Vogan 1995 (proof of Prop. 6.35) [c]
- not formalized because: construction of `η_{𝔥,0}` (Part 0, Hard Duality) not formalized
- date: 2026-12-12; status: open

## T-InducedFunctionals-04

- result: Lemma 2.29 of [IndFunct]
- wrapper: `Deferred.EtaFamilyPolynomial` (`Deferred/Generic.lean`)
- printed proof: Lemma 2.29 of [IndFunct]
- rests on: none
- untracked: Proposition 2.13 of [IndFunct] [d], sources: Knapp–Vogan 1995 (proof of Prop. 6.35, (6.43), (6.44), p. 417; Theorem 6.55 (b)) [c] | Proposition 2.16 of [IndFunct] [d], sources: Knapp–Vogan 1995 ((3.29), p. 193; (3.31)) [c] | (18) of [IndFunct] [d], sources: - | Knapp–Vogan 1995 (proof of Prop. 6.35) [c]
- note (2026-12-22): [IndFunct] states the explicit formulae on `C`-invariant representatives
  (Proposition 2.16 of [IndFunct], Corollary 2.17 of [IndFunct]); the statement of the wrapper is unaffected.
- not formalized because: as T-InducedFunctionals-03
- date: 2026-12-12; status: open

## T-InducedFunctionals-05

- result: Corollary 6.3 of [IndFunct]
- wrapper: `Deferred.MultOneOffE` (`Deferred/Generic.lean`)
- printed proof: Corollary 6.3 of [IndFunct], Theorem 6.1 of [IndFunct]
- rests on: none
- untracked: Theorem 6.1 of [IndFunct] [d] (its proof uses the standard facts of Section 6.2 of [IndFunct]), sources: Borel et al. 1987 (VI, Theorems 7.11, 7.13) [c]; Hayashi–Januszewski (preprint) (Theorem 3.7.21(3), Corollary 3.7.22, Lemma 3.7.10; Lemma 3.7.32(1)) [c]; Hotta–Takeuchi–Tanisaki 2008 (proof of Theorem 3.2.3, p. 85; Proposition 1.4.3, p. 25; Proposition 1.7.1(i), p. 54) [c]; Kashiwara 1989 (4.2–4.6, pp. 81–83; 4.16, pp. 87–88; Theorem 4.8.1, p. 84; Theorem 4.9.2, p. 84, Proposition 4.15.1, p. 87) [c]; Mumford–Fogarty–Kirwan 1994 (Theorem 1.1, p. 27, Amplification 1.3, p. 30) [c] | Lemma 6.2 of [IndFunct] [d] (its proof uses the standard facts of Section 6.2 of [IndFunct]), sources: Mumford–Fogarty–Kirwan 1994 (Theorem 1.1, p. 27, Amplification 1.3, p. 30) [c]; Rinehart 1963 (Theorem 3.1, p. 198) [c] | Lemma 6.5 of [IndFunct] [d] ((Orb), (Tr_ν), (Re), (Op) for the Rankin–Selberg datum), sources: - | Lemma 6.6 of [IndFunct] [d], sources: - | (18) of [IndFunct] [d], sources: - | Corollary 3.10 of [IndFunct] [d], sources: Vogan–Zuckerman 1984 (Theorem 5.6, Proposition 6.3 (c)) [c] | Theorem 3.4 of [IndFunct] [d] (through Corollary 3.10 of [IndFunct]), sources: Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.1.4); Theorem 1.6.1; Theorem 1.4.10; (11.1.7), Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c] (as in T-InducedFunctionals-17) | Hotta–Takeuchi–Tanisaki 2008 (proof of Theorem 3.2.3, p. 85; Proposition 1.4.3, p. 25; Proposition 1.7.1(i), p. 54) [c] ((St1)–(St8), Section 6.2 of [IndFunct]) | Kashiwara 1989 (4.2–4.6, pp. 81–83; 4.16, pp. 87–88; Theorem 4.8.1, p. 84; Theorem 4.9.2, p. 84, Proposition 4.15.1, p. 87) [c] ((St1)–(St8), Section 6.2 of [IndFunct]) | Borel et al. 1987 (VI, Theorems 7.11, 7.13) [c] ((St1)–(St8), Section 6.2 of [IndFunct]) | Mumford–Fogarty–Kirwan 1994 (Theorem 1.1, p. 27, Amplification 1.3, p. 30) [c] ((St1)–(St8), Section 6.2 of [IndFunct]) | Rinehart 1963 (Theorem 3.1, p. 198) [c] ((St1)–(St8), Section 6.2 of [IndFunct])
- not formalized because: D-module theory not available in Mathlib
- date: 2026-12-12; status: open

## T-InducedFunctionals-06

- result: Lemma 2.29 of [IndFunct]
- wrapper: `Deferred.EtaBottomConstant` (`Deferred/Generic.lean`)
- printed proof: Lemma 2.29 of [IndFunct]
- rests on: none
- untracked: Proposition 2.13 of [IndFunct] [d], sources: Knapp–Vogan 1995 (proof of Prop. 6.35, (6.43), (6.44), p. 417; Theorem 6.55 (b)) [c] | Proposition 2.16 of [IndFunct] [d], sources: Knapp–Vogan 1995 ((3.29), p. 193; (3.31)) [c] | (18) of [IndFunct] [d], sources: - | Knapp–Vogan 1995 (proof of Prop. 6.35) [c]
- note (2026-12-22): [IndFunct] states the explicit formulae on `C`-invariant representatives
  (Proposition 2.16 of [IndFunct], Corollary 2.17 of [IndFunct]); the statement of the wrapper is unaffected.
- not formalized because: as T-InducedFunctionals-03
- date: 2026-12-12; status: open

## T-InducedFunctionals-07

- result: Theorem 5.7 of [IndFunct]
- wrapper: `Deferred.EtaBottomNonzero` (`Deferred/Generic.lean`)
- printed proof: Theorem 5.7 of [IndFunct], Theorem 5.5 of [IndFunct]
- rests on: `TheoremN.theoremN_ii` (formalized; Sun 2019, Lemma 3.6 is `TheoremN.lemmaP`, Knapp–Vogan Prop. 4.173 is `Hyp.BorelBottWeilLine`, both carried by it), `Deferred.LCK`
- untracked: Lemma 4.2 of [IndFunct] [d], sources: - | Lemma 6.5 of [IndFunct] [d] (through Lemma 4.2 of [IndFunct]), sources: - | (18) of [IndFunct] [d] (through Lemma 4.2 of [IndFunct]), sources: - | Lemma 2.28 of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a); Chapter I, Definitions 1.94, 1.115 and Lemma 1.113) [c] | (18) of [IndFunct] [d], sources: - | Section 2.9.2 of [IndFunct] [d], sources: Knapp–Vogan 1995 (Chapter I, Definitions 1.94, 1.115 and Lemma 1.113; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a); Proposition 4.173) [c]; Vogan–Zuckerman 1984 (Theorem 5.6 (b), p. 75) [c]
- not formalized because: the algebraic core of Theorem N is `TheoremN.theoremN_ii` on a different datum; the bridge to `Route2` is not formalized (D-InducedFunctionals-03)
- date: 2026-12-12; status: open

## T-InducedFunctionals-08

- result: (27) of [IndFunct]
- wrapper: `Deferred.BottomInduced` (`Deferred/Nonvanishing.lean`)
- printed proof: (27) of [IndFunct]
- rests on: none
- untracked: (20) of [IndFunct] [d], sources: - | (22) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c]
- not formalized because: Bernstein functor and induced bottom layer not formalized
- date: 2026-12-12; status: open

## T-InducedFunctionals-09

- result: Theorem 5.5 of [IndFunct]
- wrapper: `Deferred.FixedSplitting` (`Deferred/Nonvanishing.lean`)
- printed proof: Theorem 5.5 of [IndFunct] (i)
- rests on: none
- untracked: Lemma 5.2 of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183) [c] (through (27) of [IndFunct] [d], below) | (27) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183) [c] (through Theorem 2.11 of [IndFunct] [d]) | (20) of [IndFunct] [d], sources: - | (22) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c]
- not formalized because: complete reducibility of representations of compact groups not set up for `Representation`
- date: 2026-12-12; status: open

## T-InducedFunctionals-10

- result: Theorem 5.5 of [IndFunct]
- wrapper: `Deferred.FixedInLieEigen` (`Deferred/Nonvanishing.lean`)
- printed proof: Theorem 5.5 of [IndFunct] (i)
- rests on: none
- untracked: -
- not formalized because: differential of the `L′`-action not formalized
- date: 2026-12-12; status: open

## T-InducedFunctionals-11

- result: Proposition 2.13 of [IndFunct]
- wrapper: `Deferred.EtaBottomEquivariant` (`Deferred/Nonvanishing.lean`)
- printed proof: Proposition 2.13 of [IndFunct]
- rests on: none
- untracked: Knapp–Vogan 1995 (proof of Prop. 6.35, (6.43), (6.44), p. 417; Theorem 6.55 (b)) [c]
- not formalized because: as T-InducedFunctionals-03
- date: 2026-12-12; status: open

## T-InducedFunctionals-12

- result: Lemma 5.4 of [IndFunct]
- wrapper: `Deferred.EtaBottomRestriction` (`Deferred/Nonvanishing.lean`)
- printed proof: Lemma 5.4 of [IndFunct]
- rests on: `Deferred.BottomInduced` ((27) of [IndFunct]: "the inclusion of (27)"; added 2026-12-13)
- untracked: Corollary 2.17 of [IndFunct] [d], sources: Knapp–Vogan 1995 (Chapter I, Definitions 1.94, 1.115 and Lemma 1.113; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a); (3.29), p. 193; (3.31)) [c] | Proposition 2.16 of [IndFunct] [d], sources: Knapp–Vogan 1995 ((3.29), p. 193; (3.31)) [c] | Proposition 2.13 of [IndFunct] [d], sources: Knapp–Vogan 1995 (proof of Prop. 6.35, (6.43), (6.44), p. 417; Theorem 6.55 (b)) [c] | (20) of [IndFunct] [d], sources: - | Knapp–Vogan 1995 (proof of Prop. 6.35) [c] (through Proposition 2.13 of [IndFunct])
- note (2026-12-22): [IndFunct] states the explicit formulae on `C`-invariant representatives
  (Proposition 2.16 of [IndFunct], Corollary 2.17 of [IndFunct]); the statement of the wrapper is unaffected.
- not formalized because: as T-InducedFunctionals-03
- date: 2026-12-12; status: open

## T-InducedFunctionals-13

- result: Theorem 2.20 of [IndFunct]
- wrapper: `Deferred.NonvanishingCriterion` (`Deferred/Nonvanishing.lean`)
- printed proof: Theorem 2.20 of [IndFunct]
- rests on: `Hyp.BorelBottWeilLine` (Theorem 2.11 of [IndFunct])
- untracked: Corollary 2.17 of [IndFunct] [d], sources: Knapp–Vogan 1995 (Chapter I, Definitions 1.94, 1.115 and Lemma 1.113; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a); (3.29), p. 193; (3.31)) [c] | Proposition 2.13 of [IndFunct] [d], sources: Knapp–Vogan 1995 (proof of Prop. 6.35, (6.43), (6.44), p. 417; Theorem 6.55 (b)) [c] | Section 2.5.4 of [IndFunct] [d], sources: Knapp–Vogan 1995 (p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c] (through the next entry) | Theorem 2.10 of [IndFunct] [d], sources: Knapp–Vogan 1995 (p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c]
- note (2026-12-22): the present proof cites Proposition 2.13 of [IndFunct], Theorem 2.11 of [IndFunct] and
  Corollary 2.17 of [IndFunct]; the duality entries above are reached through Corollary 2.17 of [IndFunct]. The
  printed theorem is now for `𝔭 = 𝔥`, `D = L` and one-dimensional `X`, `Y`, the case used here.
- note (2026-12-22): [IndFunct] states the explicit formulae on `C`-invariant representatives
  (Proposition 2.16 of [IndFunct], Corollary 2.17 of [IndFunct]); the statement of the wrapper is unaffected.
- not formalized because: Hard Duality (Part 0) not formalized
- date: 2026-12-12; status: open

## T-InducedFunctionals-14

- result: Section 5.2 of [IndFunct], the paragraph after Lemma 5.1 of [IndFunct] (
  Section key, conventions §7.1): "$\liek_\CC=\liel_\CC+\overline\lieq\cap\liek_\CC$ follows from (Coh2)"
- wrapper: `Deferred.CompactTransversality` (`Deferred/Nonvanishing.lean`)
- printed proof: Section 5.2 of [IndFunct] (from (Coh2))
- rests on: none (uses (Coh2), a class (i) hypothesis of the printed Theorem N, not an input)
- untracked: -
- not formalized because: the Lie algebras are abstract subalgebras in Lean
- date: 2026-12-12; status: open

## T-InducedFunctionals-15

- result: Lemma 5.2 of [IndFunct]
- wrapper: `Deferred.BcircCompletelyReducible` (`Deferred/Nonvanishing.lean`)
- printed proof: Lemma 5.2 of [IndFunct]
- rests on: none
- untracked: (27) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183) [c] (through Theorem 2.11 of [IndFunct] [d]) | (20) of [IndFunct] [d], sources: - | (22) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c]
- not formalized because: as T-InducedFunctionals-14
- date: 2026-12-12; status: open

## T-InducedFunctionals-16

- result: Lemma 5.2 of [IndFunct]
- wrapper: `Deferred.BcircNilpotentAction` (`Deferred/Nonvanishing.lean`)
- printed proof: Lemma 5.2 of [IndFunct], Section 5.2 of [IndFunct]
- rests on: none
- untracked: Lemma 5.2 of [IndFunct] [d] (`B°` is finite-dimensional), sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183) [c] | Humphreys 1980 (Section 6.4, Corollary, p. 30) [c] (an ad-nilpotent element of a semisimple Lie algebra acts nilpotently in every finite-dimensional representation; stated in Section 5.2 of [IndFunct] without source) (added 2026-12-13)
- not formalized because: as T-InducedFunctionals-14
- date: 2026-12-12; status: open

## T-InducedFunctionals-17

- result: Lemma 3.11 of [IndFunct]
- wrapper: `Deferred.WignerCentreWeight` (`Deferred/Weights.lean`)
- printed proof: Lemma 3.11 of [IndFunct]
- rests on: none
- untracked: Theorem 3.4 of [IndFunct], (ii) [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.1.4); Theorem 1.6.1; Theorem 1.4.10; (11.1.7), Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c] | Proposition 3.9 of [IndFunct] [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.1.4); Theorem 1.6.1; Theorem 1.4.10; (11.1.7), Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Vogan–Zuckerman 1984 (Theorem 5.6; Theorem 5.6 (a)) [c]; Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c] | Borel–Wallach 2000 (Chapter I, Theorem 5.3 (ii); Theorem 4.1, Corollary 4.2) [c] | Knapp–Vogan 1995 (Proposition 7.212) [c]
- not formalized because: weights are free linear forms (D-InducedFunctionals-06)
- date: 2026-12-12; status: open

## T-InducedFunctionals-18

- result: Proposition 2.27 of [IndFunct]
- wrapper: `Deferred.KTypeHighestWeight` (`Deferred/Weights.lean`)
- printed proof: Proposition 2.27 of [IndFunct]
- rests on: `Hyp.BorelBottWeilLine` (Theorem 2.11 of [IndFunct]), `Weights.rhodominant` (Lemma 2.26 of [IndFunct], formalized; moved from `untracked` on 2026-12-13)
- untracked: (22) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c] | Remark 2.24 of [IndFunct] [d] (`CK⁰`), sources: -
- not formalized because: compact groups and their Cartan subalgebras not formalized (D-InducedFunctionals-05)
- date: 2026-12-12; status: open

## T-InducedFunctionals-19

- result: Corollary 5.8 of [IndFunct]
- wrapper: none (was `Deferred.BranchingSO`)
- status: withdrawn (2026-12-12: on the datum the row stated exactly the consequence
  of the published source, the [IndFunct] part not being expressible; carried directly as `Hyp.BranchingSO`
  (`Hyp/Branching.lean`), trust c. The id is not reused)

## T-InducedFunctionals-20

- result: Corollary 5.8 of [IndFunct]
- wrapper: none (was `Deferred.BranchingU`)
- status: withdrawn (2026-12-12: on the datum the row stated exactly the consequence
  of the published source, the [IndFunct] part not being expressible; carried directly as `Hyp.BranchingU`
  (`Hyp/Branching.lean`), trust c. The id is not reused)

## T-InducedFunctionals-21

- result: Lemma 6.17 of [IndFunct]
- wrapper: `Deferred.CentreActsByPsi` (`Deferred/Centre.lean`)
- printed proof: Lemma 6.17 of [IndFunct] (i)
- rests on: none
- untracked: Hotta–Takeuchi–Tanisaki 2008 ((9.4.7), (9.11.1), (11.1.7)) [c]
- not formalized because: twisted D-modules not in Mathlib
- date: 2026-12-12; status: open

## T-InducedFunctionals-22

- result: Proposition 6.21 of [IndFunct]
- wrapper: `Deferred.ConcentratedIso` (`Deferred/Comparison.lean`)
- printed proof: Proposition 6.21 of [IndFunct] (second paragraph)
- rests on: `Hyp.PlacementFullyFaithful` (Pandžić 2007, §2.3)
- untracked: -
- not formalized because: equivariant derived categories not in Mathlib
- date: 2026-12-12; status: open

## T-InducedFunctionals-23

- result: Lemma 6.16 of [IndFunct]
- wrapper: `Deferred.ZuckermanSingleDegree` (`Deferred/Comparison.lean`)
- printed proof: Lemma 6.16 of [IndFunct] (i)
- rests on: none
- untracked: Knapp–Vogan 1995 (Thms 5.35 (b), 5.99 (b) and the proof of Theorem 5.99, Cor. 3.6, (5.3b)) [c] | Miličić–Pandžić (1.6) [c] | Pandžić 2007 (1.3.3) [c] | Lemma 2.28 of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a); Chapter I, Definitions 1.94, 1.115 and Lemma 1.113) [c]
- not formalized because: as T-InducedFunctionals-22
- date: 2026-12-12; status: open

## T-InducedFunctionals-24

- result: Lemma 6.16 of [IndFunct]
- wrapper: `Deferred.DeltaAlphaFactorization` (`Deferred/Comparison.lean`)
- printed proof: Lemma 6.16 of [IndFunct] (ii), (iii)
- rests on: none
- untracked: Pandžić 2007 (1.3.2, 1.3.3) [c] | Miličić–Pandžić (1.3, 1.4, 1.6) [c] | Kelly–Street 1974 (Prop. 2.2) [c] | Grothendieck 1957 (II.2.2.1) [c] | (6) of [IndFunct] [d], sources: Sun 2019 (Lemma 3.3, Proposition 3.4; arXiv numbering, not checked in print) [c]
- not formalized because: as T-InducedFunctionals-22
- date: 2026-12-12; status: open

## T-InducedFunctionals-25

- result: Proposition 6.21 of [IndFunct]
- wrapper: `Deferred.RhoNonzeroAtZero` (`Deferred/Comparison.lean`)
- printed proof: Proposition 6.21 of [IndFunct] (last sentence), Proposition 5.9 of [IndFunct], Theorem 5.7 of [IndFunct]
- rests on: `Deferred.EtaBottomNonzero` (Theorem 5.7 of [IndFunct]), `Weights.nzero_real`, `Weights.nzero_cx` (Proposition 5.9 of [IndFunct], formalized)
- untracked: -
- not formalized because: as T-InducedFunctionals-07
- date: 2026-12-12; status: open

## T-InducedFunctionals-26

- result: Proposition 6.21 of [IndFunct]
- wrapper: `Deferred.TranslationEquivalence` (`Deferred/Comparison.lean`)
- printed proof: Proposition 6.21 of [IndFunct] (third and fourth paragraphs)
- rests on: `Deferred.ZuckermanSingleDegree`, `Deferred.DeltaAlphaFactorization` (Lemma 6.16 of [IndFunct]), `Deferred.CentreActsByPsi`, `Hyp.CentreActsByCharacter` (Lemma 6.17 of [IndFunct]), `Hyp.PlacementFullyFaithful` (Pandžić 2007, §2.3)
- untracked: Pandžić 2007 (1.1, 2.1, 3.1.3, 3.1.5) [c] | Miličić–Pandžić (5.2) [c] | Lemma 6.18 of [IndFunct] [d], sources: Grothendieck 1957 (II.2.2.1) [c]; Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.2.10); Theorem 11.2.2; (9.4.7); (9.11.1); (11.1.7), Remark 11.1.1; Corollary 11.2.6 (ii)) [c]; Miličić–Pandžić (§1; 5.2) [c]; Pandžić 2007 (1.3) [c] | Lemma 3.7 of [IndFunct] [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((11.2.1); Chapter 10, preamble) [c]; Vogan–Zuckerman 1984 ((5.1)) [c]
- not formalized because: as T-InducedFunctionals-22
- date: 2026-12-12; status: open

## T-InducedFunctionals-27

- result: Lemma 6.20 of [IndFunct]
- wrapper: `Deferred.HomLine` (`Deferred/Comparison.lean`)
- printed proof: Lemma 6.20 of [IndFunct]
- rests on: `Deferred.CentreActsByPsi`, `Hyp.CentreActsByCharacter` (Lemma 6.17 of [IndFunct])
- untracked: Lemma 3.7 of [IndFunct] [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((11.2.1); Chapter 10, preamble) [c]; Vogan–Zuckerman 1984 ((5.1)) [c] | Lemma 6.17 of [IndFunct], (iv) [d], sources: Hotta–Takeuchi–Tanisaki 2008 (Corollary 11.2.6 (ii)) [c] | Hotta–Takeuchi–Tanisaki 2008 (Theorem 1.6.1, p. 48) [c] (Kashiwara's equivalence, (St2)) | Kashiwara 1989 (4.16, pp. 87–88) [c] (twisted form of (St2)) | Lemma 6.6 of [IndFunct] [d] (`L_ℂ` acts simply transitively on `Z`, recalled in the preamble of Section 6.8 of [IndFunct]), sources: -
- not formalized because: as T-InducedFunctionals-21
- date: 2026-12-12; status: open

## T-InducedFunctionals-28

- result: Lemma 3.5 of [IndFunct]
- wrapper: `Deferred.EndomorphismsScalar` (`Deferred/Comparison.lean`)
- printed proof: Lemma 3.5 of [IndFunct] (as used in the proof of Theorem 6.22 of [IndFunct])
- rests on: none
- untracked: Hotta–Takeuchi–Tanisaki 2008, Thms 1.4.10, 1.6.1, (11.1.4) [c]
- not formalized because: as T-InducedFunctionals-21
- date: 2026-12-12; status: open

## T-InducedFunctionals-29

- result: Lemma 6.11 of [IndFunct]
- wrapper: `Deferred.AugGeoLine` (`Deferred/Comparison.lean`)
- printed proof: Lemma 6.11 of [IndFunct]
- rests on: none
- untracked: Lemma 6.10 of [IndFunct] [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((11.1.7), Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c] | Lemma 6.2 of [IndFunct] [d] (its proof uses the standard facts of Section 6.2 of [IndFunct]), sources: Mumford–Fogarty–Kirwan 1994 (Theorem 1.1, p. 27, Amplification 1.3, p. 30) [c]; Rinehart 1963 (Theorem 3.1, p. 198) [c]
- not formalized because: as T-InducedFunctionals-21
- date: 2026-12-12; status: open

## T-InducedFunctionals-30

- result: Lemma 6.12 of [IndFunct]
- wrapper: `Deferred.AugPolynomial` (`Deferred/Comparison.lean`)
- printed proof: Lemma 6.12 of [IndFunct] (proof)
- rests on: `Deferred.EtaFamilyPolynomial` (Lemma 2.29 of [IndFunct])
- untracked: Lemma 4.2 of [IndFunct] [d], sources: - | Lemma 6.5 of [IndFunct] [d] (through Lemma 4.2 of [IndFunct]), sources: - | (18) of [IndFunct] [d] (through Lemma 4.2 of [IndFunct]), sources: - | Lemma 6.6 of [IndFunct] [d], sources: - | (26) of [IndFunct] [d], sources: -
- not formalized because: as T-InducedFunctionals-03
- date: 2026-12-12; status: open

## T-InducedFunctionals-31

- result: (28) of [IndFunct]
- wrapper: `Deferred.EtaProportionalToLambda` (`Deferred/Comparison.lean`)
- printed proof: (28) of [IndFunct]
- rests on: `Route2.rigidity` (Theorem 6.4 of [IndFunct], formalized), `Deferred.MultOneOffE`; and the hypotheses of the theorem as they are verified in Section 6.6 of [IndFunct] (added 2026-12-13): `Hyp.JacquetRankinSelbergFunctionals` ((An″)), `Deferred.EtaEquivariant`, `Deferred.EtaFamilyPolynomial`, and `Deferred.AugGeoLine` (Lemma 6.11 of [IndFunct], which defines `aug^geo_s`)
- untracked: Lemma 6.10 of [IndFunct] [d] (`I_geo = U(𝔥)·F^H_0 I_geo`: one representation `ρ_geo(ιv) = Σ u_i w_i` for all `s`, behind the polynomiality of `η^geo_s`), sources: Hotta–Takeuchi–Tanisaki 2008 ((11.1.7), Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c]
- not formalized because: linear forms not tied to the representations (D-InducedFunctionals-06)
- date: 2026-12-12; status: open

## T-InducedFunctionals-32

- result: Corollary 6.15 of [IndFunct]
- wrapper: `Deferred.GeometricImageNonvanishing` (`Deferred/Comparison.lean`)
- printed proof: Corollary 6.15 of [IndFunct] (i)
- rests on: `Deferred.MultOneOffE`, `Deferred.EtaBottomNonzero`, `Route2.rigidity`
- untracked: Theorem 6.14 of [IndFunct] [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.1.4); Theorem 1.6.1; Theorem 1.4.10; (11.1.7), Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a); Chapter I, Definitions 1.94, 1.115 and Lemma 1.113) [c]; Sun 2019 (Lemma 3.6) [c]; Vogan–Zuckerman 1984 (Theorem 5.5; Theorem 5.6; Theorem 5.6 (a); Theorem 5.6, Proposition 6.3 (c)) [c]; Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c]
- not formalized because: as T-InducedFunctionals-21; `E` untied (D-InducedFunctionals-07)
- date: 2026-12-12; status: open

## T-InducedFunctionals-33

- result: Lemma 2.31 of [IndFunct]
- wrapper: none (was `Deferred.RankinSelbergFunctional`)
- status: withdrawn (2026-12-12: on the datum the row stated exactly the consequence
  of the published source, the [IndFunct] part not being expressible; carried directly as
  `Hyp.JacquetRankinSelbergFunctionals` (`Hyp/Generic.lean`), trust c. The id is not reused)

## T-InducedFunctionals-34

- result: Lemma 2.25 of [IndFunct] ((Coh5) for the Rankin–Selberg datum)
- wrapper: `Deferred.LCK` (`Deferred/Weights.lean`), defined as `TheoremN.Coh5` applied
- printed proof: Lemma 2.25 of [IndFunct]
- rests on: none
- untracked: (19) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a); Chapter I, Definitions 1.94, 1.115 and Lemma 1.113) [c]
- not formalized because: the groups `K`, `L`, `CK⁰` of the datum are abstract in `Weights/`, `TheoremN/`
- date: 2026-12-12; status: open
