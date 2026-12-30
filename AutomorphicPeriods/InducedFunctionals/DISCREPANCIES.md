# DISCREPANCIES — InducedFunctionals ([IndFunct])

Deviations of the Lean text from [IndFunct] (conventions §7.3). Results of [IndFunct] carried at (d) are not
listed here; they are in `DEFERRED.md`. Created 2026-12-12.

## D-InducedFunctionals-01

- manuscript statement: Theorem 5.5 of [IndFunct], Proposition 5.9 of [IndFunct]
- kind: formalization gap
- Lean binder: `hideal : ∀ b ∈ 𝔟, ∀ n ∈ 𝔫, ⁅b, n⁆ ∈ 𝔫` of `TheoremN.fixed_to_H0_injective`,
  `theoremN_i`, `theoremN_ii`, `theoremN`, `Weights.nzero_real`, `Weights.nzero_cx`
- description: in [IndFunct], `𝔫 = 𝔲̄ ∩ 𝔨_ℂ` is the nilradical of `𝔟 = 𝔮̄ ∩ 𝔨_ℂ`, hence an ideal of it; the
  printed statements do not state this. In Lean `𝔟`, `𝔫` are arbitrary subalgebras, so the property is
  a hypothesis.
- justification: no construction of `𝔮̄ ∩ 𝔨_ℂ` and its nilradical in the Lean datum.
- manuscript claim weakened: no (the hypothesis holds in the situation of [IndFunct]).
- note (2026-12-13): Lemma 5.1 of [IndFunct] is no longer listed; there
  `hideal` of `TheoremN.lemmaP` is the printed hypothesis "$\lien\subseteq\lieb$ an ideal of $\lieb$" (class (i)).
- status: open (not proved because `𝔟`, `𝔫` are not constructed from a parabolic subalgebra)
- date: 2026-12-12

## D-InducedFunctionals-02

- manuscript statement: Corollary 6.23 of [IndFunct]
- kind: formalization gap (earlier: "extra hypothesis", not a kind of §7.3)
- Lean binder: `hE : Dense Eᶜ` of `BC.bc_end_to_end` and `BC.cor_bc_ii`; `hΛ : ∀ s, Λ s ≠ 0` of
  `BC.bc_end_to_end` (both class (iii), open)
- description: in [IndFunct], `E` is the exceptional set of Theorem 6.1 of [IndFunct], closed with
  dense complement (`Route2.isClosed_dense_of_multOneOffE`), and `Λ_s|_V ≠ 0` follows from
  `Λ_s(x₁) = 1` (Lemma 2.31 of [IndFunct]). In `BC/` the set `E` and the forms `Λ_s` are free,
  so both are hypotheses. `hη : ∀ s, η s = a s • Λ s` of `bc_end_to_end`, `cor_bc_ii` encodes the
  definition of `η_s` through (28) of [IndFunct], and `hk` of `bcfun_of_bcmod` is proved by
  `augScalar_const` inside `bc_end_to_end`; neither is a discrepancy.
- justification: the `BC/` layer is not connected to the `Route2/` datum.
- manuscript claim weakened: no.
- status: open (`hE` and `hΛ`; not proved because `E` and `Λ_s` are free in `BC/`. `hE` is provable once `E` is
  taken from `Deferred.MultOneOffE` (`Route2.isClosed_dense_of_multOneOffE`), `hΛ` once `Λ_s` is taken from
  `Hyp.JacquetRankinSelbergFunctionals` (`normalized`))
- date: 2026-12-12

## D-InducedFunctionals-03

- manuscript statement: Corollary 6.8 of [IndFunct], Theorem 5.7 of [IndFunct]
- kind: omitted hypothesis (conventions §7.3; earlier `encoding`, then `omitted part`)
- Lean: `Deferred.EtaBottomNonzero` (T-InducedFunctionals-07; since 2026-12-13: the
  mark attaches to the wrapper; until then the binder `hB0 : Deferred.EtaBottomNonzero Η.η B` of
  `Route2.corCbottom`)
- description: the printed hypothesis of Corollary 6.8 of [IndFunct] is `Hom_L(B, ε) ≠ 0`; the Lean theorem
  `Route2.corCbottom` takes its consequence `η_0|_B ≠ 0` (Theorem 5.7 of [IndFunct]), carried at (d) by the
  wrapper `Deferred.EtaBottomNonzero`, whose statement is the case `Hom_L(B, ε) ≠ 0` of Theorem NR without
  that hypothesis (it states `η_0|_B ≠ 0` outright). The omitted hypothesis therefore sits in the wrapper's
  statement, and `corCbottom` itself is stronger than print given the wrapper (no mark of its own). The
  derivation is `TheoremN.theoremN_ii` on the datum of `TheoremN/`, which is not connected to the datum of
  `Route2/`.
- justification: no common datum for `Route2/` and `TheoremN/`.
- manuscript claim weakened: no (the substitution is the step of the printed proof).
- status: open
- date: 2026-12-12

## D-InducedFunctionals-04

- manuscript statement: Proposition 6.21 of [IndFunct], Lemma 6.16 of [IndFunct]
- kind: encoding
- Lean: `BC.ConcentratedData` (functors `ι`, `Hs`), `Deferred.ZuckermanSingleDegree`,
  `Deferred.ConcentratedIso`
- description: "cohomology concentrated in the single degree `S_𝔮`" is encoded as membership in the
  essential image of the placement functor `ι` (an object isomorphic to a module placed in degree
  `S_𝔮`). Equivalent in `D^b(A, L)` by the truncation argument of Pandžić 2007, §2.3; derived
  categories are not formalized.
- justification: no derived categories or t-structures in the Lean datum.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-12

## D-InducedFunctionals-05

- manuscript statement: Proposition 2.27 of [IndFunct], Corollary 5.8 of [IndFunct]
- kind: omitted hypothesis; encoding (the data binders) (Q2 strict, since 2026-12-12; until then `encoding`)
- Lean: `Weights.IsHighestWeight`, `Deferred.KTypeHighestWeight`, `Hyp.BranchingSO`,
  `Hyp.BranchingU`; data binders `𝔫hw`, `H` of `Weights.nzero_real`, `nzero_cx`,
  `balanced_real_homLres`
- description: the highest weight of `B°|_{K⁰}` with respect to the Borel subalgebra `𝔮 ∩ 𝔨` is
  encoded by a non-zero vector annihilated by `𝔫hw` with eigenvalues `w i` under `H i`; `𝔫hw` and `H`
  (the nilradical and coordinates of a Cartan subalgebra) are data binders, not constructed from
  `K⁰`. They are not tied non-degenerately: with `𝔫hw = ⊥` the condition holds for any eigenvector
  (witness `Weights.NonVacuity.ktype_witness`), so `KTypeHighestWeight` and `BranchingSO`/`BranchingU`
  are the printed statements only for `(𝔫hw, H)` the nilradical and Cartan coordinates of `𝔮 ∩ 𝔨`;
  a condition fixing them (maximality of `𝔫hw`, `H` a basis of a Cartan subalgebra) needs `K⁰`.
  `BranchingSO`/`BranchingU` also carry free `K'`, `L`, `ε` (D-InducedFunctionals-06): they are
  hypotheses on the supplied data, false for data not of the Rankin–Selberg shape. The residual stays
  open.
- ruling Q2 (strict, since 2026-12-12): Proposition 2.27 of [IndFunct] fixes `𝔫hw`, `H` (the nilradical and
  Cartan coordinates of `𝔮 ∩ 𝔨`); the wrappers leave them free, and `𝔫hw = ⊥` makes `KTypeHighestWeight` hold
  for any eigenvector, while a choice of `𝔫hw`, `H` without highest weight vector makes `BranchingSO`,
  `BranchingU` vacuous (their sources, the branching laws, also constrain `K′`, `L`, `ε`): `omitted
  hypothesis` for all three.
- supplied data: `Deferred.KTypeHighestWeight.𝔫`, `Deferred.KTypeHighestWeight.H`, `Hyp.BranchingSO.𝔫`,
  `Hyp.BranchingSO.H`, `Hyp.BranchingU.𝔫`, `Hyp.BranchingU.H`
- constrained by: Proposition 2.27 of [IndFunct], Corollary 5.8 of [IndFunct]
- mark (per use, conventions §4.0 item 4; since 2026-12-12): the rows T-InducedFunctionals-18 and the `Hyp` constants are not starred by
  their uses; `Hyp.BranchingSO`, `BranchingU` carry c* as wrappers. Free uses (marked): `KTypeHighestWeight` in
  `nzero_real`, `nzero_cx`, `balanced_real_homLres`; `BranchingSO` in `nzero_real`, `balanced_real_homLres`;
  `BranchingU` in `nzero_cx`. All three theorems are d/c*.
- justification: compact Lie groups and their Cartan subalgebras are not in the Lean datum.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-12

## D-InducedFunctionals-06

- manuscript statement: Lemma 3.11 of [IndFunct], Lemma 3.13 of [IndFunct],
  Lemma 7.1 of [IndFunct], (28) of [IndFunct]
- kind: omitted hypothesis; encoding (Q2 strict, since 2026-12-12; until then `encoding`)
- Lean: `Hyp.VoganZuckermanLowestWeight`, `Deferred.WignerCentreWeight`, `Hyp.BranchingInterlacing`,
  `Deferred.EtaProportionalToLambda`
- description: these inputs state an identity between free linear forms on `𝔱` (resp. free
  sequences `ℕ → ℤ`, free functionals on `V`); the forms are not tied in Lean to the representations
  they are weights of (resp. functionals on). The connection to the cited results is by docstring.
- justification: the representations are not in the Lean datum of `Weights/`, `BC/`.
- ruling Q2 (strict, since 2026-12-12): the printed statements fix the forms (weights of given representations)
  and the wrappers leave them free; a choice eases each wrapper: `lwF′ := −lam′` (`VoganZuckermanLowestWeight`),
  `rho′` (`WignerCentreWeight`), `a` or `n = 0` (`BranchingInterlacing`), `Λ_s := aug_s ∘ ρ`, `a = 1`,
  `augG = 0`, `a′ = 0` (`EtaProportionalToLambda`). `omitted hypothesis` for all four.
- supplied data: `Hyp.VoganZuckermanLowestWeight.lwF'`, `Deferred.WignerCentreWeight.rho'`,
  `Hyp.BranchingInterlacing.a`, `Hyp.BranchingInterlacing.n`, `Deferred.EtaProportionalToLambda.Λ`,
  `Deferred.EtaProportionalToLambda.a`, `Deferred.EtaProportionalToLambda.augG`, `Deferred.EtaProportionalToLambda.a'`
- constrained by: Lemma 3.11 of [IndFunct], Lemma 3.13 of [IndFunct],
  Lemma 7.1 of [IndFunct], (28) of [IndFunct]
- mark (per use, conventions §4.0 item 4; since 2026-12-12): rows T-InducedFunctionals-17, -31 d/c (unstarred); `Hyp.VoganZuckermanLowestWeight`,
  `BranchingInterlacing` carry c*. Free uses (marked): `VoganZuckermanLowestWeight`, `WignerCentreWeight` in
  `coefficientweight` (d/c*); `BranchingInterlacing` (`a` free) in `antitone_of_interlacing`,
  `antitone_nu_of_interlacing`, `balanced_real`, `balanced_real_hom` (c*), `il_of_interlacing` (d/c* since 2026-12-14:
  untracked leaves, D-InducedFunctionals-40), `balanced_real_homLres` (d/c*);
  `EtaProportionalToLambda` in `bcfun_of_bcmod`, `bc_end_to_end` (d/c*).
- note (2026-12-13, on Lemma 3.11 of [IndFunct]): `Weights.coefficientweight` is now an
  unmapped helper and has no value; `Hyp.VoganZuckermanLowestWeight` and `Deferred.WignerCentreWeight` have only that
  unmapped consumer, so the free uses listed for `coefficientweight` mark nothing (information only).
- manuscript claim weakened: no.
- status: open
- date: 2026-12-12

## D-InducedFunctionals-07

- manuscript statement: Corollary 6.15 of [IndFunct], Corollary 6.23 of [IndFunct]
- kind: encoding (from the strict ruling Q2 until the per-use ruling, 2026-12-12: `omitted hypothesis; encoding`)
- Lean: `Deferred.GeometricImageNonvanishing a' E`, `BC.cor_bc_ii`, `BC.bc_end_to_end`
- description: `E` is the exceptional set of Theorem 6.1 of [IndFunct] in [IndFunct]; in `BC/` it is
  a free set (with `hE : Dense Eᶜ`, D-InducedFunctionals-02).
- justification: as D-InducedFunctionals-02.
- supplied data: `E`, `a'`
- constrained by: Corollary 6.15 of [IndFunct], Corollary 6.23 of [IndFunct]
- constrained via: `cor_bc_ii.hcomp`
- ruling Q2 (per use, conventions §4.0 item 4; since 2026-12-12; §6.1 item 7): `E` is an
  object of the conclusions of both uses; `a′` is not an object of the conclusion of `cor_bc_ii` (the earlier claim
  that it is was wrong), where it is constrained by the binder `hcomp` (`a′` tied to `a`), so the
  encoding check (§6.1 item 7) passes there. By the positions rule (§7.3) `a′` is free in `bc_end_to_end` too, and
  no non-wrapper binder of `bc_end_to_end` constrains it; that use is
  `omitted hypothesis` and is split off into D-InducedFunctionals-14 (§7.3: one kind per entry). This entry
  covers the use in `cor_bc_ii`: `encoding`, no mark (T-InducedFunctionals-32 is d/c*, since 2026-12-13 through the mark of `Deferred.EtaBottomNonzero`,
  D-InducedFunctionals-03, not through this entry). `cor_bc_ii`, `bc_end_to_end` are d/c* through the class (iii) binder `hE`
  (D-InducedFunctionals-02).
- manuscript claim weakened: no.
- status: open
- date: 2026-12-12

## D-InducedFunctionals-08

- manuscript statement: Theorem 2.11 of [IndFunct]
- kind: weaker conclusion
- Lean: `Hyp.BorelBottWeilLine`
- description: the input states only `dim H₀(𝔫; B°) ≤ 1`, the consequence used in Theorem N, not the
  printed Borel–Bott–Weil theorem (Knapp–Vogan 1995, Prop. 4.173).
- justification: the printed statement needs compact groups and line bundles.
- manuscript claim weakened: no (the input is weaker than the cited result).
- status: open
- date: 2026-12-12

## D-InducedFunctionals-09

- manuscript statement: Section 6.1 of [IndFunct] (standing assumption:
  "Let $V$ be a $(\lieg,K)$-module with Casselman--Wallach globalization $V^\infty$"); used in
  Theorem 6.4 of [IndFunct], Corollary 6.7 of [IndFunct], Corollary 6.8 of [IndFunct]
- kind: encoding
- Lean: `CWGlobalization V Vinf` (`Globalization.lean`), field `dense : DenseRange j`; binder `G` of
  `Route2.rigidity`, `Route2.corC`, `Route2.corC_hypC`, `Route2.corCbottom` (binder-list class `i-enc`,
  `matches` = `Section 6.1 of [IndFunct] D-InducedFunctionals-09`)
- description: `V^∞` is not constructed. It is a topological vector space `Vinf` with a linear map
  `j : V → V^∞`, and the property through which `Vinf` stands for the Casselman–Wallach globalization
  is the density of `V` in `V^∞`. Source of the property (recalled in Section 2.2 of [IndFunct]): W. Casselman, Canad. J. Math. 41 (1989), 385–438; N. R. Wallach, *Real
  reductive groups II* (1992), Chapter 11; J. Bernstein, B. Krötz, Israel J. Math. 199 (2014), 45–111,
  Theorem 1.1.
- note: Section 2.2 of [IndFunct] cites the density to N. R. Wallach, *Real reductive groups II* (1992), 11.5.6 (p. 88) and
  Theorem 11.6.7 (1) (pp. 95–96), both checked in print.
- justification: conventions §4.0, tie-break item 1; `LEAN_PROJECT.md` §2 (`hj`, decided for [MultOne] in fix
  cycles r5, r6). The structure is defined in [IndFunct] and imported by [MultOne] for Section 3 of [MultOne].
- manuscript claim weakened: no.
- status: open (print check done for Wallach 1992, 11.5.6, Theorem 11.6.7 (1); not confirmed until the
  review (§7.2 item 7); the entry for `LEAN_PROJECT.md` (condition (3) of the tie-break) is to be added)
- date: 2026-12-12

## D-InducedFunctionals-10

- manuscript statement: Theorem 6.4 of [IndFunct], Corollary 6.7 of [IndFunct], Corollary 6.8 of [IndFunct]
- kind: formalization gap
- Lean binder: `hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf G.j Λ ∈ homHL ρh (dψ s) ρL ε` of
  `Route2.rigidity`, `Route2.corC`, `Route2.corC_hypC`, `Route2.corCbottom`
- description: restriction to `V` maps `Hom_H(V^∞, ψ_s)` into `Hom_{𝔥,L}(V, ψ_s)`
  ((3) of [IndFunct]: by differentiation of `t ↦ exp(tX)w`
  in `V^∞`). It is a step of the text, not a separately stated result, and the property is not one of
  the definition of `V^∞` (conventions §4.0, tie-break item 1 (1)); in Lean the actions `σ` of `H` on
  `Vinf` and `ρh`, `ρL` of `(𝔥, L)` on `V` are unrelated, so it is a hypothesis.
- justification: differentiation in the Fréchet space `V^∞` and the relation between `σ` and `ρh`, `ρL`
  are not in the Lean datum. Until 2026-12-12 (Unit 1 migration) it was the `Deferred` wrapper
  `RestrictionToVFamily` (T-InducedFunctionals-02, withdrawn).
- manuscript claim weakened: no.
- status: open (not proved, because `σ` is not tied to `ρh`, `ρL`)
- date: 2026-12-12

## D-InducedFunctionals-11

- manuscript statement: Lemma 2.31 of [IndFunct], Corollary 6.7 of [IndFunct]
- kind: omitted hypothesis; encoding (Q2 strict, since 2026-12-12; until then `encoding`)
- Lean: `Hyp.JacquetRankinSelbergFunctionals σ ψ j Λ x₁`; binder `hJ` of `Route2.corC`,
  `Route2.corC_hypC`, `Route2.corCbottom`
- description: `Λ` is a free family of continuous linear functionals on `Vinf` and `x₁` a free
  vector, not the archimedean Rankin–Selberg integrals and the vector of Jacquet's theorems; the input
  states Jacquet's three assertions (equivariance, polynomiality, `Λ_s(x₁) = 1`) about them. The
  identification of the family of characters `ψ_s` with that of the Rankin–Selberg datum
  (Lemma 2.31 of [IndFunct]) is not expressible.
- justification: the Rankin–Selberg integrals and the groups `G`, `H` are not in the Lean datum.
- supplied data: `Λ`, `x₁`
- constrained by: Lemma 2.31 of [IndFunct], Corollary 6.7 of [IndFunct]
- ruling Q2 (per use, conventions §4.0 item 4; since 2026-12-12): the printed `Λ`, `x₁` are the Rankin–Selberg integrals and Jacquet's vector;
  any family with the three properties satisfies the wrapper: `omitted hypothesis`, the wrapper carries c*.
  Free uses (marked): `corC_hypC` (`J` is not in its conclusion), `corCbottom` (`σ`, `ψ` are not in its
  conclusion), `corC` (positions: an occurrence under `∃`, `fun`, `↔`, `¬`/`≠`, in a disjunct or branch does not bind). All three
  are d/c* through the class (iii) binder `hdiff` anyway.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-12

## D-InducedFunctionals-12

- manuscript statement: Theorem 5.5 of [IndFunct] (hypotheses (Coh1)–(Coh4), (Coh6),
  Section 5.1 of [IndFunct]); through it Proposition 5.9 of [IndFunct]; the wrapper rows
  (27) of [IndFunct], Section 5.2 of [IndFunct], the rows of `Deferred.FixedSplitting`,
  `FixedInLieEigen` (key Theorem 5.5 of [IndFunct]), Lemma 5.4 of [IndFunct] ("Assume
  (Coh1)--(Coh6).") and Theorem 2.20 of [IndFunct] (applied
  in the proof of Theorem 5.5 of [IndFunct] (ii)); as standing assumptions
  of Section 5 of [IndFunct] ("We assume the following.",
  registered as a standing assumption) also at Lemma 5.2 of [IndFunct] and
  Theorem 5.7 of [IndFunct]
- kind: omitted hypothesis (conventions §7.3; earlier `omitted part`, then
  `formalization gap` by §4.0, tie-break item 3; no Lean binder carries the gap, so the new kind fits the
  text: printed hypotheses that the Lean form omits and that are not provably redundant in the encoding)
- Lean: `Deferred.BottomInduced` (T-InducedFunctionals-08), `Deferred.FixedSplitting` (-09),
  `Deferred.FixedInLieEigen` (-10), `Deferred.CompactTransversality` (-14), `Deferred.EtaBottomRestriction`
  (-12), `Deferred.NonvanishingCriterion` (-13) (the last two since 2026-12-13), `Deferred.BcircCompletelyReducible` (-15),
  `Deferred.BcircNilpotentAction` (-16), `Deferred.EtaBottomNonzero` (-07) (the last three since 2026-12-13: standing assumptions count as printed hypotheses); the first four since 2026-12-13: the mark attaches to wrapper and `Deferred` rows; until then `TheoremN.theoremN_i`, `theoremN_ii`,
  `theoremN`, `Weights.nzero_real`, `nzero_cx`, which are proved from these inputs and are stronger than
  print given them). Not `restrict_fixed_injective`, `fixed_to_H0_injective`: these are steps of the proof,
  stated in the text without (Coh1)–(Coh6).
- description: of the printed hypotheses of Theorem N only (Coh5) is a binder (`hLK : Coh5 K' L`,
  class (i)). (Coh1)–(Coh4), (Coh6) are about objects not in the Lean datum (the `θ`-stable parabolic
  subalgebra `𝔮`, `C`, the `(𝔮, C)`-module `X`, the seed, `D_{𝔮∩𝔥}`), so they are not bound as class (i)
  binders; the consequences the proof uses are carried as the (d) inputs `Deferred.BottomInduced`
  (T-InducedFunctionals-08), `FixedSplitting` (-09), `FixedInLieEigen` (-10), `CompactTransversality`
  (-14, from (Coh2)), `NonvanishingCriterion` (-13). In `nzero_*` the hypotheses
  are those of the Rankin–Selberg datum, where they hold by [IndFunct].
  `EtaBottomRestriction` states the conclusion of Lemma R for arbitrary `B0`, `η`, `η0`, without the
  hypotheses (Coh1)–(Coh6) printed in the lemma ((Coh5) included; it is bound as `hLK` in the declarations
  using the wrapper). `NonvanishingCriterion` states "condition (iii) ⇒ `η°_{𝔩,0} ≠ 0`" without the printed
  hypotheses of Theorem nonvanishing (for `𝔭 = 𝔥`, `D = L`: the conditions `cond:sum`, `cond:num`, `X` and `Y` one-dimensional, `C` meeting every component of `K`, the fair range) and its conditions (i), (ii);
  in the application to `(𝔤, K′) ⊇ (𝔥, L′)` these hold by (Coh1)–(Coh3), (Coh6), by `K′ = CK^0`, `D = L′`,
  and (ii) is (Coh4).
  `BcircCompletelyReducible`, `BcircNilpotentAction` (Lemma 5.2 of [IndFunct], whose proof
  uses Theorem borelbottweil for `K′` under (Coh1)) and `EtaBottomNonzero` (Theorem 5.7 of [IndFunct], whose own
  setting, the Rankin–Selberg data, satisfies (Coh1)–(Coh6), as its proof verifies) are stated for arbitrary
  `W`, `𝔫`, resp. `η`, `B`, without the standing assumptions (Coh1)–(Coh6) of the section.
- note (2026-12-22): the printed hypotheses of Theorem 2.20 of [IndFunct] are quoted from the present text
  (`𝔭 = 𝔥`, `D = L`, `X` and `Y` one-dimensional; `cond:num` in the form
  `dim (𝔩 ∩ 𝔮 ∩ 𝔭)/(𝔩 ∩ 𝔠 ∩ 𝔡) = S_𝔭`). The Lean statement is unchanged: it is used for `(𝔤, K′) ⊇ (𝔥, L′)`, `𝔭 = 𝔥`,
  `D = L′`, one-dimensional `X`, `Y`.
- justification: as stated; binding them would need statement `def`s about objects the datum lacks.
- manuscript claim weakened: no (the Lean theorems assume consequences of the omitted hypotheses).
- mark: since 2026-12-13 on the four wrapper rows (their printed statements are steps of the proof of
  Theorem 5.5 of [IndFunct] under (Coh1)–(Coh6) — `eq:bottominduced` in Section 5.1 of [IndFunct], the
  splitting and eigenvector steps of (i), and the paragraph "follows from (Coh2)" — while the wrappers state
  them outright on the Lean data), and on the rows of `EtaBottomRestriction`, `NonvanishingCriterion` (whose
  printed statements carry the hypotheses themselves); it passes to the declarations using them. Until 2026-12-13 the five proved
  declarations were marked `*` by this entry (§4.0 item 4 (3) before 2026-12-13).
- status: open (not expressible on the datum (no `𝔮`, `C`, `X`, seed, `D_{𝔮∩𝔥}` in Lean))
- date: 2026-12-12

## D-InducedFunctionals-13

- manuscript statement: Corollary 6.3 of [IndFunct], Lemma 2.29 of [IndFunct], Theorem 5.5 of [IndFunct]
  (proof), (27) of [IndFunct], Lemma 5.4 of [IndFunct], Lemma 2.25 of [IndFunct],
  Theorem 2.11 of [IndFunct], Lemma 6.16 of [IndFunct], Proposition 6.21 of [IndFunct],
  Lemma 6.11 of [IndFunct], Lemma 6.12 of [IndFunct]
- kind: omitted hypothesis (since 2026-12-12: Q2 strict, per use; conventions §4.0 item 4,
  §7.3)
- own-object line (since 2026-12-12): a use of a wrapper is free if a parameter whose value the
  printed statement constrains is left otherwise unconstrained by the consuming theorem (neither an object of
  its conclusion nor fixed by a class (i) binder), and a choice of it makes the wrapper easier to satisfy or
  vacuous. A field or component of an object of the conclusion counts as bound only if it occurs in the
  conclusion: choosing a field that does not occur (e.g. `localWeights` of `B` in `prop_axiomsG`, or `R.cd.ι` in
  `rho_ne_zero_iff`) weakens the hypothesis without changing what the conclusion says (since 2026-12-12, overruling the earlier reading that every field of such an object is bound). Free uses are
  marked `*`; bound uses are not; a `Deferred` row is not starred by its uses, and a
  `Hyp` wrapper with such data carries c*, passing to its free uses only.
- Lean, per wrapper: the free data, an easing choice, the free uses (marked) and the bound uses:
  - `Deferred.EtaEquivariant` (T-03): `ρh`, `ρL`, `dψ`, `ε` (all `0`); free in `corC_hypC`, `corCbottom`;
    bound in `corC`.
  - `MultOneOffE` (T-05): `E` (larger), and `ρh`, `ρL`, `dψ`, `ε` (`ιh = Unit`, `ρh = 0`, `dψ = 1`, so that
    `Hom_{𝔥,L}(V, ψ_s) = 0`); free in `corC_hypC`, `corCbottom`, `isClosed_dense_of_multOneOffE` (`E` is in its
    conclusion, `ρh`, `ρL`, `dψ`, `ε` are not); bound in `corC`.
  - `BottomInduced` (T-08): `K′`, `B0` (`K′ = ⊤`, `B0 = ⊤`); free in `theoremN_i`, `theoremN_ii`, `theoremN`,
    `nzero_real`, `nzero_cx`.
  - `FixedSplitting` (T-09): `B0` (`⊥`); free in `theoremN_*`, `nzero_*`; bound in `restrict_fixed_injective`.
  - `FixedInLieEigen` (T-10): `𝔩` (`⊥`); free in `fixed_to_H0_injective`, `theoremN_*`, `nzero_*`.
  - `EtaBottomEquivariant` (T-11): `L`, `ε` (`L = ⊥`); free in `nzero_*`, `theoremN_ii` (positions: an occurrence under `∃`, `fun`, `↔`, `¬`/`≠`, in a disjunct or branch does not bind); bound in
    `theoremN`.
  - `EtaBottomRestriction` (T-12): `η0` (`η ∘ B0.subtype`, `c = 1`); free in `theoremN_ii`, `theoremN`,
    `nzero_*`.
  - `NonvanishingCriterion` (T-13): `𝔫` (`⊤`); free in `theoremN_ii`, `theoremN`, `nzero_*`.
  - `CompactTransversality` (T-14): `𝔩`, `𝔟` (`𝔩 = ⊤`); free in `fixed_to_H0_injective`, `theoremN_*`, `nzero_*`.
  - `BcircCompletelyReducible` (T-15): `B0` with its Lie-module instance (trivial action); free in `theoremN_*`,
    `nzero_*`, `fixed_to_H0_injective` (the instance `#5` does not occur there as a whole).
  - `BcircNilpotentAction` (T-16): `𝔫` (`⊥`); free in `theoremN_*`, `nzero_*`, `fixed_to_H0_injective` (`𝔫`
    does not occur there in a binding position).
  - `LCK` (T-34): `K′` (`⊤`); free in `nzero_*`.
  - `ConcentratedIso` (T-22), `ZuckermanSingleDegree` (T-23), `DeltaAlphaFactorization` (T-24),
    `Hyp.PlacementFullyFaithful`: the placement data `cd`, the morphisms `g`, `β`, `b` of a `RhoData`
    (at `R₀`: the identity placement; a placement that is an equivalence makes `ZuckermanSingleDegree` hold whatever the
    Zuckerman degrees); free in `rhononzero`, `bc_scalar`, `bc_end_to_end` (at `R₀` and at `R`), `rho_ne_zero_iff` (`R.cd.ι`,
    `R.b` do not occur in its conclusion `R.ρ ≠ 0 ↔ R.S.beta.app R.M ≠ 0`; `R.g` is tied to `R.ρ` by `R.hρ`),
    `RhoData.rho_eq_smul` (`R.cd.ι` and `R.S.beta` do not occur in its conclusion); free at `c.ι` in
    `map_eq_zero_iff`, `ne_zero_iff`: `c.Hs` occurs in their conclusions, `c.ι` only in the premises `hX`, `hY`,
    and under amendment (2) only the conclusion counts (the earlier reading
    "bound, since the premises fix the objects" is withdrawn). Both are d/c*, and so is every theorem using them.
  - `RhoNonzeroAtZero` (T-25): `R₀` (any `R₀` with `ρ ≠ 0`); free in `rhononzero`, `bc_scalar`, `bc_end_to_end`.
  - `TranslationEquivalence` (T-26): `R₀` (`R₀ := R`, identity transports); free in `rhononzero`,
    `bc_scalar`, `bc_end_to_end`.
  - `AugGeoLine` (T-29): `augG` (`aug_s ∘ φ`); free in `bc_end_to_end`, `augScalar_const` (positions: an occurrence under `∃`, `fun`, `↔`, `¬`/`≠`, in a disjunct or branch does not bind).
  - `AugPolynomial` (T-30): `w`, `p` (`0`); free in `augScalar_const`, `bc_end_to_end`.
  - `HomLine` (T-27): `Vg`, `Ig`, `ρgeo` (a zero `Ig`, realisable only through `R.cd.Hs`, `R.S`, `R.M`, since
    `Θs` fixes `Ig` up to isomorphism); free in `bc_end_to_end` (none of them occurs in its conclusion), `bc_scalar` (its
    conclusion is `∃ c, …`), `RhoData.rho_eq_smul` (positions: an occurrence under `∃`, `fun`, `↔`, `¬`/`≠`, in a disjunct or branch does not bind).
  - `EtaFamilyPolynomial` (T-04): the family `η` (`Η.η s := Η.η 0`, a constant polynomial); free in
    `corC_hypC`, whose conclusion mentions only the value `η 0` (the values of a
    function-valued datum are components; the fix-cycle-3 reading "bound" is withdrawn), and in `corC`,
    `corCbottom` (positions: an occurrence under `∃`, `fun`, `↔`, `¬`/`≠`, in a disjunct or branch does not bind).
  - `Hyp.BorelBottWeilLine`: `𝔫` (`⊤`); free in `theoremN_i`, `theoremN`.
  - (not `KTypeHighestWeight`, `BranchingSO`, `BranchingU`, `VoganZuckermanLowestWeight`, `WignerCentreWeight`,
    `BranchingInterlacing`, `EtaProportionalToLambda`, `JacquetRankinSelbergFunctionals`: D-InducedFunctionals-05,
    -06, -11 record their free uses.)
- supplied data: `Deferred.EtaEquivariant.ρh`, `Deferred.EtaEquivariant.ρL`, `Deferred.EtaEquivariant.dψ`,
  `Deferred.EtaEquivariant.ε`, `Deferred.MultOneOffE.E`, `Deferred.MultOneOffE.ρh`, `Deferred.MultOneOffE.ρL`,
  `Deferred.MultOneOffE.dψ`, `Deferred.MultOneOffE.ε`, `Deferred.BottomInduced.K'`, `Deferred.BottomInduced.B0`,
  `Deferred.FixedSplitting.B0`, `Deferred.FixedInLieEigen.𝔩`, `Deferred.EtaBottomEquivariant.L`,
  `Deferred.EtaBottomEquivariant.ε`, `Deferred.EtaBottomRestriction.η0`, `Deferred.NonvanishingCriterion.𝔫`,
  `Deferred.CompactTransversality.𝔩`, `Deferred.CompactTransversality.𝔟`, `Deferred.BcircCompletelyReducible.#5`,
  `Deferred.BcircNilpotentAction.𝔫`, `Deferred.LCK.K'`, `Deferred.ConcentratedIso.c.ι`, `Hyp.PlacementFullyFaithful.c.ι`,
  `Deferred.ZuckermanSingleDegree.R.cd`, `Deferred.ZuckermanSingleDegree.R.g`, `Deferred.ZuckermanSingleDegree.R.b`,
  `Deferred.DeltaAlphaFactorization.R.cd`, `Deferred.DeltaAlphaFactorization.R.g`,
  `Deferred.DeltaAlphaFactorization.R.b`, `Deferred.RhoNonzeroAtZero.R₀`, `Deferred.TranslationEquivalence.R₀`,
  `Deferred.AugGeoLine.augG`, `Deferred.AugPolynomial.w`, `Deferred.AugPolynomial.p`, `Deferred.HomLine.Vg`,
  `Deferred.HomLine.Ig`, `Deferred.HomLine.ρgeo`, `Deferred.EtaFamilyPolynomial.η`, `Hyp.BorelBottWeilLine.𝔫`
- constrained by: Corollary 6.3 of [IndFunct], Lemma 2.29 of [IndFunct], Theorem 5.5 of [IndFunct],
  (27) of [IndFunct], Lemma 5.4 of [IndFunct], Lemma 2.25 of [IndFunct], Theorem 2.11 of [IndFunct],
  Lemma 6.16 of [IndFunct], Proposition 6.21 of [IndFunct], Lemma 6.11 of [IndFunct], Lemma 6.12 of [IndFunct]
- unmarked wrappers (every use bound): `EtaBottomConstant`, `EtaBottomNonzero` (`B` is an
  object of the conclusion of `corCbottom`), `GeometricImageNonvanishing` (D-InducedFunctionals-07),
  `EndomorphismsScalar`, `CentreActsByPsi`, `Hyp.CentreActsByCharacter`.
- description: the printed statements fix these data (the exceptional set, the bottom layer, the subgroups and
  subalgebras of Theorem N, the datum at `μ₀`, the geometric augmentation, the vector `w`); the wrappers leave
  them free.
- justification: the objects fixing these data are not in the Lean datum, or not tied to it.
- manuscript claim weakened: no.
- mark: no `Deferred` row is starred by these entries. Marked theorems (free uses): `corC_hypC`, `corCbottom`,
  `fixed_to_H0_injective`, `theoremN_i`, `theoremN_ii`, `theoremN`, `nzero_real`, `nzero_cx`, `rhononzero`,
  `bc_end_to_end`, `augScalar_const`, `corC` (free `η`; also through D-InducedFunctionals-11), all
  d/c* already; `isClosed_dense_of_multOneOffE`, `rho_ne_zero_iff`, `RhoData.rho_eq_smul` d/c → d/c* (free uses;
  `rho_eq_smul` also through `rho_ne_zero_iff`); `bc_scalar` d/c → d/c* (`HomLine`'s data occur only
  under `∃`).
- status: open
- date: 2026-12-12

## D-InducedFunctionals-14

- manuscript statement: Corollary 6.15 of [IndFunct], Corollary 6.23 of [IndFunct]
- kind: omitted hypothesis (split off from D-InducedFunctionals-07)
- Lean: `Deferred.GeometricImageNonvanishing a' E`, `BC.bc_end_to_end`
- description: in `bc_end_to_end` the coefficient `a′` of the geometric image is free: it occurs in no
  determining position of the conclusion (§7.3, positions), and no binder of `bc_end_to_end` other than the
  wrapper binder constrains it; the printed relation of `a′` to `a` ((28) of [IndFunct]) is omitted there.
- justification: as D-InducedFunctionals-07.
- supplied data: `a'`
- constrained by: Corollary 6.23 of [IndFunct]
- mark: the free use in `bc_end_to_end` is marked `*`; `bc_end_to_end` is d/c* already (also through `hE`,
  D-InducedFunctionals-02). This entry stars no `Deferred` row (T-InducedFunctionals-32 is d/c* since 2026-12-13, through the mark of
  `Deferred.EtaBottomNonzero`, D-InducedFunctionals-03, not through this entry).
- manuscript claim weakened: no.
- status: open
- date: 2026-12-13

## D-InducedFunctionals-15

- manuscript statement: Theorem 6.4 of [IndFunct]
- kind: no witness
- reason: no declaration of `Witness/` exhibits `CWGlobalization` together with `AnSecond`
- Lean: `Route2.rigidity`
- description: no registered non-vacuity witness (§6.3) for `rigidity` (hypotheses: the package structure
  `CWGlobalization` and the condition `Route2.AnSecond`, binder `hAn`, class (i)): no declaration of
  `Witness/` references `rigidity`, and none exhibits `CWGlobalization` together with `AnSecond`; the
  partial witnesses `Route2.PolyEx.corC_applies` and `corCbottom_applies` concern `corC` and `corCbottom`.
  A witness is left to a later unit.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-13

## D-InducedFunctionals-16

- manuscript statement: [W. Fulton and J. Harris, Representation theory. A first course, Springer, 1991], Ex6.12, [W. Fulton and J. Harris, Representation theory. A first course, Springer, 1991], eq25.34-eq25.35, Corollary 6.23 of [IndFunct], Lemma 5.3 of [IndFunct], Lemma 5.1 of [IndFunct], Lemma 6.18 of [IndFunct], Lemma 2.26 of [IndFunct], Proposition 5.9 of [IndFunct], Theorem 6.22 of [IndFunct], Theorem 6.4 of [IndFunct]
- kind: formalization gap
- lean binder: `hsmul`, `haug`, `hℓ`, `hw`, `hη` of `BC.bc_end_to_end`; `hβ` of `BC.bc_scalar`; `hc`, `hk₀`, `hρ`, `hk`, `hΛ` of `BC.bcfun_of_bcmod`; `hS`, `h`, `hz`, `hc` of `Centre.central_scalar_of_generated`; `hψ`, `hz` of `Centre.centre_acts`; `#7` of `Deferred.BcircNilpotentAction`; `hB0` of `Deferred.BottomInduced`; `hB0`, `#15` of `Deferred.FixedInLieEigen`; `hB0` of `Deferred.FixedSplitting`; `hB0` of `Deferred.NonvanishingCriterion`; `hB0` of `Hyp.BranchingSO`; `hB0` of `Hyp.BranchingU`; `hηW`, `hη`, `hE`, `hdim` of `Route2.rigidity`; `hB0`, `hindep`, `htop` of `TheoremN.lemmaA`; `#13`, `hsum`, `hideal`, `hfin`, `#9` of `TheoremN.lemmaP`; `hB0`, `#15`, `hLK` of `TheoremN.theoremN`; `hw1`, `hwz`, `hconv`, `hW`, `hρ`, `hT`, `hw2` of `Weights.coefficientweight`; `hB0`, `#15`, `hk`, `hlast` of `Weights.nzero_real`; `hlu`, `huu`, `ht`, `t`, `hH`, `hE`, `#5`, `#6`, `#7` of `Weights.rhodominant`; fields: `hρ`, `resFaithful`, `resZero` of `BC.RhoData`
- description: binders and structure fields not yet matched against the printed statements and their
  standing assumptions; classified (iii) by the conservative reading of the ruling of 2026-12-13 (when
  unsure between classes, the class giving the worse trust), pending the statement-fidelity review (§7.2),
  which reclassifies each entry (class (i) with its source line, (i-enc), or a gap of its own).
- justification: no per-binder comparison with the manuscript has been made yet.
- manuscript claim weakened: no.
- status: withdrawn (2026-12-13: each binder reclassified, class (i) or `conclusion` with its printed place, or class (iii) under D-InducedFunctionals-17 to -28)
- status note: open
- reason: every binder and field listed was reclassified (class (i) or `conclusion` with its printed place, or class (iii) under D-InducedFunctionals-17 to -28); no binder and no row names this entry
- note (2026-12-22): `hβ` of `BC.bc_scalar`, listed above, no longer exists (D-InducedFunctionals-26, proved).
- date: 2026-12-13

## D-InducedFunctionals-17

- manuscript statement: Theorem 5.5 of [IndFunct], Lemma 5.3 of [IndFunct], Proposition 5.9 of [IndFunct], [W. Fulton and J. Harris, Representation theory. A first course, Springer, 1991], eq25.34-eq25.35, [W. Fulton and J. Harris, Representation theory. A first course, Springer, 1991], Ex6.12, Lemma 7.1 of [IndFunct]
- kind: formalization gap
- Lean binder: `hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0` of `TheoremN.lemmaA` (implicit binder), `TheoremN.theoremN`,
  `Weights.nzero_real`, `Weights.balanced_real_homLres` (since 2026-12-14, when it became the row of Lemma 7.1); parameter `hB0` of the wrappers `Deferred.BottomInduced` (T-InducedFunctionals-08),
  `Deferred.FixedSplitting` (-09), `Deferred.FixedInLieEigen` (-10), `Deferred.NonvanishingCriterion` (-13),
  `Hyp.BranchingSO`, `Hyp.BranchingU`
- description: in [IndFunct], `B°` is the bottom layer for the pair `(𝔤, K′)`, a `(𝔨, K′)`-module, embedded in `B` by the unit
  `B° → ind_{K′}^K B° = B` of (27) of [IndFunct] (§5.1, p. 50; proof of Lemma 5.4, p. 52); its image is
  `K′`-stable. In Lean `B0` is an arbitrary subspace of `B`, and the `K′`-stability needed to restrict `ρ` to it is a
  hypothesis. None of the printed statements (Lemma 5.3, Theorem 5.5, Proposition 5.9, Lemma 7.1, the branching laws) makes it.
- justification: `B°` is not constructed by the Bernstein functor in Lean. Candidate for an encoding property
  (conventions §4.0, tie-break item 1: a property of the object `B°` belonging to its definition), which needs a
  listing in `LEAN_PROJECT.md` (condition (3)); until then class (iii).
- manuscript claim weakened: no (the property holds for `B°` in [IndFunct]).
- status: open (not proved because `B°` is not constructed)
- date: 2026-12-13

## D-InducedFunctionals-18

- manuscript statement: Theorem 5.5 of [IndFunct], Proposition 5.9 of [IndFunct]
- kind: formalization gap
- Lean binder: the instance argument `[LieModule ℂ 𝔨 B0]` (`#15` of `TheoremN.theoremN`, `Weights.nzero_real`, and of the
  wrapper `Deferred.FixedInLieEigen`; `#7` of the wrapper `Deferred.BcircNilpotentAction`, as `[LieModule ℂ 𝔨 W]`)
- description: in [IndFunct], `𝔨_ℂ` acts on the `(𝔨, K′)`-module `B°` by the differential of the action of `K′` (proof of
  Lemma 5.2, p. 51), a `ℂ`-linear Lie algebra action. In Lean the action of `𝔨` on `B0` is a separate
  `LieRingModule` instance, and its `ℂ`-bilinearity is the `Prop` class `LieModule`, a hypothesis; the action is not
  tied to `ρ`.
- justification: `B°` and the differential of the `K′`-action are not constructed. Candidate for an encoding property
  as D-InducedFunctionals-17.
- manuscript claim weakened: no.
- status: open (not proved because the action of `𝔨` is not derived from `ρ`)
- date: 2026-12-13

## D-InducedFunctionals-19

- manuscript statement: Lemma 5.3 of [IndFunct]
- kind: formalization gap
- Lean binder: `hindep : iSupIndep (translate ρ hB0)`, `htop : iSup (translate ρ hB0) = ⊤` of `TheoremN.lemmaA`
- description: the two binders state `B = ⊕_{γ ∈ K/K′} γB°`, i.e. (27) of [IndFunct], the decomposition
  into `CK⁰`-isotypic pieces (p. 51), which the printed proof of Lemma 5.3 uses through Mackey's formula. Lemma 5.3
  assumes only (Coh5). The decomposition is a separately printed result of [IndFunct], carried elsewhere by the wrapper
  `Deferred.BottomInduced` (T-InducedFunctionals-08), whose fields are exactly these two statements; by the
  tie-break of conventions §4.0 (item 2) it is an input, and the binders should be that wrapper. Recorded as a gap
  until the statement is changed (proposed statement change).
- justification: raw restatement of an input, kept from the stage-13 statement.
- manuscript claim weakened: no.
- status: proved (the gap is re-encoded, not proved in Lean: the binders became the input
  `hBI : Deferred.BottomInduced ρ hB0` of `TheoremN.lemmaA`, `TheoremN/LemmaAInduced.lean`; the raw form is the unmapped
  helper `TheoremN.lemmaAEquiv`)
- status note: open (not proved; to be replaced by the binder `Deferred.BottomInduced ρ hB0`)
- date: 2026-12-13

## D-InducedFunctionals-20

- manuscript statement: Lemma 2.26 of [IndFunct]
- kind: formalization gap
- Lean binder: `t : IsSl2Triple H E F`, `hH : H ∈ 𝔱`, `hE : E ∈ 𝔲′ ⊓ kFix θ` of `Weights.rhodominant`
- description: Lemma 2.26 (p. 31) quantifies over the roots `α ∈ Δ(𝔲′ ∩ 𝔨, 𝔱)` with coroots `H_α`; the Lean statement
  quantifies over `𝔰𝔩₂`-triples `(E, H, F)` with `H ∈ 𝔱`, `E ∈ 𝔲′ ∩ 𝔨`. The passage from a root to such a triple
  (the root space `𝔨_α` is a line in `𝔲′ ∩ 𝔨`, and `(E, H_α, F)` is an `𝔰𝔩₂`-triple) is the first step of the printed
  proof, not a hypothesis of the lemma; the Cartan property of `𝔱` that it needs is not assumed in Lean.
- justification: root systems of the reductive Lie algebra `𝔨` are not used in the Lean statement.
- manuscript claim weakened: no (the Lean statement holds for every such triple).
- status: open (not proved because the existence of the triple for a root of `𝔱` is not formalized)
- obstacle (proposed statement change, kept as a recorded gap since 2026-12-13): Mathlib provides roots,
  coroots and the `𝔰𝔩₂`-triple of a root (`LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero`,
  `IsSl2Triple.h_eq_coroot`) only for Lie algebras with non-degenerate Killing form (`IsKilling`), with a splitting
  Cartan subalgebra; `𝔨` is reductive, not semisimple, so these do not apply to it. Stating the lemma over
  `α ∈ Δ(𝔲′ ∩ 𝔨, 𝔱)` with coroot `H_α` needs a reduction to `[𝔨, 𝔨]` (semisimple, with the Cartan subalgebra
  `𝔱 ∩ [𝔨, 𝔨]`, `𝔨 = 𝔷(𝔨) ⊕ [𝔨, 𝔨]`, the roots of `𝔱` vanishing on `𝔷(𝔨)`) and a Cartan set-up for `𝔱` as a
  Lie subalgebra of `kFix θ`; estimate about 300 lines, hard.
- date: 2026-12-13

## D-InducedFunctionals-21

- manuscript statement: Proposition 5.9 of [IndFunct]
- kind: formalization gap
- Lean binder: `hk : ∀ i, i + 1 < n → interleave k l i = interleave (kZero n) (lZero n) i`,
  `hlast : |interleave k l (n - 1)| = |interleave (kZero n) (lZero n) (n - 1)|` of `Weights.nzero_real`
- description: Proposition 5.9 (p. 54) assumes `μ = 0`; the proof computes the highest weights of `B°|_{K⁰}` at `μ = 0`
  (`k_j = n + 3 − 2j`, `l_j = n + 2 − 2j`, up to the sign of the last coordinate) from Proposition 2.27 and the multiset
  `Δ(𝔲 ∩ 𝔰)`. In Lean the weights `k`, `l` are free and the outcome of this computation is a hypothesis.
- justification: the weights are not computed from `μ` in Lean (D-InducedFunctionals-05).
- manuscript claim weakened: no.
- status: open (not proved because `μ` and `2ρ(𝔲 ∩ 𝔰)` are not in the Lean datum)
- date: 2026-12-13

## D-InducedFunctionals-22

- manuscript statement: Lemma 3.11 of [IndFunct]
- kind: formalization gap
- Lean binder: `hT : T₁ ⊔ T₂ = ⊤`, `hw2`, `hw1`, `hwz` (the action of `w_{0,K}` on `𝔱`), `hconv : ∀ t, lam' t = −lam (w t)`,
  `hW : ∀ t, lwF' t = hwF (w t)`, `hρ : ∀ t ∈ T₂, rho' t = 0` of `Weights.coefficientweight`
- description: Lemma 3.11 (p. 45) assumes only `H*(𝔤, K⁰; π⁰ ⊗ F) ≠ 0`. The binders are the steps of its proof
  (`𝔱 = (𝔱 ∩ 𝔤′) ⊕ (𝔷 ∩ 𝔨)`; `w_{0,K}` as an element of `W(𝔤, 𝔠)` maps the highest weight of `F` w.r.t. `𝔟` to its lowest
  weight w.r.t. `𝔟′`; `𝔷` acts trivially on `𝔲′`) and the convention `λ′|_𝔱 = −w_{0,K}λ|_𝔱` of
  Section 3.2 of [IndFunct]; none is a hypothesis of the lemma, and none has a separately stated printed
  source in [IndFunct]. The printed hypothesis itself does not occur in the Lean statement; its consequences enter through
  `Hyp.VoganZuckermanLowestWeight` and `Deferred.WignerCentreWeight`.
- justification: the representations `π⁰`, `F`, the Weyl group and the Cartan subalgebra are not in the Lean datum.
- manuscript claim weakened: no.
- status: withdrawn (since 2026-12-13: `Weights.coefficientweight` is an unmapped helper, the computation of
  the printed proof; the row Lemma 3.11 of [IndFunct] is `omitted`, D-InducedFunctionals-32)
- status note: open (not proved because the objects are not constructed)
- reason: `Weights.coefficientweight` is an unmapped helper (the computation of the printed proof) and the row of the lemma is `omitted` (D-InducedFunctionals-32); no mapped declaration has the binders
- date: 2026-12-13

## D-InducedFunctionals-23

- manuscript statement: Lemma 6.17 of [IndFunct]
- kind: formalization gap
- Lean binder: the instance argument `[IsLieAbelian Z]` (`#11` of `Centre.centre_acts`)
- description: in [IndFunct] `𝔷` is the centre of `𝔤`, an abelian ideal, and `ψ ∈ 𝔷*` (section prose before Lemma 6.17, p. 70;
  proof of (i): "ψ is a character of the abelian ideal z"); in Lean `Z` is a Lie algebra given as a factor of
  `Z × G'`, and that it is abelian is the instance hypothesis `[IsLieAbelian Z]` (from which `ψ` vanishes on
  brackets, `Centre.lie_eq_zero_of_isLieAbelian`). The section prose is not a registered standing-assumption range.
- justification: `Z` is not constructed as the centre of `𝔤`. Candidate for an encoding property (a property of the
  object `𝔷` belonging to its definition, conventions §4.0, tie-break item 1), which needs a listing in
  `LEAN_PROJECT.md`; until then class (iii).
- manuscript claim weakened: no.
- status: open (not proved because `Z` is not the centre of a reductive Lie algebra in Lean)
- status note: until the statement change the binder was `hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0`, a
  property of `ψ`
- date: 2026-12-13

## D-InducedFunctionals-24

- manuscript statement: Lemma 6.18 of [IndFunct]
- kind: formalization gap
- Lean binder: `hz`, `hc` (centrality of `z` and `c` in the ring `A`), `hS : Submodule.span A S = ⊤`,
  `h : ∀ s ∈ S, z • s = c • s` of `Centre.central_scalar_of_generated`
- description: the declaration is the general algebraic step "a central element acting by a central scalar on a
  generating set acts by it on the module", used in the proof of Lemma 6.18 (ii) (p. 71: "being central, on `M_x` by
  the same character"). Lemma 6.18 has no hypotheses of this form; the binders are the hypotheses of that step.
- justification: the modules `X`, `ω`, `M_x` of Lemma 6.18 are not in the Lean datum.
- manuscript claim weakened: no.
- status: withdrawn (statement change: `Centre.central_scalar_of_generated` is no longer the
  declaration of Lemma 6.18 of [IndFunct], which is now an `omitted` row; the declaration is an unmapped
  helper for a step of the printed proof)
- status note: open (not proved; the row's declaration is a step of the printed proof, proposed statement change)
- reason: `Centre.central_scalar_of_generated` is an unmapped helper for a step of the printed proof and the row of the lemma is `omitted`; no mapped declaration has the binders
- date: 2026-12-13

## D-InducedFunctionals-25

- manuscript statement: Proposition 6.21 of [IndFunct], Corollary 6.23 of [IndFunct]
- kind: formalization gap
- Lean binder: fields `resFaithful : Res.Faithful`, `resZero : Res.PreservesZeroMorphisms`,
  `hρ : ρ = D1.hom ≫ g ≫ D2.inv` of the structure `BC.RhoData` (binders `R`, `R₀` of `BC.rhononzero`,
  `BC.bc_end_to_end`; parameters of the wrappers `Deferred.ZuckermanSingleDegree`, `DeltaAlphaFactorization`,
  `RhoNonzeroAtZero`, `TranslationEquivalence`)
- description: `Res` stands for the restriction from `(𝔤, L)`- to `(𝔥, L)`-modules, which is faithful and preserves
  zero morphisms by definition, and `hρ` is the displayed definition of `ρ` through the Hard Duality isomorphisms
  (Section 6.8.3 of [IndFunct]). In Lean `Res`, `ρ` are data and these properties are fields. They are not hypotheses of
  Proposition 6.21 or Corollary 6.23.
- justification: the module categories and the restriction functor are not constructed. Candidates for encoding
  properties (definition of the objects), which need a listing in `LEAN_PROJECT.md`; until then class (iii).
- manuscript claim weakened: no.
- status: open (not proved because `Res`, `ρ` are not constructed)
- date: 2026-12-13

## D-InducedFunctionals-26

- manuscript statement: Theorem 6.22 of [IndFunct]
- kind: formalization gap
- Lean binder: `hβ : β ≠ 0` of `BC.bc_scalar`
- description: Theorem 6.22 (p. 74) makes no such hypothesis; `β ≠ 0` (equivalently `δ ∘ α₁ ≠ 0`) is
  Proposition 6.21, which the printed proof applies ("Finally `c ≠ 0`, as `δ ∘ α₁ ≠ 0` by Proposition 6.21"). That
  proposition is formalized (`BC.rhononzero`), but `bc_scalar` is stated on free `β`, not on a `RhoData`.
- justification: `bc_scalar` is stated in an arbitrary `ℂ`-linear category.
- manuscript claim weakened: no.
- status: proved (`BC.bc_scalar` is stated for the data `R₀`, `R : BC.RhoData` of `BC.rhononzero` with its
  inputs, and `β ≠ 0` is obtained from `BC.rhononzero` in the proof; the step for a free `β` is the unmapped
  `BC.bc_scalar_of_ne_zero`)
- status note: open (provable by stating the theorem for a `RhoData` and applying `BC.rhononzero`;
  proposed statement change)
- date: 2026-12-13

## D-InducedFunctionals-27

- manuscript statement: Lemma 6.12 of [IndFunct]
- kind: formalization gap
- Lean binder: `hk₀ : k₀ ≠ 0`, `hk : ∀ s x, aug s (φ x) = k₀ * augG s x`, `hΛ : ∀ s, Λ s ≠ 0` of
  `BC.bcfun_of_bcmod`
- description: Lemma 6.12 (p. 66) assumes the named condition (BC_mod) in "(BC_mod) implies (BC_fun)"; it is the
  class (i) binder `hmod : BCmod φ ρ ρG` (statement `def` `BC.BCmod`, key
  (BC$_{\rm mod}$) in Section 6.8.1 of [IndFunct]). `hk₀`, `hk` (the scalar `k(s)` is constant and non-zero) are the
  conclusion of the first step of the printed proof, proved in Lean as `BC.augScalar_const`; `hΛ` (`Λ_s ≠ 0`) comes
  from (An″) through Lemma 2.31 of [IndFunct]. None is a hypothesis of the lemma in this form.
- justification: the declaration is the last step of the proof of (BC_mod) ⇒ (BC_fun).
- manuscript claim weakened: no.
- status: open (not proved in this form; the binders `hc`, `hρ`, which restated (BC_mod) inline, are replaced by
  `hmod`, proposed statement change, first half)
- date: 2026-12-13

## D-InducedFunctionals-28

- manuscript statement: Corollary 6.23 of [IndFunct]
- kind: formalization gap
- Lean binder: `hsmul` (`Res` is `ℂ`-linear on morphisms), `haug : ∀ s, aug s ≠ 0`, `hℓ : ℓ ≠ 0`, `hw : ∀ s, augG s w = ℓ`,
  `hη : ∀ s, η s = a s • Λ s` of `BC.bc_end_to_end`
- description: Corollary 6.23 (p. 75) makes no hypotheses except (T) (D-InducedFunctionals-48). `hsmul` is a property of the restriction functor
  (cf. D-InducedFunctionals-25); `haug`, `hℓ`, `hw` are the facts "`aug_s ≠ 0`" and "`w ∈ F^H_0 I_geo` with
  `ℓ(w) ≠ 0`" of the proof of Lemma 6.12; `hη` introduces `η` as `a • Λ` (the first identity of
  (28) of [IndFunct]), so that `η` occurs only in the conclusion. None is printed in the statement.
- justification: `aug_s`, `aug^geo_s`, `ℓ`, `η_s` are free in `BC/` (D-InducedFunctionals-02, -07).
- manuscript claim weakened: no.
- status: open (not proved because these objects are free in `BC/`)
- date: 2026-12-13

## D-InducedFunctionals-29

- manuscript statement: Lemma 5.3 of [IndFunct]
- kind: weaker conclusion
- Lean: `TheoremN.lemmaA` (a `noncomputable def` of type `homL ρ L ε ≃ₗ[ℂ] homLres ρ K' L ε hB0`)
- description: Lemma 5.3 (p. 51) states that restriction `λ ↦ λ|_{B°}` is an isomorphism
  `Hom_L(B, ε) → Hom_{L′}(B°, ε|_{L′})`. The type of `lemmaA` asserts only the existence of a linear equivalence
  between the two spaces; that it is the restriction map (`LinearEquiv.ofBijective (resLA …)`) is visible in the
  definition, not in the statement.
- justification: stage-13 encoding as a `def`.
- manuscript claim weakened: no (the claim of the print is proved in the body; the statement exposes less).
- status: resolved (`TheoremN.lemmaA` now concludes `Function.Bijective (resLA ρ ε hB0)`; the equivalence is the
  unmapped helper `TheoremN.lemmaAEquiv`)
- status note: open (proposed statement change: `Function.Bijective (resLA ρ L ε hB0)`)
- date: 2026-12-13

## D-InducedFunctionals-30

- manuscript statement: Lemma 6.17 of [IndFunct]
- kind: omitted part
- Lean: `Centre.centre_acts`
- description: of Lemma 6.17 (p. 70) only the algebraic half of (i) is formalized: `Z(𝔤) = S(𝔷) ⊗ Z(𝔤′)` acts on a
  module on which `𝔷` acts by `ψ` and `Z(𝔤′)` by `χ′` through the character `ψ ⊗ χ′`. The assertions (TD1), (TD2)
  for `D_{(ν′,ψ)}`, the isomorphism `U_θ → Γ(𝒳, D_{(ν′,ψ)})`, and parts (ii)–(iv) are not formalized
  ((iv) is carried as untracked input of T-InducedFunctionals-27, the action of `Z(𝔤′)` by `Hyp.CentreActsByCharacter`).
- justification: twisted D-modules are not formalized (as T-InducedFunctionals-21).
- manuscript claim weakened: no.
- status: open
- date: 2026-12-13

## D-InducedFunctionals-31

- manuscript statement: Lemma 6.18 of [IndFunct]
- kind: omitted part
- Lean: `Centre.central_scalar_of_generated`
- description: the declaration keyed to Lemma 6.18 (p. 71) is the algebraic step of the proof of (ii) ("being central,
  on `M_x` by the same character"): a central element acting by a central scalar on a generating set acts by it on
  the module. The statements of Lemma 6.18 themselves are not formalized.
- justification: the modules `X`, `ω`, `M_x` are not in the Lean datum.
- manuscript claim weakened: no.
- status: withdrawn (statement change: the declaration is an unmapped helper; the row
  Lemma 6.18 of [IndFunct] has no Lean declaration and status `omitted`, which records that Lemma 6.18 is not
  formalized; a `Deferred` row would need a consumer of Lemma 6.18 in Lean, which has none)
- status note: open (proposed statement change: move the declaration to a helper and give Lemma 6.18
  a `Deferred` row)
- date: 2026-12-13

## D-InducedFunctionals-32

- manuscript statement: Lemma 3.11 of [IndFunct]
- kind: omitted part
- Lean: none (`Weights.coefficientweight` is an unmapped helper)
- description: Lemma 3.11 (p. 45) is not formalized. Its hypothesis `H*(𝔤, K⁰; π⁰ ⊗ F) ≠ 0` has no Lean objects: the
  module `π⁰`, the representation `F` and relative Lie algebra cohomology are not in the Lean datum, so neither the
  hypothesis nor the conclusion (`λ|_𝔱` is the restriction of the highest weight of `F`) can be stated. The helper
  `Weights.coefficientweight` formalizes the computation with weights of the printed proof, on free linear forms on
  `𝔱`, from the steps of the proof (formerly the class (iii) binders of D-InducedFunctionals-22) and the inputs
  `Hyp.VoganZuckermanLowestWeight`, `Deferred.WignerCentreWeight`.
- justification: `π⁰`, `F`, `(𝔤, K⁰)`-cohomology, the Weyl group and the Cartan subalgebra are not constructed.
- manuscript claim weakened: no (nothing is claimed).
- status: open
- date: 2026-12-13

## D-InducedFunctionals-33

- manuscript statement: Lemma 6.12 of [IndFunct]
- kind: formalization gap
- Lean binder: `hmod : BCmod φ ρ ρG` of `BC.bcfun_of_bcmod` (class (iii); it states the printed (BC_mod), key
  (BC$_{\rm mod}$) in Section 6.8.1 of [IndFunct], through the statement `def` `BC.BCmod`, whose parameter
  `φ : Ig ≃ₗ[ℂ] I` is only `ℂ`-linear)
- description: the printed (BC_mod) (§6.8.1, p. 66) asks for an `(𝔥, L)`-isomorphism `φ : I_geo → I`; `BC.BCmod`
  takes `φ` a `ℂ`-linear isomorphism, as `I`, `I_geo` carry no `(𝔥, L)`-action in `BC/`. The equivariance is used in
  the printed proof only to get `k(s)` constant, which enters as the class (iii) binder `hk`
  (D-InducedFunctionals-27).
- justification: the `(𝔥, L)`-module structures of `I`, `I_geo` are not in the Lean datum of `BC/` (since 2026-12-13: a formalization gap, not an encoding).
- manuscript claim weakened: no.
- status: open (not proved because `I`, `I_geo` are not `(𝔥, L)`-modules in Lean)
- date: 2026-12-13

## D-InducedFunctionals-34

- manuscript statement: Proposition 2.13 of [IndFunct], under the standing assumptions of
  Section 2.5 of [IndFunct] ("We assume that the three
  conditions" `cond:sum`, `cond:int`, `cond:num` "are satisfied"; "we assume that the same is true for
  $D_{\lieq\cap\liep}$", i.e. that it is trivial; both registered as a standing assumption)
- kind: omitted hypothesis
- Lean: `Deferred.EtaBottomEquivariant` (T-InducedFunctionals-11)
- description: since 2026-12-13 the standing assumptions in force at a printed
  statement count as its printed hypotheses. The wrapper states `η ∈ Hom_L(B, ε)` for arbitrary `ρ`, `L`, `ε`,
  `η`; `𝔮`, `𝔭`, `𝔠`, `𝔡` and `D_{𝔮∩𝔭}` have no Lean objects in it, so the conditions of the construction of
  Section 2.5.2 of [IndFunct] are dropped. In the uses (`theoremN_ii`, `theoremN`, `nzero_*`) they are
  (Coh2), (Coh3), (Coh6) for `𝔭 = 𝔥` (cf. D-InducedFunctionals-12).
- justification: the cohomologically induced modules and the parabolic data are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the row T-InducedFunctionals-11 has the value d/c* (until 2026-12-13 d/c); the mark passes to the
  declarations using the wrapper, which are already marked.
- status: open (until the construction is formalized)
- date: 2026-12-13

## D-InducedFunctionals-35

- manuscript statement: Corollary 6.3 of [IndFunct] ("Assume (Orb), (Tr$_\nu$), (Re),
  (Op), with $H_{\CC,x_0}=\{1\}$")
- kind: omitted hypothesis
- Lean: `Deferred.MultOneOffE` (T-InducedFunctionals-05)
- description: the wrapper states that `E` is a finite union of cosets and `dim Hom_{𝔥,L}(V, ψ_s) ≤ 1` for
  `s ∉ E`, outright on the Lean data. The printed hypotheses (Orb), (Tr_ν), (Re), (Op) and `H_{ℂ,x₀} = {1}`
  concern the flag variety, the orbits, the twisted sheaf and the stabilizer, which have no Lean objects; they
  are not hypotheses of the wrapper. They would be needed even if the free data of D-InducedFunctionals-13
  were tied to the printed objects, so the omission is not covered by that per-use entry (since 2026-12-13: a wrapper dropping a hypothesis of its own printed statement, §4.0 item 4 (3)).
- justification: the geometry of Section 6.1 of [IndFunct] is not in the Lean datum.
- note (2026-12-22): for the Rankin–Selberg datum the paper verifies (Re) under Hypothesis (T) of
  Section 2.9.2 of [IndFunct] (D-InducedFunctionals-48).
- manuscript claim weakened: no.
- mark: the row T-InducedFunctionals-05 has the value d/c* (until 2026-12-13 d/c); the mark passes to the
  declarations using the wrapper.
- status: open (until the geometric input is formalized)
- date: 2026-12-13

## D-InducedFunctionals-36

- manuscript statement: Lemma 3.11 of [IndFunct] ("Assume that
  $H^*(\lieg,K^0;\pi^0\otimes F)\neq0$ for an irreducible finite-dimensional representation $F$ of $\lieg$"), and
  the cited vanishing part of Vogan–Zuckerman 1984, Theorem 5.5, used in its proof (same hypothesis for
  `A_{𝔟′}(λ′) ⊗ F` on `𝔤′`)
- kind: omitted hypothesis
- Lean: `Deferred.WignerCentreWeight` (T-InducedFunctionals-17), `Hyp.VoganZuckermanLowestWeight`
- description: both inputs state an identity of weights outright (`hwF = −(λ′ + 2ρ′)` on `𝔷 ∩ 𝔨`, resp.
  `lwF′ = −λ′` on `𝔱 ∩ 𝔤′`). The printed hypothesis that the relative Lie algebra cohomology with coefficients
  in `F` does not vanish is not a hypothesis of either; it has no Lean objects. It would be needed even if the
  free forms of D-InducedFunctionals-06 were tied to the representations, so the omission is not covered by
  that per-use entry.
- justification: relative Lie algebra cohomology and the representations are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the row T-InducedFunctionals-17 has the value d/c* (until 2026-12-13 d/c); the row of
  `Hyp.VoganZuckermanLowestWeight` stays c*; the marks pass to the declarations using the wrappers.
- status: open
- date: 2026-12-13

## D-InducedFunctionals-37

- manuscript statement: Theorem 2.11 of [IndFunct] ("Assume that $C$ meets every
  connected component of $K$. Let $Z$ be an irreducible $(\liec_K,C)$-module whose $\lieb\cap\liec_K$-highest weights
  are $\lieb$-dominant."), cited from Knapp–Vogan 1995, Prop. 4.173
- kind: omitted hypothesis
- Lean: `Hyp.BorelBottWeilLine`
- description: the input states `dim W/𝔫W ≤ 1` for an arbitrary `𝔨`-module `W` and subalgebra `𝔫` (its
  conclusion is weaker than the printed one, D-InducedFunctionals-08). The hypotheses that `C` meets every
  component and that `Z` is irreducible with dominant highest weights have no Lean objects and are not
  hypotheses of the input.
- justification: compact groups, the Bernstein functor and `Z` are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the row stays c* (§4.0 item 4 (3)); the mark passes to the declarations using the input.
- status: open
- date: 2026-12-13

## D-InducedFunctionals-38

- manuscript statement: Lemma 3.5 of [IndFunct] ("Let $Z$ be a
  smooth connected closed subvariety of a smooth variety $W$, … and $\Mm$ a $\D_Z^{\Ll|_Z}$-connection on $Z$ of rank
  one")
- kind: omitted hypothesis
- Lean: `Deferred.EndomorphismsScalar` (T-InducedFunctionals-28)
- description: the wrapper states that every endomorphism of an arbitrary object `Vg` is a scalar. The printed
  hypotheses that `Z` is connected (and smooth, closed in the smooth `W`) and that `ℳ` is a connection of rank
  one are conditions on objects without Lean counterparts; they would be needed even if `Vg` were tied to
  `i_*ℳ`.
- justification: varieties and `𝒟`-modules are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the row T-InducedFunctionals-28 has the value d/c* (until 2026-12-13 d/c); its only use is the unmapped
  helper `BC.bc_scalar_change` (docstring: d/c*).
- status: open
- date: 2026-12-13

## D-InducedFunctionals-39

- manuscript statement: Lemma 6.17 of [IndFunct] (i), with Hotta–Takeuchi–Tanisaki 2008, Thm 11.2.2
  ([R. Hotta, K. Takeuchi and T. Tanisaki, D-modules, perverse sheaves, and representation theory, Birkhäuser, 2008], Thm11.2.2)
- kind: omitted hypothesis (Q2, per use; §7.3)
- Lean: `Hyp.CentreActsByCharacter ρ χ′`
- description: in print the character by which `Z(𝔤′)` acts is `χ′ = χ_λ`, the central character attached to
  `λ` (Hotta–Takeuchi–Tanisaki (9.4.9)), on the global sections of a `𝒟_λ`-module; in Lean `χ′` is a free function
  `U(𝔤′) → k`. With `χ′` free and not tied to `λ`, the input holds for any `χ′` by which the centre happens to
  act, so the wrapper is a hypothesis on the supplied data. `ρ` is bound in every use.
- justification: twisted differential operators and the Harish-Chandra homomorphism are not in the Lean datum.
- manuscript claim weakened: no.
- supplied data: `χ'`
- constrained by: [R. Hotta, K. Takeuchi and T. Tanisaki, D-modules, perverse sheaves, and representation theory, Birkhäuser, 2008], Thm11.2.2, Lemma 6.17 of [IndFunct]
- mark (per use): free in `Centre.centre_acts` (`χ′` occurs in the conclusion only applied to `evPsi ψ _ z`, not
  to a whole-domain variable, §7.3);
  the row is c*; `centre_acts` is d/c* already (D-InducedFunctionals-23); the unmapped helper `centre_acts_twist`
  carries the mark (docstring d/c*).
- status: open
- date: 2026-12-13


## D-InducedFunctionals-40

- manuscript statement: Lemma 3.13 of [IndFunct]
- kind: omitted part
- Lean: `Weights.il_of_interlacing`, `Weights.kOf`, `Weights.lOf`
- description: Lemma 3.13 (p. 46) has two assertions: (Wt), `λ_π = (μ_j − μ_{n+2−j})_j`, `λ_σ = (ν_j − ν_{n+1−j})_j`,
  and, under (Bal_ℝ), (Il). Only the second is stated in Lean (`il_of_interlacing`), and on the formulae
  `k_j = μ_j − μ_{n+2−j} + n + 3 − 2j`, `l_j = ν_j − ν_{n+1−j} + n + 2 − 2j` built into the definitions `kOf`, `lOf`.
  In print these are not definitions: `k`, `l` are the weights `μ_K` of Corollary 3.10 of [IndFunct]
 , and the formulae are (Wt) together with the coefficients of `2ρ(𝔲 ∩ 𝔰)` from
  the multiset `Δ(𝔲 ∩ 𝔰)` of the proof of that corollary; (Wt) is proved "By Lemma 3.11 of [IndFunct]" and used as "By (Wt), `k_j = …`". Lemma 3.11 has no
  Lean proof (row omitted, D-InducedFunctionals-32). By conventions §12 item 20 (since 2026-12-14) these
  printed results are untracked leaves of the row (`untracked` column: Lemma 3.11 and the results its proof
  uses, Corollary 3.10 of [IndFunct]), which is therefore d/c*. `kOf_eq`, `lOf_eq` prove that `kOf`, `lOf` are
  (Wt) plus `2ρ(𝔲 ∩ 𝔰)` in the Lean coordinates, not (Wt) itself. The hypothesis (Bal_ℝ) enters only through its
  consequence by (Br), `Hyp.BranchingInterlacing` (D-InducedFunctionals-06).
- justification: `π`, `σ`, `M_μ`, `M_ν`, relative Lie algebra cohomology and the weights `μ_K` are not in the Lean
  datum of `Weights/` (as D-InducedFunctionals-32).
- manuscript claim weakened: yes (omitted part: (Wt)).
- status: open
- confirmed: fidelity re-check of 2026-12-14
- date: 2026-12-14

## D-InducedFunctionals-41

- manuscript statement: Lemma 7.1 of [IndFunct]
- kind: omitted part
- Lean: `Weights.balanced_real_homLres` (the row's declaration), further counterparts `Weights.balanced_real`,
  `Weights.balanced_real_hom`, `Weights.balanced_cx`
- description: Lemma 7.1 (p. 83) asserts, for `μ` balanced, `Hom_{L_v}(B_v, χ_v^{-1}|_{L_v}) ≠ 0` at every
  archimedean place and every `χ`, and "more precisely" the inequalities on `k`, `l` at a real place and
  `dist(a, λ(b, 0)) = 0` at a complex place. In Lean: `balanced_real_homLres` asserts `Hom_{L′}(B°, ε|_{L′}) ≠ 0`
  at a real place, for `B°` with highest weight `(k, l)` equal to `(kOf n μ, lOf n ν)` up to the sign of the last
  coordinate (the class (iii) binders `hk`, `hlast`, D-InducedFunctionals-42); `balanced_real` asserts only the
  "more precisely" clause at a real place, `balanced_cx` only the combinatorial core of the complex place
  (`dist = 0` from an interlacing), without the headline assertion there. Not formalized: the passage from `B°`,
  `L′` to `B_v`, `L_v` (Corollary 5.8 of [IndFunct] (e) "and its proof", through Lemma 5.3 of [IndFunct]), the complex place as a non-vanishing statement, and the derivation of the interlacing
  from "`μ` balanced" by (D4) and (Br) (carried by `Hyp.BranchingInterlacing`, D-InducedFunctionals-06).
  Until 2026-12-14 the row named `balanced_real` (trust c*); re-pointed to the declaration asserting the printed
  non-vanishing (conventions §7.1, "One row per key").
- justification: `B_v`, `L_v`, the quasi-character `χ` and the complex-place data are not in the Lean datum of
  `Weights/`.
- manuscript claim weakened: yes (omitted part).
- status: open
- confirmed: fidelity re-check of 2026-12-14
- date: 2026-12-14

## D-InducedFunctionals-42

- manuscript statement: Lemma 7.1 of [IndFunct]
- kind: formalization gap
- Lean binder: `hk : ∀ i, i + 1 < n → interleave k l i = interleave (kOf n μ) (lOf n ν) i`,
  `hlast : |interleave k l (n - 1)| = |interleave (kOf n μ) (lOf n ν) (n - 1)|` of `Weights.balanced_real_homLres`
- description: the proof of Lemma 7.1 computes the highest weights of
  `B°|_{K⁰}` at a real place, `k_j = μ_j − μ_{n+2−j} + n + 3 − 2j`, `l_j = ν_j − ν_{n+1−j} + n + 2 − 2j` up to the sign
  of the last coordinate, from Proposition 2.27 of [IndFunct] (carried by `hhw`,
  `Deferred.KTypeHighestWeight`, T-InducedFunctionals-18), the coefficients of `2ρ(𝔲 ∩ 𝔰)` and the computation of the
  proof of Lemma 3.13 of [IndFunct] applied to `𝔮`. In Lean the weights `k`, `l` are free and
  the outcome of this computation is a hypothesis (as D-InducedFunctionals-21 for `nzero_real`). The printed
  results it rests on without Lean proof are recorded in the row's `untracked` column.
- justification: the weights are not computed from `μ` in Lean (D-InducedFunctionals-05).
- manuscript claim weakened: no.
- status: open (not proved because `μ`, `𝔮` and `2ρ(𝔲 ∩ 𝔰)` are not in the Lean datum)
- confirmed: fidelity re-check of 2026-12-14
- date: 2026-12-14

## D-InducedFunctionals-43

- manuscript statement: Lemma 6.5 of [IndFunct]
- kind: omitted part
- Lean: `Route2.hst_orbit_count` (the row's declaration: the first assertion), further counterparts
  `Route2.hst_open_orbit` (the second and third assertions, in the weaker form below), `Route2.places_mirabolic`
  (the product over places, `(Tr_ν)` part only), `Triple.exists_cocharacter_shape_of_not_open` (the shape of the
  cocharacter, for triples)
- description: Lemma 6.5 (p. 63) has three assertions. (1) at most `N! 2^N` orbits: `hst_orbit_count`, as printed
  (for the encoding D-InducedFunctionals-44). (2) "The open orbit is unique and has trivial stabilizer":
  `hst_open_orbit` proves that there is a point with trivial stabilizer and that every point with trivial
  stabilizer lies in its orbit, the latter for `|K| > 2` (true for `K = ℂ`); the openness of this orbit (by
  dimension, `N² = dim(Fl_N × Fl_N × ℂ^N)`) is not formalized. (3) "The stabilizer of every point not in the open
  orbit contains the cocharacter `τ(t) = 1 + (t − 1)X`, `X` a rank one idempotent of trace one, and `det τ(t) = t`":
  `hst_open_orbit` gives a group homomorphism `τ : Kˣ →* GL_N(K)` with values in `Hst`, fixing the point, with
  `det τ(t) = t`; the shape `1 + (t − 1)X` (needed for an algebraic cocharacter in (Tr_ν)) is proved for triples only
  (`Triple.exists_cocharacter_shape_of_not_open`), and its transport to `Hst` is not formalized.
- justification: Zariski topology and dimension of flag varieties are not formalized; the transport of the shape
  through the bijection of the first paragraph of the proof is not carried out.
- manuscript claim weakened: yes (omitted part: openness; the shape of `τ`).
- status: open
- confirmed: fidelity re-check of 2026-12-14
- date: 2026-12-14

## D-InducedFunctionals-44

- manuscript statement: Lemma 6.5 of [IndFunct]
- kind: encoding
- Lean: `Route2.Hst`, `Route2.InY`, `Route2.pairSmul` (`Route2/MirabolicH.lean`)
- description: `GL_n(ℂ)` acting on `Fl_N × Fl_n` is encoded as the subgroup `Hst` of `GL_N(K)` of elements fixing
  `e_N` and the hyperplane `hyp = ⟨e_1, …, e_n⟩` (`diag(GL_n, 1)`, characterized as this stabilizer, as in the first
  paragraph of the printed proof), acting on the pairs `(V_•, W′_•) ∈ Fl_N × Fl_N` with `W′_n = hyp` (`InY`); the
  isomorphism `h ↦ diag(h, 1)` from `GL_n` onto `Hst` and the identification `Fl_n ≅ Y`, `W_• ↦ W′_•`, are not
  formalized. The field is a general `K`, specialized to `ℂ` in print.
- justification: as in the printed proof, which works with `diag(GL_n, 1)` and `W′_•`; the identifications are
  elementary and not needed for the statements proved.
- manuscript claim weakened: no.
- status: open
- confirmed: fidelity re-check of 2026-12-14
- date: 2026-12-14

## D-InducedFunctionals-45

- manuscript statement: Corollary 6.23 of [IndFunct] (i), and the last clause of (ii)
- kind: omitted part
- Lean: `BC.bc_end_to_end` (`BC/EndToEnd.lean`)
- description: the conclusion is part (ii) of the corollary without its last clause: `a = κ a'` with `κ ≠ 0`, the
  zeros of `a` lie in `E`, `a` is not identically zero, and `η_s ≠ 0` for `s ∉ E`. Not in the conclusion: part (i),
  that is (BC_mod) with `φ = 𝒟⁻¹ ∘ Θ_L`, `ι = Θ_K⁻¹ ∘ 𝒟`, hence (BC_fun), (BC_weak) and `ker ρ = 0`; and "also when
  `Hom_L(B, ε) = 0`, where `η_s|_B = 0` for every `s`". The equation of (BC_mod) is
  `RhoData.rho_eq_smul`, and the equality of functionals of (BC_fun) with `φ` and `ι` is used in the proof; neither
  is asserted. The bottom layer `B` does not occur in the data of `BC/`. The printed statement is for finitely many
  archimedean places, the Lean one for the data `R₀`, `R` given.
- justification: the theorem was formulated for the functions `a`, `a'`; the bottom layer needs a datum common to
  `BC/` and `TheoremN/`.
- manuscript claim weakened: yes (omitted part: (i); the last clause of (ii)).
- status: open
- date: 2026-12-22

## D-InducedFunctionals-46

- manuscript statement: Proposition 5.9 of [IndFunct]
- kind: omitted part
- Lean: `Weights.nzero_real` (`Weights/Nzero.lean`)
- description: the Lean theorem states `η_{𝔩,0} ≠ 0` at one real place. The proposition also asserts
  `Hom_L(B, χ⁻¹|_L) ≠ 0` (a step of the Lean proof, not in its conclusion), for complex places (`Weights.nzero_cx`,
  a separate declaration), for finitely many places, and for the bottom layer of the twist of `A_𝔮(0)` by a
  character of `π₀(G)`.
- justification: one place at a time; products of places and the twist have no Lean objects.
- manuscript claim weakened: yes (omitted part: the four assertions named).
- status: open
- date: 2026-12-22

## D-InducedFunctionals-47

- manuscript statement: Theorem 6.22 of [IndFunct]
- kind: omitted part
- Lean: `BC.bc_scalar` (`BC/Comparison.lean`)
- description: the theorem asserts that there are isomorphisms `Θ_K`, `Θ_L` with `δ ∘ α₁ ∘ Θ_K = c · Θ_L ∘ ρ_geo`,
  `c ≠ 0`. In Lean the isomorphisms `ΘK`, `Θs` (`Θ_*`) are given (data binders); their existence, in the paper from
  Corollary R1R2, Theorem realization, Hard Duality and Proposition star, is not asserted. The identity is stated for
  `β = H^S(β^equi(M))` and `Θ_*`, before the base change isomorphism of Lemma 6.16 of [IndFunct] (iii) which
  turns it into the printed one, and for the data `R₀`, `R` given, not for finitely many places.
- justification: the modules `Γ(𝒳,ℳ)`, `Γ(O_H,𝒩)` are not constructed; they are objects `Vg`, `Ig` of a category.
- manuscript claim weakened: yes (omitted part: existence of `Θ_K`, `Θ_L`; several places).
- status: open
- date: 2026-12-22

## D-InducedFunctionals-48

- manuscript statement: Hypothesis (T) of Section 2.9.2 of [IndFunct] ("At each archimedean place $v$ under
  consideration the two factors of $A_\lieq(\mu)_v$ are irreducible and essentially tempered, and have non-zero
  $(\lieg,K^0)$-cohomology with coefficients in the corresponding factor of $M(\mu)^\vee$"), assumed throughout
  Section 6.8 of [IndFunct] and printed in Corollary 6.7 of [IndFunct], Corollary 6.8 of [IndFunct],
  Corollary 6.15 of [IndFunct], Proposition 6.21 of [IndFunct], Theorem 6.22 of [IndFunct],
  Corollary 6.23 of [IndFunct]
- kind: omitted hypothesis
- Lean: `Deferred.ZuckermanSingleDegree` (T-InducedFunctionals-23), `Deferred.DeltaAlphaFactorization` (-24),
  `Deferred.TranslationEquivalence` (-26), `Deferred.HomLine` (-27), `Deferred.AugGeoLine` (-29),
  `Deferred.AugPolynomial` (-30), `Deferred.EtaProportionalToLambda` (-31),
  `Deferred.GeometricImageNonvanishing` (-32)
- description: the wrappers state results of Section 6.8 of [IndFunct] on the Lean data without (T),
  which concerns `μ` and the module `A_𝔮(μ)` and has no Lean object. It is therefore not a hypothesis of
  `Route2.corC`, `Route2.corCbottom`, `BC.rhononzero`, `BC.bc_scalar`, `BC.bc_end_to_end` either; these are proved from
  their inputs, which the paper proves under (T). In `corC`, `corCbottom` (T) enters the paper's proof through (Re)
  and (An″), that is through `Deferred.MultOneOffE` (whose printed hypothesis is (Re), D-InducedFunctionals-35) and
  `Hyp.JacquetRankinSelbergFunctionals`. Not listed: `Deferred.RhoNonzeroAtZero` ("for $\mu_0$, (T) is not used") and
  `Deferred.ConcentratedIso` (no `μ`). Theorem N, Theorem NR and Proposition Nzero do not use (T).
- justification: relative Lie algebra cohomology, temperedness and `A_𝔮(μ)` are not in the Lean datum.
- manuscript claim weakened: no (the Lean theorems assume consequences of (T)).
- mark: the rows T-InducedFunctionals-27, -29, -30 have the value d/c* (until 2026-12-22 d/c); the other rows are d/c*
  already. The mark passes to the declarations using the wrappers, which are d/c* already.
- status: open (not expressible on the datum)
- date: 2026-12-22
