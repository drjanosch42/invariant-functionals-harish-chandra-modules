# DISCREPANCIES — HCMultiplicityOne ([MultOne])

Deviations of the Lean text from [MultOne] (conventions §7.3). Results of [MultOne] carried at (d) are not
listed here; they are in `DEFERRED.md`. Created 2026-12-12 (Unit 2 of the migration, conventions §4.0).

## D-HCMultiplicityOne-01

- manuscript statement: Proposition 3.1 of [MultOne], Corollary 3.2 of [MultOne], Lemma 3.3 of [MultOne],
  Proposition 6.1 of [MultOne], Theorem 6.2 of [MultOne], Theorem 6.9 of [MultOne], Theorem 8.67 of [MultOne], Corollary 8.68 of [MultOne],
  Theorem 7.11 of [MultOne], Theorem 8.81 of [MultOne]
- kind: formalization gap
- Lean binder: `hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε` (for families `∀ s`, for the
  product the same on `⨂ V_v`) of `TheoremA.multone`, `multone_le_range`, `homH_ne_zero_on_B`,
  `rank_homH_le_one`, `theoremA_algebraic_core`, `rank_homH_le_one_of_hdiff`, `prop_core_homH`,
  `theoremA_of_graded_zero`, `theoremA_of_graded_pos`, `lemma_family`, `theoremA_four`,
  `theoremA_five_algebraic`, `theoremA_five`, `TheoremAq.theoremAq_one`, `theoremAq_two`,
  `theoremAq_three`, `theoremAq_three_pos`, `theoremSp_of_parity`, `theoremSp`, `spsix_i`, `spsix_ii`,
  `GGP.theoremG`, `theoremG_of_order`, `theoremO`, `Localization.theoremG_of_geometry`,
  `Localization.theoremA_of_geometry`
- description: restriction to `V` maps `Hom_H(V^∞, ψ)` into `Hom_{𝔥,L}(V, ψ)` (the map
  (3) of [MultOne]; the differentiation of `t ↦ exp(tX)v` in `V^∞` in the proof of
  Proposition 3.1 of [MultOne]). It is a step of the text, not a
  separately stated result, and not one of the properties of the definition of `V^∞` (conventions §4.0,
  tie-break item 1 (1)); in Lean the action `σ` of `H` on `Vinf` and `ρh`, `ρL` of `(𝔥, L)` on `V` are
  unrelated, so it is a hypothesis. Same gap as D-InducedFunctionals-10.
- justification: differentiation in the Fréchet space `V^∞` and the relation between `σ` and `ρh`, `ρL`
  are not in the Lean datum.
- manuscript claim weakened: no.
- note (since 2026-12-14, Q2): (3) of [MultOne] is not a separately stated result, so no
  value changes. The differentiation step rests on the density of `V` in `V^∞` (Wallach, *Real reductive groups II*, 11.5.6,
  Theorem 11.6.7 (1)), the same density as
  `CWGlobalization.dense` of [IndFunct] (D-InducedFunctionals-09, D-InducedFunctionals-10); it is the density item on the
  author's list.
- status: open (not proved, because `σ` is not tied to `ρh`, `ρL`)
- date: 2026-12-12

## D-HCMultiplicityOne-02

- manuscript statement: Section 3 of [MultOne] (standing assumption: "and $V^\infty$ the Casselman--Wallach globalization of $V$"); likewise §6–§8 (Theorems A,
  A_𝔮, sp, G, O)
- kind: encoding
- Lean: `CWGlobalization V Vinf` ([IndFunct], `InducedFunctionals/Globalization.lean`, D-InducedFunctionals-09),
  field `dense : DenseRange j`; binder `G` of every theorem listed in D-HCMultiplicityOne-01 except
  `theoremA_five_algebraic`, `theoremA_five` (which take `T : TensorGlobalization`, D-HCMultiplicityOne-04) and of the
  statement `def` `TheoremA.AnFamily` (binder-list class `i-enc`, `matches` =
  `Section 3 of [MultOne] D-HCMultiplicityOne-02`). One structure for all of §3, §6–§8. Until 2026-12-12 the
  map `j` and the binder `hj : DenseRange j`.
- description: `V^∞` is not constructed. It is a topological vector space `Vinf` with a linear map
  `j : V → V^∞`; the property through which `Vinf` stands for the Casselman–Wallach globalization is the
  density of `V` in `V^∞`. Source of the property (recalled in Section 2.2 of [MultOne]): W. Casselman, Canad. J. Math. 41 (1989), 385–438; N. R. Wallach, *Real
  reductive groups II* (1992), 11.5.6, Theorem 11.6.7 (1); J. Bernstein, B. Krötz, Israel J. Math. 199 (2014), 45–111,
  Theorem 1.1.
- justification: conventions §4.0, tie-break item 1; `LEAN_PROJECT.md` §2 (`hj`, decided for [MultOne] in fix
  cycles r5, r6). The structure is shared with [IndFunct], which states it first; it is not duplicated.
- manuscript claim weakened: no.
- status: open (not confirmed until the print check of one of the sources (§7.2 item 7); the entry for
  `LEAN_PROJECT.md` (condition (3) of the tie-break) is to be added)
- date: 2026-12-12

## D-HCMultiplicityOne-03

- manuscript statement: Theorem 6.2 of [MultOne] (1)–(5), Corollary 6.4 of [MultOne], Theorem 6.9 of [MultOne],
  Theorem 8.67 of [MultOne], Corollary 8.68 of [MultOne], Theorem 8.81 of [MultOne]
- kind: formalization gap
- Lean binder: `hd : ∀ r, r ≠ d₀ → Module.rank ℂ (homGr … r) = 0` (resp. `r ≠ 0`), `hd0` (the bound at
  `d₀`) of `TheoremA.theoremA_of_graded_zero`, `theoremA_of_graded_pos`, `theoremA_four`,
  `theoremA_five_algebraic`, `theoremA_five`, `TheoremAq.theoremSp_of_parity`, `theoremSp`, `spsix_i`,
  `spsix_ii`, `GGP.theoremO_two`, `theoremO`; the structure `TheoremAq.AqNumbers` (`off`, `at_d₀`) of
  `theoremAq_one`, `theoremAq_two`, `theoremAq_three`, `theoremAq_three_pos`. From 2026-12-13 until the
  re-keying of the same day also `hV`, `hLB` of `TheoremA.theoremA_algebraic_core` for Theorem 6.2 of [MultOne];
  that declaration is now the principal declaration of Corollary 3.2 of [MultOne], where `hV`, `hLB` are
  printed (class (i)), and Theorem A (1), (2) is `Localization.theoremA_of_geometry`, which derives (C0),
  (C1) and the numbers from (R1), (G2), (G4)–(G7)
- description: the printed hypotheses of these theorems are (R1)–(R3), (G1)–(G7) on the datum (resp.
  on `𝒳_𝔮`, on `Sp`, Theorem O (1)); the numbers `d_r(ε)` of the Koszul homology are hypotheses of the Lean
  statements, which have no flag variety and no orbits in their data. Since 2026-12-14: the former exemption ("derived numbers, or a conclusion of the same
  theorem, are not a (d) input") is dropped. A row whose numbers are the conclusion of a separately stated result,
  or the theorem's own headline conclusion obtained from such results, does not claim more than the result
  supplying them: the supplying results are recorded as untracked [d] entries of the row. So
  Theorem 6.9 of [MultOne] (`AqNumbers`: Proposition axiomsG for the datum on `𝒳_𝔮`, part of its own conclusion) is
  d/c*; Theorem 8.81 of [MultOne] (`hd`, `hd0`: the graded numbers `d_r(ε) = δ_{r,0}`, which follow from Theorem O (1)
  by (R3); its own conclusion, obtained through Proposition axiomsG,
  Corollary openorbitreductive and Proposition openorbitterm) is d/c*; Corollary 8.68 of [MultOne] (`hd0`: the bound
  of Theorem sp for these data) is d/c*; Theorem 8.67 of [MultOne] (`hd`, `hd0`: Corollary openorbitreductive and
  Proposition axiomsG) is d/c* through T-HCMultiplicityOne-10 already. Corollary 6.4 of [MultOne] keeps a*: its
  numbers come from its own printed hypothesis (R4) in its own proof (the Hilbert series is `1` "by (R4)"), an
  ordinary class (iii) step with no separately stated source. For Theorem A (1)–(3) the route
  `Localization.theoremA_of_geometry` (principal declaration of Theorem 6.2 of [MultOne]) derives the numbers from
  (G2), (G4)–(G7) (class (i)) and the `Deferred` inputs T-HCMultiplicityOne-03, -04 (d/c*). The unmapped
  declarations listed (`theoremA_of_graded_pos`, `theoremA_four`, `theoremA_five(_algebraic)`,
  `theoremSp_of_parity`, `spsix_ii`, `GGP.theoremO_two`, `theoremAq_two`, `theoremAq_three(_pos)`) carry no value.
  In Proposition 6.1 of [MultOne] (`prop_core`, `prop_core_homH`) the same binders are the printed hypotheses
  (class (i)).
- justification: the geometry of §4–§5 is formalized only through `Localization/` (orbit data and
  weights), not as varieties.
- manuscript claim weakened: no (the conclusions are those of the theorems; the hypotheses are
  consequences of the printed ones).
- status: open (partially closed by `Localization.prop_core_of_geometry`; exemption dropped 2026-12-14)
- date: 2026-12-12

## D-HCMultiplicityOne-04

- manuscript statement: (2) of [MultOne] ("In the shape (b) we take as part of the
  datum that $V^\infty=\pi^\infty\hat\otimes\sigma^\infty$ … and likewise $V^\infty=\hat\bigotimes_vV_v^\infty$
  for finite products over places"); used in Theorem 6.2 of [MultOne] (5)
- kind: encoding
- Lean: `TheoremA.TensorGlobalization Gv` (`TheoremA/Products.lean`): the factors `Gv`, a linear
  map `j : ⨂ V_v → V^∞`, and the field `tensor` (for continuous functionals `Λ_v` on `V_v^∞` there is a
  continuous `Λ'` on `V^∞` with `Λ'(j(⨂ x_v)) = ∏ Λ_v(x_v)`); binder `T` of `theoremA_five_algebraic`,
  `theoremA_five` (binder-list class `i-enc`, `matches` = `(2) of [MultOne]
  D-HCMultiplicityOne-04`). Until 2026-12-12 the `Prop` bundle `ProductGlobalization` (fields `dense`,
  `hdiff`, `tensor`, the last with `H`-equivariance); after the first migration commit an extension of
  `CWGlobalization` with an equivariant `tensor` (L3).
- description: the completed projective tensor product is not constructed. The property through which
  `Vinf` stands for `⨂̂ V_v^∞` is the universal property of `⨂̂_π` for the continuous multilinear form
  `(w_v) ↦ ∏ Λ_v(w_v)` (part of the definition of the completed projective tensor product), restricted to
  the algebraic tensor product of the `V_v`. Density of `⨂ V_v` in `⨂̂ V_v^∞` and the `H`-equivariance of
  the extension are steps of the proof of Theorem A (5) and are not in the structure
  (D-HCMultiplicityOne-11).
- justification: conventions §4.0, tie-break item 1 (the property is part of the definition of the
  object of the datum).
- reference for the property (definition and universal property of the projective tensor product and
  its completion): A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer.
  Math. Soc. 16 (1955), Chapitre I, §1, n° 1; F. Trèves, *Topological Vector Spaces, Distributions and
  Kernels*, Academic Press (1967), Chapter 43 (Proposition 43.4, and Definition 43.5 of `E ⊗̂_π F`; the
  extension of a continuous linear form to the completion by Theorem 5.1). For finitely many factors by
  induction. Not cited in [MultOne]. Print-checked: no (locators to be confirmed in print).
- manuscript claim weakened: no.
- status: open (the entry for `LEAN_PROJECT.md` is to be added; in [MultOne] `V^∞ = ⨂̂ V_v^∞` is part of the
  datum, (2) of [MultOne])
- date: 2026-12-12
## D-HCMultiplicityOne-05

- manuscript statement: Proposition 7.10 of [MultOne], Theorem 5.5 of [MultOne],
  Lemma 5.8 of [MultOne], Lemma 5.9 of [MultOne], Proposition 8.41 of [MultOne],
  Lemma 8.29 of [MultOne], Proposition 5.6 of [MultOne], Section 8.4.5 of [MultOne],
  Lemma 8.62 of [MultOne]
- kind: omitted hypothesis; encoding (Q2 strict, since 2026-12-12; until then `encoding`)
- Lean: `Deferred.AnUnitary σ`; `Deferred.Localization B`, `SliceLocalWeights B`, `GGPOrbitConditions O`,
  `GGPOpenOrbitTerm B f wt W`, `GGPOpenOrbitWeights wt δ`, `GGPOpenOrbitSigns δ W`, `GGPKoszulEq B hfil`,
  `GGPInputNumbers ρh ρL S Fil hfil d₀`, `SpBottomCoordinates blk μ k`
- description: the inputs are stated on free data (`LocalizationData`, `OrbitInput`, the open-orbit
  coordinates `f`, `wt`, `δ`, `W`, the filtration `Fil`, the representation `σ`, the blocks and
  parameters of `Sp`), not on the varieties and representations of [MultOne], which are not in the Lean datum.
  They are hypotheses on the supplied data; the printed results are these statements only for the data
  of [MultOne]. In particular `Deferred.AnUnitary σ` is He's theorem only for `σ` the action on `π^∞ ⊗̂ σ^∞` of a
  GGP pair of `+`-interlacing unitary representations (the explicit condition "If the Harish-Chandra order
  of `(π, σ)` is a GGP order" of Proposition 7.10 of [MultOne] is not data: D-HCMultiplicityOne-30; the
  `+`-interlacing of Section 8.4.5 of [MultOne] and Proposition 8.41 of [MultOne]: D-HCMultiplicityOne-31).
- justification: the geometry and the representations are not formalized.
- manuscript claim weakened: no.
- ruling Q2 (per use, conventions §4.0 item 4; since 2026-12-12): the printed statements fix the free data, and a choice eases each
  wrapper: `SliceLocalWeights` (`localWeights = ∅`), `GGPOrbitConditions` (`ι` empty or trivial `O`), `GGPKoszulEq`
  (`B.inv`), `GGPOpenOrbitTerm` (`B.openTerm`), `GGPOpenOrbitWeights` (`wt := ggpZw δ`), `GGPOpenOrbitSigns`
  (`δ b := (W b ≤ 0)`, which satisfies it for every `W`), `Localization` (`B`, `O`, `localWeights`; also
  `stronger statement`, D-HCMultiplicityOne-09); `SpBottomCoordinates`, see D-HCMultiplicityOne-12. Free uses
  (marked): `Localization`, `SliceLocalWeights` in `prop_axiomsG`, `prop_axiomsG_G6`, `numbers_of_geometry`,
  `prop_core_of_geometry`, `theoremA_of_geometry` (added 2026-12-13), `ggpNumbers_of_geometry`,
  `theoremG_of_geometry`, and `SliceLocalWeights` in `lpweightbound_localWeights`, `mplus_localWeights`
  (since 2026-12-13) (`localWeights` is free in each:
  in `prop_axiomsG`, `prop_axiomsG_G6` it is a field of the object `B` of the conclusion, but does not occur in
  `B.inv d = B.openTerm d`, resp. the (G6) clauses);
  `GGPOrbitConditions`, `GGPKoszulEq`, `GGPOpenOrbitTerm`, `GGPOpenOrbitWeights`, `GGPOpenOrbitSigns` in
  `ggpNumbers_of_geometry`, `theoremG_of_geometry`; `GGPInputNumbers` in `cor_ggpdzero` (`ρh`, `S` are
  constrained there only by `hfil`), `theoremG`, `theoremG_of_order` (`S` does not occur in their
  conclusions, which use `hfil` only through `hfil.stable`); no bound uses. Added by the review of 2026-12-13: `GGPInputNumbers.ρL`, `.Fil`, `.d₀`, also fixed by the printed
  statement (Proposition 8.41 of [MultOne]: `V = π ⊗ σ`, the product filtration, `d₀` as in (ggpdzero)); free
  in `cor_ggpdzero` (computed), bound in `theoremG`; no value changes (`cor_ggpdzero` was d/c* already).
  `Deferred.AnUnitary σ`: `σ` is an object of every conclusion; `encoding`, no mark.
- own-object line (since 2026-12-12): as in D-InducedFunctionals-13.
- supplied data: `Deferred.Localization.B`, `Deferred.Localization.O`, `Deferred.Localization.B.localWeights`,
  `Deferred.SliceLocalWeights.B.localWeights`, `Deferred.GGPOrbitConditions.O`, `Deferred.GGPKoszulEq.B.inv`,
  `Deferred.GGPOpenOrbitTerm.B.openTerm`, `Deferred.GGPOpenOrbitWeights.wt`, `Deferred.GGPOpenOrbitSigns.δ`,
  `Deferred.GGPInputNumbers.ρh`, `Deferred.GGPInputNumbers.S`, `Deferred.GGPInputNumbers.ρL`,
  `Deferred.GGPInputNumbers.Fil`, `Deferred.GGPInputNumbers.d₀`, `Deferred.SpBottomCoordinates.blk`, `Deferred.AnUnitary.σ`
- constrained by: Proposition 7.10 of [MultOne], Theorem 5.5 of [MultOne], Lemma 5.8 of [MultOne],
  Lemma 5.9 of [MultOne], Proposition 8.41 of [MultOne], Lemma 8.29 of [MultOne],
  Proposition 5.6 of [MultOne], Section 8.4.5 of [MultOne], Lemma 8.62 of [MultOne]
- mark: no row is starred by these entries (T-04, -05, -08 d; T-01, -06, -07, -09 d/c; T-03 d/c* by D-09; T-10 d/c* by D-49).
  Marked theorems: the free uses above; all were d/c* already, `cor_ggpdzero` included.
- status: open (non-vacuity witnesses in `Localization/NonVacuity.lean`, `GGP/NonVacuity.lean`,
  `TheoremAq/NonVacuity.lean`)
- date: 2026-12-12

## D-HCMultiplicityOne-06

- manuscript statement: Corollary 7.3 of [MultOne]
- kind: formalization gap; omitted part
- Lean binder: `hX`, `hN`, `hS0`, `hNC`, `hopen` (with the free `openFin : Prop`) of
  `TheoremU.UDatum.cor_openorbitU`
- description: the orbit dimension at `y₀` (`dim 𝒳 = dim 𝔥' - dim 𝔥'_{y₀}`), `rk N = dim 𝒳_𝔤 - dim 𝒳`,
  `dim Lie S_0 = dim S_0`, `N_𝒞 = 0` at the open orbit and the characterization of an open orbit with
  finite stabilizer are steps of the printed proof, not separately stated results; the varieties `𝒳`,
  `𝒳_𝔤` and the group `S_0` are not in the Lean datum (`UDatum` is linear algebra).
- justification: no algebraic geometry of orbits in the Lean datum.
- omitted part: assertion (ii), "the orbit `H'_ℂ y₀` is open in `𝒳_𝔤` with finite stabilizer", is not
  stated on geometric objects: `openFin : Prop` is free and `hopen : openFin ↔ 𝔥'_{y₀} = ⊥` is assumed, so
  the geometric content of (ii) is assumed, not proved; only the Lie-algebra side `𝔥'_{y₀} = ⊥ ↔ …` is
  proved.
- manuscript claim weakened: yes, for (ii) (omitted part); no for the dimension identities.
- status: open
- date: 2026-12-12

## D-HCMultiplicityOne-07

- manuscript statement: Lemma 8.34 of [MultOne] (the row of `ggpfirstkind`; the step is in paragraph
  "Conclusion for the first kind" of section ggpD, and uses Theorem ggplp; until
  2026-12-13 the token was `thm:ggplp`, which is not the row the gap concerns)
- kind: formalization gap
- Lean binder: `hN : 1 ≤ Nplus` of `GGP.OrbitDatum.ggpfirstkind`
- description: `Nplus = ⟨φ, Σ wt N^{+,*}⟩` is a free integer, not computed from the weights of `N^{+,*}`,
  which are not in the Lean datum; `hN` is the step "`φ ≥ 1` on the weights of `N^{+,*}`
  (Theorem 8.32 of [MultOne]) and `N^{+,*} ≠ 0`" of the printed argument.
- justification: `N^{+,*}` is not constructed in `GGP/`.
- manuscript claim weakened: no.
- status: withdrawn (2026-12-13: Lemma 8.34 of [MultOne] is `omitted`, and
  `ggpfirstkind` is an unmapped helper, the paragraph "Conclusion for the first kind")
- reason: the binder `hN` belongs only to the unmapped helper `ggpfirstkind`; no mapped declaration has it
- status note: open (not proved: `Nplus` is still free in `ggpfirstkind`)
- date: 2026-12-12

## D-HCMultiplicityOne-08

- manuscript statement: Section 5.2 of [MultOne] (the assumption (K) and the fibre complex `𝒦_d(y₀)` at the
  open orbit); used in Section 8.4.5 of [MultOne] (paragraph "The open orbit") and Proposition 8.41 of [MultOne]
- kind: encoding
- Lean: binder `hf : span ℂ (range f) = span ℂ (range fun i : σ => X (Sum.inl i))` of
  `Localization.ggpNumbers_of_geometry`, `theoremG_of_geometry` (intended binder-list class `i-enc`, `matches` =
  `Section 5.2 of [MultOne] D-HCMultiplicityOne-08`; not admissible, since the owner's row
  Proposition 8.41 of [MultOne] lies outside that section: the binder list has `hf` class (iii) under
  D-HCMultiplicityOne-35)
- description: the open-orbit fibre complex is encoded in coordinates adapted to `im F`, in which the
  linear forms `f` defining it span the coordinate forms of the first block (paragraph "The open orbit");
  `hf` is this property of the encoding, not a result: it is part of the definition of coordinates adapted
  to `im F` (any basis of `im F` extended to a basis of the fibre), not a statement of [MultOne].
- justification: conventions §4.0, tie-break item 1.
- manuscript claim weakened: no.
- status: withdrawn (2026-12-15: the `i-enc` keying under Section 5.2 of [MultOne] is not admissible; `hf` is class (iii))
- replaced by: D-HCMultiplicityOne-35
- date: 2026-12-12

## D-HCMultiplicityOne-09

- manuscript statement: Theorem 5.5 of [MultOne], with the contraction
  clause of Theorem 5.11 of [MultOne], Lemma 5.12 of [MultOne] and the paragraph "Twists"
  ((8) of [MultOne])
- kind: stronger statement; encoding
- Lean: `Deferred.Localization B` (T-HCMultiplicityOne-03), field `iso`
- description: the wrapper is one constant composed of: Theorem localization for `n = 0` in dimensions,
  for the twisted complex `𝒦_d ⊗ ε'^{-1}` (paragraph "Twists"); (Sl_𝒞) encoded as `0 < φ_𝒞` on the
  twisted weights `(O C).W.tw`, i.e. (Sl_𝒞) composed with the contraction clause of Theorem lpweightbound /
  Lemma mplus (first sentence of their proofs), the slice `Σ` and the contraction having no Lean objects;
  (LV_𝒞) as "no element of `localWeights C` is `0`". The hypotheses (S1′) = (G1) (smoothness,
  irreducibility, finitely many orbits) and (S2) (the complexes `𝒦_d`) of the theorem are dropped, as they
  have no Lean objects. So the wrapper is stronger than the printed statement; on the data of [MultOne], where
  (G1) and (S2) hold, it is the printed statement.
- justification: Σ, the contraction, the twist, the variety and the complexes are not in the Lean datum;
  a split into separate wrappers would need stand-ins for them (generic carriers), so the wrapper stays one
  constant.
- manuscript claim weakened: no.
- mark: the row T-HCMultiplicityOne-03 has the value d/c*, and every declaration carrying the wrapper is
  marked `*` (§4.0 item 4 (2); since 2026-12-12, option (c)); since 2026-12-12 (Q1) the mark
  no longer passes to T-HCMultiplicityOne-01 through the formalized `prop_axiomsG` (T-01 is d/c): weakening the wrapper to the printed statement (option
  (a)) needs Lean objects for (S1′), (S2), Σ and the twist, and a split (option (b)) would need stand-ins
  for them (generic carriers); neither is possible on the present datum.
- status: open (until the localization is formalized)
- date: 2026-12-12

## D-HCMultiplicityOne-10

- manuscript statement: Proposition 5.16 of [MultOne] (hypotheses (G1)–(G5) of
  Section 5.6 of [MultOne]), Theorem 6.2 of [MultOne] ((1): (G1)–(G7))
- kind: omitted hypothesis (conventions §7.3; earlier `stronger statement`)
- Lean: `Localization.prop_axiomsG`, `prop_axiomsG_G6`, `numbers_of_geometry`, `prop_core_of_geometry`,
  `theoremA_of_geometry` (for Theorem 6.2 of [MultOne], whose hypotheses include (G1)–(G5); added 2026-12-13) (not `ggpNumbers_of_geometry`, `theoremG_of_geometry`: Proposition 8.41 of [MultOne] asserts
  (G1)–(G5), and these carry their `*` through `Deferred.Localization`, D-HCMultiplicityOne-09)
- description: the printed hypotheses (G1) (= (S1′)) and (G3) ((Sl_𝒞) without the contraction clause, and
  (Tr_𝒞), at every non-open orbit) are not binders: the statement `def`s `G2`, `G4`, `G5` (binders `hG2`,
  `hG4`, `hG5`) carry (G2), (G4), (G5), and `hS` the Schur-minor part of (Tr_𝒞) (until 2026-12-13 all in
  `hO : ∀ C, (O C).Hyp`); the rest of (G1), (G3) has no Lean objects and enters only through the
  `Deferred` input `Deferred.Localization`, which drops them (D-HCMultiplicityOne-09). The Lean statements
  therefore have fewer hypotheses than the printed ones.
- mark: the five declarations have the effective trust d/c* (§4.0 item 4 (3); since 2026-12-12):
  adding (G1), (G3) as hypotheses (option (a)) needs Lean objects for the variety, Σ and (Tr_𝒞), and
  splitting them off (option (b)) would need generic carriers; neither is possible on the present datum.
- justification: as for D-HCMultiplicityOne-09.
- manuscript claim weakened: no.
- status: withdrawn (since 2026-12-13: the `omitted hypothesis` mark, §4.0 item 4 (3), attaches
  only to wrapper and `Deferred` rows)
- reason: proved declaration stronger than print: the five declarations are proved from (G2), (G4), (G5), the
  gaps `hS`, `hc` (D-HCMultiplicityOne-21) and their `Deferred` inputs, whose statements are what (G1), (G3)
  give in the printed proofs; (G1) = (S1′) and the encoding of (Sl_𝒞) are recorded at the wrapper
  `Deferred.Localization` (D-HCMultiplicityOne-09, T-HCMultiplicityOne-03); (Tr_𝒞), not a hypothesis of
  Theorem 5.5 of [MultOne], enters through `hS` (D-HCMultiplicityOne-21) and the wrapper
  `Deferred.SliceLocalWeights` (T-HCMultiplicityOne-04, D-HCMultiplicityOne-28) (corrected 2026-12-13)
- status note: open (until 2026-12-13)
- date: 2026-12-12

## D-HCMultiplicityOne-11

- manuscript statement: Theorem 6.2 of [MultOne] (5), proof ("Since each $V_v$ is dense
  in $V_v^\infty$, the algebraic tensor product $V=\bigotimes_vV_v$ is dense in $\hat\bigotimes_vV_v^\infty$";
  "it is $H$-equivariant for $\psi$ on the dense subspace $\bigotimes_vV_v^\infty$, hence everywhere")
- kind: formalization gap
- Lean binder: `hdense : DenseRange T.j` of `TheoremA.theoremA_five_algebraic`, `theoremA_five`; `hequiv`
  (a continuous `Λ'` with `Λ'(j(⨂ x_v)) = ∏ Λ_v(x_v)` for `Λ_v ∈ Hom_{H_v}(V_v^∞, ψ_v)` lies in
  `Hom_H(V^∞, ψ)`) of `theoremA_five`
- description: both are steps of the printed proof of Theorem A (5), not properties of the datum
  (2) of [MultOne]; [MultOne] cites no source for the density of the algebraic tensor product
  in the completed projective tensor product. In Lean `⨂̂`, the action of `H = ∏ H_v` and its relation to the
  `σ_v` are not constructed, so the steps are hypotheses.
- justification: the completed projective tensor product is not in the Lean datum.
- manuscript claim weakened: no.
- status: open (not proved, because `Vinf` and `σ` are not built from the factors)
- date: 2026-12-12

## D-HCMultiplicityOne-12

- manuscript statement: Lemma 8.62 of [MultOne] (last sentence), with the blocks of
  Lemma 8.66 of [MultOne]; used in Theorem 8.67 of [MultOne]
- kind: omitted hypothesis (Q2, per use, since 2026-12-12; until then `encoding`, D-HCMultiplicityOne-05)
- Lean: `Deferred.SpBottomCoordinates blk μ k` (T-HCMultiplicityOne-10), binder `hk` of `TheoremAq.theoremSp`
- description: in print `blk j` is the block of the `j`-th coordinate of `μ_K`, so the block `j` has `n j`
  coordinates, and `k` are the coordinates of the bottom `K`-type. In `theoremSp` the map `blk` is constrained
  only by `hblk : Surjective blk`; the fibre sizes `n j`, expressible on the binders `n`, `blk`, are not
  imposed. With other fibres the wrapper holds for `k` that are not, up to order and sign, the coordinates of
  `μ_K`, so it is easier to satisfy than the printed statement; `k` enters the conclusion (`parityInd k e`).
- justification: the binder was not stated when the wrapper was introduced; adding the fibre
  condition is possible and is left to a later unit (the bound `invDim_eq_parityInd` does not need it).
- manuscript claim weakened: no.
- supplied data: `blk`
- constrained by: Lemma 8.62 of [MultOne]
- mark (per use): the row T-HCMultiplicityOne-10 is d/c* (D-HCMultiplicityOne-49); the use in `theoremSp` is free and marked (`theoremSp`
  is d/c* also through the class (iii) binders `hdiff`, `hd`, `hd0`).
- status: open
- date: 2026-12-12

## D-HCMultiplicityOne-13

- manuscript statement: Theorem 8.32 of [MultOne]
- kind: no witness
- reason: the only witness of `zeta_pairing` is an `example` (`Witness/GGP/NonVacuityGeometric.lean`), which cannot be registered
- Lean: `GGP.OrbitDatum.zeta_pairing`
- description: no registered non-vacuity witness (§6.3) for `zeta_pairing` (hypothesis: the package
  structure `GGP.OrbitDatum`): the joint satisfiability is exhibited only by an `example`
  (`Witness/GGP/NonVacuityGeometric.lean`, `dMix.zeta_pairing`), which is not a constant and cannot be named
  in the `witness` column; the partial witness is that `example`. Restating it as a theorem is a code change,
  left to a later unit.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-14

- manuscript statement: Theorem 5.11 of [MultOne]
- kind: no witness
- reason: no declaration of `Witness/` exhibits `SliceWeights` with `LPad`, `Omega`, `SchurId` and `CondM`
- Lean: `Localization.SliceWeights.lpweightbound`
- description: no registered non-vacuity witness (§6.3) for `lpweightbound` (hypotheses: the package
  structure `Localization.SliceWeights` and `SliceWeights.LPad`): no declaration of `Witness/` applies
  `lpweightbound` or exhibits `SliceWeights` together with `LPad`, `Omega`, `SchurId` and `CondM`; the example
  orbit of `Witness/Localization/NonVacuity.lean` (`orbitEx_lv`) uses the field `OrbitInput.Hyp.lv`, not
  `lpweightbound`. A witness is left to a later unit.
- manuscript claim weakened: no.
- status: withdrawn (witness orbitEx_lv applies lpweightbound to a non-degenerate example satisfying all hypotheses)
- status note: open
- date: 2026-12-13

## D-HCMultiplicityOne-15

- manuscript statement: Section 5.6 of [MultOne] ((An)), Proposition 7.10 of [MultOne]
- kind: encoding
- Lean: `Deferred.AnUnitary σ` (row `Proposition 7.10 of [MultOne]`)
- description: the row of Proposition 7.10 of [MultOne] (until 2026-12-16 an input row of (An) at (c)) carries `Deferred.AnUnitary σ := ∃ Λ, An σ 1 Λ`,
  that is the statement `def` `TheoremA.An` with `ψ` trivial and the functional `Λ` existentially
  quantified, not `TheoremA.An` applied to the theorem's own `Λ`; the printed (An) asserts the existence
  of `Λ`, and Proposition 7.10 of [MultOne] gives it for `ψ` trivial (since 2026-12-13: the keying is accepted).
- manuscript claim weakened: no.
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-16

- manuscript statement: Corollary 7.3 of [MultOne], Corollary 8.68 of [MultOne], Lemma 5.13 of [MultOne], Lemma 8.9 of [MultOne], Lemma 8.7 of [MultOne], Lemma 8.8 of [MultOne], Lemma 8.4 of [MultOne], Lemma 8.3 of [MultOne], Lemma 8.5 of [MultOne], Lemma 8.66 of [MultOne], Lemma 8.61 of [MultOne], Lemma 8.63 of [MultOne], Proposition 8.27 of [MultOne], Theorem 6.9 of [MultOne], Theorem 7.1 of [MultOne], Theorem 8.10 of [MultOne], Theorem 8.6 of [MultOne], Theorem 8.67 of [MultOne]
- kind: formalization gap
- lean binder: `hg` of `RS.RgI_mem_BL`; `hx`, `hy`, `hyx`, `hε`, `hX`, `horth`, `hS` of `RS.compression_zero`; `hε`, `hadj`, `hcomp`, `hins`, `hS`, `hY`, `hup` of `RS.killB_up`; `hu`, `hiso` of `RS.line_normal`; `hℓ0`, `hL` of `RS.peel_exists`; `hn` of `RS.rslp`; `hu0`, `hfirst`, `hψ`, `hdec` of `RS.rsnegative`; `hE`, `hiso` of `RS.rsorbits`; `hf`, `h0`, `ha` of `RSComplex.lpmonotone_poly`; `hnon`, `hf`, `h0` of `RSComplex.prop_rscomplexlocal_ii`; `hn` of `TheoremAq.character_trivial_iff`; `hg` of `TheoremAq.sg_isSp`; `hB`, `hdet`, `hcompat`, `hσ`, `he` of `TheoremAq.spsigma`; `hfil`, `hξ` of `TheoremAq.spsix_i`; `hfil`, `hn` of `TheoremAq.theoremAq_one`; `hfil`, `hn`, `hblk` of `TheoremAq.theoremSp`; `#3`, `#7` of `TheoremU.UDatum.cor_openorbitU`; `#3` of `TheoremU.UDatum.thmU_one`; fields: `at_d₀`, `off` of `TheoremAq.AqNumbers`; `B_nondeg`, `B_symm`, `bπ_θ`, `bσ_le`, `bσ_θ`, `h_nondeg`, `h_θ`, `pr_B`, `pr_id`, `pr_mem`, `uπ_mem`, `uσ_mem`, `θ_inv`, `θ_invol` of `TheoremU.UDatum`
- description: binders and structure fields not yet matched against the printed statements and their
  standing assumptions; classified (iii) by the conservative reading of the ruling of 2026-12-13 (when
  unsure between classes, the class giving the worse trust), pending the statement-fidelity review (§7.2),
  which reclassifies each entry (class (i) with its source line, (i-enc), or a gap of its own).
  The rows and binders of `Localization/` and `TheoremA/` (except `ggpNumbers_of_geometry`) were reclassified
  on 2026-12-13 and removed from this entry: they are class (i), `conclusion`, or
  class (iii) under D-HCMultiplicityOne-17 (withdrawn since) to D-HCMultiplicityOne-23.
  The rows, binders and fields of `GGP/`, `OGGP/`, the GGP wrappers and `Localization.ggpNumbers_of_geometry`
  were reclassified on 2026-12-13 and removed from this entry: they are class (i)
  (standing ranges of sections glblock and ggpD, or the owner's statement), `conclusion`, or class (iii)
  under D-HCMultiplicityOne-18 (`hfil`, `FiniteDimensional (Fil 0)`), D-HCMultiplicityOne-32 (fields of
  `GGP.HCOrder`), D-HCMultiplicityOne-33, D-HCMultiplicityOne-34, D-HCMultiplicityOne-35.
  The remaining rows, binders and fields (`RS/`, `RSComplex/`, `TheoremAq/`, `TheoremU/`) were reclassified on
  2026-12-14: they are class (i) (the owner's statement, or the standing range of
  section ggpsetting), or class (iii) under D-HCMultiplicityOne-01, -03, -06, -18 and D-HCMultiplicityOne-39 to
  D-HCMultiplicityOne-45; the binders of `RS.RgI_mem_BL`, `RS.compression_zero`, `RS.killB_up` and
  `RS.peel_exists` were removed with their rows (now `omitted`).
- justification: no per-binder comparison with the manuscript had been made.
- manuscript claim weakened: no.
- status: withdrawn (reclassified 2026-12-14)
- reason: every binder and field listed was compared with the printed statements and reclassified (see the description); no binder and no row names this entry
- status note: a catch-all, open from 2026-12-13 until the reclassification of 2026-12-14
- note (2026-12-22): `hE`, `hiso` of `RS.rsorbits` say that `E` is a point of `Q(𝖵)`, and `hn` of `RS.rslp` is the
  printed "Let $n\geq1$"; both are class (i).
- date: 2026-12-13

## D-HCMultiplicityOne-17

- manuscript statement: Corollary 3.2 of [MultOne]
- kind: formalization gap; omitted part
- Lean binder: `hne : homHL ρh dψ ρL ε ≠ ⊥` of `TheoremA.resB_bijective_of_ne_bot`
- description: the printed hypotheses (a) and (b) of Proposition 3.1 of [MultOne] are replaced by
  `Hom_{𝔥,L}(V, ψ) ≠ 0`, which the printed proof obtains from (b) by density and the differentiation step
  ("As `Λ|_V ≠ 0` spans the middle space"); it is a step of the proof, not a separately stated result.
  Omitted part: the first map `Hom_H(V^∞, ψ) → Hom_{𝔥,L}(V, ψ)` and `Λ|_B ≠ 0` are not in the conclusion
  of `resB_bijective_of_ne_bot`; they are in `theoremA_algebraic_core`, whose hypotheses are those of the
  corollary (`hV`, `hLB`, (An)), with `hdiff` (D-HCMultiplicityOne-01) (proposed statement change: key the corollary to that declaration).
- justification: `resB_bijective_of_ne_bot` is the linear algebra of the second map, without `V^∞`.
- manuscript claim weakened: yes, for the first map and `Λ|_B ≠ 0` (omitted part); no otherwise.
- status: withdrawn (statement change of 2026-12-13:
  Corollary 3.2 of [MultOne] is keyed to `TheoremA.theoremA_algebraic_core`, whose hypotheses `hV`, `hLB`,
  `hAn` are the printed ones and whose conclusion contains both maps and `Λ|_B ≠ 0`)
- reason: `resB_bijective_of_ne_bot` is no longer a mapped declaration; the binder `hne` and the omitted part concern only that unmapped helper, and the new principal declaration has neither
- status note: open (not proved: `hne` needs (b), density and `hdiff`, which the declaration does not have)
- date: 2026-12-13

## D-HCMultiplicityOne-18

- manuscript statement: Proposition 6.1 of [MultOne], Corollary 6.4 of [MultOne], (G7) in Section 5.5 of [MultOne],
  (R1) in Section 5.6 of [MultOne], Theorem 6.2 of [MultOne], Theorem 7.11 of [MultOne], Theorem 8.81 of [MultOne],
  Corollary 8.42 of [MultOne], Proposition 8.41 of [MultOne], Theorem 6.9 of [MultOne], Theorem 8.67 of [MultOne],
  Corollary 8.68 of [MultOne] (and the wrappers of Proposition ggpinput and
  Lemma ggpkoszul, T-HCMultiplicityOne-01, -06, whose binders `hfil` are listed below; their keys are not
  tokens here, as a gap token on a `Deferred` row would declare its printed proof incomplete)
- kind: formalization gap
- Lean binder: `hfil : GradedFiltration ρh ρL S Fil` of `TheoremA.prop_core`,
  `TheoremA.theoremA_of_graded_zero` and of the statement `def` `Localization.G7`; `#21 :
  FiniteDimensional ℂ (Fil 0)` of `TheoremA.theoremA_of_graded_zero`; field `filtration` of the statement
  `def` `TheoremA.Realization` (row (R1) in Section 5.6 of [MultOne], added 2026-12-13), and its field
  `bottom`; `hR :
  Realization ρh ρL S Fil B` of `Localization.theoremA_of_geometry` (Theorem A (1), (2)); since 2026-12-13
  `hfil` and the instance `FiniteDimensional ℂ (Fil 0)` (`#15`,
  `#16`, `#9`) of `GGP.theoremG`, `GGP.theoremO`, `GGP.cor_ggpdzero`, `hfil` of
  `Localization.ggpNumbers_of_geometry`, and `hfil` of `Deferred.GGPInputNumbers`, `Deferred.GGPKoszulEq`;
  since 2026-12-14 `hfil` of `TheoremAq.theoremAq_one`,
  `TheoremAq.theoremSp`, `TheoremAq.spsix_i`
- description: the printed hypothesis is (R1) (Section 5.6 of [MultOne], "Hodge realization"). The
  binder `hfil` is the filtration with (F1)–(F3), which the paragraph after
  Lemma 4.2 of [MultOne] derives from (R1); `Fil 0` stands
  for `B`, and `Fil_0 V = B` (with `B` finite-dimensional by the datum) also comes from (R1). The
  derivation is running text, not a separately stated result, and (R1) has no statement `def` (the
  isomorphism `gr V ≅ Γ(𝒴, pr^*𝓛)` has no Lean objects). The Lean hypothesis is weaker than (R1).
  In (G7) the filtration of (R1) is presupposed; `hfil` is needed there to form `d_r(ε)`.
  Since 2026-12-13 (R1) has the statement `def` `TheoremA.Realization`: its fields are the filtration with (F1)–(F3) (`filtration`, the
  derived form above, so class (iii) here) and `Fil_0 V = B` (`bottom`, printed as `Fil_0 = B ⊗ χ_V^{-1}`;
  listed under this entry as well, since the printed clause has no `χ_V` in Lean and a class (i) source in
  the section key `#R1` would need a confirmed standing range); the character `χ_V`, `K`-stability, the step for all of `𝔰` and `gr V ≅ Γ(𝒴, pr^*𝓛)` are not
  expressed, so its body is weaker than the display, and a binder in which it occurs is class (iii) under
  this entry (not `i-enc`).
  The binders `hfil` of the rows of Theorems A_𝔮, sp, G, O and of the GGP wrappers are of the same kind;
  they are classified in the reviews of those rows. Theorems G and O, Corollary ggpdzero (through
  Proposition ggpinput) and Proposition ggpinput assume (R1) through Theorem A, resp. the data of Lemma
  ggpkoszul, whose (R1) is a conclusion (as in D-HCMultiplicityOne-03); in the Lean statements of the GGP
  rows and wrappers the filtration is supplied with (F1)–(F3) and `Fil 0` finite-dimensional, as above, so
  these binders are class (iii) under this entry (2026-12-13; the binders
  of Theorems A_𝔮 and sp are not covered by this entry). In Theorem A_𝔮 and Theorem sp (and Corollary
  spsix through Theorem sp) (R1) is a printed hypothesis, resp. a conclusion of Lemma sprealization, and the
  Lean statements supply the filtration with (F1)–(F3) as above; these binders are class (iii) under this entry
  (2026-12-14).
  Since 2026-12-14: where (R1) is the conclusion of a separately stated lemma, the binder carries that
  lemma, recorded as an untracked [d] entry of the row: Lemma sprealization for Corollary 8.68 of [MultOne], Lemma
  oggprealization for Theorem 8.81 of [MultOne] (both rows d/c*); the class (iii) entry stays for the derived form of
  the filtration.
- justification: the realization (R1) is not formalized.
- manuscript claim weakened: no.
- status: open (not proved, because (R1) cannot be stated on the Lean data)
- date: 2026-12-13

## D-HCMultiplicityOne-19

- manuscript statement: (An$'$) in Section 5.6 of [MultOne]
- kind: formalization gap
- Lean binder: `hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B` of the statement `def` `TheoremA.AnFamily`
- description: `B` is `L`-stable because it is the `K`-stable bottom layer of the datum
  (Section 2.1 of [MultOne]); `hB` is needed to form `Hom_L(B, ε)`. The
  section of (An′), Section 5.6 of [MultOne], has no assuming clause for `B`, and a registered
  standing-assumption range of Section 2.1 of [MultOne] does not support a binder of a statement outside
  that section (conventions §6.1 item 3). The binder is therefore not class (i); it is kept at class (iii)
  by the conservative reading, although it says what the datum assumes.
- justification: no standing-assumption range valid for the whole paper exists in the register.
- manuscript claim weakened: no.
- status: open (until a paper-wide range for the datum is admitted, or `AnFamily` takes `B` as part of a
  datum structure)
- date: 2026-12-13

## D-HCMultiplicityOne-20

- manuscript statement: Theorem 5.11 of [MultOne], Lemma 5.12 of [MultOne], Proposition 5.16 of [MultOne]
- kind: formalization gap
- Lean binder: carriers (conventions §4.0 item 4, interim rule for a data-encoding gap): `hA :
  (O C).W.SchurMinor` of `Localization.lpweightbound_localWeights`, `Localization.mplus_localWeights` (the
  principal declarations since 2026-12-13; before, `hA : D.SchurMinor` of the helpers
  `Localization.SliceWeights.lpweightbound`, `mplus`), and `hS : ∀ C,
  (O C).W.SchurMinor` of `Localization.prop_axiomsG` (class (iii), since 2026-12-13): through them the proofs use the weight identity
  `SchurId`, stated in terms of `κ'`, `ω'`, as the identity of Lemma 5.8 of [MultOne] for the weights of
  `Z_y^*`, `R_y`. The gap itself is the data encoding of `Localization.SliceWeights` (fields `κ'`, `ω'`), a
  printed fact built into a datum. (Earlier: no carrier; before, the removed binders
  `hS : SchurId D` of `lpweightbound`, `mplus`.) The properties of the minor stay under
  D-HCMultiplicityOne-21 through the fields `schur_hom`, `schur_inv` of `SchurMinor`.
- description: `SliceWeights` has one field `κ'` for the weights `κ_b`, `b ∈ J'`, of the columns `J'` and for the
  weights of `Z_y^*`, and one field `ω'` for the weights `ω_s`, `s ∈ I'`, and those of `R_y`; their equality is
  Lemma 5.8 of [MultOne] (ii), used in the proofs of Theorem 5.11 of [MultOne] and
  Lemma 5.12 of [MultOne], and is built into the encoding (no Lean objects for `Z_y`, `R_y`). The same
  encoding underlies `OrbitInput` in Proposition 5.16 of [MultOne]. Until 2026-12-13 the entry also covered
  the weight identity of Lemma 5.8 of [MultOne] (i), assumed as the raw binder `hS`; since the
  statement change of 2026-12-13 `SliceWeights`
  carries the minor `A_{I₀J₀}` and the identity is derived (`SliceWeights.SchurMinor.schurId`, from
  `schur_weight_identity`) from the properties `SchurMinor` of the minor, which are under
  D-HCMultiplicityOne-21.
- justification: the slice, `F → N_y`, `Z_y` and `R_y` are not in the Lean datum.
- manuscript claim weakened: no.
- status: open (part (ii) not provable on the present datum; part (i) derived since 2026-12-13)
- date: 2026-12-13

## D-HCMultiplicityOne-21

- manuscript statement: Lemma 5.8 of [MultOne], Theorem 5.11 of [MultOne], Lemma 5.12 of [MultOne],
  Proposition 5.16 of [MultOne], Theorem 6.2 of [MultOne]
- kind: formalization gap
- Lean binder: `hA` of `Localization.schur_weight_identity`; the fields `schur_hom`, `schur_inv` of the
  statement structure `Localization.SliceWeights.SchurMinor` (until 2026-12-13 fields of
  `Localization.OrbitInput.Hyp`), reached through `hA` of `Localization.lpweightbound_localWeights`,
  `mplus_localWeights` (until 2026-12-13 of the helpers `SliceWeights.lpweightbound`, `mplus`) and
  `hS : ∀ C, (O C).W.SchurMinor` of
  `Localization.prop_axiomsG` (these binders are listed as carriers of D-HCMultiplicityOne-20 since
  2026-12-13); `hc : ∀ C, 1 ≤ (O C).W.c` of `Localization.prop_axiomsG` (until 2026-12-13 the fields
  `schur`, `nonopen` of the removed structure `OrbitInput.Hyp`, binder `hO`); `hS`, `hc` of
  `Localization.theoremA_of_geometry`
- description: the homogeneity of `A_{ab}` of weight `ω_a - κ_b` is stated in the set-up of
  Section 5.3 of [MultOne] as a consequence of (Tr_𝒞) and the
  choice of weight bases, not as an assumption or a stated result (`hA`, `schur_hom`). `schur_inv` is the
  choice of `I₀`, `J₀` with `A_{I₀J₀}(0)` invertible, which Lemma 5.8 of [MultOne] makes in its
  statement and which exists by the rank of `A(0)`; in Theorem 5.11 of [MultOne],
  Lemma 5.12 of [MultOne] and Proposition 5.16 of [MultOne] it is not a hypothesis (the proofs of the first
  two cite Lemma schur (i)).
  `nonopen` (`c ≥ 1`) is the step "`c ≥ 1` as `𝒞` is not open" of the proof of
  Theorem 5.11 of [MultOne]. None is a hypothesis of the printed statements or a separately stated
  result.
- justification: the slice, the trivializations of (Tr_𝒞) and the map `F → N_y` are not in the Lean datum.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-22

- manuscript statement: Lemma 5.8 of [MultOne]
- kind: omitted part
- Lean: `Localization.schur_weight_identity`
- description: only the weight identity of (i) is formalized. "`det A_{I₀J₀}` is a non-zero constant" is
  not; (ii) is built into the encoding of `SliceWeights` (D-HCMultiplicityOne-20); (iii) is part of the
  `Deferred` wrapper `SliceLocalWeights` (T-HCMultiplicityOne-04). The hypothesis that `φ` is positive on
  the weights of `N_𝒞^*` is used only for the omitted constancy and is not a binder (the wrapper
  `SliceLocalWeights` drops it, D-HCMultiplicityOne-28).
- manuscript claim weakened: yes (omitted part).
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-23

- manuscript statement: Proposition 5.16 of [MultOne]
- kind: formalization gap
- Lean binder: until 2026-12-13 `hO : ∀ C, (O C).Hyp` of `Localization.prop_axiomsG`, fields `G2`, `G4`, `G5`
  of `Localization.OrbitInput.Hyp` (structure removed); now none
- description: (G2), (G4), (G5) are named hypotheses printed in Proposition 5.16 of [MultOne] ("Assume
  (G1)–(G5)"). They are stated inline, as fields of the package structure `OrbitInput.Hyp`, together with
  the steps of D-HCMultiplicityOne-21, not by statement `def`s with rows of their own (keys
  `Section 5.5 of [MultOne]#G2`, `#G4`, `#G5` of `LEAN_PROJECT.md`), as conventions §4.0 requires for a named
  hypothesis of class (i). The content of the fields agrees with the displays at every non-open orbit
  (`G2` is (Ω) for `O.W`, `G4` (LP′)(a)–(d) for `O.φ`, `G5` (M) or (M⁺) for the twisted fibre weight).
- justification: written before the statement-`def` rule of conventions §4.0 (2026-12-12).
- manuscript claim weakened: no.
- status: closed (statement change of 2026-12-13: the
  statement `def`s `Localization.G2`, `G4`, `G5`, rows `Section 5.5 of [MultOne]#G2`, `#G4`, `#G5`, occur in the class
  (i) binders `hG2`, `hG4`, `hG5` of `prop_axiomsG`; the steps are the separate binders `hS`, `hc`,
  D-HCMultiplicityOne-21)
- status note: open (until the statement `def`s exist)
- date: 2026-12-13

## D-HCMultiplicityOne-24

- manuscript statement: Lemma 4.1 of [MultOne]
- kind: weaker conclusion; omitted part
- Lean: `TheoremA.rank_Aspace_le`
- description: the declaration proves one step of (i) in dual, additive form: `dim A_r ≤ dim A_{r+1} +
  d_r(ε)` for `A_r = {φ ∈ Hom_{𝔥,L}(V, ψ) : φ|_{Fil_{r-1}V} = 0}`, i.e. `dim (Q/Q_{r-1})^* ≤ dim
  (Q/Q_r)^* + d_r(ε)`, which is weaker than `dim Q_r/Q_{r-1} ≤ d_r(ε)` when `Q/Q_r` is
  infinite-dimensional. The sum bound of (i), its part on `Hom_H(V^∞, ψ)`, and (ii)–(iv) are not stated as
  such; their consequences under the hypotheses of Proposition 6.1 of [MultOne] are `TheoremA.core_chain`,
  `prop_core`, `prop_core_homH`, and (iii) under `V = τ + W_ψ(V)` is `finrank_homHL_le`, `resB_injective`.
- manuscript claim weakened: yes (weaker conclusion, omitted part).
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-25

- manuscript statement: Lemma 2.1 of [MultOne]
- kind: omitted part
- Lean: `TheoremA.localglobal_sup`
- description: only the assertion "In particular, if `V_v = B_v + W_{ψ_v}(V_v)` for every `v`, then `V = B +
  W_ψ(V)`" is formalized. The identity `V/W_ψ(V) = ⨂_v V_v/W_{ψ_v}(V_v)` is not (the tensor product does not
  commute with quotients in Mathlib).
- manuscript claim weakened: yes (omitted part).
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-26

- manuscript statement: Theorem 5.11 of [MultOne], Lemma 5.12 of [MultOne]
- kind: omitted part
- Lean: `Localization.lpweightbound_localWeights`, `Localization.mplus_localWeights` (since 2026-12-13;
  until then `Localization.SliceWeights.lpweightbound`, `mplus`, now unmapped helpers)
- description: since 2026-12-13 the conclusions are stated for the `T_𝒞`-weights `X.localWeights C` of
  `Λ^a 𝔲_𝒞^* ⊗ ℍ^p_y(Σ, 𝒦_d|_Σ)`, through the `Deferred` input `SliceLocalWeights`
  (T-HCMultiplicityOne-04: Lemma 5.8 of [MultOne] (iii), Lemma 5.9 of [MultOne]), including
  (LV_𝒞) (until then they were stated for the displayed weights `SliceWeights.displayed` only). Still not
  stated: the contraction clause ("`φ` contracts `Σ` to `y`") and (Sl_𝒞) of the conclusions; and in
  Theorem 5.11 of [MultOne] the last step `-(c + r_𝒞) ≤ -1` and (LV_𝒞) are stated under `c ≥ 1`
  (true at a non-open orbit, which the Lean data do not express). The contraction clause and (Sl_𝒞) are not stated (they enter
  `Deferred.Localization`, D-HCMultiplicityOne-09). The printed hypotheses (Sl_𝒞) without the contraction
  clause and (Tr_𝒞) concern `Σ` and are not used for the weights; they are not binders.
- manuscript claim weakened: yes (omitted part).
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-27

- manuscript statement: (LP$'$) in Definition 5.10 of [MultOne]
- kind: encoding; omitted part
- Lean: `Localization.SliceWeights.LPad`
- description: the statement `def` `LPad` is (LP′)(a)–(d); condition (M) of the definition is the
  separate statement `def` `SliceWeights.CondM` (row `Definition 5.10 of [MultOne]#M`). The weights of `Z_y` enter (b)
  as the negatives of the field `κ'` and those of `R_y` enter (c) as the field `ω'` (encoding of
  D-HCMultiplicityOne-20).
- manuscript claim weakened: no.
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-28

- manuscript statement: Lemma 5.8 of [MultOne] ("Let $\varphi\in X_*(T_{\mathcal C})$
  be positive on the weights of $N_{\mathcal C}^*$"), through (iii) used in Lemma 5.9 of [MultOne];
  the standing assumption of Section 5.3 of [MultOne] ("At a non-open
  orbit $\mathcal C$ in the situation (K) we assume (Sl$_{\mathcal C}$) without the contraction clause, and
  (Tr$_{\mathcal C}$) …", registered as a standing assumption), under which both lemmas are stated
- kind: omitted hypothesis
- Lean: `Deferred.SliceLocalWeights` (T-HCMultiplicityOne-04)
- description: the wrapper states `B.localWeights C ⊆ (O C).W.displayed` at every orbit, outright on the Lean
  data. The printed hypothesis of Lemma schur that `φ` is positive on the weights of `N_𝒞^*` (needed for (i),
  hence for the quasi-isomorphism of (iii)) is not a hypothesis of the wrapper; `φ` and the weights of
  `N_𝒞^*` have no Lean objects in `SliceLocalWeights`. Nor are the standing assumptions in force at both
  lemmas (since 2026-12-13: standing assumptions count as printed hypotheses): the situation
  (K), (Sl_𝒞) without the contraction clause and (Tr_𝒞) at the non-open orbits concern `Σ`, `Φ`, `𝓛` and
  the trivializations, which have no Lean objects (since 2026-12-13). The standing
  assumption of §5.1 on `G_0` is D-HCMultiplicityOne-29.
- justification: the slice, `N_𝒞` and the coordinates `t_l` are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the row T-HCMultiplicityOne-04 has the value d* (§4.0 item 4 (3)); the mark passes to the declarations
  using the wrapper (`prop_axiomsG`, `prop_axiomsG_G6`, `numbers_of_geometry`, `prop_core_of_geometry`,
  `theoremA_of_geometry`, `ggpNumbers_of_geometry`, `theoremG_of_geometry`, `lpweightbound_localWeights`,
  `mplus_localWeights`), all of which are already marked.
- status: open (until the slice and the Koszul reduction are formalized)
- date: 2026-12-13

## D-HCMultiplicityOne-29

- manuscript statement: the standing assumption of Section 5 of [MultOne] (
  "Throughout, varieties are over $\CC$ and $G_0$ is a reductive linear algebraic group, not necessarily connected.
  By a $G_0$-module we mean a rational one", registered as a standing assumption), in force at
  Theorem 5.5 of [MultOne], Proposition 5.6 of [MultOne], Lemma 5.8 of [MultOne],
  Lemma 5.9 of [MultOne]
- kind: omitted hypothesis
- Lean: `Deferred.Localization` (T-HCMultiplicityOne-03), `Deferred.GGPOpenOrbitTerm` (T-HCMultiplicityOne-07),
  `Deferred.SliceLocalWeights` (T-HCMultiplicityOne-04)
- description: since 2026-12-13 the standing assumptions in force at a printed
  statement count as its printed hypotheses. The three wrappers state their content outright on the Lean data;
  `G_0`, its reductivity and the rationality of its modules have no Lean objects in them, so the standing
  assumption is dropped. (`GGPOpenOrbitTerm` also does not carry the situation (K) of the statement of
  Proposition 5.6 of [MultOne]; its data are free, D-HCMultiplicityOne-05.)
- justification: the group `G_0`, the variety and its rational modules are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the rows T-HCMultiplicityOne-03 (d/c*, also D-HCMultiplicityOne-09), T-HCMultiplicityOne-04 (d*, also
  D-HCMultiplicityOne-28) and T-HCMultiplicityOne-07 (d/c → d/c*) are starred (§4.0 item 4 (3)); the mark passes
  to the declarations using them (`ggpNumbers_of_geometry`, `theoremG_of_geometry` for T-07), which are already
  marked.
- status: open (until the localization is formalized)
- date: 2026-12-13

## D-HCMultiplicityOne-30

- manuscript statement: Proposition 7.10 of [MultOne] ("If the Harish-Chandra order of
  $(\pi,\sigma)$ is a GGP order, then (An) holds")
- kind: omitted hypothesis
- Lean: `Deferred.AnUnitary` (row `Proposition 7.10 of [MultOne]`)
- description: the wrapper asserts `∃ Λ, An σ 1 Λ` for the supplied `σ`. The printed conditional "If the
  Harish-Chandra order of `(π, σ)` is a GGP order" is a hypothesis on the discrete series `π`, `σ` of `G′`,
  `H′` (arbitrary under the standing clause of the subsection), which have no
  Lean objects. It would be needed even if `σ` were tied to the action on `π^∞ ⊗̂ σ^∞`, so it is not covered
  by the entry D-HCMultiplicityOne-05 on the free data.
- justification: the representations and their Harish-Chandra order are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the row has the value d/c* (until 2026-12-16 c*, until 2026-12-13 c, §4.0 item 4 (3)); the mark passes to the declarations
  using the input, which are already marked.
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-31

- manuscript statement: the standing clause of Section 8.4.5 of [MultOne] ("In this
  subsection $\pi$ and $\sigma$ are discrete series representations of $\U(p+1,q)$ and $\U(p,q)$ whose
  Harish-Chandra order $\mathfrak O$ is a GGP order with $+$-interlacing", registered as a
  standing assumption); the clause "whose Harish-Chandra order is a GGP order with $+$-interlacing" of
  Proposition 8.41 of [MultOne]
- kind: omitted hypothesis
- Lean: `Deferred.GGPOpenOrbitWeights` (T-HCMultiplicityOne-08), `Deferred.GGPOpenOrbitSigns`
  (T-HCMultiplicityOne-09), `Deferred.GGPOrbitConditions` (T-HCMultiplicityOne-05), `Deferred.GGPInputNumbers`
  (T-HCMultiplicityOne-01, added 2026-12-13: its statement
  `d_r(1) = δ_{r,d₀}` is the conclusion of Proposition 8.41 of [MultOne] without the order condition)
- description: the three wrappers state their content outright on the Lean data (`wt ∘ inr = ggpZw δ`;
  the signs of `W` against `δ`; (G2), the Schur minors, (G4), (G5) and `c ≥ 1` at every orbit). The
  `+`-interlacing of the Harish-Chandra order of `π`, `σ`, standing in Section 8.4.5 of [MultOne] (since 2026-12-13) and stated in Proposition 8.41 of [MultOne], is used through Lemmas ggpcomb and
  ggpkindb; `π`, `σ` have no Lean objects in the wrappers, so the condition is dropped. It would be needed
  even if the free data of D-HCMultiplicityOne-05 were tied to the printed objects.
- justification: the representations and their Harish-Chandra order are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the rows T-HCMultiplicityOne-08 (d → d*), T-HCMultiplicityOne-09 (d/c → d/c*) and
  T-HCMultiplicityOne-05 (d → d*) are starred, T-HCMultiplicityOne-01 was starred already (d/c*); since
  fixes B5, B6 (untracked "Parameters" leaf, Vogan–Zuckerman [c])
  T-HCMultiplicityOne-05 and T-HCMultiplicityOne-08 are d/c*; the mark passes to `GGPInputNumbers`,
  `ggpNumbers_of_geometry`, `theoremG_of_geometry`, which are already marked.
- status: open
- date: 2026-12-13


## D-HCMultiplicityOne-32

- manuscript statement: Lemma 8.33 of [MultOne], Lemma 8.40 of [MultOne], Lemma 8.35 of [MultOne],
  Lemma 8.39 of [MultOne], Lemma 8.38 of [MultOne], Lemma 8.34 of [MultOne],
  Lemma 7.9 of [MultOne], Corollary 8.42 of [MultOne] (the Harish-Chandra order `𝔒` of `(π, σ)`,
  defined in paragraph "Harish-Chandra parameters" of section unitary)
- kind: formalization gap
- Lean binder: fields `anti`, `coset`, `nvp`, `nvm`, `nwp`, `nwm` of `GGP.HCOrder`
- description: `HCOrder p q` is a marked word with rational values, strictly decreasing (`anti`), in the
  cosets `ℤ + n/2` for the marks `v`, `ℤ + (n-1)/2` for the marks `w` (`coset`), with `p+1`, `q`, `p`, `q`
  marks `v⁺`, `v⁻`, `w⁺`, `w⁻` (`nvp` … `nwm`). The printed object is the Harish-Chandra order of a pair of
  discrete series `π`, `σ` of `U(p+1,q)`, `U(p,q)`; the fields are the properties of its entries that the
  paragraph "Harish-Chandra parameters" recalls (a recalled parametrization, not an assumption of the
  section, so not class (i) through a standing range, conventions §7.2 item 8), and the representations
  have no Lean objects. That every such word is the Harish-Chandra order of a pair of discrete series is not
  stated in [MultOne] either. The fields are an encoding of the definition of `𝔒` rather than a gap in substance;
  the admissible class would be `i-enc` with a print-checked (b) source for the parametrization and an entry
  in `LEAN_PROJECT.md`.
  Since 2026-12-14: tie-break item 1 is
  not met (the clause "Let π and σ be discrete series representations", Section 7.5 of [MultOne], is not registered; no `i-enc`
  entry, no `LEAN_PROJECT.md` listing, no print-checked (b) source in [MultOne]'s bibliography), so by tie-break item 2
  `anti`, `coset` are an input at the level of the recalled external result, a cited `b` leaf. It is recorded as
  an untracked [b] entry (`Knapp 1986 (Theorem 9.20, p. 310; Theorem 12.21, p. 454; §XII.8, pp. 469–470) [b]`;
  author list; located 2026-12-15 on the 2001 printing; Theorems 9.20 and 12.21 are stated for semisimple groups, the
  compact centre of U(r,s) is covered by §XII.8) of every row whose statement
  carries `HCOrder`: lem:ggpcomb, lem:hedictionary, lem:ggpmonotone, lem:ggpbracket, lem:ggpexchange (b*),
  lem:ggpkindb (d/b*), cor:ggpdzero (d/c*, unchanged). The counts `nvp`…`nwm` are definitional (block sizes).
  Possible later upgrade: the encoding route (`i-enc`, tie-break item 1) once a print-checked source is available
  (author's list: Harish-Chandra's papers on the discrete series, or A. W. Knapp, *Representation Theory of
  Semisimple Groups*), with the clause of Section 7.5 of [MultOne] registered and a `LEAN_PROJECT.md` entry; the rows then return to a*
  (lem:ggpkindb to d*), as for [IndFunct] `CWGlobalization.dense` (D-InducedFunctionals-09).
- justification: discrete series and their Harish-Chandra parameters are not in the Lean datum.
- manuscript claim weakened: no.
- status: open (until the fields are classified `i-enc` or the parametrization is formalized)
- date: 2026-12-13

## D-HCMultiplicityOne-33

- manuscript statement: Lemma 8.37 of [MultOne]
- kind: formalization gap
- Lean binder: `hr : r ≤ p + 1` of `GGP.OrbitDatum.ggpsigmaplus`
- description: the lemma assumes `s ≤ p` only ("Let `s ≤ p` and `ϱ* = ϱ(r,s)`");
  `ϱ(r,s)` is defined for all `r, s ≥ 0`. The Lean statement adds `r ≤ p + 1`, which is not printed. It is
  implied by the premises `r + s = p`, resp. `r + s = p + 1`, of both conjuncts of the conclusion, so the
  Lean statement is equivalent to the printed one; the binder is redundant, not a restriction.
- justification: the binder was added for the proof (it is the hypothesis of `card_Pset_add`).
- manuscript claim weakened: no.
- status: open (proposed statement change: drop `hr`)
- date: 2026-12-13

## D-HCMultiplicityOne-34

- manuscript statement: Proposition 8.80 of [MultOne]
- kind: formalization gap; weaker conclusion
- Lean binder: `hx : StrictAnti x`, `hy : StrictAnti y` of `GGP.det_interlace`
- description: the declaration states one step of the printed proof (case `n` odd, the evaluation of the
  determinant of Blattner's formula): for strictly decreasing integer sequences
  `x`, `y`, `det(1[x_j ≥ y_i]) = 1` if `x`, `y` interlace and `0` otherwise. The proposition,
  `dim Hom_H(π^∞ ⊗̂ σ^∞, ψ) = 1` under (L2), (L1), (CL), is not stated: its objects and the inputs (L1), (L2),
  (CL) (preprints) are not in the Lean datum. The binders `hx`, `hy` are hypotheses of the step (the
  Harish-Chandra and highest-weight coordinates are strictly decreasing), not printed hypotheses of the
  proposition.
- justification: the representations, Blattner's formula and the inputs of the proposition are not
  formalized.
- manuscript claim weakened: yes (weaker conclusion: only a step of the proof).
- status: withdrawn (2026-12-13: Proposition 8.80 of [MultOne] is `omitted`,
  trust `-`; `det_interlace` is an unmapped helper, the proof step of Proposition 8.80 of [MultOne])
- reason: no assertion of the proposition is formalized, so the row claims no counterpart; the binders `hx`, `hy` belong only to the unmapped helper
- status note: open (the proposition is not formalized)
- date: 2026-12-13

## D-HCMultiplicityOne-35

- manuscript statement: Proposition 8.41 of [MultOne]
- kind: formalization gap
- Lean binder: `hf : span ℂ (range f) = span ℂ (range fun i : σ => X (Sum.inl i))` of
  `Localization.ggpNumbers_of_geometry`
- description: the coordinates adapted to `im F` at the open orbit (D-HCMultiplicityOne-08). The binder
  cannot be class `i-enc` under `Section 5.2 of [MultOne]`: the owner's row Proposition 8.41 of [MultOne] does
  not lie in that section (conventions §4.0, the owner check of the binder list), and no line of the
  statement of the proposition prints the property. It stays class (iii) until the encoding is listed and
  keyed admissibly.
- justification: conventions §4.0, tie-break; the fibre complex is not formalized.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-36

- manuscript statement: Proposition 8.31 of [MultOne], Theorem 8.32 of [MultOne]
- kind: omitted part
- Lean: `GGP.OrbitDatum.card_Pset_add`, `GGP.OrbitDatum.zeta_pairing`
- description: `GGP/` formalizes the combinatorial model of section caseunitary. Of
  Proposition 8.31 of [MultOne] only the dimension identity of (i), `|𝒫_{r,s}| + ι_r + r + s = p + 1 +
  |𝒩_{r,s}|`, is stated (`card_Pset_add`); the description of `U_r ∩ V_{<s}`, the weights in (i), (ii) and
  (iii) are not. Of Theorem 8.32 of [MultOne] the separation `lb < ub` (`ggplp_separation`, `lbp_lt_ubp`), the
  monotonicity (`ggplp_monotone`), the pairings of `φ_st` with the weights of `Z^±_{[b]}` as given by
  Proposition ggpblocks (ii) (`zeta_pairing`), with `𝔲_𝒞⁺` (`phiSt_uplus`) and the decrease of `ζ`
  (`zeta_decreasing`) are stated; `φ > 0` on `N^{+,*}` and (a)–(d) of Definition lp on the actual weights are
  not. Until 2026-12-13 this entry also had a part (2), kind `weaker conclusion`, on printed formulas used as
  definitions; that part is the formalization gap D-HCMultiplicityOne-38, and the
  rows lem:ggpweight and prop:oggpexistence are `omitted` (fixes B3, B4).
- justification: the flag varieties, the slices and the line bundles are not formalized.
- manuscript claim weakened: yes (omitted part).
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-37

- manuscript statement: the standing clause of Section 7.5 of [MultOne] (registered as a
  standing assumption), in force at Proposition 7.10 of [MultOne]; the standing clause of
  Section 8.4.1 of [MultOne] (registered) and the hypotheses "Let
  $V=\pi\otimes\sigma$, $B=\tau_\pi\otimes\tau_\sigma$ … and $\mathrm{Fil}_\bullet V$ the product of the
  filtrations of Lemma ggprealization" of Lemma 8.29 of [MultOne]; the hypotheses "Let $\pi$ and $\sigma$
  be discrete series representations of $\U(p+1,q)$ and $\U(p,q)$ …, $V=\pi\otimes\sigma$,
  $B=\tau_\pi\otimes\tau_\sigma$, $\psi$ trivial, and $d_0$ as in (ggpdzero)" of Proposition 8.41 of [MultOne]
  (the order condition of that clause: D-HCMultiplicityOne-31)
- kind: omitted hypothesis
- Lean: `Deferred.AnUnitary` (row `Proposition 7.10 of [MultOne]`), `Deferred.GGPKoszulEq`
  (T-HCMultiplicityOne-06), `Deferred.GGPInputNumbers` (T-HCMultiplicityOne-01), `Deferred.GGPOrbitConditions`
  (T-HCMultiplicityOne-05)
- description: since 2026-12-13 the standing assumptions in force at a printed
  statement, and the "Let …" clauses of the statement, count as its printed hypotheses. The wrappers state
  their content outright on the Lean data: `p`, `q`, `n ≥ 1`, the groups `U(p+1,q) ⊇ U(p,q)`, the discrete
  series `π`, `σ` and the identifications `V = π ⊗ σ`, `B = τ_π ⊗ τ_σ`, `Fil = ` the product filtration have no
  Lean objects in them, so these hypotheses are dropped. They would be needed even if the data of the
  wrappers were tied to `V` (D-HCMultiplicityOne-05): the representations of which `V` is the tensor product
  are not data.
- justification: the groups, the representations and their realizations are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the rows `Proposition 7.10 of [MultOne]` (d/c*, D-HCMultiplicityOne-30), T-HCMultiplicityOne-06
  (d/c*), T-HCMultiplicityOne-01 (d/c*) and T-HCMultiplicityOne-05 (d*, D-HCMultiplicityOne-31) are starred
  already; no value changes.
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-38

- manuscript statement: Lemma 8.36 of [MultOne], Lemma 8.74 of [MultOne], Proposition 8.76 of [MultOne],
  Lemma 8.40 of [MultOne], Lemma 8.39 of [MultOne], Lemma 8.38 of [MultOne],
  Lemma 8.35 of [MultOne], Corollary 8.42 of [MultOne]
- kind: formalization gap
- Lean binder: carriers (conventions §4.0 item 4, interim rule for a data-encoding gap; precedent
  D-HCMultiplicityOne-20): `d : OrbitDatum p` of `GGP.OrbitDatum.ggpcancel`; `p : RS.Rep n` of `OGGP.Zy_eq`,
  `OGGP.oggp_theorem2`
- description: printed results built into definitions that occur in the statements (until 2026-12-13 part (2) of D-HCMultiplicityOne-36, kind `weaker conclusion`). `Zpair` is the pairing
  with the weights of `Z^±_{[b]}` given by Proposition 8.31 of [MultOne] (ii)
  (lem:ggpcancel). `Zy`, `Ry` are the display of Section 8.8 of [MultOne], derived in print "by Theorem U (1), (2)" (lem:oggpcollapse, prop:oggplp); prop:oggplp also encodes "open" as `TCcoords p = ∅` through
  thm:rsorbits (iii), and is stated for `x′ = V_•` only. `nuB`, `ConeB` are the `(ν_𝒞)_b` display
  before lem:ggpkindb, derived in print "By Proposition ggpblocks (iii)" and "By Lemma ggpweight"
 . Latent in rows starred already (derived in running text): `rB` (`r(b) = p+1−r′_{ϖ⁻¹(b)}`; lem:ggpbracket,
  lem:ggpexchange), `lam`, `lamTilde` (the `λ′` formula along `𝔒`; lem:ggpmonotone), `muPi`, `muSig`
  (the `μ′⁻` display in paragraph "The open orbit"; cor:ggpdzero). The Lean statements are the printed ones
  for these terms; their identification with the printed objects is proved in [MultOne] and not formalized.
  Since 2026-12-14 (Q1 extension) Theorem U (1),
  (2) as `T_𝒞`-modules (and, for prop:oggplp, the geometric part of Theorem rsorbits (iii)) is recorded as an
  untracked [d] entry of lem:oggpcollapse and prop:oggplp, which are d*. Further: lem:ggpcancel is d*, with
  Proposition 8.31 of [MultOne] (ii) as untracked [d] entry (the row prop:ggpblocks is at a for `card_Pset_add`
  only; the weights of (i)–(iii) are an omitted part, D-HCMultiplicityOne-36), and lem:ggpkindb is d* (d/b* with
  the cited leaf of D-HCMultiplicityOne-32), with
  prop:ggpblocks (iii) and Lemma 8.34 of [MultOne] (row omitted) as untracked [d] entries.
- justification: the spaces `Z_y`, `R_y`, `N_𝒞^*`, the line bundle `𝓛′` and the Blattner parameters are not in
  the Lean datum.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-13

## D-HCMultiplicityOne-39

- manuscript statement: Theorem 7.1 of [MultOne], Corollary 7.3 of [MultOne]
- kind: formalization gap; omitted part
- Lean binder: `#3 : CharZero K` of `TheoremU.UDatum.thmU_one` and `TheoremU.UDatum.cor_openorbitU`, `#7 :
  FiniteDimensional K V` of `TheoremU.UDatum.cor_openorbitU`; fields `θ_invol`, `h_θ`, `pr_mem`, `pr_id`, `pr_B`,
  `bπ_θ`, `bσ_θ`, `bσ_le`, `uπ_mem`, `uσ_mem` of `TheoremU.UDatum`
- description: Theorem U is formalized as linear algebra over a field `K` of characteristic `0`
  (`UDatum`, `TheoremU/Core.lean`). Class (i) are the fields `B_symm`, `B_nondeg`, `θ_inv`, `h_nondeg`, which are
  (U0) (standing range of Section 7.1 of [MultOne]). The other fields are
  properties of the printed objects that the text derives or recalls, not assumptions: `θ` is an involution and
  `𝔥'` is `θ`-stable (from "`H'` … `θ`-stable"); `pr` is given by its defining properties ("the orthogonal
  projection"); `𝔟_{y_π}`, `𝔟_{y_σ}` are `θ`-stable and `𝔟_{y_σ} ⊆ 𝔥'` (for `y ∈ 𝒳_Q`);
  `𝔲 = 𝔟^⊥` ("as `𝔟^⊥ = 𝔲` for every Borel subalgebra"). `CharZero K` and `FiniteDimensional K V` stand
  for `K = ℂ` and `dim 𝔤' < ∞`. Data encoding (since 2026-12-13, interim; carrier `#3` of both rows):
  `LieS` is defined as `𝔩' ∩ 𝔟_π ∩ 𝔟_σ`, which is the first line of the printed proof of (1), so that the assertion `𝔥'_y ∩ 𝔩' = Lie S_𝒞` of `thmU_one` and of `cor_openorbitU` holds by
  definition; the identification with the Lie algebra of the stabilizer is not proved. Omitted part: the
  assertion `N_𝒞^* ⊕ Z_y ≅ (T^*_{H'_ℂ y}𝒳_𝔤)_y` as `T_𝒞`-modules is formalized on dimensions only
  (`finrank_NstarC_add_Zy`; the equivariance of the maps is `USymm.Φm_equivariant`, `USymm.Φp_equivariant`).
- justification: Lie algebras, Borel subalgebras, flag varieties and stabilizers are not in the Lean datum.
- manuscript claim weakened: yes, for the `T_𝒞`-module isomorphism (omitted part); no otherwise.
- status: open (not proved, because the Lie algebra structure is not in `UDatum`)
- date: 2026-12-14

## D-HCMultiplicityOne-40

- manuscript statement: Lemma 5.13 of [MultOne], Proposition 8.27 of [MultOne]
- kind: formalization gap; omitted part
- Lean binder: `hf`, `h0` of `RSComplex.lpmonotone_poly` and of `RSComplex.prop_rscomplexlocal_ii`
- description: the printed hypothesis `Γ(𝒳, 𝓜)^{G₀} ≠ 0` of Lemma 5.13 of [MultOne] (smooth irreducible
  `𝒳`, finitely many orbits, the trivialization on `Σ`), resp. `dist(a, λ(b, l)) = 0` of
  Proposition 8.27 of [MultOne] (ii), is replaced by a non-zero polynomial `f` on the slice, weighted
  homogeneous of weight `-m` (resp. `-L`): the restriction to `Σ` of a non-zero invariant section, which the
  printed proofs obtain (for (ii) through (R1) and (Br)). It is a step of the printed proofs, not a separately
  stated result; but for Lemma 5.13 of [MultOne] the step uses Lemma 5.4 of [MultOne] (iii)
  ("`G₀Σ` is open"), an `omitted` row, which is recorded as an untracked [d]
  entry of the row; the row is d*. Omitted part: the assertion "In particular, if `Γ(𝒳, 𝓛′)^{G₀} ≠ 0`, then (M) holds" of
  Lemma 5.13 of [MultOne].
- justification: varieties, line bundles and their sections are not in the Lean datum.
- manuscript claim weakened: yes, for the "In particular" of Lemma lpmonotone (omitted part); no otherwise.
- status: open (not proved, because sections of line bundles are not formalized)
- date: 2026-12-14

## D-HCMultiplicityOne-41

- manuscript statement: Proposition 8.27 of [MultOne]
- kind: formalization gap; omitted part
- Lean binder: `hnon : NonOpen d` of `RSComplex.prop_rscomplexlocal_ii` (carrier, since 2026-12-13,
  interim)
- description: printed results built into definitions that occur in the statement: "`𝒞` not open" is
  `NonOpen d` (`#S < p`), through Corollary 8.30 of [MultOne] and Theorem 8.17 of [MultOne]; `T_𝒞` and its
  dimension `dimT d` through Theorem 8.17 of [MultOne] (ii); the slice weights (weights of `N_𝒞^*`) through
  Theorem 8.17 of [MultOne] (iv); and `ν_𝒞` is `nuC = L + wt det 𝔲_𝒞 - wt det N_𝒞^*`, the display of the printed
  proof, derived there from `Z_y ≅ N_𝒞^*` and `N ≅ T𝒳`. `hnon` is the printed
  hypothesis "at every non-open orbit" in this encoding, so class (iii). Theorem glblock and Corollary ggporbits,
  which have no rows and are not formalized as stated, are recorded as untracked [d] entries of the row (since 2026-12-14, Q1 extension: a separately stated result built into a definition counts as supplied); the
  row is d*. Omitted part: assertion (i), the
  "In particular" of (ii) (the hypercohomology and Theorem rsreal (i)–(v)), and (iii).
- justification: the orbits, the stabilizers and the line bundle are not in the Lean datum.
- manuscript claim weakened: yes, for (i), (iii) and the rest of (ii) (omitted part); no otherwise.
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-42

- manuscript statement: Theorem 8.67 of [MultOne]
- kind: formalization gap
- Lean binder: `hn : ∀ j, 0 < n j` of `TheoremAq.theoremSp`; `hblk :
  Function.Surjective blk` of `TheoremAq.theoremSp`
- description: the blocks `I_j` are the maximal intervals on which the coordinates of `ξ` are constant, `n_j =
  |I_j|`; that they are non-empty and that every block contains a coordinate
  follows from this definition in the running text, and is not a hypothesis of the statement. Earlier the entry also covered Lemma 8.66 of [MultOne], keyed to the
  proof step `character_trivial_iff`; that row is now `omitted` (since 2026-12-14), the declaration is an
  unmapped helper, and its binder `hn` has no entry.
- justification: `Q_𝔮` and the blocks of `ξ` are not in the Lean datum.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-43

- manuscript statement: Lemma 8.63 of [MultOne]
- kind: formalization gap
- Lean binder: `hσ`, `he`, `hB`, `hdet`, `hcompat` of `TheoremAq.spsigma`
- description: the lemma is formalized for an abstract commutative group `T` with an endomorphism `σ`, characters
  `e_i` and a matrix `B = (β(v_i, v_j))`. The binders are properties of the printed data that the text derives:
  `σ` is an involution (`σ = Ad(D)`, `D² = 1`); the weights `e_i` are distinct (weights of a maximal torus of
  `GL_n` on `ℂ^n`; used in the printed proof, "the `e_j` being distinct"); `B` is symmetric and invertible (`β`
  symmetric and non-degenerate, Section 8.7 of [MultOne]); and `hcompat`, `e_i(t) β(v_i, v_j) = β(v_i, v_j)
  e_j(σ(t)⁻¹)`, is the first line of the printed proof, from `t^† = σ(t)⁻¹` and the adjointness of `†`. The
  first four are not separately stated results. `hcompat` carries the assertion "on `K_ℂ = GL_n(ℂ)` it is `g ↦
  (g^†)⁻¹`" of Lemma 8.61 of [MultOne], which is in the omitted part of that
  row (D-HCMultiplicityOne-46) (since 2026-12-14); it
  is recorded as an untracked [d] entry of the row, whose value is d*. `hB`, `hdet` encode the assuming clause "Let
  `β` be the standard symmetric bilinear form" of Section 8.7 of [MultOne], not registered (class (iii) kept, conservative).
- justification: the torus `T_y ⊆ K_ℂ = GL_n(ℂ)` and the action of `σ` on it are not in the Lean datum.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-44

- manuscript statement: Theorem 8.10 of [MultOne]
- kind: formalization gap; omitted part
- Lean binder: carrier `p : RS.Rep n` of `RS.rslp` (since 2026-12-13, interim; precedent
  D-HCMultiplicityOne-38)
- description: printed results built into the statement: "`𝒞` is open" is `TCcoords p = ∅`, through
  Theorem 8.6 of [MultOne] (iii) (the combinatorial part is `TCcoords_eq_empty_iff`, the geometric part is not
  formalized); `X_*(T_𝒞)` and `dim T_𝒞 = #TCcoords p` through Theorem 8.6 of [MultOne] (i) (`torus_coordinate`).
  Omitted part: the paragraph "In particular, for every `n ≥ 2`, `Z_{y₀} = 0` at the open orbits, and (G4) holds at
  every non-open orbit …".
- note (2026-12-14): the encoding of "open" rests
  on the geometric part of Theorem 8.6 of [MultOne] (iii), an omitted part (D-HCMultiplicityOne-47); it is
  recorded as an untracked [d] entry of thm:rslp, which is d* (Q1 extension, since 2026-12-14).
- justification: the orbits on `Q(V)` and their dimensions are not in the Lean datum.
- manuscript claim weakened: yes, for the "In particular" (omitted part); no otherwise.
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-45

- manuscript statement: Corollary 7.2 of [MultOne]
- kind: formalization gap; omitted part
- Lean binder: carriers `wN`, `wZ` of `TheoremU.cone_i` (no `Prop` binder; since 2026-12-13, interim)
- description: in print `𝔄_𝒞 = wt Ξ_y`; `cone_i` (and `cone_ii`–`cone_iv`) take `𝔄` to be the union of the
  weights of `N_𝒞^*` and of `Z_y`, which is Theorem U (2). The weights are free
  families; under this encoding the first assertion of (i) is a tautology, and the content of (ii)–(iv) is linear
  algebra, proved. Theorem U (2) as `T_𝒞`-modules is an omitted part of thm:U (D-HCMultiplicityOne-39), so it is
  recorded as an untracked [d] entry of the row (since 2026-12-14, Q1 extension); the row is d*. Omitted part: the
  second assertion of (i) (`S_𝒞^0 = T_𝒞 ⋉ U_𝒞` implies `𝔥'_y = 𝔱_𝒞 ⊕ 𝔲_𝒞 ⊕ R_y`).
- justification: `Ξ_y` and the torus `T_𝒞` are not in the Lean datum of `Cone.lean`.
- manuscript claim weakened: yes, for the second assertion of (i) (omitted part); no otherwise.
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-46

- manuscript statement: Lemma 8.61 of [MultOne]
- kind: omitted part
- Lean: `TheoremAq.sg_isSp` (counterparts `sg_theta`, `fixed_isSp_iff`, `orth_fromBlocks_iff`)
- description: formalized: `σ` preserves `G`, commutes with `θ`, `H = G^σ = {diag(A, ᵗA⁻¹)}`, and `diag(A, ᵗA⁻¹)`
  is orthogonal iff `A` is. Not formalized: `L ≅ O(n)` embedded in `U(n)`, `σ` on `K = U(n)` and on `K_ℂ`, `L_ℂ =
  O(n, ℂ)`, `𝔷 = 0`, `F = 𝔥 ∩ 𝔰 = 𝔰^σ`, `σ = -1` on `𝔱`, `σ(𝔭^±) = 𝔭^∓`.
- manuscript claim weakened: yes (omitted part).
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-47

- manuscript statement: Theorem 8.6 of [MultOne]
- kind: omitted part
- Lean: `RS.rsorbits` (counterparts `RS.torus_coordinate`, `RS.TCcoords_eq_empty_iff`)
- description: formalized: every `B_L`-orbit on `Q(V)` contains exactly one representative `p`; (i); the
  combinatorial part of (iii) (`dim T_𝒞 = 0` exactly for case (B2) with `j = 1` at every step). Not formalized:
  the finiteness of the set of orbits as a statement (the representatives form an inductive type), (ii), and
  in (iii) that the stabilizer is trivial, that the orbit is open, one per component, and that every other orbit
  has smaller dimension.
- manuscript claim weakened: yes (omitted part).
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-48

- manuscript statement: Lemma 8.8 of [MultOne]
- kind: specialization
- Lean: `RS.rsnegative`
- description: stated for the representatives `p : Rep n` of Theorem 8.6 of [MultOne], not for every `p ∈
  Q(V)`; the torus `T ⊆ T_L ∩ B_p` and `ϑ ∈ X_*(T)` are a cocharacter of `T_L` whose values stabilize the flag of `p`.
  The application (Theorem rslp) uses only representatives.
- manuscript claim weakened: yes (specialization).
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-49

- manuscript statement: the standing clause of Section 8.7 of [MultOne] (registered
  as a standing assumption) and the hypotheses "Let $\lieq$ be as above, $\lambda$ admissible and integral,
  $\pi=\Gamma(\mathcal X_\lieq,i_*\Mm)$ … and $\tau=F^H_c\pi$" of Lemma 8.62 of [MultOne]
- kind: omitted hypothesis
- Lean: `Deferred.SpBottomCoordinates` (T-HCMultiplicityOne-10)
- description: as in D-HCMultiplicityOne-37 (since 2026-12-13: the standing assumptions in
  force at a printed statement, and its "Let …" clauses, are its printed hypotheses). The wrapper states its
  content outright on integers `blk`, `μ`, `k`: the group `Sp_{2n}(ℝ)`, the parabolic `𝔮`, the parameter `λ`, the
  module `π` and its bottom layer `τ`, of which `μ` and `k` are the coordinates, have no Lean objects in it, so these
  hypotheses are dropped. They would be needed even if `blk`, `μ`, `k` were tied to the consuming theorem
  (D-HCMultiplicityOne-12 records the fibre condition on `blk`).
- justification: the group, the module `A_𝔮(λ)` and its geometric realization are not in the Lean datum.
- manuscript claim weakened: no.
- mark: the row T-HCMultiplicityOne-10 (d/c until this review, now d/c*); its consumer `TheoremAq.theoremSp` is
  d/c* already.
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-50

- manuscript statement: Theorem 8.10 of [MultOne]
- kind: no witness
- reason: the hypotheses became class (i) on 2026-12-14, which adds no declarations (the type dump is to stay unchanged), and `Witness/` has no RS file
- Lean: `RS.rslp`
- description: no registered non-vacuity witness (§6.3) for `RS.rslp` (hypotheses `hn : 1 ≤ n`). Partial witness: none
  registered; for `n = 1` the hypothesis holds and the two representatives `Rep 1` are explicit. Adding a named witness in `Witness/RS/` is a code change, left to a later unit.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-14

## D-HCMultiplicityOne-51

- manuscript statement: Theorem 8.6 of [MultOne]
- kind: no witness
- reason: the hypotheses became class (i) on 2026-12-14, which adds no declarations (the type dump is to stay unchanged), and `Witness/` has no RS file
- Lean: `RS.rsorbits`
- description: no registered non-vacuity witness (§6.3) for `RS.rsorbits` (hypotheses `hE`, `hiso` (a linearly independent family of `dd n` pairwise orthogonal isotropic vectors)). Partial witness: none
  registered; the flag `fullFlag p` of any representative `p` (e.g. for `n = 0`, the empty family) satisfies the hypotheses. Adding a named witness in `Witness/RS/` is a code change, left to a later unit.
- manuscript claim weakened: no.
- status: open
- date: 2026-12-14
