# Invariant functionals on Harish-Chandra modules: multiplicity one, continuity and non-vanishing

The repository contains partial Lean 4 / Mathlib formalizations accompanying two papers of Fabian Januszewski:

* `[MultOne]`: "Multiplicity one for Harish-Chandra modules and automatic continuity", library
  `AutomorphicPeriods.HCMultiplicityOne`;
* `[IndFunct]`: "Continuity and non-vanishing of cohomologically induced functionals", library
  `AutomorphicPeriods.InducedFunctionals`.

`AutomorphicPeriods.Common` is used by both; `HCMultiplicityOne` imports four modules of `InducedFunctionals`. In the files of the repository
`[MultOne]` and `[IndFunct]` denote the versions of the two papers of December 30, 2026, to which all theorem numbers refer; the arXiv identifiers did not exist when
this release was made.

## What is proved

The Lean theorems are proved without `sorry` and depend only on `propext`, `Classical.choice` and `Quot.sound`. They are
not the printed theorems without further assumptions. Flag varieties, D-modules, cohomological induction, the
Casselman–Wallach globalization and the Rankin–Selberg integrals are not constructed; what the proofs use of them is a
hypothesis of the Lean statement:

* results of the papers which are not formalized: directory `Deferred/`, listed in `DEFERRED.md`;
* results of the literature: directory `Hyp/` ([IndFunct]);
* some further steps proved in the papers: ordinary hypotheses, listed in `DISCREPANCIES.md`. In [MultOne] these are the graded
  numbers `d_r(ε)`, the graded filtration, the differentiation step `hdiff` (restriction maps `Hom_H(V^∞, ψ)` into
  `Hom_{𝔥,L}(V, ψ)`), and in `theoremA_of_geometry` the invertible minor `hS` and the codimension `hc` of a non-open
  orbit. In [IndFunct] these are `hdiff`, `hideal`, the stability `hB0` of `B0` under `K'` and the bilinearity of the action of
  `𝔨` on it, the highest weight `hk`, `hlast` of the bottom layer, the properties of the restriction functor and the
  formula for `ρ` in `RhoData`, the isomorphisms `Θ_K`, `Θ_*`, and `hsmul`, `haug`, `hℓ`, `hw`, `hΛ`, `hE` of
  `bc_end_to_end`.

Hypothesis (T) of [IndFunct] (the factors of the module are irreducible, essentially tempered and cohomological) is not
expressible on the Lean data. It does not occur in `corC`, `bc_scalar`, `bc_end_to_end`, which assume instead inputs
proved in the paper under (T).

## Declarations selected for comparison

| paper | declaration | extent |
|---|---|---|
| [MultOne], Theorem 6.2 (1), (2) | `Localization.theoremA_of_geometry` | conditional on the localization theorem, the local weights, `hS`, `hc` and `hdiff` |
| [MultOne], Proposition 3.1 | `TheoremA.multone` | conditional on `hdiff` |
| [MultOne], Theorem 6.9 | `TheoremAq.theoremAq_one` | Theorem 6.2 (1) for a datum on `𝒳_𝔮`, `d₀ = 0`; graded numbers and `hdiff` assumed |
| [MultOne], Theorem 8.67 | `TheoremAq.theoremSp` | the bound; graded numbers and `hdiff` assumed |
| [MultOne], Theorem 7.11 | `GGP.theoremG` | conditional on the graded numbers, `hdiff` and (An) (Proposition 7.10) |
| [MultOne], Theorem 8.81 (2) | `GGP.theoremO_two` | the graded numbers `d_r(ε) = δ_{r,0}`, which follow from assertion (1) by (R3), assumed; without (An) |
| [MultOne], Theorem 8.81 (3), (4) | `GGP.theoremO` | the graded numbers `d_r(ε) = δ_{r,0}`, which follow from assertion (1) by (R3), `hdiff` and (An) assumed |
| [MultOne], Theorem 7.1 (1) | `TheoremU.UDatum.thmU_one` | partial: `Lie S_𝒞` replaced by `𝔩' ∩ 𝔟_π ∩ 𝔟_σ` |
| [MultOne], Theorem 8.6 | `RS.rsorbits` | partial: the classification |
| [MultOne], Theorem 8.10 (i), (ii) | `RS.rslp` | partial: without the final sentence |
| [IndFunct], Theorem 5.5 | `TheoremN.theoremN` | (Coh1)–(Coh4), (Coh6) replaced by consequences; `hideal` |
| [IndFunct], Proposition 5.9 | `Weights.nzero_real` | partial: non-vanishing at one real place |
| [IndFunct], Theorem 6.4 (i)–(iv) | `Route2.rigidity` | partial: without the supplement on `v_0`; conditional on `hdiff` |
| [IndFunct], Corollary 6.7 | `Route2.corC` | conditional on Jacquet's functionals, multiplicity one off `E`, `hdiff` |
| [IndFunct], Theorem 6.22 | `BC.bc_scalar` | partial: `Θ_K`, `Θ_*` given |
| [IndFunct], Corollary 6.23 (ii) | `BC.bc_end_to_end` | partial: without part (i) and without the assertion on the bottom layer |

## Palomar entries

| entry | Comparator configuration | metadata |
|---|---|---|
| [MultOne] | `Palomar/HCMultiplicityOne/comparator.json` | `Palomar/HCMultiplicityOne/formalization.yaml` |
| [IndFunct] | `Palomar/InducedFunctionals/comparator.json` | `Palomar/InducedFunctionals/formalization.yaml` |

`Challenge.lean` states the selected theorems with `sorry` and imports only Mathlib; `Solution.lean` imports the library.

## How it was made

The author fixed the scope and the way in which unformalized inputs are carried. The Lean code, its documentation and the metadata
were written by AI agents (Claude Opus 5.5, Fable 5.2, Sonnet 5.5, Haiku 5.5, Opus 5.6 and Sonnet 5.6 by Anthropic, Mistral Large 4 by
Mistral AI). The author takes full responsibility for the text and the mathematics.
`DEFERRED.md` and `DISCREPANCIES.md` are the working records of the project; "conventions", "MAP", "binder list", "ruling" and
"review" refer there to internal documents and steps which are not part of the repository, and labels such as `lem:ggpkindb` or
"Lemma schur" are those of the LaTeX sources. `D-01` in the metadata stands for `D-HCMultiplicityOne-01` in [MultOne] and for
`D-InducedFunctionals-01` in [IndFunct]. Page numbers of [IndFunct] refer to an earlier version. "Manuscript claim weakened: yes" means that
the Lean statement proves less than the printed statement; it does not concern the paper. The letters in brackets are trust levels: `a` proved, `b`
refereed source compared with the print, `c` other published source or preprint, `d` proved in one of the two papers and not
formalized; `*` marks a gap recorded in `DISCREPANCIES.md`.

## Build

Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```
lake exe cache get
lake build
lake build Palomar
lake comparator --config Palomar/HCMultiplicityOne/comparator.json
lake comparator --config Palomar/InducedFunctionals/comparator.json
```

## Licence

Apache-2.0 (`LICENSE`).
