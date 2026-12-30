module

public import AutomorphicPeriods.InducedFunctionals.Weights.Branching
public import AutomorphicPeriods.InducedFunctionals.TheoremN.Assembly
public import AutomorphicPeriods.InducedFunctionals.Deferred.Weights
public import AutomorphicPeriods.InducedFunctionals.Hyp.Branching

/-!
# Proposition 5.9 of [IndFunct] — (N) at `μ = 0`

Paper label: Proposition 5.9 of [IndFunct]: `Hom_L(B, χ⁻¹|_L) ≠ 0` at `μ = 0`, at every archimedean
place, for every `n ≥ 1` and every `χ`;
"hence, by Theorem 5.7 of [IndFunct], (N) holds".

Lean: the combinatorial core is `condE_zero`, `dist_zero` (`Branching.lean`). Here it is composed with the algebraic
core of Theorem N (`theoremN_ii`, `TheoremN/Assembly.lean`; Theorem 5.7 of [IndFunct]
is its Rankin–Selberg
instance, proof to, on paper): `η_{𝔩,0} ≠ 0`. The hypotheses are those of `theoremN_ii`
(module docstring of `TheoremN/Assembly.lean`) and

* `hk`, `hlast` (real), `ha`, `hb` (complex): `k`, `l` (resp. `a`, `b`) equal `kZero`, `lZero`
  (`aZero`, `bZero`, i.e. `2ρ(𝔲 ∩ 𝔰)` by `twoRhoReal`, `twoRhoCx`) up to the sign of the last
  coordinate: the value of `μ_K` at `μ = 0`, i.e. the case `μ = 0` of the statement.
* `hhw`: `Deferred.KTypeHighestWeight`, `(k, l)` (resp. `(a, b)`) is the highest weight of
  `B°|_{K⁰}` with respect to `𝔫hw` and the coordinates `H` (Prop Proposition 2.27 of [IndFunct]);
  trust d,
resting on `Hyp.BorelBottWeilLine` (T-InducedFunctionals-18).
* `hBrSO`, `hBrU`: `Hyp.BranchingSO`, `Hyp.BranchingU`, for the highest weight `(k, l)`
  (resp. `(a, b)`) of `B°`, (e) (resp. (d)) ⇒ `Hom_{L′}(B°, ε|_{L′}) ≠ 0`; Cor
  Corollary 5.8 of [IndFunct]
  (e), (d) without Lemma A (Lemma A is applied in the proof, by `homL_ne_bot_iff`, from
  `lemmaAEquiv`); trust c (Fulton–Harris 1991, not print-checked).
* `hLK`: `Deferred.LCK`, (Coh5) for the datum (Lemma 2.25 of [IndFunct]); the printed proposition
  does not assume (Coh5), so here it is an input, trust d (no further input), defined as the
  statement `def` `TheoremN.Coh5` applied. In `homL_ne_bot_iff` (Lemma A) it is class (i).

The content proved in Lean in this file and in `Branching.lean` is combinatorial: `condE_zero`,
`dist_zero` (and `balanced_real`, `balanced_cx`). As a Lean statement, `nzero_real` is
`theoremN_ii.mpr` composed with `homL_ne_bot_iff`, `hBrSO` and `hhw`; the highest weight is tied to
`B°` through `IsHighestWeight` (`Weights/HighestWeight.lean`), for the data `𝔫hw`, `H` (not tied to
the group, D-InducedFunctionals-05).

The inputs are `Hyp.BranchingSO` (real) and
`Hyp.BranchingU` (complex), with `Deferred.KTypeHighestWeight`; the inputs passed to
`theoremN_ii` are those of `TheoremN/Assembly.lean`; `homL_ne_bot_iff` keeps the printed hypotheses
of Lemma A raw. `hideal` is a formalization gap (D-InducedFunctionals-01).

No `axiom`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Weights

open TheoremN Route2 Datum Module Hyp Deferred

variable {K B 𝔨 : Type*} [Group K] [AddCommGroup B] [Module ℂ B] [LieRing 𝔨] [LieAlgebra ℂ 𝔨]
  {ρ : Representation ℂ K B} {K' L : Subgroup K} {ε : L →* ℂ} {B0 : Submodule ℂ B}
  (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0)
  [LieRingModule 𝔨 B0] [LieModule ℂ 𝔨 B0] {𝔩 𝔟 𝔫 : LieSubalgebra ℂ 𝔨}

/-- Lemma A at the level of non-vanishing: `Hom_L(B, ε) ≠ 0 ↔ Hom_{L′}(B°, ε|_{L′}) ≠ 0`, from
`lemmaAEquiv`.
-/
theorem homL_ne_bot_iff (hindep : iSupIndep (translate ρ hB0)) (htop : iSup (translate ρ hB0) = ⊤)
    (hLK : Coh5 K' L) :
    homL ρ L ε ≠ ⊥ ↔ homLres ρ K' L ε hB0 ≠ ⊥ := by
  rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact (lemmaAEquiv (ε := ε) hindep htop hLK).nontrivial_congr

/-- **Part of Proposition 5.9 of [IndFunct], one real place** (D-InducedFunctionals-46): at `μ = 0`, `η_{𝔩,0} ≠ 0`, for every `n`
([IndFunct]: `n ≥ 1`).
Proved from `theoremN_ii`, `lemmaAEquiv` (via `homL_ne_bot_iff`), `condE_zero` and the inputs.
Trust: d/c*. `Hyp` inputs: `BranchingSO`. `Deferred` inputs: `KTypeHighestWeight`
(T-InducedFunctionals-18), `LCK` (T-InducedFunctionals-34; (Coh5), which
Proposition 5.9 of [IndFunct] does not assume) and those of `theoremN_ii`. Formalization gaps: `hideal`
(D-InducedFunctionals-01); (Coh1)–(Coh4), (Coh6) not bound
(D-InducedFunctionals-12); free uses (Q2) of `KTypeHighestWeight`, the branching input,
`LCK` and the Theorem N inputs (D-InducedFunctionals-05, -13). Further counterpart: `nzero_cx` (the
complex place). -/
theorem nzero_real (n : ℕ) (k l : ℕ → ℤ)
    (hk : ∀ i, i + 1 < n → interleave k l i = interleave (kZero n) (lZero n) i)
    (hlast : |interleave k l (n - 1)| = |interleave (kZero n) (lZero n) (n - 1)|)
    (𝔫hw : LieSubalgebra ℂ 𝔨) (H : ℕ → 𝔨) (hhw : KTypeHighestWeight B0 𝔫hw H n (interleave k l))
    (hBrSO : BranchingSO n k l ρ K' L ε hB0 𝔫hw H)
    (hind : BottomInduced ρ hB0)
    (hLK : LCK K' L)
    (hsum : CompactTransversality 𝔩 𝔟) (hideal : ∀ b ∈ 𝔟, ∀ n ∈ 𝔫, ⁅b, n⁆ ∈ 𝔫)
    (hcr : BcircCompletelyReducible 𝔨 B0) (hfin : BcircNilpotentAction B0 𝔫) (dε : 𝔩 → ℂ)
    (hcompact : FixedSplitting K' L ε hB0) (hdiff : FixedInLieEigen K' L ε hB0 𝔩 dε)
    (η : Dual ℂ B) (hη : EtaBottomEquivariant ρ L ε η) (η0 : Dual ℂ B0)
    (hR : EtaBottomRestriction B0 η η0) (hcrit : NonvanishingCriterion K' L ε hB0 𝔫 η0) :
    η ≠ 0 :=
  (theoremN_ii hB0 hind hLK hsum hideal hcr hfin dε hcompact hdiff η hη η0 hR hcrit).mpr
    ((homL_ne_bot_iff hB0 hind.indep hind.iSup_eq_top hLK).mpr
      (nzero_real_hom n k l hk hlast (hBrSO.homLres_ne_bot hhw.isHighestWeight)))

/-- **Proposition 5.9 of [IndFunct], complex place**: at `μ = 0`, `η_{𝔩,0} ≠ 0`.
At a complex place the paper proves (d) without Lemma A (`K` connected, `K′ = K`, `B° = B`,
`L′ = L`); here Lemma A is the trivial instance. Proved from `theoremN_ii`, `lemmaAEquiv` (via
`homL_ne_bot_iff`), `dist_zero` and the inputs. Trust: d/c* (the `Deferred` inputs
rest on (c) inputs). `Hyp` inputs: `BranchingU`. `Deferred` inputs: `KTypeHighestWeight`
(T-InducedFunctionals-18), `LCK` (T-InducedFunctionals-34; (Coh5), which
Proposition 5.9 of [IndFunct] does not assume) and those of `theoremN_ii`. Formalization gaps: `hideal`
(D-InducedFunctionals-01); (Coh1)–(Coh4), (Coh6) not bound
(D-InducedFunctionals-12); free uses (Q2) of `KTypeHighestWeight`, the branching input,
`LCK` and the Theorem N inputs (D-InducedFunctionals-05, -13). -/
theorem nzero_cx (n : ℕ) (a b : ℕ → ℤ) (ha : ∀ i < n + 1, a i = aZero n i) (hb : ∀ i < n, b i = bZero n i)
    (𝔫hw : LieSubalgebra ℂ 𝔨) (H : ℕ → 𝔨)
    (hhw : KTypeHighestWeight B0 𝔫hw H (2 * n + 1) (pairWeight n a b))
    (hBrU : BranchingU n a b ρ K' L ε hB0 𝔫hw H)
    (hind : BottomInduced ρ hB0)
    (hLK : LCK K' L)
    (hsum : CompactTransversality 𝔩 𝔟) (hideal : ∀ b ∈ 𝔟, ∀ n ∈ 𝔫, ⁅b, n⁆ ∈ 𝔫)
    (hcr : BcircCompletelyReducible 𝔨 B0) (hfin : BcircNilpotentAction B0 𝔫) (dε : 𝔩 → ℂ)
    (hcompact : FixedSplitting K' L ε hB0) (hdiff : FixedInLieEigen K' L ε hB0 𝔩 dε)
    (η : Dual ℂ B) (hη : EtaBottomEquivariant ρ L ε η) (η0 : Dual ℂ B0)
    (hR : EtaBottomRestriction B0 η η0) (hcrit : NonvanishingCriterion K' L ε hB0 𝔫 η0) :
    η ≠ 0 :=
  (theoremN_ii hB0 hind hLK hsum hideal hcr hfin dε hcompact hdiff η hη η0 hR hcrit).mpr
    ((homL_ne_bot_iff hB0 hind.indep hind.iSup_eq_top hLK).mpr
      (nzero_cx_hom n a b ha hb (hBrU.homLres_ne_bot hhw.isHighestWeight)))

omit [LieModule ℂ 𝔨 B0] in
/-- **Lemma 7.1 of [IndFunct], real place**, with the branching conclusion: if `μ`,
`ν` satisfy
the interlacing of (Br) for `GL_{n+1} ⊇ GL_n` and `(k, l)`, the highest weight of `B°|_{K⁰}`, is
`(kOf n μ, lOf n ν)` up to the sign of the last coordinate, then `Hom_{L′}(B°, ε|_{L′}) ≠ 0`.
The row's declaration of the lemma. Further counterparts: `balanced_real` (the "more
precisely" clause at a real place), `balanced_real_hom` (logical form), `balanced_cx` (the combinatorial core at
a complex place); the passage to `B_v`, `L_v` and the complex place as a non-vanishing statement are not
formalized (omitted part D-InducedFunctionals-41).
Proved from `balanced_real_hom` and the inputs. Trust: d/c* (untracked: the computation of the proof
of
Lemma 3.13 of [IndFunct] applied to `𝔮` and Corollary 3.10 of [IndFunct], for the formulae built into
`kOf`, `lOf`; formalization gaps `hk`, `hlast` (D-InducedFunctionals-42), `hB0` (D-InducedFunctionals-17); free
uses of `KTypeHighestWeight`, `BranchingSO`, `BranchingInterlacing`, Q2, D-InducedFunctionals-05, -06);
`Hyp` input `BranchingInterlacing`, `BranchingSO`; `Deferred` input `KTypeHighestWeight`
(T-InducedFunctionals-18). -/
theorem balanced_real_homLres (n : ℕ) (μ ν : ℕ → ℤ) (a : ℤ) (hIl : BranchingInterlacing n μ ν a)
    (k l : ℕ → ℤ) (hk : ∀ i, i + 1 < n → interleave k l i = interleave (kOf n μ) (lOf n ν) i)
    (hlast : |interleave k l (n - 1)| = |interleave (kOf n μ) (lOf n ν) (n - 1)|)
    (𝔫hw : LieSubalgebra ℂ 𝔨) (H : ℕ → 𝔨) (hhw : KTypeHighestWeight B0 𝔫hw H n (interleave k l))
    (hBrSO : BranchingSO n k l ρ K' L ε hB0 𝔫hw H) :
    homLres ρ K' L ε hB0 ≠ ⊥ :=
  balanced_real_hom n μ ν a hIl k l hk hlast (hBrSO.homLres_ne_bot hhw.isHighestWeight)

end AutomorphicPeriods.InducedFunctionals.Weights
