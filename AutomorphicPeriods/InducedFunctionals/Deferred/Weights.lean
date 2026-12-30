module

public import AutomorphicPeriods.InducedFunctionals.Weights.Branching
public import AutomorphicPeriods.InducedFunctionals.Weights.HighestWeight
public import AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaA
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Results of [IndFunct] used as inputs of the weight computations ([IndFunct])

Trust-(d) inputs of Lemma 3.11 of [IndFunct], Proposition 5.9 of [IndFunct] and
Lemma 7.1 of [IndFunct]: results proved in [IndFunct], not yet formalized, each a `Prop`
structure carried as a named explicit binder (conventions §4 (d)). Weights are sequences `ℕ → ℤ`
(`0`-based), as in `Weights/Branching.lean`, or linear forms on `𝔱`, as in
`Weights/CoefficientWeight.lean`. Tracking ids refer to `DEFERRED.md`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Deferred

open Weights TheoremN

section Coefficient

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

/-- On `T₂ = 𝔷 ∩ 𝔨` the highest weight `hwF` of `F` is `−(λ′ + 2ρ(𝔲′ ∩ 𝔰))`: `𝔷 ∩ 𝔨` acts on `π⁰` by
`μ′_K = λ′|_𝔱 + 2ρ(𝔲′ ∩ 𝔰)` (Theorem 3.4 of [IndFunct] (ii)) and, by Wigner's lemma, `𝔷` acts
trivially on `π⁰ ⊗ F` (proof of Lemma 3.11 of [IndFunct]).
Trust: d. Proof: Lemma 3.11 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Theorem 3.4 of [IndFunct] (ii) [d], sources: Hotta–Takeuchi–Tanisaki 2008 ((9.4.9);
(11.1.4); Theorem 1.6.1; Theorem 1.4.10; (11.1.7), Remark 11.1.1; Definition 1.3.3, Lemma 1.3.4;
Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c]; Hartshorne 1977 (III, Remark 7.15) [c];
Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld
2004 (Theorem 4.2.1) [c] | Proposition 3.9 of [IndFunct] [d], sources:
Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.1.4); Theorem 1.6.1; Theorem 1.4.10; (11.1.7), Remark
11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c];
Vogan–Zuckerman 1984 (Theorem 5.6; Theorem 5.6 (a)) [c]; Hartshorne 1977 (III, Remark 7.15) [c];
Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark following its proof) [c]; Lazarsfeld
2004 (Theorem 4.2.1) [c] | Borel–Wallach 2000 (Chapter I, Theorem 5.3 (ii); Theorem 4.1,
Corollary 4.2) [c] | Knapp–Vogan 1995 (Proposition 7.212) [c].
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-36:
`H^*(𝔤, K⁰; π⁰ ⊗ F) ≠ 0` dropped). Q2 (`omitted hypothesis`, D-InducedFunctionals-06), per use: free
at `coefficientweight`. Tracking: T-InducedFunctionals-17. -/
structure WignerCentreWeight (T₂ : Submodule k T) (hwF lam' rho' : Module.Dual k T) : Prop where
  eq : ∀ t ∈ T₂, hwF t = -(lam' t + rho' t)

end Coefficient

section Bottom

variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B] {𝔨 : Type*} [LieRing 𝔨]
  [LieAlgebra ℂ 𝔨]

/-- Proposition 2.27 of [IndFunct], in coordinates: `w` is the highest weight of `B°|_{K⁰}` (the
`𝔨`-module `B0`) with respect to the nilpotent subalgebra `𝔫` of the Borel subalgebra `𝔮 ∩ 𝔨`, in
the coordinates given by `H` (`m` coordinates). At `μ = 0` the weight is `2ρ(𝔲 ∩ 𝔰)`. `𝔫` and `H`
are data, not constructed from `K⁰` (D-InducedFunctionals-05).
Trust: d. Proof: Proposition 2.27 of [IndFunct]. Rests on: `Hyp.BorelBottWeilLine`
(Theorem 2.11 of [IndFunct]), `Weights.rhodominant` (Lemma 2.26 of [IndFunct], formalized).
Untracked: (22) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p.
183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c] | Remark 2.24 of [IndFunct] (`CK⁰`)
[d], sources: -.
Row value (`DEFERRED.md`): d/c. Q2 (`omitted hypothesis`, D-InducedFunctionals-05), per use: free at
`nzero_real`, `nzero_cx`, `balanced_real_homLres`. Tracking: T-InducedFunctionals-18. -/
structure KTypeHighestWeight (B0 : Submodule ℂ B) [LieRingModule 𝔨 B0] (𝔫 : LieSubalgebra ℂ 𝔨)
    (H : ℕ → 𝔨) (m : ℕ) (w : ℕ → ℤ) : Prop where
  isHighestWeight : IsHighestWeight B0 𝔫 H m w

end Bottom

section LCK

variable {K : Type*} [Group K]

/-- Lemma 2.25 of [IndFunct]: `L · CK⁰ = K` at every archimedean place, i.e. (Coh5) holds for the
Rankin–Selberg datum; defined as the statement `def` `TheoremN.Coh5` applied, so that the two cannot
drift (conventions §4.0). Input of Proposition 5.9 of [IndFunct] (through
Theorem 5.7 of [IndFunct]), which does not assume (Coh5).
Trust: d. Proof: Lemma 2.25 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: (19) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183;
Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a); Chapter I, Definitions 1.94, 1.115 and Lemma
1.113) [c].
Row value (`DEFERRED.md`): d/c. Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`nzero_real`, `nzero_cx`. Tracking: T-InducedFunctionals-34. -/
def LCK (K' L : Subgroup K) : Prop := Coh5 K' L

end LCK

end AutomorphicPeriods.InducedFunctionals.Deferred
