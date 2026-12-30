module

public import AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaP
public import AutomorphicPeriods.InducedFunctionals.TheoremN.Fixed
public import AutomorphicPeriods.InducedFunctionals.Datum

/-!
# Results of [IndFunct] used as inputs of Theorem N (Section 5 of [IndFunct])

Trust-(d) inputs of Theorem 5.5 of [IndFunct] and of Proposition 5.9 of [IndFunct]: results
proved in [IndFunct], not yet formalized, each a `Prop` structure carried as a named explicit binder
(conventions §4 (d)). Tracking ids refer to `DEFERRED.md`. Notation as in
`TheoremN/Assembly.lean`: `ρ` the action of `K` on `B`, `B0 = B°` stable under `K′`, `L′ = L ⊓ K′`,
`𝔫 = 𝔲̄ ∩ 𝔨_ℂ`, `𝔟 = 𝔮̄ ∩ 𝔨_ℂ`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Deferred

open TheoremN Route2 Datum Module

section Group

variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B]

/-- (27) of [IndFunct]: `B = ind_{K′}^K B° = ⊕_{γ ∈ K/K′} γB°`, i.e. the translates
`ρ(g)B°` (`gK′ ∈ K/K′`) are independent and span `B`.
Trust: d. Proof: (27) of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: (20) of [IndFunct] [d], sources: - |
(22) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p.
183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c].
Row value (`DEFERRED.md`): d/c* (open gap
D-InducedFunctionals-17 of its class (iii) parameters). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`theoremN_i`, `theoremN_ii`, `theoremN`, `nzero_real`, `nzero_cx`. Tracking:
T-InducedFunctionals-08. -/
structure BottomInduced (ρ : Representation ℂ K B) {K' : Subgroup K} {B0 : Submodule ℂ B}
    (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) : Prop where
  indep : iSupIndep (translate ρ hB0)
  iSup_eq_top : iSup (translate ρ hB0) = ⊤

/-- `B° = (B°)^{(L′,ε)} + W_ε(B°)`, the form used of "`Hom_{L′}(B°, ε)` is the dual of
`(B°)^{(L′,ε)}`, `B°` being a finite-dimensional, hence completely reducible, representation of the
compact group `L′`" (proof of Theorem 5.5 of [IndFunct] (i)).
Trust: d. Proof: Theorem 5.5 of [IndFunct] (i). Rests on: no `lean_decl` constant.
Untracked: Lemma 5.2 of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition
4.173; p. 183) [c] (through (27) of [IndFunct] [d], below) |
(27) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183) [c]
(through Theorem 2.11 of [IndFunct] [d]) | (20) of [IndFunct] [d], sources:
- | (22) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p.
183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c].
Row value (`DEFERRED.md`): d/c* (open gap
D-InducedFunctionals-17 of its class (iii) parameters). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`theoremN_i`, `theoremN_ii`, `theoremN`, `nzero_real`, `nzero_cx`; bound at
`restrict_fixed_injective`. Tracking: T-InducedFunctionals-09. -/
structure FixedSplitting {ρ : Representation ℂ K B} (K' L : Subgroup K) (ε : L →* ℂ)
    {B0 : Submodule ℂ B} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) : Prop where
  sup_eq_top : fixedSub K' L ε hB0 ⊔ coinvSpan (rhoRes ρ L hB0) (epsRes K' L ε) = ⊤

/-- `(B°)^{(L′,ε)} ⊆ (B°)^{(𝔩,dε)}`: `L′` is open in `L`, so `𝔩` acts on `B°` by the differential of
the action of `L′` (proof of Theorem 5.5 of [IndFunct] (i)).
Trust: d. Proof: Theorem 5.5 of [IndFunct] (i). Rests on: no `lean_decl` constant.
Untracked: -.
Row value (`DEFERRED.md`): d* (open gap
D-InducedFunctionals-17, -18 of its class (iii) parameters). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`fixed_to_H0_injective`, `theoremN_i`, `theoremN_ii`, `theoremN`, `nzero_real`, `nzero_cx`.
Tracking: T-InducedFunctionals-10. -/
structure FixedInLieEigen {ρ : Representation ℂ K B} (K' L : Subgroup K) (ε : L →* ℂ)
    {B0 : Submodule ℂ B} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) {𝔨 : Type*} [LieRing 𝔨]
    [LieAlgebra ℂ 𝔨] [LieRingModule 𝔨 B0] [LieModule ℂ 𝔨 B0] (𝔩 : LieSubalgebra ℂ 𝔨)
    (dε : 𝔩 → ℂ) : Prop where
  le : fixedSub K' L ε hB0 ≤ eigen 𝔩 dε

/-- `η_{𝔩,0} ∈ Hom_L(B, ε)`: Proposition 2.13 of [IndFunct] (the functional on the bottom layer is
`(𝔩, L)`-equivariant by construction).
Trust: d. Proof: Proposition 2.13 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Knapp–Vogan 1995, proof of Prop. 6.35, (6.43), (6.44), p. 417; Theorem 6.55 (b) [c].
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-34: the standing
assumptions of Section 2.5 of [IndFunct] dropped). Q2 (`omitted hypothesis`,
D-InducedFunctionals-13), per use: free at `nzero_real`, `nzero_cx`, `theoremN_ii`; bound at
`theoremN`. Tracking: T-InducedFunctionals-11. -/
structure EtaBottomEquivariant (ρ : Representation ℂ K B) (L : Subgroup K) (ε : L →* ℂ)
    (η : Dual ℂ B) : Prop where
  mem : η ∈ homL ρ L ε

/-- Lemma 5.4 of [IndFunct]: `η_{𝔩,0}|_{B°} = c · η°_{𝔩,0}` for a constant `c ≠ 0`.
Trust: d. Proof: Lemma 5.4 of [IndFunct]. Rests on: `Deferred.BottomInduced` (the inclusion of
(27) of [IndFunct]).
Untracked: Corollary 2.17 of [IndFunct] [d], sources: Knapp–Vogan 1995 (Chapter I, Definitions
1.94, 1.115 and Lemma 1.113; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a);
(3.29), p. 193; (3.31)) [c] | Proposition 2.16 of [IndFunct] [d], sources:
Knapp–Vogan 1995 ((3.29), p. 193; (3.31)) [c] |
Proposition 2.13 of [IndFunct] [d], sources: Knapp–Vogan 1995 (proof of Prop. 6.35, (6.43),
(6.44), p. 417; Theorem 6.55 (b)) [c] |
(20) of [IndFunct] [d], sources: - | Knapp–Vogan 1995, proof of Prop. 6.35, through
Proposition 2.13 of [IndFunct] [c].
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-12: (Coh1)–(Coh6)
dropped; also mark of `Deferred.BottomInduced`). Q2 (`omitted hypothesis`,
D-InducedFunctionals-13), per use: free at `theoremN_ii`, `theoremN`, `nzero_real`, `nzero_cx`.
Tracking: T-InducedFunctionals-12. -/
structure EtaBottomRestriction (B0 : Submodule ℂ B) (η : Dual ℂ B) (η0 : Dual ℂ B0) : Prop where
  exists_const : ∃ c : ℂ, c ≠ 0 ∧ ∀ b : B0, η b = c * η0 b

/-- Theorem 2.20 of [IndFunct] for `(𝔤, K′) ⊇ (𝔥, L′)`, in the form used in the proof of
Theorem 5.5 of [IndFunct] (ii): if the map `(B°)^{(L′,ε)} → H₀(𝔫; B°)` is non-zero (condition (iii)),
then `η°_{𝔩,0} ≠ 0`.
Trust: d. Proof: Theorem 2.20 of [IndFunct]. Rests on: `Hyp.BorelBottWeilLine`
(Theorem 2.11 of [IndFunct]). Untracked: Corollary 2.17 of [IndFunct] [d], sources:
Knapp–Vogan 1995 (Chapter I, Definitions 1.94, 1.115 and Lemma 1.113; p. 183; Theorem 3.5 (b), (c);
Theorem 3.1; Theorem 3.5 (a); (3.29), p. 193; (3.31)) [c] |
Proposition 2.13 of [IndFunct] [d],
sources: Knapp–Vogan 1995 (proof of Prop. 6.35, (6.43), (6.44), p. 417; Theorem 6.55 (b)) [c] |
Section 2.5.4 of [IndFunct] [d], sources: Knapp–Vogan 1995 (p. 183;
Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c] (through the next entry) |
Theorem 2.10 of [IndFunct] [d], sources: Knapp–Vogan 1995 (p. 183; Theorem 3.5 (b), (c);
Theorem 3.1; Theorem 3.5 (a)) [c].
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-12: the
hypotheses of Theorem 2.20 of [IndFunct] and its conditions (i), (ii) dropped; open gap
D-InducedFunctionals-17 of its class (iii) parameters). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`theoremN_ii`, `theoremN`, `nzero_real`, `nzero_cx`. Tracking: T-InducedFunctionals-13. -/
structure NonvanishingCriterion {ρ : Representation ℂ K B} (K' L : Subgroup K) (ε : L →* ℂ)
    {B0 : Submodule ℂ B} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) {𝔨 : Type*} [LieRing 𝔨]
    [LieAlgebra ℂ 𝔨] [LieRingModule 𝔨 B0] (𝔫 : LieSubalgebra ℂ 𝔨) (η0 : Dual ℂ B0) : Prop where
  ne_zero : (∃ v ∈ fixedSub K' L ε hB0, v ∉ nW (W := B0) 𝔫) → η0 ≠ 0

end Group

section Lie

variable {𝔨 : Type*} [LieRing 𝔨] [LieAlgebra ℂ 𝔨]

/-- `𝔨_ℂ = 𝔩_ℂ + 𝔮̄ ∩ 𝔨_ℂ`, derived from (Coh2) in Section 5.2 of [IndFunct] (the hypothesis
`𝔨 = 𝔩 + 𝔟` of Lemma 5.1 of [IndFunct] for `𝔟 = 𝔮̄ ∩ 𝔨_ℂ`).
Trust: d. Proof: Section 5.2 of [IndFunct], from (Coh2). Rests on: none (uses (Coh2), a class
(i) hypothesis of the printed Theorem N, not an input). Untracked: -.
Row value (`DEFERRED.md`): d* (open `omitted hypothesis` D-InducedFunctionals-12:
(Coh2) dropped). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`fixed_to_H0_injective`, `theoremN_i`, `theoremN_ii`, `theoremN`, `nzero_real`, `nzero_cx`.
Tracking: T-InducedFunctionals-14. -/
structure CompactTransversality (𝔩 𝔟 : LieSubalgebra ℂ 𝔨) : Prop where
  sup_eq_top : 𝔩.toSubmodule ⊔ 𝔟.toSubmodule = ⊤

variable (W : Type*) [AddCommGroup W] [Module ℂ W] [LieRingModule 𝔨 W] [LieModule ℂ 𝔨 W]

variable (𝔨) in
/-- Lemma 5.2 of [IndFunct]: `B° = W` is a completely reducible `𝔨_ℂ`-module.
Trust: d. Proof: Lemma 5.2 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: (27) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition 4.173; p.
183) [c] (through Theorem 2.11 of [IndFunct] [d]) | (20) of [IndFunct] [d],
sources: - | (22) of [IndFunct] [d], sources: Knapp–Vogan 1995 (Proposition
4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5 (a)) [c].
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-12: the standing
(Coh1)–(Coh6) dropped). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`theoremN_i`, `theoremN_ii`, `theoremN`, `nzero_real`, `nzero_cx`, `fixed_to_H0_injective`.
Tracking: T-InducedFunctionals-15. -/
structure BcircCompletelyReducible : Prop where
  complementedLattice : ComplementedLattice (LieSubmodule ℂ 𝔨 W)

/-- `B° = W` is a sum of finite-dimensional `𝔨_ℂ`-submodules on which every element of
`𝔫 = 𝔲̄ ∩ 𝔨_ℂ` acts nilpotently: Lemma 5.2 of [IndFunct] (finite dimension) and the
nilpotency of the elements of `𝔫` in finite-dimensional representations of the reductive `𝔨_ℂ`
(Section 5.2 of [IndFunct]).
Trust: d. Proof: Lemma 5.2 of [IndFunct], Section 5.2 of [IndFunct].
Rests on: no `lean_decl` constant.
Untracked: Lemma 5.2 of [IndFunct] [d] (`B°` is finite-dimensional), sources:
Knapp–Vogan 1995 (Proposition 4.173; p. 183) [c] | Humphreys 1980 (Section 6.4, Corollary, p. 30) [c]
(an ad-nilpotent element of a semisimple Lie algebra acts nilpotently in every finite-dimensional
representation; stated in Section 5.2 of [IndFunct] without source).
Row value (`DEFERRED.md`): d/c* (open gap D-InducedFunctionals-18 of its class (iii) parameters;
open `omitted hypothesis` D-InducedFunctionals-12: the standing (Coh1)–(Coh6) dropped). Q2 (`omitted
hypothesis`, D-InducedFunctionals-13), per use: free at `theoremN_i`, `theoremN_ii`, `theoremN`,
`nzero_real`, `nzero_cx`, `fixed_to_H0_injective`. Tracking: T-InducedFunctionals-16. -/
structure BcircNilpotentAction (𝔫 : LieSubalgebra ℂ 𝔨) : Prop where
  locallyFiniteNil : LocallyFiniteNil W 𝔫

end Lie

end AutomorphicPeriods.InducedFunctionals.Deferred
