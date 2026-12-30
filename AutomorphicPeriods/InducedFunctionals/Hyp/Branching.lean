module

public import AutomorphicPeriods.InducedFunctionals.Weights.Branching
public import AutomorphicPeriods.InducedFunctionals.Weights.HighestWeight
public import AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaA

/-!
# Inputs of the non-vanishing cases: the branching laws (Br) ([IndFunct])

Trust-(c) inputs of Proposition 5.9 of [IndFunct] through Corollary 5.8 of [IndFunct] (d), (e): the
branching laws (Br) of Section 3.3 of [IndFunct] for `SO(n + 1) ⊇ SO(n)` and `U(n + 1) ⊇ U(n)`,
stated on the bottom layer `B°` with highest weights in the sense of `Weights.IsHighestWeight`;
`Prop` structures carried as named explicit binders (conventions §4 (c) 2). The case
`GL_{n+1} ⊇ GL_n` is `Hyp.BranchingInterlacing`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Hyp

open Weights TheoremN

variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B] {𝔨 : Type*} [LieRing 𝔨]
  [LieAlgebra ℂ 𝔨]

/-- Corollary 5.8 of [IndFunct] (e) without Lemma A, at a real place: if `(k, l)` (interleaved, `n`
coordinates) is the highest weight of `B°|_{K⁰}` with respect to `𝔫`, `H`, and satisfies condition
(e) (`CondE n k l`), then `Hom_{L′}(B°, ε|_{L′}) ≠ 0`.
Trust: c. Source: (Br) for `SO(n + 1) ⊇ SO(n)`, Section 3.3 of [IndFunct]: W. Fulton, J. Harris,
*Representation theory. A first course*, GTM 129, Springer (1991), (25.34), (25.35), p. 426, as
cited in [IndFunct]. Print-checked: no (becomes `Cited` after the print check). The [IndFunct] part of the proof of
Corollary 5.8 of [IndFunct] (e) (`L′ = SO(n)`, `ε|_{L′} = 1`, by (19) of [IndFunct]) is
not expressible on the abstract `K′`, `L`, `ε` (D-InducedFunctionals-06), so the input is the
branching law on the datum. It is
a hypothesis on the supplied data, false for data not of the Rankin–Selberg shape (`K′`, `L`, `ε`,
`𝔫`, `H` free; D-InducedFunctionals-05, -06).
Mark: c* (Q2 (`omitted hypothesis`, D-InducedFunctionals-05), per use: free at `nzero_real`,
`balanced_real_homLres`; the mark passes to the free uses only). -/
structure BranchingSO (n : ℕ) (k l : ℕ → ℤ) (ρ : Representation ℂ K B) (K' L : Subgroup K)
    (ε : L →* ℂ) {B0 : Submodule ℂ B} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) [LieRingModule 𝔨 B0]
    (𝔫 : LieSubalgebra ℂ 𝔨) (H : ℕ → 𝔨) : Prop where
  homLres_ne_bot : IsHighestWeight B0 𝔫 H n (interleave k l) → CondE n k l →
    homLres ρ K' L ε hB0 ≠ ⊥

/-- Corollary 5.8 of [IndFunct] (d) without Lemma A, at a complex place: if `(a, b)` (`pairWeight`,
`2n + 1` coordinates) is the highest weight of the bottom layer with respect to `𝔫`, `H`, and
`dist(a, λ(b, 0)) = 0`, then `Hom_{L′}(B°, ε|_{L′}) ≠ 0`.
Trust: c. Source: (Br) for `U(n + 1) ⊇ U(n)`, Section 3.3 of [IndFunct]: W. Fulton, J. Harris,
*Representation theory. A first course*, GTM 129, Springer (1991), Exercise 6.12, p. 80, as cited
in [IndFunct]. Print-checked: no (becomes `Cited` after the print check). The [IndFunct] part of the proof of
Corollary 5.8 of [IndFunct] (d) (`ε = 1` on `L = U(n)`) is not expressible on the abstract `L`, `ε`
(D-InducedFunctionals-06). It is a
hypothesis on the supplied data, false for data not of the Rankin–Selberg shape (`K′`, `L`, `ε`,
`𝔫`, `H` free; D-InducedFunctionals-05, -06).
Mark: c* (Q2 (`omitted hypothesis`, D-InducedFunctionals-05), per use: free at `nzero_cx`; the mark
passes to the free uses only). -/
structure BranchingU (n : ℕ) (a b : ℕ → ℤ) (ρ : Representation ℂ K B) (K' L : Subgroup K)
    (ε : L →* ℂ) {B0 : Submodule ℂ B} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) [LieRingModule 𝔨 B0]
    (𝔫 : LieSubalgebra ℂ 𝔨) (H : ℕ → 𝔨) : Prop where
  homLres_ne_bot : IsHighestWeight B0 𝔫 H (2 * n + 1) (pairWeight n a b) →
    dist n a (lam n b 0) = 0 → homLres ρ K' L ε hB0 ≠ ⊥

end AutomorphicPeriods.InducedFunctionals.Hyp
