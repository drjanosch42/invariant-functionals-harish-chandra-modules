module

public import AutomorphicPeriods.HCMultiplicityOne.Localization.Weights
public import AutomorphicPeriods.HCMultiplicityOne.Localization.OpenOrbit
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The orbit data and the localization data

Data of Section 5.5 of [MultOne]: the data `OrbitInput` at a non-open orbit (the Schur minor is
part of its slice weights), the statement `def`s `G2`, `G4`, `G5` of the printed conditions (G2),
(G4), (G5), and the data `LocalizationData` of the hypercohomology
dimensions. The sheaf-theoretic inputs are the `Deferred` wrappers
`Deferred.Localization` and `Deferred.SliceLocalWeights` (`Deferred/Localization.lean`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.Localization

open Module Cardinal MvPolynomial

/-- The data at a non-open orbit `𝒞`: `T_𝒞 ≅ (ℂ^×)^n`, so `X^*(T_𝒞) = ℤ^n`; the slice weights, with
the minor `A_{I₀J₀}` over `A = ℂ[t_1, …, t_c]` (`SliceWeights.A`); the cocharacter `φ_𝒞` (a
cocharacter pairs `X^*(T_𝒞)` with `ℤ`). -/
structure OrbitInput where
  n : ℕ
  W : SliceWeights (Fin n → ℤ)
  φ : (Fin n → ℤ) →+ ℤ

section Conditions

variable {ι : Type}

/-- (G2) ((G2) in Section 5.5 of [MultOne]): (Ω) at every non-open orbit `𝒞` (`ι` indexes the non-open
orbits). Statement `def` of a named condition (class (i)); trust `-`. -/
def G2 (O : ι → OrbitInput) : Prop := ∀ C, (O C).W.Omega

/-- (G4) ((G4) in Section 5.5 of [MultOne]): `φ_𝒞` satisfies (LP′)(a)–(d) at every non-open orbit `𝒞`.
Statement `def` of a named condition (class (i)); trust `-`. -/
def G4 (O : ι → OrbitInput) : Prop := ∀ C, (O C).W.LPad (O C).φ

/-- (G5) ((G5) in Section 5.5 of [MultOne]): `φ_𝒞` satisfies (M), or (M⁺), for the line bundle
`𝓛 ⊗ ε'^{-1}`, at every non-open orbit `𝒞`; the twist is encoded by `wtL'` being the twisted fibre
weight (paragraph "Twists" of Section 5.3 of [MultOne]). Statement `def` of a named
condition (class (i)); trust `-`. -/
def G5 (O : ι → OrbitInput) : Prop :=
  ∀ C, (O C).W.CondM (O C).φ ∨ (O C).W.CondMplus (O C).φ

/-- (LV_𝒞) at every non-open orbit from (G2), (G4), (G5), `c ≥ 1` and the Schur minor of the slice
weights (the proofs of Theorem lpweightbound and Lemma mplus): no displayed weight is `0`. -/
theorem lv_of_G {O : ι → OrbitInput} (hG2 : G2 O) (hS : ∀ C, (O C).W.SchurMinor) (hG4 : G4 O)
    (hG5 : G5 O) (hc : ∀ C, 1 ≤ (O C).W.c) (C : ι) {x : Fin (O C).n → ℤ}
    (hx : x ∈ (O C).W.displayed) : x ≠ 0 := by
  rcases hG5 C with hM | hM
  · exact SliceWeights.lv_of_lp (hG2 C) (hS C) (hG4 C) hM (hc C) hx
  · exact SliceWeights.lv_of_mplus (hG2 C) (hS C) (hG4 C) hM hx

end Conditions

/-- **The localization data** (not constructed; the cardinals and weight sets are free). `ι` indexes
the non-open orbits.
* `inv d = dim ℍ^0(𝒳, 𝒦_d ⊗ ε'^{-1})^{G₀}`, `openTerm d = dim ℍ^0(S₀, 𝒦_d(y₀) ⊗ ε'^{-1})`;
* `localWeights 𝒞`: the `T_𝒞`-weights of `Λ^a 𝔲_𝒞^* ⊗ ℍ^p_y(Σ, (𝒦_d ⊗ ε'^{-1})|_Σ)`, all `a, p, d`.
The statements relating them, Theorem 5.5 of [MultOne] and Lemmas
5.8 of [MultOne] (iii), Lemma 5.9 of [MultOne], are the `Deferred` wrappers
`Deferred.Localization`, `Deferred.SliceLocalWeights` (a datum structure carries no input,
conventions §4.0). -/
structure LocalizationData (ι : Type) (O : ι → OrbitInput) where
  inv : ℕ → Cardinal.{0}
  openTerm : ℕ → Cardinal.{0}
  localWeights : (C : ι) → Set (Fin (O C).n → ℤ)

end AutomorphicPeriods.HCMultiplicityOne.Localization
