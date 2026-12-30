module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import AutomorphicPeriods.InducedFunctionals.Hyp.Weights
public import AutomorphicPeriods.InducedFunctionals.Deferred.Weights

/-!
# Lemma 3.11 of [IndFunct] (the weight bookkeeping)

Paper label: Lemma 3.11 of [IndFunct].

Statement of [IndFunct]: if `H^*(𝔤, K⁰; π⁰ ⊗ F) ≠ 0` for an irreducible finite-dimensional `F`, then `λ|_𝔱` is the restriction
to `𝔱` of the highest weight of `F` with respect to `𝔟`.

The lemma is not formalized: its hypothesis has no Lean objects (no `π⁰`, `F`, relative Lie algebra
cohomology; D-InducedFunctionals-32). The proof in [IndFunct] has three representation-theoretic inputs and a
computation with weights; `coefficientweight` below (an unmapped helper) proves the computation, with
the inputs and the steps of the proof as hypotheses.

| hypothesis | stands for | status |
|---|---|---|
| `hVZ` | `π⁰ ≅ A_{𝔟′}(λ′)` (Theorem 3.4 of [IndFunct] (iv)) and the vanishing part of Vogan–Zuckerman 1984, Theorem 5.5 (a consequence of Theorem 5.3 (b) there and Wigner's lemma), applied to `𝔤′`: `−λ′|_{𝔠∩𝔤′}` is the lowest weight of `F` with respect to `𝔟′` | in print: Vogan–Zuckerman 1984 (`voganzuckerman1984`), Theorem 5.5, vanishing part, with Theorem 5.3 (b) (locators as cited in [IndFunct]; their print check is not recorded in [IndFunct]) |
| `hW` | `w_{0,K} ∈ W(𝔤, 𝔠)` maps the highest weight of `F` w.r.t. `𝔟` (= lowest w.r.t. `𝔟̄`) to its lowest weight w.r.t. `𝔟′` (`Ad(w̃)⁻¹𝔟′ = 𝔟̄`) | standard (Weyl group permutes the weights of `F`); proved on paper in [IndFunct] |
| `hconv` | the convention `λ′|_𝔱 = −w_{0,K} λ|_𝔱` of section Section 3.2 of [IndFunct] | definition in [IndFunct] |
| `hρ` | `𝔷` acts trivially on `𝔲′`, so `2ρ(𝔲′ ∩ 𝔰)` vanishes on `𝔷 ∩ 𝔨` | standard |
| `hWig` | `𝔷 ∩ 𝔨` acts on `π⁰` by `μ′_K = λ′|_𝔱 + 2ρ(𝔲′ ∩ 𝔰)` (Theorem 3.4 of [IndFunct] (ii) and the `K⁰`-type of highest weight `μ′_K`), and by Wigner's lemma `𝔷` acts trivially on `π⁰ ⊗ F`; so the weights of `F` on `𝔷 ∩ 𝔨` are `−μ′_K` there | Wigner's lemma, Borel–Wallach 2000, Chapter I, Theorem 5.3 (ii) (cf. Knapp–Vogan 1995, Proposition 7.212), as cited in [IndFunct]; Theorem 3.4 of [IndFunct] (ii) proved on paper in [IndFunct] |
| `w`, `hw2`, `hw1`, `hwz` | `w_{0,K}` acting on `𝔱 = (𝔱 ∩ 𝔤′) ⊕ (𝔷 ∩ 𝔨)` as an involution preserving `𝔱 ∩ 𝔤′` and trivial on `𝔷 ∩ 𝔨` | standard |

Weights are linear functionals on `𝔱` (`Module.Dual k T`); `w` acts on them by `χ ↦ χ ∘ w` (`w = w⁻¹`).

`hVZ` and `hWig` are the structures
`Hyp.VoganZuckermanLowestWeight` and `Deferred.WignerCentreWeight`.

No `axiom`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Weights

open Hyp Deferred

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

/-- The computation with weights of the proof of Lemma 3.11 of [IndFunct] (not the
lemma, whose hypothesis `H^*(𝔤, K⁰; π⁰ ⊗ F) ≠ 0` has no Lean objects; D-InducedFunctionals-32): the
highest weight `hwF` of `F` with respect to `𝔟`, restricted to `𝔱`, is `λ|_𝔱`, from the steps of the
module docstring. Here `T₁ = 𝔱 ∩ 𝔤′`, `T₂ = 𝔷 ∩ 𝔨`, `lam = λ|_𝔱`, `lam' = λ′|_𝔱`, `lwF'` the lowest
weight of `F` with respect to `𝔟′`, `rho' = 2ρ(𝔲′ ∩ 𝔰)`. `Hyp` inputs:
`VoganZuckermanLowestWeight`. `Deferred` inputs: `WignerCentreWeight` (T-InducedFunctionals-17). -/
theorem coefficientweight (T₁ T₂ : Submodule k T) (hT : T₁ ⊔ T₂ = ⊤) (w : T →ₗ[k] T)
    (hw2 : ∀ t, w (w t) = t) (hw1 : ∀ t ∈ T₁, w t ∈ T₁) (hwz : ∀ t ∈ T₂, w t = t)
    (lam lam' hwF lwF' rho' : Module.Dual k T)
    (hconv : ∀ t, lam' t = -lam (w t))
    (hVZ : VoganZuckermanLowestWeight T₁ lam' lwF')
    (hW : ∀ t, lwF' t = hwF (w t))
    (hρ : ∀ t ∈ T₂, rho' t = 0)
    (hWig : WignerCentreWeight T₂ hwF lam' rho') :
    hwF = lam := by
  have h1 : ∀ t ∈ T₁, hwF t = lam t := by
    intro t ht
    -- `hwF = w·lwF′ = w·(−λ′) = w w λ = λ` on `𝔱 ∩ 𝔤′`
    have := hW (w t)
    rw [hw2] at this
    rw [← this, hVZ.eq_neg _ (hw1 t ht), hconv, hw2, neg_neg]
  have h2 : ∀ t ∈ T₂, hwF t = lam t := by
    intro t ht
    rw [hWig.eq t ht, hρ t ht, add_zero, hconv, hwz t ht, neg_neg]
  ext t
  have ht : t ∈ T₁ ⊔ T₂ := hT ▸ Submodule.mem_top
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp ht
  rw [map_add, map_add, h1 t₁ ht₁, h2 t₂ ht₂]

end AutomorphicPeriods.InducedFunctionals.Weights
