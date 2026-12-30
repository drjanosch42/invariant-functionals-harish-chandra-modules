module

public import AutomorphicPeriods.InducedFunctionals.Datum

/-!
# Input of Corollary C: Jacquet's Rankin–Selberg functionals `Λ_s`

Trust-(c) input of Corollary 6.7 of [IndFunct], a `Prop` structure carried as a named
explicit binder (conventions §4 (c) 2). The family `Λ_s` is data (`Route2.JacquetFamily`).
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Hyp

open Datum Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf] {H : Type*}

/-- The archimedean Rankin–Selberg functionals `Λ_s ∈ Hom_H(V^∞, ψ_s)`, continuous by type, satisfy
(a) `Λ_s(h x) = ψ_s(h) Λ_s(x)`, (c) `s ↦ Λ_s(v)` is a polynomial for `v ∈ V`, and (b)
`Λ_s(x₁) = 1` for all `s`, for one `x₁ ∈ V` (Lemma 2.31 of [IndFunct], through which (An″)
holds in Section 6.6 of [IndFunct]). Here `σ` is the action of `H` on `V^∞` and
`j : V → V^∞`; `Λ` is a free family of continuous functionals, not the Rankin–Selberg integrals
(D-InducedFunctionals-11).
Trust: c. Source: H. Jacquet, *Archimedean Rankin–Selberg integrals*, Contemp. Math. 489 (2009),
Thms 2.1 (ii), 2.3 (i), 2.7 (i), as cited in [IndFunct]. Print-checked: no (becomes `Cited` after the print
check). Lemma 2.31 of [IndFunct] adds to these only the identification of the family
`ψ_s`, which is not expressible on the datum; so the lemma is carried by this input (the (d) row
T-InducedFunctionals-33 is withdrawn). The structure takes `Λ`, `x₁` as data and states their
properties; Jacquet's theorem is the existence statement `∃ Λ x₁, …`, which is the form a print
check compares against (the users of the structure need the data, so the data form is kept).
Mark: c* (Q2 (`omitted hypothesis`, D-InducedFunctionals-11), per use: free at `corC_hypC`,
`corCbottom`, `corC`; the mark passes to the free uses only). -/
structure JacquetRankinSelbergFunctionals (σ : H → Vinf →L[ℂ] Vinf) (ψ : ℂ → H → ℂ)
    (j : V →ₗ[ℂ] Vinf) (Λ : ℂ → Vinf →L[ℂ] ℂ) (x₁ : V) : Prop where
  equivariant : ∀ s, Λ s ∈ homH σ (ψ s)
  poly : ∀ v : V, ∃ p : ℂ[X], ∀ s, Λ s (j v) = p.eval s
  normalized : ∀ s, Λ s (j x₁) = 1

end AutomorphicPeriods.InducedFunctionals.Hyp
