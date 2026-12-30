module

public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Input of the coefficient weight

Trust-(c) input of Lemma 3.11 of [IndFunct], a `Prop` structure carried as a named
explicit binder (conventions §4 (c) 2). Weights are linear forms on `𝔱`, as in
`Weights/CoefficientWeight.lean`. The results of [IndFunct] used here are in
`Deferred/Weights.lean`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Hyp

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T]

/-- On `T₁ = 𝔱 ∩ 𝔤′` the lowest weight `lwF'` of `F` with respect to `𝔟′` is `−λ′` (`lam'` =
`λ′|_𝔱`): the vanishing part of Vogan–Zuckerman, Theorem 5.5, with Theorem 5.3 (b) there, applied to
`𝔤′` and `π⁰ ≅ A_{𝔟′}(λ′)` (proof of Lemma 3.11 of [IndFunct], with
Theorem 3.4 of [IndFunct] (iv)).
Trust: c. Source: D. A. Vogan, G. J. Zuckerman, Compositio Math. 53 (1984), 51–90, Thm 5.5 and
Thm 5.3 (b), as cited in [IndFunct]. Print-checked: no (becomes `Cited` after the print check). The
identification `π⁰ ≅ A_{𝔟′}(λ′)` (Theorem 3.4 of [IndFunct] (iv), a result of [IndFunct]) only selects
the module to which Vogan–Zuckerman is applied; as the weights are free linear forms here
(D-InducedFunctionals-06), a separate (d) part would have no content, so the input is kept whole at
(c).
Mark: c* (Q2 (`omitted hypothesis`, D-InducedFunctionals-06), per use: free at `coefficientweight`;
the mark passes to the free uses only; open `omitted hypothesis` D-InducedFunctionals-36: the
cohomology hypothesis of Theorem 5.5 dropped). -/
structure VoganZuckermanLowestWeight (T₁ : Submodule k T) (lam' lwF' : Module.Dual k T) :
    Prop where
  eq_neg : ∀ t ∈ T₁, lwF' t = -lam' t

end AutomorphicPeriods.InducedFunctionals.Hyp
