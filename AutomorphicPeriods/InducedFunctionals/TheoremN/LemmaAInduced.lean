module

public import AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaA
public import AutomorphicPeriods.InducedFunctionals.Deferred.Nonvanishing

/-!
# Lemma A of (Lemma 5.3 of [IndFunct]) with the induced decomposition as an input

Paper label: Lemma 5.3 of [IndFunct].

Statement of [IndFunct]: under (Coh5) `L · K′ = K`, restriction `λ ↦ λ|_{B°}` is an isomorphism
`Hom_L(B, ε) ≅ Hom_{L′}(B°, ε|_{L′})`. The decomposition `B = ind_{K′}^K B° = ⊕_{γ ∈ K/K′} γB°`
((27) of [IndFunct]), which the printed proof uses through Mackey's formula, is the input
`Deferred.BottomInduced`; the proof is that of `TheoremN/LemmaA.lean` (`resLA_injective`, `extend`),
where the decomposition is assumed as two raw hypotheses (`lemmaAEquiv`). This file is separate from
`TheoremN/LemmaA.lean` because `Deferred/Nonvanishing.lean` imports it.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.TheoremN

open Deferred

variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B]
  {ρ : Representation ℂ K B} {K' L : Subgroup K} {ε : L →* ℂ} {B0 : Submodule ℂ B}
  {hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0}

/-- **Lemma A** (Lemma 5.3 of [IndFunct]): under (Coh5) `L · K′ = K`, with
`B = ind_{K′}^K B° = ⊕_{γ ∈ K/K′} γB°` ((27) of [IndFunct], the input
`BottomInduced`), restriction `Hom_L(B, ε) → Hom_{L′}(B°, ε|_{L′})`, `λ ↦ λ|_{B°}`, is bijective.
Trust: d/c* (open gap D-InducedFunctionals-17 of `hB0`; the input `BottomInduced`
is d/c*). Conditional on: (Coh5). `Deferred` inputs: `BottomInduced` (T-InducedFunctionals-08). -/
theorem lemmaA (hBI : BottomInduced ρ hB0) (hLK : Coh5 K' L) :
    Function.Bijective (resLA ρ ε hB0) :=
  ⟨resLA_injective hBI.iSup_eq_top hLK, fun ψ =>
    ⟨(lemmaAEquiv hBI.indep hBI.iSup_eq_top hLK).symm ψ,
      (lemmaAEquiv hBI.indep hBI.iSup_eq_top hLK).apply_symm_apply ψ⟩⟩

end AutomorphicPeriods.InducedFunctionals.TheoremN
