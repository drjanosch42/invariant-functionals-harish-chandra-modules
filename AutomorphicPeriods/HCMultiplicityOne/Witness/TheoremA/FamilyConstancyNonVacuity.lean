module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.FamilyConstancy
public import AutomorphicPeriods.HCMultiplicityOne.Witness.TheoremA.CoreNonVacuity

/-!
# Non-vacuity of `theoremA_four` (witness A of `Witness/TheoremA/CoreNonVacuity.lean`)

The family is constant (`ψ_s = (0, 1)`, `Λ_s = pr₁`): on witness A the equivariance `Λ(Xv) = dψ_s Λ(v)` with
`X(x, y) = (0, x)` forces `dψ_s = 0`, so the family cannot vary. `b₀ = (1, 0)`, `φ = pr₁|_B`. The hypotheses
of `theoremA_four` are the graded data `hdA`, `hd0A` (proved), `hdiff` (unfolding), `φ(b₀) = 1 ≠ 0`; the
conclusion is `Λ_s(b₀) = 1`. (An′) is the statement `def`
`AnFamily`, whose polynomiality clause is discharged by the constant polynomial `1`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA.CoreNV

open AutomorphicPeriods.InducedFunctionals.Route2 AutomorphicPeriods.InducedFunctionals.Datum Module Polynomial

theorem witness_four :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ _ : ℂ, (ContinuousLinearMap.fst ℂ ℂ ℂ) ((1, 0) : W) = c := by
  have hΛ : (ContinuousLinearMap.fst ℂ ℂ ℂ) ∈ homH (sigmaW Xop) (psiW 1) := by
    intro h x
    rcases h with ⟨⟩ | ⟨⟩ <;> simp [sigmaW, psiW, Xop, sgn]
  have hΛ0 : (ContinuousLinearMap.fst ℂ ℂ ℂ) ≠ 0 := fun h => by
    simpa using congrArg (fun f : W →L[ℂ] ℂ => f (1, 0)) h
  let b0 : ↥(filW 0) := ⟨(1, 0), by show _ ∈ Fil0; simp [mem_Fil0]⟩
  let φ : Module.Dual ℂ (filW 0) := (LinearMap.fst ℂ ℂ ℂ).comp (filW 0).subtype
  have hφL : φ ∈ homLB (fun _ : Unit => (1 : ℂ)) (filW 0) ((gradedW Xop).stable 0) := by
    intro l x
    have := mem_Fil0.mp x.2
    simp [φ, sgn, this]
  have hφ : φ b0 ≠ 0 := by simp [φ, b0]
  have hAn' : AnFamily GW (sigmaW Xop) (fun _ => psiW 1) (fun _ => ContinuousLinearMap.fst ℂ ℂ ℂ)
      (fun _ : Unit => (1 : ℂ)) (filW 0) ((gradedW Xop).stable 0) b0 :=
    ⟨fun _ => hΛ, fun _ => hΛ0, ⟨C 1, fun s => by simp [b0]⟩, φ, hφL, hφ⟩
  obtain ⟨c, hc, hcs⟩ := theoremA_four (dψ := fun _ _ => (0 : ℂ)) (gradedW Xop) hdA hd0A GW
    (fun _ => hdiffW Xop 1) hAn'
  exact ⟨c, hc, fun s => by simpa [b0] using hcs s⟩

end AutomorphicPeriods.HCMultiplicityOne.TheoremA.CoreNV
