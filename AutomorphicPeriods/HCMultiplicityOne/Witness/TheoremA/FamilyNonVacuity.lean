module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Family
public import AutomorphicPeriods.InducedFunctionals.Witness.Route2.CorCNonVacuity

/-!
# Non-vacuity of Lemma 3.3 of [MultOne]

The `example` testing Lemma 3.3 of [MultOne] (`lemma_family`) on the toy family of
`InducedFunctionals/Route2/CorCNonVacuity.lean` (`B = V = ℂ`, `b₀ = 1`). It is placed in the `HCMultiplicityOne` library
so that the `InducedFunctionals` library does not import [MultOne]; the toy data are those of the `InducedFunctionals` file.
-/

@[expose] public section

noncomputable section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA.FamilyNonVacuity

open AutomorphicPeriods.InducedFunctionals.Route2 AutomorphicPeriods.InducedFunctionals.Route2.NonVacuity
open AutomorphicPeriods.InducedFunctionals.Datum AutomorphicPeriods.HCMultiplicityOne.TheoremA Module Polynomial

/-- Lemma 3.3 of [MultOne] applies to the toy family (`B = V = ℂ`, `b₀ = 1`, `φ = id|_B`). -/
example : ∀ s, (J.Λ s) (j ((⟨1, trivial⟩ : (⊤ : Submodule ℂ ℂ)) : ℂ)) ≠ 0 := by
  have hV : ∀ s, (⊤ : Submodule ℂ ℂ) ⊔ Wpsi ρh (dψ s) ρL ε = ⊤ := fun _ => top_sup_eq _
  have hB : ∀ l, ∀ b ∈ (⊤ : Submodule ℂ ℂ), ρL l b ∈ (⊤ : Submodule ℂ ℂ) := fun l => l.elim
  have hLB : Module.rank ℂ (homLB ε ⊤ hB) ≤ 1 := by
    refine (rank_submodule_le_one_iff' _).2 ⟨(⊤ : Submodule ℂ ℂ).subtype, fun φ _ => ?_⟩
    refine Submodule.mem_span_singleton.2 ⟨φ ⟨1, trivial⟩, ?_⟩
    ext x
    have : x = (x : ℂ) • (⟨1, trivial⟩ : (⊤ : Submodule ℂ ℂ)) := by ext; simp
    conv_rhs => rw [this]
    simp [mul_comm]
  have hφL : ((⊤ : Submodule ℂ ℂ).subtype : Module.Dual ℂ (⊤ : Submodule ℂ ℂ)) ∈ homLB ε ⊤ hB :=
    fun l => l.elim
  exact (lemma_family (hB := hB) G hdiff hJ.equivariant
    (fun s h => by simpa [h] using hJ.normalized s) hV hLB hφL (b₀ := ⟨1, trivial⟩) (by simp)).1

end AutomorphicPeriods.HCMultiplicityOne.TheoremA.FamilyNonVacuity

end
