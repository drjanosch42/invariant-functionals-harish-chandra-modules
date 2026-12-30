module

public import AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaA

/-!
# `(B°)^{(L′,ε)}` (proof of Theorem 5.5 of [IndFunct])

The definition `fixedSub`, in a module of its own so that the inputs of
Theorem N in `Hyp/Nonvanishing.lean` can be stated before the theorem.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.TheoremN

open Route2 Module

variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B]
  {ρ : Representation ℂ K B} {K' L : Subgroup K} {ε : L →* ℂ} {B0 : Submodule ℂ B}
  (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0)

attribute [local instance high] AutomorphicPeriods.Common.isScalarTower_complex
  AutomorphicPeriods.Common.submonoidClass_subgroup in
variable (K' L ε) in
/-- `(B°)^{(L′,ε)}`: the vectors of `B°` on which `L′ = L ∩ K′` acts by `ε`. -/
def fixedSub : Submodule ℂ B0 where
  carrier := {v | ∀ l : ↥(L ⊓ K'), rhoRes ρ L hB0 l v = epsRes K' L ε l • v}
  add_mem' {v w} hv hw l := by simp [map_add, hv l, hw l, smul_add]
  zero_mem' l := by simp
  smul_mem' c v hv l := by simp [map_smul, hv l, smul_comm c]

end AutomorphicPeriods.InducedFunctionals.TheoremN
