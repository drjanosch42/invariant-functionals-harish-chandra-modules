module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Products

/-!
# Non-vacuity of `TensorGlobalization`

One place (`S = Unit`), `V = V^∞ = ℂ`, `L` acting by the identity with `ε = 1`, no `𝔥`-operators, `H = Unit`
acting by the identity with `ψ = 1`, `j = ` the canonical isomorphism `⨂_{Unit} ℂ ≃ ℂ`. The
structure holds with `Λ' = Λ_v`. The witness exercises density (surjectivity of `j`), `tensor` (a
product formula, here over a one-element index set) and the binder `hdiff` (restriction lands in
`Hom_{𝔥,L}` for the product operators `opAt`, `hdiff_unit`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum Module
  PiTensorProduct
open scoped TensorProduct

namespace NVProduct

abbrev Vc : Unit → Type := fun _ => ℂ

/-- `L_v` acts by the identity. -/
def ρLc : ∀ v : Unit, Unit → Module.End ℂ (Vc v) := fun _ _ => LinearMap.id
/-- No `𝔥`-operators. -/
def ρhc : ∀ v : Unit, Empty → Module.End ℂ (Vc v) := fun _ e => e.elim
-- witness signature
set_option linter.unusedVariables false in
def dψc : ∀ v : Unit, Empty → ℂ := fun _ e => e.elim
-- witness signature
set_option linter.unusedVariables false in
def εc : ∀ v : Unit, Unit → ℂ := fun _ _ => 1

/-- `j : ⨂_{Unit} ℂ → ℂ`. -/
noncomputable def jc : (⨂[ℂ] w : Unit, Vc w) →ₗ[ℂ] ℂ :=
  (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := Vc) ()).toLinearMap

theorem jc_tprod (x : ∀ v : Unit, Vc v) : jc (tprod ℂ x) = x () := by
  simp [jc]

/-- Each factor `ℂ` is its own globalization. -/
def Gc : ∀ v : Unit, CWGlobalization (Vc v) ℂ := fun _ => ⟨LinearMap.id, by simpa using
    denseRange_id⟩

/-- The product globalization at one place (`TensorGlobalization`,
with density, equivariance and the differentiation step separate: `dense_unit`, `equiv_unit`,
`hdiff_unit`). -/
noncomputable def TensorGlobalization.of_unit :
    TensorGlobalization (V := Vc) (Vinfv := fun _ : Unit => ℂ) Gc (Vinf := ℂ) where
  j := jc
  tensor Λ := ⟨Λ (), fun x => by simp [jc_tprod, Gc]⟩

/-- Density for the witness at one place (the binder `hdense` of `theoremA_five`). -/
theorem dense_unit : DenseRange TensorGlobalization.of_unit.j :=
  (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := Vc) ()).surjective.denseRange

-- witness signature
set_option linter.unusedVariables false in
/-- Equivariance for the witness at one place (the binder `hequiv` of `theoremA_five`). -/
theorem equiv_unit : ∀ Λ : ∀ v : Unit, ℂ →L[ℂ] ℂ,
    (∀ v, Λ v ∈ homH (H := Unit) (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun _ => 1)) →
    ∀ Λ' : ℂ →L[ℂ] ℂ, (∀ x : ∀ v, Vc v, Λ' (TensorGlobalization.of_unit.j (tprod ℂ x)) =
      ∏ v, Λ v ((Gc v).j (x v))) → Λ' ∈ homH (H := Unit) (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun
          _ => 1) :=
  fun _ _ _ _ _ _ => by simp

-- witness signature
set_option linter.unusedVariables false in
/-- The differentiation step for the product at one place (the binder `hdiff` of `theoremA_five`).
-/
theorem hdiff_unit : ∀ Λ ∈ homH (H := Unit) (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun _ => 1),
    resInf TensorGlobalization.of_unit.j Λ ∈
      homHL (ρhP ρhc) (fun i : Σ v, Empty => dψc i.1 i.2) (ρLP ρLc) (fun i : Σ v, Unit => εc i.1
          i.2) := by
  intro Λ _
  rintro (⟨⟨⟩, i⟩ | ⟨⟨⟩, ⟨⟩⟩) t
  · exact i.elim
  · simp [ρLP, opAt, ρLc, εc]

end NVProduct

end AutomorphicPeriods.HCMultiplicityOne.TheoremA
