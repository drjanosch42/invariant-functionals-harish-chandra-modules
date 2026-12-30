module

public import AutomorphicPeriods.InducedFunctionals.Centre.Dictionary
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Non-vacuity witness for `centre_acts` / `centre_acts_twist`

`𝔤 = ℚ × 𝔤𝔩₂(ℚ)` (centre `𝔷 = ℚ`, `𝔤′ = 𝔤𝔩₂` non-abelian), acting on `W = ℚ` by `(z, x) ↦ 3 z + tr x`, so that
`𝔷` acts by the non-zero character `ψ = 3`, `𝔤′` acts non-trivially (through the trace), and `U(𝔤′)`
acts by scalars (`W` is one-dimensional). The twist is by `φ(z, x) = 5 z` (a character of `𝔤` vanishing
on `𝔤′`); the twisted `ψ′ = 8`.
-/

@[expose] public section

open UniversalEnvelopingAlgebra Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace AutomorphicPeriods.InducedFunctionals.Centre

abbrev Gl2 := Matrix (Fin 2) (Fin 2) ℚ

/-- The representation `(z, x) ↦ (3 z + tr x) · id` of `ℚ × 𝔤𝔩₂(ℚ)` on `ℚ`. -/
noncomputable def witnessRep : ℚ × Gl2 →ₗ⁅ℚ⁆ Module.End ℚ ℚ where
  toFun p := (3 * p.1 + trace p.2) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, trace_add]; rw [← add_smul]; ring_nf
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, trace_smul, smul_eq_mul, RingHom.id_apply]
    rw [← smul_assoc]; congr 1; ring
  map_lie' {x y} := by
    have h1 : ⁅x.1, y.1⁆ = (0 : ℚ) := by
      rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    have h2 : trace ⁅x.2, y.2⁆ = (0 : ℚ) := by
      rw [LieRing.of_associative_ring_bracket, trace_sub, trace_mul_comm, sub_self]
    simp only [LieAlgebra.Prod.bracket_apply, h1, h2, mul_zero, add_zero, zero_smul]
    ext
    simp [LieRing.of_associative_ring_bracket, mul_comm]

/-- `ψ = 3`. -/
def witnessψ : ℚ →ₗ[ℚ] ℚ := (3 : ℚ) • LinearMap.id

theorem witnessψ_lie (x y : ℚ) : witnessψ ⁅x, y⁆ = 0 := by
  simp [witnessψ, LieRing.of_associative_ring_bracket, mul_comm]

/-- `𝔷 = ℚ` is abelian (local instance). -/
local instance witnessZ_abelian : IsLieAbelian ℚ :=
  ⟨fun x y => by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]⟩

/-- `χ′(c) := (ρ|_{𝔤′}(c))(1)`: on the one-dimensional `W`, every endomorphism is a scalar. -/
noncomputable def witnessχ (c : UniversalEnvelopingAlgebra ℚ Gl2) : ℚ := repB witnessRep c 1

theorem witnessχ_spec (c : UniversalEnvelopingAlgebra ℚ Gl2) :
    repB witnessRep c = algebraMap ℚ (Module.End ℚ ℚ) (witnessχ c) := by
  ext
  simp [witnessχ, Algebra.algebraMap_eq_smul_one]

/-- The hypotheses of `centre_acts` hold and the conclusion is non-trivial: the central element
`ι(1, 0)` acts by `3 ≠ 0`. -/
theorem centre_witness :
    (∀ z, witnessRep (z, 0) = algebraMap ℚ _ (witnessψ z)) ∧
    repU witnessRep (ι ℚ ((1 : ℚ), (0 : Gl2))) =
      algebraMap ℚ _ (witnessχ (evPsi witnessψ witnessψ_lie (ι ℚ ((1 : ℚ), (0 : Gl2))))) ∧
    witnessχ (evPsi witnessψ witnessψ_lie (ι ℚ ((1 : ℚ), (0 : Gl2)))) = 3 := by
  have hρ : ∀ z, witnessRep (z, 0) = algebraMap ℚ _ (witnessψ z) := by
    intro z; ext; simp [witnessRep, witnessψ, Algebra.algebraMap_eq_smul_one]
  refine ⟨hρ, ?_, ?_⟩
  · refine centre_acts witnessRep witnessψ ⟨hρ⟩ witnessχ
      ⟨fun c _ => witnessχ_spec c⟩ ?_
    exact fun u => iota_central (L := ℚ × Gl2) (k := ℚ) ((1 : ℚ), (0 : Gl2))
      (fun y => by ext <;> simp [LieRing.of_associative_ring_bracket, mul_comm]) u
  · rw [evPsi_ι]
    simp [witnessχ, repB, witnessψ, Algebra.algebraMap_eq_smul_one]

/-- A central element with a non-trivial `𝔤′`-part: `z = ι(1,0) · ι(0,1)` (the product of the central
elements `ι(1,0) ∈ 𝔷` and `ι(0,1)`, `1 ∈ 𝔤𝔩₂` the identity matrix, central in `𝔤`). `centre_acts` is applied to
it: it acts by `ψ(1) · tr(1) = 3 · 2 = 6`. (`W = ℚ` is one-dimensional, so `hχ` is automatic; a witness
with `dim W > 1` needs Schur's lemma for `U(𝔤𝔩₂)` and is not formalized.) -/
theorem centre_witness_prod :
    repU witnessRep (ι ℚ ((1 : ℚ), (0 : Gl2)) * ι ℚ ((0 : ℚ), (1 : Gl2))) =
      algebraMap ℚ _ (witnessχ (evPsi witnessψ witnessψ_lie
        (ι ℚ ((1 : ℚ), (0 : Gl2)) * ι ℚ ((0 : ℚ), (1 : Gl2))))) ∧
    witnessχ (evPsi witnessψ witnessψ_lie
        (ι ℚ ((1 : ℚ), (0 : Gl2)) * ι ℚ ((0 : ℚ), (1 : Gl2)))) = 6 := by
  have hρ : ∀ z, witnessRep (z, 0) = algebraMap ℚ _ (witnessψ z) := by
    intro z; ext; simp [witnessRep, witnessψ, Algebra.algebraMap_eq_smul_one]
  have c1 : ∀ u, ι ℚ ((1 : ℚ), (0 : Gl2)) * u = u * ι ℚ ((1 : ℚ), (0 : Gl2)) := fun u =>
    (iota_central (L := ℚ × Gl2) (k := ℚ) ((1 : ℚ), (0 : Gl2))
      (fun y => by ext <;> simp [LieRing.of_associative_ring_bracket, mul_comm]) u).symm
  have c2 : ∀ u, ι ℚ ((0 : ℚ), (1 : Gl2)) * u = u * ι ℚ ((0 : ℚ), (1 : Gl2)) := fun u =>
    (iota_central (L := ℚ × Gl2) (k := ℚ) ((0 : ℚ), (1 : Gl2))
      (fun y => by
        ext <;> simp [LieRing.of_associative_ring_bracket]) u).symm
  refine ⟨?_, ?_⟩
  · refine centre_acts witnessRep witnessψ ⟨hρ⟩ witnessχ
      ⟨fun c _ => witnessχ_spec c⟩ ?_
    intro u
    rw [← mul_assoc, ← c1 u, mul_assoc, ← c2 u, ← mul_assoc]
  · rw [map_mul, evPsi_ι, evPsi_ι]
    simp [witnessχ, repB, witnessψ, witnessRep, Algebra.algebraMap_eq_smul_one]
    norm_num

/-- The twist by `φ = 5 · fst` (vanishing on `𝔤′`) shifts the character to `8 = 3 + 5` on `𝔷`. -/
noncomputable def witnessφ : ℚ × Gl2 →ₗ[ℚ] ℚ := (5 : ℚ) • LinearMap.fst ℚ ℚ Gl2

theorem witnessφ_lie (x y : ℚ × Gl2) : witnessφ ⁅x, y⁆ = 0 := by
  simp [witnessφ, LieRing.of_associative_ring_bracket, mul_comm]

/-- `centre_acts_twist` applied to the witness (`φ = 5 · fst`, `φ(0, g) = 0`, `χ′ = witnessχ`): the
central element `ι(1, 0)` acts on the twist by `χ′(evPsi (ψ + φ|_𝔷) ι(1, 0)) = 3 + 5 = 8`. -/
theorem twist_witness :
    repU (twistRep witnessRep witnessφ witnessφ_lie) (ι ℚ ((1 : ℚ), (0 : Gl2))) =
      algebraMap ℚ _ (8 : ℚ) := by
  have hρ : ∀ z, witnessRep (z, 0) = algebraMap ℚ _ (witnessψ z) := by
    intro z; ext; simp [witnessRep, witnessψ, Algebra.algebraMap_eq_smul_one]
  have hφ' : ∀ g : Gl2, witnessφ (0, g) = 0 := fun g => by simp [witnessφ]
  rw [centre_acts_twist witnessRep witnessψ witnessψ_lie ⟨hρ⟩ witnessχ ⟨fun c _ => witnessχ_spec c⟩
    witnessφ witnessφ_lie hφ' (fun u => iota_central (L := ℚ × Gl2) (k := ℚ) ((1 : ℚ), (0 : Gl2))
      (fun y => by ext <;> simp [LieRing.of_associative_ring_bracket, mul_comm]) u), evPsi_ι]
  congr 1
  simp [witnessχ, repB, witnessψ, witnessφ, Algebra.algebraMap_eq_smul_one]
  norm_num

end AutomorphicPeriods.InducedFunctionals.Centre
