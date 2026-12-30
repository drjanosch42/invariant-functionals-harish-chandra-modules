module

public import AutomorphicPeriods.InducedFunctionals.Weights.RhoDominant
public import AutomorphicPeriods.InducedFunctionals.Weights.Nzero
public import AutomorphicPeriods.InducedFunctionals.Witness.TheoremN.NonVacuity
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Basis

/-!
# Non-vacuity witnesses

Case: "rhodominant at `𝔤𝔩_m`".

* **Lemma rhodominant** (`rhodominant_gl3`): `𝔤 = 𝔤𝔩₃(ℂ)`, `θ(X) = −J Xᵗ J` (`J` the antidiagonal), so
  `𝔨 = 𝔰𝔬(J) ≅ 𝔰𝔬₃`, `𝔰` the persymmetric matrices; `𝔮′ = 𝔟` the upper triangular Borel subalgebra (`θ`-stable),
  `𝔩′` the diagonal, `𝔲′` the strictly upper triangular matrices; `𝔱 = ℂH` with `H = diag(2, 0, −2)`,
  `E = E₀₁ − E₁₂`, `F = 2(E₁₀ − E₂₁)` (an `𝔰𝔩₂`-triple in `𝔨`). All hypotheses of `rhodominant` hold, and
  `U = 𝔲′ ∩ 𝔰 = ℂ(E₀₁ + E₁₂) ⊕ ℂE₀₂` is non-zero with `ad H` acting by `2` and `4` (`E01_add_E12_mem`,
  `E02_mem`, `adH_E02`), so `tr(ad H | U) = 6`; the conclusion is not vacuous.
* **Nzero**: `condE_zero`, `dist_zero` are unconditional; the (Br)-hypothesis `CondE → Hom_L(B, ε) ≠ 0` is satisfied
  by the witness `theoremN_witness`, in which `Hom_L(B, ε) ≠ 0` (`nzero_hBr_witness`).
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Weights.NonVacuity

open Module LinearMap LieAlgebra Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `𝔤𝔩₃(ℂ)`. -/
abbrev gl3 := Matrix (Fin 3) (Fin 3) ℂ

/-- `θ(X)_{ij} = −X_{2−j, 2−i}`, i.e. `θ(X) = −J Xᵗ J`. -/
def θ3 : gl3 →ₗ⁅ℂ⁆ gl3 where
  toFun X := Matrix.of fun i j => -X j.rev i.rev
  map_add' X Y := by ext i j; simp; ring
  map_smul' c X := by ext i j; simp
  map_lie' {X Y} := by
    ext i j
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.rev] <;> ring

theorem θ3_apply (X : gl3) (i j : Fin 3) : θ3 X i j = -X j.rev i.rev := rfl

/-- `𝔩′`: the diagonal matrices. -/
def diagSub : Submodule ℂ gl3 where
  carrier := {X | ∀ i j, i ≠ j → X i j = 0}
  add_mem' hX hY i j h := by simp [hX i j h, hY i j h]
  zero_mem' i j _ := rfl
  smul_mem' c X hX i j h := by simp [hX i j h]

/-- `𝔲′`: the strictly upper triangular matrices. -/
def upperSub : Submodule ℂ gl3 where
  carrier := {X | ∀ i j, j ≤ i → X i j = 0}
  add_mem' hX hY i j h := by simp [hX i j h, hY i j h]
  zero_mem' i j _ := rfl
  smul_mem' c X hX i j h := by simp [hX i j h]

/-- `H = diag(2, 0, −2)`. -/
def H3 : gl3 := !![2, 0, 0; 0, 0, 0; 0, 0, -2]
/-- `E = E₀₁ − E₁₂`. -/
def E3 : gl3 := !![0, 1, 0; 0, 0, -1; 0, 0, 0]
/-- `F = 2(E₁₀ − E₂₁)`. -/
def F3 : gl3 := !![0, 0, 0; 2, 0, 0; 0, -2, 0]

/-- `𝔱 = ℂH`. -/
def tSub : Submodule ℂ gl3 := ℂ ∙ H3

theorem hlu3 : ∀ x ∈ diagSub, ∀ y ∈ upperSub, ⁅x, y⁆ ∈ upperSub := by
  intro X hX Y hY i j hij
  have hX' : ∀ i j : Fin 3, i ≠ j → X i j = 0 := hX
  have hY' : ∀ i j : Fin 3, j ≤ i → Y i j = 0 := hY
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp_all

theorem huu3 : ∀ x ∈ upperSub, ∀ y ∈ upperSub, ⁅x, y⁆ ∈ upperSub := by
  intro X hX Y hY i j hij
  have hX' : ∀ i j : Fin 3, j ≤ i → X i j = 0 := hX
  have hY' : ∀ i j : Fin 3, j ≤ i → Y i j = 0 := hY
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp_all

theorem H3_mem_kFix : H3 ∈ kFix θ3 := by
  rw [mem_kFix]; ext i j; fin_cases i <;> fin_cases j <;> simp [θ3_apply, H3, Fin.rev]

theorem E3_mem_kFix : E3 ∈ kFix θ3 := by
  rw [mem_kFix]; ext i j; fin_cases i <;> fin_cases j <;> simp [θ3_apply, E3, Fin.rev]

theorem ht3 : tSub ≤ diagSub ⊓ kFix θ3 := by
  rw [tSub, Submodule.span_singleton_le_iff_mem, Submodule.mem_inf]
  refine ⟨fun i j h => ?_, H3_mem_kFix⟩
  fin_cases i <;> fin_cases j <;> simp [H3] at h ⊢

theorem E3_mem : E3 ∈ upperSub ⊓ kFix θ3 := by
  refine Submodule.mem_inf.mpr ⟨fun i j h => ?_, E3_mem_kFix⟩
  fin_cases i <;> fin_cases j <;> simp [E3] at h ⊢

theorem triple3 : IsSl2Triple H3 E3 F3 where
  h_ne_zero h := by have := congrFun (congrFun h 0) 0; simp [H3] at this
  lie_e_f := by
    ext i j; simp only [Ring.lie_def]
    fin_cases i <;> fin_cases j <;> simp [H3, E3, F3]
  lie_h_e_nsmul := by
    ext i j; simp only [Ring.lie_def]
    fin_cases i <;> fin_cases j <;> simp [H3, E3]
  lie_h_f_nsmul := by
    ext i j; simp only [Ring.lie_def]
    fin_cases i <;> fin_cases j <;> simp [H3, F3]

/-- **Lemma rhodominant at `𝔤𝔩₃`**: every hypothesis of `rhodominant` is satisfied. -/
theorem rhodominant_gl3 :
    ∃ n : ℕ, trace ℂ ↥(upperSub ⊓ sFix θ3)
      ((ad ℂ gl3 H3).restrict (adH_stable θ3 hlu3 ht3 (Submodule.mem_span_singleton_self H3))) = n :=
  rhodominant θ3 hlu3 huu3 ht3 triple3 (Submodule.mem_span_singleton_self H3) E3_mem

/-- `E₀₂ ∈ 𝔲′ ∩ 𝔰`. -/
theorem E02_mem : Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℂ) ∈ upperSub ⊓ sFix θ3 := by
  refine Submodule.mem_inf.mpr ⟨fun i j h => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at h ⊢
  · rw [mem_sFix]; ext i j; fin_cases i <;> fin_cases j <;> simp [θ3_apply, Fin.rev]

/-- `E₀₁ + E₁₂ ∈ 𝔲′ ∩ 𝔰`. -/
theorem E01_add_E12_mem :
    Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ) + Matrix.single 1 2 1 ∈ upperSub ⊓ sFix θ3 := by
  refine Submodule.mem_inf.mpr ⟨fun i j h => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at h ⊢
  · rw [mem_sFix]; ext i j; fin_cases i <;> fin_cases j <;> simp [θ3_apply, Fin.rev]

/-- `ad H · E₀₂ = 4 E₀₂`: the conclusion of `rhodominant_gl3` concerns a non-zero `U` with non-zero weights. -/
theorem adH_E02 : ad ℂ gl3 H3 (Matrix.single 0 2 1) = (4 : ℂ) • Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℂ) := by
  rw [ad_apply, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H3, Matrix.vecMul, dotProduct, Matrix.single_apply]; norm_num

/-! ### Nzero: the (Br)-hypothesis is satisfiable non-trivially -/

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- In the witness `theoremN_witness` of Theorem N, `Hom_L(B, ε) ≠ 0`, hence (Lemma A,
`homL_ne_bot_iff`)
`Hom_{L′}(B°, ε|_{L′}) ≠ 0`; so the input `hBrSO : Hyp.BranchingSO n k l …` of `nzero_real` is
satisfiable with a non-zero `Hom`, for the `𝔤𝔩₂`-module `B° = ℂ²`, `𝔫 = 0`, `H = 0`. -/
theorem nzero_hBr_witness (n : ℕ) (k l : ℕ → ℤ) :
    Hyp.BranchingSO n k l TheoremN.NonVacuity.ρZ ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ)
      TheoremN.NonVacuity.hB0_Z (⊥ : LieSubalgebra ℂ TheoremN.NonVacuity.gl) 0 :=
  ⟨fun _ _ => (homL_ne_bot_iff TheoremN.NonVacuity.hB0_Z
    (@iSupIndep_subsingleton _ _ _ QuotientGroup.subsingleton_quotient_top _)
    TheoremN.NonVacuity.htop_Z
    (fun g => ⟨g, Subgroup.mem_top _, 1, Subgroup.mem_top _, (mul_one g).symm⟩)).mp
    TheoremN.NonVacuity.theoremN_witness.2⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The input `hhw : Deferred.KTypeHighestWeight …` of `nzero_real` is satisfiable together with
`nzero_hBr_witness`: in the same `𝔤𝔩₂`-module `B° = ℂ²`, with `𝔫 = 0` and `H = 0`, the weight `0` is
a highest weight (vector `e₀`). -/
theorem ktype_witness (n : ℕ) :
    Deferred.KTypeHighestWeight TheoremN.NonVacuity.T (⊥ : LieSubalgebra ℂ TheoremN.NonVacuity.gl)
      0 n 0 :=
  ⟨⟨⟨Pi.single 0 1, trivial⟩, fun h => TheoremN.NonVacuity.e0_ne_zero (congrArg Subtype.val h),
    fun x hx => by rw [(LieSubalgebra.mem_bot x).mp hx, zero_lie],
    fun i _ => by simp⟩⟩

end AutomorphicPeriods.InducedFunctionals.Weights.NonVacuity
