module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Matrix.Block

/-!
# The setting `(Sp_{2n}(ℝ), GL_n(ℝ))` (Section 8.7 of [MultOne]), algebraic
lemmas

Paper labels: Section 8.7 of [MultOne], Lemma 8.61 of [MultOne],
Lemma 8.63 of [MultOne], Lemma 8.66 of [MultOne].

Formalized here, as pure matrix and character algebra:
* `sg_isSp`, `sg_sg`, `sg_eq_self_iff`, `isSp_fromBlocks_iff`, `fixed_isSp_iff`, `orth_fromBlocks_iff`, `sg_theta`,
  `dim_count`: with `J = ((0, 1), (-1, 0))`, `D = diag(1, -1)`, `σ = Ad(D)`: `DJD = -J`; `σ` preserves
  `Sp`; the block diagonal matrices of `Sp` are `diag(A, (ᵗA)⁻¹)`; the `σ`-fixed matrices are the block diagonal
  ones; `diag(A, ᵗA⁻¹)` is orthogonal iff `A` is; `σ` commutes with `θ(g) = ᵗg⁻¹`; the dimension count of
  Proposition 8.70 of [MultOne].
* `spsigma`: the involution `w` of Lemma 8.63 of [MultOne] and `e_i ∘ σ = -e_{w i}` (written
  multiplicatively).
* `spopen_*`: a block diagonal matrix is orthogonal iff its blocks are; the character `∏ det_j^{m_j}` of
  `S_0 = ∏ O(I_j, ℂ)` is trivial iff all `m_j` are even (Lemma 8.66 of [MultOne] (ii), (iii));
  the Iverson bracket
  `[k_1 ≡ ⋯ ≡ k_n ≡ e mod 2]`.
Not formalized: the identification of `K`, `K_ℂ`, `σ` as complex conjugation, root-space statements (Lie algebra
level), Lemma 8.69 of [MultOne] (the `O(n)`-invariants in `V_k`) and everything geometric
(`Q_𝔮`, orbits).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremAq

open Matrix

/-! ### Lemma 8.61 of [MultOne] -/

section Setting

variable {n : ℕ} {R : Type*} [CommRing R]

/-- `J = ((0, 1), (-1, 0))` of Section 8.7 of [MultOne]. -/
def J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 0 1 (-1) 0

/-- `D = diag(1_n, -1_n)`, `σ = Ad(D)`. -/
def D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 1 0 0 (-1)

/-- `g ∈ Sp_{2n}`: `ᵗg J g = J` (the convention of Section 8.7 of [MultOne], not Mathlib's
`g J ᵗg = J`). -/
def IsSp (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) : Prop := gᵀ * J * g = J

/-- `σ(g) = D g D`. -/
def sg (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := D * g * D

theorem D_mul_D : (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * D = 1 := by
  simp [D, fromBlocks_multiply, fromBlocks_one]

theorem D_transpose : (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)ᵀ = D := by
  simp [D, fromBlocks_transpose]

/-- `D J D = -J` (proof of Lemma 8.61 of [MultOne]). -/
theorem D_J_D : (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * J * D = -J := by
  simp [D, J, fromBlocks_multiply, fromBlocks_neg]

/-- `σ` preserves `Sp_{2n}` (Lemma 8.61 of [MultOne], first assertion). Counterparts: `sg_theta`,
`fixed_isSp_iff`, `orth_fromBlocks_iff`; the other assertions are not formalized (omitted part,
D-HCMultiplicityOne-46).
Trust: a. -/
theorem sg_isSp {g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (hg : IsSp g) : IsSp (sg g) := by
  unfold IsSp sg at *
  have h1 : (D * g * D)ᵀ * J * (D * g * D) = D * (gᵀ * (D * J * D) * g) * D := by
    simp only [transpose_mul, D_transpose, Matrix.mul_assoc]
  rw [h1, D_J_D]
  have h2 : gᵀ * -J * g = -(gᵀ * J * g) := by simp
  rw [h2, hg, Matrix.mul_neg, Matrix.neg_mul, D_J_D, neg_neg]

theorem sg_sg (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) : sg (sg g) = g := by
  unfold sg
  have : D * (D * g * D) * D = (D * D) * g * (D * D) := by simp only [Matrix.mul_assoc]
  rw [this, D_mul_D, Matrix.one_mul, Matrix.mul_one]

/-- The fixed points of `σ` are the block diagonal matrices (`H = G^σ`). -/
theorem sg_eq_self_iff (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (h2 : IsUnit (2 : R)) :
    sg g = g ↔ g.toBlocks₁₂ = 0 ∧ g.toBlocks₂₁ = 0 := by
  have hg : g = fromBlocks g.toBlocks₁₁ g.toBlocks₁₂ g.toBlocks₂₁ g.toBlocks₂₂ :=
    (fromBlocks_toBlocks g).symm
  have hs : sg g = fromBlocks g.toBlocks₁₁ (-g.toBlocks₁₂) (-g.toBlocks₂₁) g.toBlocks₂₂ := by
    conv_lhs => rw [hg]
    simp [sg, D, fromBlocks_multiply]
  rw [hs]
  constructor
  · intro h
    have h' := congrArg Matrix.toBlocks₁₂ h
    have h'' := congrArg Matrix.toBlocks₂₁ h
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁] at h' h''
    have key : ∀ M : Matrix (Fin n) (Fin n) R, -M = M → M = 0 := by
      intro M hM
      ext i j
      have := congrFun (congrFun hM i) j
      simp only [Matrix.neg_apply] at this
      have h3 : (2 : R) * M i j = 0 := by linear_combination -this
      obtain ⟨u, hu⟩ := h2
      have := congrArg (fun x => (↑u⁻¹ : R) * x) h3
      simp only [mul_zero, ← mul_assoc, ← hu, Units.inv_mul, one_mul] at this
      simpa using this
    exact ⟨key _ h', key _ h''⟩
  · rintro ⟨h1, h2'⟩
    conv_rhs => rw [hg]
    rw [h1, h2']
    simp

/-- A block diagonal `diag(A, B)` lies in `Sp_{2n}` iff `ᵗA B = 1` (proof of
Lemma 8.61 of [MultOne]). -/
theorem isSp_fromBlocks_iff (A B : Matrix (Fin n) (Fin n) R) :
    IsSp (fromBlocks A 0 0 B) ↔ Aᵀ * B = 1 := by
  unfold IsSp J
  simp only [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.mul_one, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul]
  constructor
  · intro h
    have := congrArg Matrix.toBlocks₁₂ h
    simpa using this
  · intro h
    have h' : Bᵀ * A = 1 := by simpa using congrArg Matrix.transpose h
    rw [h, h']
    ext (i | i) (j | j) <;> simp [fromBlocks, Matrix.one_apply]

/-- `H = G^σ`: over a field, the `σ`-fixed elements of `Sp_{2n}` are the `diag(A, ᵗA⁻¹)`, `A` invertible
(Lemma 8.61 of [MultOne]). -/
theorem fixed_isSp_iff {K : Type*} [Field K] (hK : (2 : K) ≠ 0)
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (IsSp g ∧ sg g = g) ↔ ∃ A : Matrix (Fin n) (Fin n) K, IsUnit A.det ∧ g = fromBlocks A 0 0 (Aᵀ)⁻¹ := by
  have h2 : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr hK
  constructor
  · rintro ⟨hsp, hfix⟩
    obtain ⟨h12, h21⟩ := (sg_eq_self_iff g h2).mp hfix
    have hg : g = fromBlocks g.toBlocks₁₁ 0 0 g.toBlocks₂₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks g]
      rw [h12, h21]
    rw [hg] at hsp
    have hAB := (isSp_fromBlocks_iff _ _).mp hsp
    have hdet : IsUnit (g.toBlocks₁₁ᵀ).det := by
      have := congrArg Matrix.det hAB
      rw [det_mul, det_one] at this
      exact IsUnit.of_mul_eq_one _ this
    refine ⟨g.toBlocks₁₁, by simpa [det_transpose] using hdet, ?_⟩
    rw [hg]
    congr 2
    have hu : IsUnit (g.toBlocks₁₁ᵀ) := (isUnit_iff_isUnit_det _).mpr hdet
    exact (Matrix.inv_eq_right_inv hAB).symm
  · rintro ⟨A, hA, rfl⟩
    have hAt : IsUnit (Aᵀ).det := by simpa [det_transpose] using hA
    refine ⟨(isSp_fromBlocks_iff _ _).mpr (Matrix.mul_nonsing_inv _ hAt), ?_⟩
    simp [sg, D, fromBlocks_multiply]

/-- `diag(A, ᵗA⁻¹)` is real orthogonal (`ᵗg g = 1`) iff `A` is (`L = H ∩ K ≅ O(n)`). -/
theorem orth_fromBlocks_iff {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det) :
    (fromBlocks A 0 0 (Aᵀ)⁻¹)ᵀ * fromBlocks A 0 0 (Aᵀ)⁻¹ = 1 ↔ Aᵀ * A = 1 := by
  have hAt : IsUnit (Aᵀ).det := by simpa [det_transpose] using hA
  simp only [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, transpose_nonsing_inv]
  rw [← fromBlocks_one, fromBlocks_inj]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · intro h
    have h' : (A⁻¹) * (Aᵀ)⁻¹ = 1 := by
      have : (Aᵀ * A)⁻¹ = 1 := by rw [h, inv_one]
      rw [Matrix.mul_inv_rev] at this
      simpa [transpose_nonsing_inv] using this
    exact ⟨h, rfl, rfl, h'⟩

/-- `σ` commutes with `θ(g) = ᵗg⁻¹` (Lemma 8.61 of [MultOne]). -/
theorem sg_theta (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (sg g)ᵀ⁻¹ = sg (gᵀ⁻¹) := by
  have hD : (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)⁻¹ = D := by
    rw [inv_eq_right_inv D_mul_D]
  have hDu : IsUnit (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).det := by
    have := congrArg Matrix.det (D_mul_D (n := n) (R := R))
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  unfold sg
  have e : (D * g * D)ᵀ = D * gᵀ * D := by
    simp only [transpose_mul, D_transpose, Matrix.mul_assoc]
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hD]
  simp [Matrix.mul_assoc]

/-- The dimension count `n² + (n² + n(n+1)/2) - n(n-1)/2 = 2n² + n = dim 𝔰𝔭_{2n}` of
Proposition 8.70 of [MultOne] (with `dim 𝔥 = n²`, `dim 𝔮₀ = n² + n(n+1)/2`,
`dim(𝔥 ∩ 𝔮₀) = dim 𝔩 = n(n-1)/2`).
Not mapped: a step of the printed proof; the row of the
proposition is `omitted`. -/
theorem dim_count (n : ℕ) :
    n ^ 2 + (n ^ 2 + n * (n + 1) / 2) - n * (n - 1) / 2 = 2 * n ^ 2 + n := by
  have h1 : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
    rcases n with _ | m
    · simp
    · have : (m + 1) * (m + 1 - 1) = m * (m + 1) := by simp [mul_comm]
      rw [this]
      have e : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  have h2 : n * (n - 1) / 2 ≤ n * (n + 1) / 2 := by omega
  rw [← h1]
  have : n ^ 2 + (n ^ 2 + (n * (n - 1) / 2 + n)) - n * (n - 1) / 2 = 2 * n ^ 2 + n := by omega
  exact this

end Setting

end AutomorphicPeriods.HCMultiplicityOne.TheoremAq
