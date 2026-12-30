module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremU.OpenOrbit
public import AutomorphicPeriods.HCMultiplicityOne.TheoremU.Cone

/-!
# Non-vacuity of Theorem 7.1 of [MultOne], Corollary 7.3 of [MultOne] and
Corollary 7.2 of [MultOne]

`UW`: `V = ℚ^4` with the dot product, `θ = diag(1, 1, -1, -1)`, `𝔥' = {x₃ = 0}` (so `𝔩' = ⟨e₀, e₁⟩`,
`𝔰_{H'} = ⟨e₂⟩`, `𝔰' = ⟨e₂, e₃⟩`), `pr = diag(1,1,1,0)`, `𝔟_π = 𝔟_σ = ⟨e₀, e₂⟩` (`θ`-stable, `𝔟_σ ⊆ 𝔥'`),
`𝔲_π = 𝔟_π^⊥ = ⟨e₁, e₃⟩`, `𝔲_σ = 𝔥' ∩ 𝔟_σ^⊥ = ⟨e₁⟩`. Then `Ξ = ⟨e₁, e₃⟩`, `Ξ ∩ 𝔨' = ⟨e₁⟩`,
`Ξ ∩ 𝔰' = ⟨e₃⟩`, `R_y = ⟨e₂⟩`, every space in the theorem is
non-zero (`witness_nonzero`; the dimensions of `N_y`, `Z_y` are not computed in Lean). `cor_openorbitU` and a non-identity
`USymm` are not instantiated. The datum satisfies all fields of `UDatum` (U0 included),
so the statements are not vacuous. For the cone, three small examples in `ℤ²` (a cone with a positive
cocharacter and `ν` outside, `ν` inside, and a non-trivial relation).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremU

open Module

namespace NV

abbrev Q4 := Fin 4 → ℚ

/-- The dot product as a bilinear form. -/
def Bd : Q4 →ₗ[ℚ] Q4 →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => ∑ i, x i * y i)
    (fun x x' y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc])
    (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])

theorem Bd_apply (x y : Q4) : Bd x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [Bd, Fin.sum_univ_four]

/-- Linear map `x ↦ (x₀, x₁, c₂ x₂, c₃ x₃)`. -/
def diag4 (c2 c3 : ℚ) : Q4 →ₗ[ℚ] Q4 where
  toFun x := ![x 0, x 1, c2 * x 2, c3 * x 3]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_left_comm]

@[simp] theorem diag4_apply (c2 c3 : ℚ) (x : Q4) :
    diag4 c2 c3 x = ![x 0, x 1, c2 * x 2, c3 * x 3] := rfl

def hW : Submodule ℚ Q4 := LinearMap.ker (LinearMap.proj 3)
def bW : Submodule ℚ Q4 := LinearMap.ker (LinearMap.proj 1) ⊓ LinearMap.ker (LinearMap.proj 3)
def uπW : Submodule ℚ Q4 := LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj 2)
def uσW : Submodule ℚ Q4 :=
  LinearMap.ker (LinearMap.proj 0) ⊓ LinearMap.ker (LinearMap.proj 2) ⊓ LinearMap.ker (LinearMap.proj 3)

theorem mem_hW {x : Q4} : x ∈ hW ↔ x 3 = 0 := by simp [hW]
theorem mem_bW {x : Q4} : x ∈ bW ↔ x 1 = 0 ∧ x 3 = 0 := by simp [bW]
theorem mem_uπW {x : Q4} : x ∈ uπW ↔ x 0 = 0 ∧ x 2 = 0 := by simp [uπW]
theorem mem_uσW {x : Q4} : x ∈ uσW ↔ (x 0 = 0 ∧ x 2 = 0) ∧ x 3 = 0 := by simp [uσW]

/-- The witness datum. -/
def UW : UDatum ℚ Q4 where
  B := Bd
  θ := diag4 (-1) (-1)
  h := hW
  pr := diag4 1 0
  bπ := bW
  bσ := bW
  uπ := uπW
  uσ := uσW
  B_symm x y := by simp only [Bd_apply]; ring
  B_nondeg x hx := by
    ext i
    fin_cases i
    · simpa [Bd_apply] using hx ![1, 0, 0, 0]
    · simpa [Bd_apply] using hx ![0, 1, 0, 0]
    · simpa [Bd_apply] using hx ![0, 0, 1, 0]
    · simpa [Bd_apply] using hx ![0, 0, 0, 1]
  θ_invol x := by ext i; fin_cases i <;> simp
  θ_inv x y := by simp only [Bd_apply, diag4_apply]; simp
  h_θ x hx := by rw [mem_hW] at *; simp [hx]
  h_nondeg x hx h0 := by
    rw [mem_hW] at hx
    ext i
    fin_cases i
    · simpa [Bd_apply, hx] using h0 ![1, 0, 0, 0] (by simp [mem_hW])
    · simpa [Bd_apply, hx] using h0 ![0, 1, 0, 0] (by simp [mem_hW])
    · simpa [Bd_apply, hx] using h0 ![0, 0, 1, 0] (by simp [mem_hW])
    · simpa using hx
  pr_mem x := by rw [mem_hW]; simp
  pr_id x hx := by rw [mem_hW] at hx; ext i; fin_cases i <;> simp [hx]
  pr_B x y hy := by rw [mem_hW] at hy; simp [Bd_apply, hy]
  bπ_θ x hx := by rw [mem_bW] at *; simp [hx]
  bσ_θ x hx := by rw [mem_bW] at *; simp [hx]
  bσ_le x hx := by rw [mem_bW] at hx; rw [mem_hW]; exact hx.2
  uπ_mem x := by
    rw [mem_uπW]
    constructor
    · rintro ⟨h0, h2⟩ y hy
      rw [mem_bW] at hy
      simp [Bd_apply, h0, h2, hy.1, hy.2]
    · intro h
      have h0 := h ![1, 0, 0, 0] (by simp [mem_bW])
      have h2 := h ![0, 0, 1, 0] (by simp [mem_bW])
      simp [Bd_apply] at h0 h2
      exact ⟨h0, h2⟩
  uσ_mem x := by
    rw [mem_uσW, mem_hW]
    constructor
    · rintro ⟨⟨h0, h2⟩, h3⟩
      refine ⟨h3, fun y hy => ?_⟩
      rw [mem_bW] at hy
      simp [Bd_apply, h0, h2, hy.1, hy.2]
    · rintro ⟨h3, h⟩
      have h0 := h ![1, 0, 0, 0] (by simp [mem_bW])
      have h2 := h ![0, 0, 1, 0] (by simp [mem_bW])
      simp [Bd_apply] at h0 h2
      exact ⟨⟨h0, h2⟩, h3⟩

/-- `e₁ ∈ Ξ ∩ 𝔨'`, `e₃ ∈ Ξ ∩ 𝔰'`, `e₂ ∈ R_y` (all non-zero), and the corresponding elements of
`N_𝒞^*` and `Z_y` given by Theorem U. -/
theorem witness_nonzero :
    (![0, 1, 0, 0] : Q4) ∈ UW.Xi ⊓ UW.kk ∧ (![0, 0, 0, 1] : Q4) ∈ UW.Xi ⊓ UW.ss ∧
    (![0, 0, 1, 0] : Q4) ∈ UW.Ry ∧
    UW.Φm ![0, 1, 0, 0] ∈ UW.NstarC ∧ UW.Φp ![0, 0, 0, 1] ∈ UW.Zy ∧
    UW.Φm ![0, 1, 0, 0] ≠ 0 ∧ UW.Φp ![0, 0, 0, 1] ≠ 0 := by
  have hXk : (![0, 1, 0, 0] : Q4) ∈ UW.Xi ⊓ UW.kk := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show _ ∈ uπW; rw [mem_uπW]; simp
    · show UW.pr _ ∈ uσW; rw [mem_uσW]; simp [UW]
    · exact (UW.mem_kk).2 (by ext i; fin_cases i <;> simp [UW])
  have hXs : (![0, 0, 0, 1] : Q4) ∈ UW.Xi ⊓ UW.ss := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show _ ∈ uπW; rw [mem_uπW]; simp
    · show UW.pr _ ∈ uσW; rw [mem_uσW]; simp [UW]
    · exact (UW.mem_ss).2 (by ext i; fin_cases i <;> simp [UW])
  refine ⟨hXk, hXs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [UDatum.mem_Ry]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show _ ∈ hW; rw [mem_hW]; simp
    · exact (UW.mem_ss).2 (by ext i; fin_cases i <;> simp [UW])
    · show _ ∈ bW; rw [mem_bW]; simp
    · show _ ∈ bW; rw [mem_bW]; simp
  · rw [← UW.thmU_two_N]; exact ⟨_, hXk, rfl⟩
  · rw [← UW.thmU_two_Z]; exact ⟨_, hXs, rfl⟩
  · intro h
    have := congrArg Prod.fst h
    simp [UDatum.Φm_apply] at this
  · intro h
    have := congrArg Prod.fst h
    simp [UDatum.Φp_apply] at this

end NV

/-! ### Cone examples (`r = 2`) -/

namespace NVCone

/-- `A = {e₀, e₁}`, `B = {(1, -1)}`: there is a cocharacter (`φ = (1, 1)`), so `NoRel` holds; `ν = (-1, -1)` is
outside the cone and `LP⁺` holds with `ν` (taking `wL = ν`, `sN = sZ = 0`); `ν = (1, 0)` is inside. -/
def A : Fin 2 → Wt 2 := ![![1, 0], ![0, 1]]
def B : Fin 1 → Wt 2 := ![![1, -1]]

theorem exists_phi : ∃ φ : Wt 2, CondAB A B φ :=
  ⟨![1, 1], fun α => by fin_cases α <;> simp [A, pair, Fin.sum_univ_two],
    fun β => by fin_cases β; simp [B, pair, Fin.sum_univ_two]⟩

theorem noRel : NoRel A B := (cone_ii A B).1 exists_phi

theorem lp_plus_example :
    ∃ φ : Wt 2, CondAB A B φ ∧ MPlus φ ![-1, -1] 0 0 :=
  (cone_iii A B noRel _ _ _).2 (by
    rintro ⟨c, hc, hb⟩
    have h0 := hb 0
    have h1 := hb 1
    have c0 := hc (Sum.inl 0)
    have c1 := hc (Sum.inl 1)
    have c2 := hc (Sum.inr 0)
    simp [nuC, wQ, gens, A, B, Fin.sum_univ_two] at h0 h1
    linarith)

theorem inCone_example : InConeAB A B (nuC ![1, 0] 0 0) := by
  refine ⟨fun o => if o = Sum.inl 0 then 1 else 0, fun o => by show 0 ≤ (if o = Sum.inl 0 then (1 : ℚ) else 0); split_ifs <;> simp, fun j => ?_⟩
  fin_cases j <;> simp [nuC, wQ, gens, A, B]

/-- Hence no `φ` satisfies (a)–(d) and (M⁺) for this `ν`. -/
theorem no_lp_plus_example : ¬ ∃ φ : Wt 2, CondAB A B φ ∧ MPlus φ ![1, 0] 0 0 := fun h =>
  ((cone_iii A B noRel _ _ _).1 h) inCone_example

/-- A non-trivial relation: `A = {(1, 0), (-1, 0)}` has no cocharacter. -/
def A2 : Fin 2 → Wt 2 := ![![1, 0], ![-1, 0]]

theorem no_phi : ¬ ∃ φ : Wt 2, CondAB A2 (fun _ : Empty => (0 : Wt 2)) φ := by
  rw [cone_ii]
  rintro h
  apply h
  refine ⟨fun _ => 1, fun e => e.elim, fun _ => zero_le_one, fun e => e.elim, ⟨0, one_ne_zero⟩, fun j => ?_⟩
  fin_cases j <;> simp [A2, Fin.sum_univ_two]

end NVCone

end AutomorphicPeriods.HCMultiplicityOne.TheoremU
