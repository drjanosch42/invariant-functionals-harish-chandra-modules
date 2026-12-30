module

public import AutomorphicPeriods.HCMultiplicityOne.RSComplex.Positivity

/-!
# `𝔲_𝒞 ⊆ N_𝒞^*` as `T_𝒞`-modules (proof of Proposition 8.27 of [MultOne]
(ii))

Paper labels: Proposition 8.27 of [MultOne] (ii) ("An element `X` of `𝔲_𝒞` is a nilpotent
element of
`𝔟_{y₊}` and of `Lie B_n`, hence lies in `𝔲_{y₊}` and in `𝔫_n`; as `pr∘X|_{V₂⁺} = X`, `(X, -X) ∈ N_𝒞^*`").
In the coordinates of Model.lean, `X ↦ ξ = X ⊕ 0` (extension by `0` on `e₀`) is the linear map `incl`:
`x_{ς⁻¹ i, ς⁻¹ j} = X_{ij}`, `x_{ς⁻¹ i, k₀} = Σ_{j∈𝖲} X_{ij}`, `x_{k₀, ·} = 0`. It is injective, lands in `N^{+,*}`
and preserves weights, whence `mult_𝔲(β) ≤ mult_{N^{+,*}}(β)` for every weight `β`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RSComplex

open AutomorphicPeriods.HCMultiplicityOne.GGP

variable {p : ℕ} (d : OrbitDatum p) (K : Type*) [Field K]

/-- The coordinates of `ξ = X ⊕ 0` in the basis `c_k ⊗ c_m^*`. -/
def inclFun (X : CoefU p K) : Coef p K
  | some i, some j => X i j
  | some i, none => ∑ j ∈ Finset.univ.filter (fun j : Fin p => (j : ℕ) ∈ d.S), X i j
  | none, _ => 0

/-- `X ↦ X ⊕ 0`, as a linear map. -/
def incl : CoefU p K →ₗ[K] Coef p K where
  toFun := inclFun d K
  map_add' := by
    intro X Y
    funext a b
    cases a <;> cases b <;> simp [inclFun, Finset.sum_add_distrib]
  map_smul' := by
    intro c X
    funext a b
    cases a <;> cases b <;> simp [inclFun, Finset.mul_sum]

theorem incl_injective : Function.Injective (incl d K) := by
  intro X Y h
  funext i j
  have := congrFun (congrFun h (some i)) (some j)
  simpa [incl, inclFun] using this

/-- On `𝔲_𝒞`, the entries `X_{ij}` with `j ∈ 𝖲` summed over the filter agree with the condition of `Ustar`. -/
theorem sum_S_eq_zero {X : CoefU p K} (hX : X ∈ Ustar d K) (i : Fin p) (hi : d.k0 < d.sinv i) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin p => (j : ℕ) ∈ d.S), X i j = 0 := by
  by_cases hiS : (i : ℕ) ∈ d.S
  · apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_filter] at hj
    apply hX.1
    intro hp
    exact d.S_anti i hiS j hj.2 hp
  · have h2 := hX.2 i hi hiS
    rw [← h2]
    symm
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.1⟩
    · intro j hj hj'
      have hjS : (j : ℕ) ∈ d.S := (Finset.mem_filter.mp hj).2
      apply hX.1
      intro hp
      exact hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS, hp⟩)

/-- `X ∈ 𝔲_𝒞 ⇒ X ⊕ 0 ∈ N^{+,*}_𝒞`: the support condition (`X ∈ 𝔲_{y₊}`, using that `𝔲_𝒞` lies in `𝔟_{y₊}`:
`X_{ij} ≠ 0 ⇒ i ≺ j`, and `Σ_{j∈𝖲} X_{ij} = 0` if `ς⁻¹ i > k₀`) and `pr∘ξ|_{V₂⁺} = X ∈ 𝔫_p`.
Source: Proposition 8.27 of [MultOne] (ii). -/
theorem incl_mem_Nstar {X : CoefU p K} (hX : X ∈ Ustar d K) : incl d K X ∈ Nstar d K := by
  refine ⟨fun a b hlt => ?_, fun i j hji => ?_⟩
  · cases a with
    | none => rfl
    | some i =>
      cases b with
      | none =>
        simp only [posn] at hlt
        have hk : d.k0 < d.sinv i := by
          have := d.sinv_ne i i.2; omega
        simpa [incl, inclFun] using sum_S_eq_zero d K hX i hk
      | some j =>
        simp only [posn] at hlt
        simp only [incl, LinearMap.coe_mk, AddHom.coe_mk, inclFun]
        apply hX.1
        intro hp
        exact hlt hp.2
  · unfold eqN
    have h1 : (if d.sinv i < d.sinv j then incl d K X (some i) (some j) else 0) = 0 := by
      split_ifs
      · simp only [incl, LinearMap.coe_mk, AddHom.coe_mk, inclFun]
        apply hX.1
        intro hp
        have := hp.1
        rw [Fin.le_def] at hji
        omega
      · rfl
    have h2 : (if (i : ℕ) ∈ d.S ∧ d.k0 < d.sinv j then incl d K X none (some j) else 0) = 0 := by
      split_ifs <;> rfl
    rw [h1, h2, add_zero]

/-- `X ⊕ 0` has the weight of `X`: if `X ∈ 𝔲_𝒞` is supported on `E_{ij}` of weight `β`, so is `X ⊕ 0` (the column
`k₀` carries `Σ_{j∈𝖲} X_{ij}` of weight `e_i - 0 = e_i - e_j`, `e_j = 0` for `j ∈ 𝖲`).
Source: Proposition 8.27 of [MultOne] (ii). -/
theorem incl_mem_Wsp {β : Wt p} {X : CoefU p K} (hX : X ∈ WspU d K β) : incl d K X ∈ Wsp d K β := by
  intro a b hab
  cases a with
  | none => exact absurd (by simp [incl, inclFun]) hab
  | some i =>
    cases b with
    | none =>
      have hs : ∑ j ∈ Finset.univ.filter (fun j : Fin p => (j : ℕ) ∈ d.S), X i j ≠ 0 := by
        simpa [incl, inclFun] using hab
      obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      have hjS : (j : ℕ) ∈ d.S := (Finset.mem_filter.mp hj).2
      have := hX i j hne
      simp only [wpos]
      rw [← this]
      simp [ev, hjS]
    | some j =>
      have : X i j ≠ 0 := by simpa [incl, inclFun] using hab
      exact hX i j this

/-- **`𝔲_𝒞 ⊆ N_𝒞^*` as weight multisets** (Proposition 8.27 of [MultOne] (ii)):
`mult_𝔲(β) ≤ mult_{N^{+,*}}(β)` for every
weight `β`, from the injective weight-preserving map `incl`.
Source: Proposition 8.27 of [MultOne] (ii). -/
theorem multU_le_multN (β : Wt p) : multU d K β ≤ multN d K β := by
  unfold multU multN
  let g : ↥(Ustar d K ⊓ WspU d K β) →ₗ[K] ↥(Nstar d K ⊓ Wsp d K β) :=
    (incl d K).restrict (fun X hX => ⟨incl_mem_Nstar d K hX.1, incl_mem_Wsp d K hX.2⟩)
  have hg : Function.Injective g := by
    intro X Y h
    apply Subtype.ext
    apply incl_injective d K
    have := congrArg Subtype.val h
    exact this
  exact LinearMap.finrank_le_finrank_of_injective hg

theorem multU_pos {β : Wt p} (h : 0 < multU d K β) : 0 < phiHom d β :=
  multN_pos d K (lt_of_lt_of_le h (multU_le_multN d K β))

end AutomorphicPeriods.HCMultiplicityOne.RSComplex
