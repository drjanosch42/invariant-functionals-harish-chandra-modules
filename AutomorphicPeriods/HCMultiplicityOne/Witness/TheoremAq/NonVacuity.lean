module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremAq.Sp6Cor
public import AutomorphicPeriods.HCMultiplicityOne.TheoremAq.Sigma
public import AutomorphicPeriods.HCMultiplicityOne.TheoremAq.Setting
public import AutomorphicPeriods.HCMultiplicityOne.Witness.TheoremA.CoreNonVacuity

/-!
# Non-vacuity (Sp_4, Sp_6 instances and witnesses of the assembly)

* `NVSigma`: Lemma 8.63 of [MultOne] for `n = 2` (`Sp_4`), `T = ℂˣ × ℂˣ`: (a) `σ = inversion`,
  `β` standard (`w = id`);
  (b) `σ(t₁, t₂) = (t₂⁻¹, t₁⁻¹)`, `β` the swap form, for which `w` is the transposition (non-trivial).
* `NVSetting`: `Sp_2 ⊆ Sp_4` instances of `isSp_fromBlocks_iff` (`n = 1`, `A = 2`, `B = 1/2`), `dim_count` at `n = 2, 3`.
* `NVParity`: `S_0 = O(1) × O(1)` (Borel in `Sp_4`) and `O(2)` (the whole flag, `ξ = (1,1)`): invariants of the
  characters, `[k ≡ e]` computed (`1` and `0`).
* `NVSp6`: the `Sp_6` data of Corollary 8.68 of [MultOne] at `t = 1, 2`: `k`, the brackets.
* `NVAq`: witnesses for `theoremAq_two`, `theoremAq_three_pos` (`CoreNV` witnesses A and B, with `AqNumbers`), and for
  `theoremSp_of_parity`: witness A with `k = (2, 0)`, `e = 0` (bracket `1`, `Hom_{𝔥,L} ≠ 0`: the bound is attained),
  witness C (`X(x,y) = (0,x)`, `ε = -1`: `d_r = 0` for all `r`, bracket `0` for `k = (2, 1)`, `Hom_{𝔥,L} = 0 = Hom_H`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremAq

open Matrix Module AutomorphicPeriods.HCMultiplicityOne.TheoremA

/-! ### `spsigma` -/

namespace NVSigma

theorem he_inj : Function.Injective (![MonoidHom.fst ℂˣ ℂˣ, MonoidHom.snd ℂˣ ℂˣ] : Fin 2 → (ℂˣ × ℂˣ) →* ℂˣ) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (exfalso
       have := congrArg (fun f : (ℂˣ × ℂˣ) →* ℂˣ => ((f (-1, 1) : ℂˣ) : ℂ)) h
       simp at this
       norm_num at this)

/-- (a) `w = id`. -/
theorem witness_id : ∃ w : Fin 2 → Fin 2, (∀ i, w (w i) = i) ∧ (∀ i j, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j ≠ 0 ↔ j = w i) ∧
    ∀ i (t : ℂˣ × ℂˣ), (![MonoidHom.fst ℂˣ ℂˣ, MonoidHom.snd ℂˣ ℂˣ] i) ((invMonoidHom : (ℂˣ × ℂˣ) →* (ℂˣ × ℂˣ)) t) =
      ((![MonoidHom.fst ℂˣ ℂˣ, MonoidHom.snd ℂˣ ℂˣ] (w i)) t)⁻¹ := by
  refine spsigma (invMonoidHom) (fun t => by simp) ![MonoidHom.fst ℂˣ ℂˣ, MonoidHom.snd ℂˣ ℂˣ] ?_ 1 ?_ ?_ ?_
  · exact he_inj
  · intro i j; simp [Matrix.one_apply, eq_comm]
  · simp
  · intro t i j
    fin_cases i <;> fin_cases j <;> simp

/-- The swap form. -/
def Bswap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def σswap : (ℂˣ × ℂˣ) →* (ℂˣ × ℂˣ) :=
  MonoidHom.mk' (fun t => (t.2⁻¹, t.1⁻¹)) (fun a b => by ext <;> simp [mul_comm])

/-- (b) `w` is the transposition: `w 0 = 1`, `w 1 = 0`, and `e_0 ∘ σ = -e_1`. -/
theorem witness_swap : ∃ w : Fin 2 → Fin 2, (∀ i, w (w i) = i) ∧ w 0 = 1 ∧ w 1 = 0 ∧
    ∀ i (t : ℂˣ × ℂˣ), (![MonoidHom.fst ℂˣ ℂˣ, MonoidHom.snd ℂˣ ℂˣ] i) (σswap t) =
      ((![MonoidHom.fst ℂˣ ℂˣ, MonoidHom.snd ℂˣ ℂˣ] (w i)) t)⁻¹ := by
  obtain ⟨w, h1, h2, h3⟩ := spsigma σswap (fun t => by simp [σswap])
    ![MonoidHom.fst ℂˣ ℂˣ, MonoidHom.snd ℂˣ ℂˣ] he_inj Bswap (by
      intro i j; fin_cases i <;> fin_cases j <;> simp [Bswap]) (by simp [Bswap, det_fin_two]) (by
      intro t i j
      fin_cases i <;> fin_cases j <;> simp [Bswap, σswap])
  refine ⟨w, h1, ?_, ?_, h3⟩
  · exact ((h2 0 1).mp (by simp [Bswap])).symm
  · exact ((h2 1 0).mp (by simp [Bswap])).symm

end NVSigma

/-! ### The setting and the parity -/

namespace NVSetting

/-- `Sp_2 = SL_2`: `diag(2, 1/2) ∈ Sp_2(ℚ)`. -/
theorem sp2_diag : IsSp (fromBlocks (!![(2 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ) 0 0 (!![(1 / 2 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ)) := by
  rw [isSp_fromBlocks_iff]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

/-- `diag(2, 3)` is not in `Sp_2`. -/
theorem sp2_diag_not : ¬ IsSp (fromBlocks (!![(2 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ) 0 0 (!![(3 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ)) := by
  rw [isSp_fromBlocks_iff]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply] at this
  norm_num at this

example : 2 ^ 2 + (2 ^ 2 + 2 * (2 + 1) / 2) - 2 * (2 - 1) / 2 = 2 * 2 ^ 2 + 2 := dim_count 2
example : 3 ^ 2 + (3 ^ 2 + 3 * (3 + 1) / 2) - 3 * (3 - 1) / 2 = 2 * 3 ^ 2 + 3 := dim_count 3

end NVSetting

namespace NVParity

/-- `Sp_4`, Borel `ξ = (2, 1)`: `S_0 = O(1) × O(1)`, `μ = (2, 1)` (coordinates of `k`), `e = 0`: the invariants of
`(𝓛 ⊗ det^{-e})` vanish (`k ≢ 0`), and the bracket is `0`. -/
theorem borel_zero : Module.finrank ℂ (fixedLine (fun g : ∀ _ : Fin 2, OrthC 1 =>
    ∏ j, (g j).1.det ^ (![2, 1] j + 0 : ℤ))) = 0 := by
  rw [invDim_spopen (fun _ : Fin 2 => 1) (fun _ => Nat.one_pos)]
  apply iverson_of_false
  intro h
  have := h 1
  simp at this

/-- `k = (2, 0)`, `e = 0`: invariants of dimension `1`. -/
theorem borel_one : Module.finrank ℂ (fixedLine (fun g : ∀ _ : Fin 2, OrthC 1 =>
    ∏ j, (g j).1.det ^ (![2, 0] j + 0 : ℤ))) = 1 := by
  rw [invDim_spopen (fun _ : Fin 2 => 1) (fun _ => Nat.one_pos)]
  apply iverson_of_true
  intro j
  fin_cases j <;> simp

/-- `ξ = (1,1)`: one block `O(2)`, `μ = (3)`, `e = 0`: `0`; `e = 1`: `1`. -/
theorem o2_zero : Module.finrank ℂ (fixedLine (fun g : ∀ _ : Fin 1, OrthC 2 =>
    ∏ j, (g j).1.det ^ (![3] j + 0 : ℤ))) = 0 := by
  rw [invDim_spopen (fun _ : Fin 1 => 2) (fun _ => by norm_num)]
  apply iverson_of_false
  intro h
  have := h 0
  simp at this
  exact absurd this (by decide)

theorem o2_one : Module.finrank ℂ (fixedLine (fun g : ∀ _ : Fin 1, OrthC 2 =>
    ∏ j, (g j).1.det ^ (![3] j + 1 : ℤ))) = 1 := by
  rw [invDim_spopen (fun _ : Fin 1 => 2) (fun _ => by norm_num)]
  apply iverson_of_true
  intro j
  fin_cases j; simp; decide

/-- Brackets `[k ≡ e]` for `Sp_4`. -/
theorem brackets : parityInd ![2, 0] 0 = 1 ∧ parityInd ![2, 1] 0 = 0 ∧ parityInd ![3, 1] 1 = 1 := by
  refine ⟨iverson_of_true ?_, iverson_of_false ?_, iverson_of_true ?_⟩
  · intro i; fin_cases i <;> simp
  · intro h; have := h 1; simp at this
  · intro i; fin_cases i <;> simp

end NVParity

namespace NVSp6

theorem k_values : bottomK 1 ξ₁ = (4, 4, -3) ∧ bottomK 1 ξ₂ = (3, -4, -4) ∧ bottomK 1 ξ₃ = (4, 0, -4) ∧
    bottomK 2 ξ₃ = (5, 0, -5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bottomK_ξ₁]; norm_num
  · rw [bottomK_ξ₂]; norm_num
  · rw [bottomK_ξ₃]; norm_num
  · rw [bottomK_ξ₃]; norm_num

/-- `U(1,1) × Sp_2(ℝ)`: `t = 1`, `e = 0` gives `1`; `t = 2` gives `0`; `t = 1`, `e = 1` gives `0`. The two
`U(2,1)` cases give `0` for all `e`. -/
theorem brackets_sp6 : parityInd (coordsW (bottomK 1 ξ₃)) 0 = 1 ∧ parityInd (coordsW (bottomK 2 ξ₃)) 0 = 0 ∧
    parityInd (coordsW (bottomK 1 ξ₃)) 1 = 0 ∧ parityInd (coordsW (bottomK 1 ξ₁)) 1 = 0 ∧
    parityInd (coordsW (bottomK 1 ξ₂)) 0 = 0 := by
  refine ⟨?_, ?_, ?_, parity_ξ₁ 1 1, parity_ξ₂ 1 0⟩
  · rw [parity_ξ₃, iverson_of_true (by decide), iverson_of_true (by decide)]
  · rw [parity_ξ₃, iverson_of_false (by decide : ¬ Odd (2 : ℤ)), zero_mul]
  · rw [parity_ξ₃, iverson_of_false (by decide : ¬ Even (1 : ℤ)), mul_zero]

end NVSp6

/-! ### The assembly -/

namespace NVAq

open AutomorphicPeriods.HCMultiplicityOne.TheoremA.CoreNV AutomorphicPeriods.InducedFunctionals.Route2 AutomorphicPeriods.InducedFunctionals.Datum

/-- `AqNumbers` for witness A (`d₀ = 0`). -/
theorem numbersA : AqNumbers (fun _ : Unit => Xop) (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ)) Set.univ filW
    (gradedW Xop) 0 := ⟨hdA, hd0A⟩

/-- `AqNumbers` for witness B (`d₀ = 1`). -/
theorem numbersB : AqNumbers (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => sgn)
    (fun _ : Unit => (-1 : ℂ)) Set.univ filW (gradedW 0) 1 := ⟨hdB, hd0B⟩

/-- `theoremAq_two` at witness A: `Hom_{𝔥,L} = ℂ·pr₁`, a line, bijective onto `Hom_L(B, 1)`. -/
theorem witness_two :
    finrank ℂ (homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ))) = 1 ∧
    ∃ b ∈ filW 0, (ContinuousLinearMap.fst ℂ ℂ ℂ) b ≠ 0 := by
  have hΛ : (ContinuousLinearMap.fst ℂ ℂ ℂ) ∈ homH (sigmaW Xop) (psiW 1) := by
    intro h x
    rcases h with ⟨⟩ | ⟨⟩ <;> simp [sigmaW, psiW, Xop, sgn]
  have hΛ0 : (ContinuousLinearMap.fst ℂ ℂ ℂ) ≠ 0 := fun h => by
    simpa using congrArg (fun f : W →L[ℂ] ℂ => f (1, 0)) h
  have : FiniteDimensional ℂ (filW 0) := by
    show FiniteDimensional ℂ Fil0; infer_instance
  obtain ⟨-, -, -, -, h7, -, b, hb, hb0⟩ :=
    theoremAq_two (dψ := fun _ : Unit => (0 : ℂ)) numbersA GW (hdiffW Xop 1) ⟨hΛ, hΛ0⟩
  exact ⟨h7, b, hb, by simpa using hb0⟩

/-- `theoremAq_three_pos` at witness B (`d₀ = 1`): `Hom_L(B, ε) = 0` and `Λ = pr₂` vanishes on `B`. -/
theorem witness_three :
    homLB (fun _ : Unit => (-1 : ℂ)) (filW 0) ((gradedW 0).stable 0) = ⊥ ∧
    (∀ b ∈ filW 0, (ContinuousLinearMap.snd ℂ ℂ ℂ) b = 0) := by
  have hΛ : (ContinuousLinearMap.snd ℂ ℂ ℂ) ∈ homH (sigmaW 0) (psiW (-1)) := by
    intro h x
    rcases h with ⟨⟩ | ⟨⟩ <;> simp [sigmaW, psiW, sgn]
  have hΛ0 : (ContinuousLinearMap.snd ℂ ℂ ℂ) ≠ 0 := fun h => by
    simpa using congrArg (fun f : W →L[ℂ] ℂ => f (0, 1)) h
  obtain ⟨-, -, -, h4, h5, -⟩ :=
    theoremAq_three_pos (dψ := fun _ : Unit => (0 : ℂ)) Nat.one_pos numbersB GW
      (hdiffW 0 (-1)) ⟨hΛ, hΛ0⟩
  exact ⟨h4, fun b hb => by simpa using h5 b hb⟩

/-- `theoremSp_of_parity` at witness A, `k = (2, 0)`, `e = 0` (bracket `1`): the bound is attained,
`Hom_{𝔥,L} ≠ 0`. -/
theorem witness_sp_attained :
    Module.rank ℂ (homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ))) ≤ 1 ∧
    homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ)) ≠ ⊥ := by
  have hb : Module.rank ℂ (homGr (fun _ : Unit => Xop) (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ)) Set.univ filW
      (gradedW Xop).stable 0) ≤ (parityInd ![2, 0] 0 : Cardinal) := by
    rw [NVParity.brackets.1]; simpa using hd0A
  obtain ⟨-, hC2, hLB, -, -, -, -⟩ :=
    theoremSp_of_parity (hfil := gradedW Xop) (dψ := fun _ : Unit => (0 : ℂ)) (σ := sigmaW Xop) (ψ := psiW 1)
      (fun r hr => hdA r (by omega)) ![2, 0] 0 hb GW (hdiffW Xop 1)
  refine ⟨?_, ?_⟩
  · rw [NVParity.brackets.1] at hLB
    simpa using hC2.trans hLB
  · intro hbot
    have := witnessA.1
    rw [hbot] at this
    simp at this

/-- Witness C: `X(x,y) = (0,x)`, `ε = -1`: `d_0 = 0`, `d_r = 0` for `r ≥ 1`. -/
theorem hdC : ∀ r, 1 ≤ r → Module.rank ℂ (homGr (fun _ : Unit => Xop) (fun _ : Unit => sgn)
    (fun _ : Unit => (-1 : ℂ)) Set.univ filW (gradedW Xop).stable r) = 0 := by
  intro r hr
  rcases r with _ | _ | k
  · omega
  · rw [homGr_top Xop (-1) 1 Nsub_one_A, rank_bot]
  · rw [homGr_top Xop (-1) (k + 2) (Nsub_top Xop k), rank_bot]

theorem homGr0C : homGr (fun _ : Unit => Xop) (fun _ : Unit => sgn)
    (fun _ : Unit => (-1 : ℂ)) Set.univ filW (gradedW Xop).stable 0 = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  ext x
  have h := hφ.2 () x
  have hx : (sgn : Module.End ℂ W) x.1 = x.1 := by
    have := mem_Fil0.mp x.2
    ext <;> simp [sgn, this]
  have h' : φ x = -1 * φ x := by
    convert h using 2
    exact Subtype.ext hx.symm
  simp only [LinearMap.zero_apply]
  linear_combination (1 / 2 : ℂ) * h'

/-- `theoremSp_of_parity` at witness C with `k = (2, 1)`, `e = 0` (bracket `0`): `Hom_{𝔥,L} = 0` and `Hom_H = 0`,
which is the true state of affairs there. -/
theorem witness_sp_zero :
    homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn) (fun _ : Unit => (-1 : ℂ)) = ⊥ ∧
    homH (sigmaW Xop) (psiW (-1)) = ⊥ := by
  have hb : Module.rank ℂ (homGr (fun _ : Unit => Xop) (fun _ : Unit => sgn) (fun _ : Unit => (-1 : ℂ)) Set.univ filW
      (gradedW Xop).stable 0) ≤ (parityInd ![2, 1] 0 : Cardinal) := by
    rw [homGr0C, rank_bot]; exact zero_le
  obtain ⟨-, -, -, -, -, hz, -⟩ :=
    theoremSp_of_parity (hfil := gradedW Xop) (dψ := fun _ : Unit => (0 : ℂ)) (σ := sigmaW Xop) (ψ := psiW (-1))
      hdC ![2, 1] 0 hb GW (hdiffW Xop (-1))
  exact hz NVParity.brackets.2.1

/-- `spsix_i` at witness C (`ξ₁`, `t = 1`, `e = 0`): the hypothesis `d_0 ≤ [k ≡ e]` holds because `d_0 = 0`. -/
theorem witness_spsix_i :
    homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn) (fun _ : Unit => (-1 : ℂ)) = ⊥ ∧
    homH (sigmaW Xop) (psiW (-1)) = ⊥ := by
  have hb : Module.rank ℂ (homGr (fun _ : Unit => Xop) (fun _ : Unit => sgn) (fun _ : Unit => (-1 : ℂ)) Set.univ filW
      (gradedW Xop).stable 0) ≤ (parityInd (coordsW (bottomK 1 ξ₁)) 0 : Cardinal) := by
    rw [homGr0C, rank_bot]; exact zero_le
  exact spsix_i (hfil := gradedW Xop) (dψ := fun _ : Unit => (0 : ℂ)) (σ := sigmaW Xop) (ψ := psiW (-1))
    ξ₁ (Or.inl rfl) 1 0 hdC hb GW (hdiffW Xop (-1))

/-- `spsix_ii` at witness C (`ξ₃`, `t = 1`, `e = 0`), including the injectivity of the restriction to `τ`. -/
theorem witness_spsix_ii :
    Function.Injective (resB (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => (-1 : ℂ))
      (filW 0) ((gradedW Xop).stable 0)) := by
  have hb : Module.rank ℂ (homGr (fun _ : Unit => Xop) (fun _ : Unit => sgn) (fun _ : Unit => (-1 : ℂ)) Set.univ filW
      (gradedW Xop).stable 0) ≤ (parityInd (coordsW (bottomK 1 ξ₃)) 0 : Cardinal) := by
    rw [homGr0C, rank_bot]; exact zero_le
  exact (spsix_ii (hfil := gradedW Xop) (dψ := fun _ : Unit => (0 : ℂ)) (σ := sigmaW Xop) (ψ := psiW (-1))
    1 0 hdC hb GW (hdiffW Xop (-1))).2.2.1

/-- `theoremSp` at witness C with one block `O(1)`, `μ = 2`, `k = (2)`, `e = 0`: `d_0 = 0` bounds the invariant
dimension; the conclusion `Fil_0 + W_ψ = V` is drawn. -/
theorem witness_theoremSp :
    filW 0 ⊔ Wpsi (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn) (fun _ : Unit => (-1 : ℂ)) = ⊤ := by
  have hb : Module.rank ℂ (homGr (fun _ : Unit => Xop) (fun _ : Unit => sgn) (fun _ : Unit => (-1 : ℂ)) Set.univ filW
      (gradedW Xop).stable 0) ≤
      (Module.finrank ℂ (fixedLine (fun g : ∀ _ : Unit, OrthC ((fun _ : Unit => 1) ()) =>
        ∏ _j : Unit, (g _j).1.det ^ ((fun _ : Unit => (2:ℤ)) _j + 0))) : Cardinal) := by
    rw [homGr0C, rank_bot]; exact zero_le
  exact (theoremSp (hfil := gradedW Xop) (dψ := fun _ : Unit => (0 : ℂ)) (σ := sigmaW Xop) (ψ := psiW (-1))
    hdC (fun _ : Unit => 1) (fun _ => Nat.one_pos) (fun _ : Fin 1 => ()) 
    (fun u => ⟨0, by cases u; rfl⟩) (fun _ => 2) ![2] ⟨⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl
        rfl,
      fun i => by fin_cases i; rfl⟩⟩ 0 hb GW
    (hdiffW Xop (-1))).1

end NVAq

end AutomorphicPeriods.HCMultiplicityOne.TheoremAq
