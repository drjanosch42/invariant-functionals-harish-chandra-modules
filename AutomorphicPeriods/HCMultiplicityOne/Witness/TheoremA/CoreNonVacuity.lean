module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Core
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Non-vacuity of Proposition 6.1 of [MultOne] (two witnesses)

`V = V^∞ = ℂ × ℂ` with the product topology, `j = id`, `L` acting through the sign involution
`σ(x, y) = (x, -y)`, `𝔥 ∩ 𝔰` acting through an operator `X`, and the filtration
`Fil_0 = {(x, 0)} ⊆ Fil_1 = Fil_2 = ⋯ = V`. The character is `ψ = (0, ε)` with a constant `ε`.
`H` is `Unit ⊕ Unit`, acting by `X` and `σ`, with `ψ = (0, ε)`; `Hom_H(V^∞, ψ)` is then the space of continuous
functionals with the same equivariance as `Hom_{𝔥,L}(V, ψ)` (`hdiff` is the unfolding of the definition; this
is the only way `H` enters, as in `TheoremA/MultOne.lean`). Nothing is trivial: `L` acts by a
non-trivial involution, `X` is
a non-zero nilpotent in witness A, and the graded pieces have the expected dimensions.

* Witness A (`d₀ = 0`): `X(x, y) = (0, x)`, `ε = 1`. Then `d_0 = 1`, `d_r = 0` for `r ≥ 1` (the `X`-image of
  `Fil_0` completes `Fil_0 + X Fil_0` to `V`), `Hom_{𝔥,L}(V, ψ) = ℂ·pr₁`, one-dimensional, bijective onto
  `Hom_L(B, ε)`, as `theoremA_of_graded_zero` predicts.
* Witness B (`d₀ = 1`): `X = 0`, `ε = -1`. Then `d_0 = 0` (`σ` is the identity on `Fil_0`, `ε = -1`),
  `d_1 ≤ 1` (proved: `hd0B`), `d_r = 0` for `r ≥ 2`; note that `S` acts by `0` here, so the case `d₀ > 0` is witnessed only by a filtration that does not grow under `𝔥∩𝔰` (`Nsub 1 = Fil_0`); `Hom_{𝔥,L}(V, ψ) = ℂ·pr₂` vanishes on `B`, and `V ≠ B + W_ψ(V)`, as
  `theoremA_of_graded_pos` predicts.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA.CoreNV

open AutomorphicPeriods.InducedFunctionals.Route2 AutomorphicPeriods.InducedFunctionals.Datum Module

abbrev W := ℂ × ℂ

/-- The sign involution `(x, y) ↦ (x, -y)` (the action of `L`). -/
def sgn : Module.End ℂ W := LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- The nilpotent `(x, y) ↦ (0, x)`. -/
def Xop : Module.End ℂ W := (LinearMap.inr ℂ ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)

/-- `Fil_0 = {(x, 0)}`. -/
def Fil0 : Submodule ℂ W := Submodule.prod ⊤ ⊥

/-- `Fil_0 = Fil0`, `Fil_{r+1} = V`. -/
def filW : ℕ → Submodule ℂ W
  | 0 => Fil0
  | _ + 1 => ⊤

theorem mem_Fil0 {x : W} : x ∈ Fil0 ↔ x.2 = 0 := by simp [Fil0, Submodule.mem_prod]

variable (X : Module.End ℂ W)

/-- (F1)–(F3) hold, for every `X`. -/
theorem gradedW : GradedFiltration (fun _ : Unit => X) (fun _ : Unit => sgn) Set.univ filW where
  mono := monotone_nat_of_le_succ fun r => by cases r <;> simp [filW]
  stable r _ x hx := by
    cases r with
    | zero => rw [filW, mem_Fil0] at hx ⊢; simp [sgn, hx]
    | succ r => simp [filW]
  step r _ _ x _ := by simp [filW]
  exhaustive := top_le_iff.mp (le_iSup filW 1)

theorem rank_le_one_of_eval {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : Submodule ℂ (Module.Dual ℂ M)) (v : M) (h : ∀ φ ∈ T, φ v = 0 → φ = 0) :
    Module.rank ℂ T ≤ 1 := by
  let f : T →ₗ[ℂ] ℂ := (LinearMap.applyₗ v).comp T.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    exact Subtype.ext (h φ.1 φ.2 hφ)
  simpa using LinearMap.rank_le_of_injective f hinj

theorem prevFil_succ (r : ℕ) : prevFil filW (r + 2) = ⊤ := rfl

theorem Nsub_top (r : ℕ) : Nsub (fun _ : Unit => X) Set.univ filW (r + 2) = ⊤ :=
  top_le_iff.mp (le_sup_left.trans' (by rw [prevFil_succ]))

theorem homGr_top (e : ℂ) (r : ℕ) (hr : Nsub (fun _ : Unit => X) Set.univ filW r = ⊤) :
    homGr (fun _ : Unit => X) (fun _ : Unit => sgn) (fun _ : Unit => e) Set.univ filW
      (gradedW X).stable r = ⊥ := by
  refine le_bot_iff.mp (inf_le_left.trans (le_of_eq ?_))
  rw [hr, Submodule.comap_top, Submodule.dualAnnihilator_top]

/-- `H = Unit ⊕ Unit` acting by `X` and `sgn`. -/
noncomputable def sigmaW : Unit ⊕ Unit → W →L[ℂ] W :=
  Sum.elim (fun _ => LinearMap.toContinuousLinearMap X) (fun _ => LinearMap.toContinuousLinearMap sgn)

/-- `ψ = (0, e)` on `H`. -/
def psiW (e : ℂ) : Unit ⊕ Unit → ℂ := Sum.elim (fun _ => 0) (fun _ => e)

theorem hdiffW (e : ℂ) : ∀ Λ ∈ homH (sigmaW X) (psiW e),
    resInf (LinearMap.id : W →ₗ[ℂ] W) Λ ∈
      homHL (fun _ : Unit => X) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn) (fun _ : Unit => e) := by
  intro Λ hΛ i v
  rcases i with ⟨⟩ | ⟨⟩
  · simpa [sigmaW, psiW] using hΛ (Sum.inl ()) v
  · simpa [sigmaW, psiW] using hΛ (Sum.inr ()) v

theorem denseW : DenseRange (LinearMap.id : W →ₗ[ℂ] W) := by
  simpa using denseRange_id

/-- `W` as its own globalization (`j = id`, dense). -/
def GW : AutomorphicPeriods.InducedFunctionals.CWGlobalization W W := ⟨LinearMap.id, denseW⟩

@[simp] theorem GW_j : GW.j = LinearMap.id := rfl

/-! ### Witness A: `d₀ = 0` -/

theorem Nsub_one_A : Nsub (fun _ : Unit => Xop) Set.univ filW 1 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have h1 : ((v.1, 0) : W) ∈ prevFil filW 1 := by show _ ∈ Fil0; simp [mem_Fil0]
  have h2 : ((0, v.2) : W) ∈ Submodule.span ℂ {y | ∃ i ∈ (Set.univ : Set Unit), ∃ x ∈ prevFil filW 1, y = (fun _ : Unit => Xop) i x} :=
    Submodule.subset_span ⟨(), trivial, (v.2, 0), by show _ ∈ Fil0; simp [mem_Fil0], by simp [Xop]⟩
  have := Submodule.add_mem_sup h1 h2
  simpa [Nsub] using this

theorem hdA : ∀ r, r ≠ 0 → Module.rank ℂ (homGr (fun _ : Unit => Xop) (fun _ : Unit => sgn)
    (fun _ : Unit => (1 : ℂ)) Set.univ filW (gradedW Xop).stable r) = 0 := by
  intro r hr
  rcases r with _ | _ | k
  · exact absurd rfl hr
  · rw [homGr_top Xop 1 1 Nsub_one_A, rank_bot]
  · rw [homGr_top Xop 1 (k + 2) (Nsub_top Xop k), rank_bot]

theorem hd0A : Module.rank ℂ (homGr (fun _ : Unit => Xop) (fun _ : Unit => sgn)
    (fun _ : Unit => (1 : ℂ)) Set.univ filW (gradedW Xop).stable 0) ≤ 1 := by
  refine rank_le_one_of_eval _ (⟨(1, 0), by show _ ∈ Fil0; simp [mem_Fil0]⟩ : ↥(filW 0)) ?_
  intro φ _ h
  ext x
  have hx : x = x.1.1 • (⟨(1, 0), by show _ ∈ Fil0; simp [mem_Fil0]⟩ : ↥(filW 0)) :=
    Subtype.ext (Prod.ext (by simp) (by simpa using mem_Fil0.mp x.2))
  rw [hx, map_smul, h]; simp

/-- Witness A: all hypotheses of `theoremA_of_graded_zero` hold, with `Λ = pr₁`, and the conclusion is the
expected one: `dim Hom_{𝔥,L}(V, ψ) = dim Hom_L(B, ε) = 1`, and `Λ` is non-zero on `B`. -/
theorem witnessA :
    finrank ℂ (homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ))) = 1 ∧
    finrank ℂ (homLB (fun _ : Unit => (1 : ℂ)) (filW 0) ((gradedW Xop).stable 0)) = 1 ∧
    ∃ b ∈ filW 0, (ContinuousLinearMap.fst ℂ ℂ ℂ) b ≠ 0 := by
  have hΛ : (ContinuousLinearMap.fst ℂ ℂ ℂ) ∈ homH (sigmaW Xop) (psiW 1) := by
    intro h x
    rcases h with ⟨⟩ | ⟨⟩ <;> simp [sigmaW, psiW, Xop, sgn]
  have hΛ0 : (ContinuousLinearMap.fst ℂ ℂ ℂ) ≠ 0 := fun h => by
    simpa using congrArg (fun f : W →L[ℂ] ℂ => f (1, 0)) h
  obtain ⟨-, -, -, -, -, -, h7, h8, b, hb, hb0⟩ :=
    theoremA_of_graded_zero (dψ := fun _ : Unit => (0 : ℂ)) (gradedW Xop) hdA hd0A
      GW (hdiffW Xop 1) ⟨hΛ, hΛ0⟩
  exact ⟨h7, h8, b, hb, by simpa using hb0⟩

/-! ### Witness B: `d₀ = 1` -/

theorem hdB : ∀ r, r ≠ 1 → Module.rank ℂ (homGr (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => sgn)
    (fun _ : Unit => (-1 : ℂ)) Set.univ filW (gradedW 0).stable r) = 0 := by
  intro r hr
  rcases r with _ | _ | k
  · have : homGr (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => sgn)
        (fun _ : Unit => (-1 : ℂ)) Set.univ filW (gradedW 0).stable 0 = ⊥ := by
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
    rw [this, rank_bot]
  · exact absurd rfl hr
  · rw [homGr_top 0 (-1) (k + 2) (Nsub_top 0 k), rank_bot]

theorem hd0B : Module.rank ℂ (homGr (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => sgn)
    (fun _ : Unit => (-1 : ℂ)) Set.univ filW (gradedW 0).stable 1) ≤ 1 := by
  refine rank_le_one_of_eval _ (⟨(0, 1), by simp [filW]⟩ : ↥(filW 1)) ?_
  intro φ hφ h
  have hk : φ (⟨(1, 0), by simp [filW]⟩ : ↥(filW 1)) = 0 := by
    have w0 : (⟨(1, 0), by simp [filW]⟩ : ↥(filW 1)) ∈ Submodule.comap (filW 1).subtype
        (Nsub (fun _ : Unit => (0 : Module.End ℂ W)) Set.univ filW 1) := by
      show ((1, 0) : W) ∈ Nsub (fun _ : Unit => (0 : Module.End ℂ W)) Set.univ filW 1
      exact le_sup_left (a := prevFil filW 1) (show ((1, 0) : W) ∈ Fil0 by simp [mem_Fil0])
    exact (Submodule.mem_dualAnnihilator _).mp hφ.1 _ w0
  ext x
  have hx : x = x.1.1 • (⟨(1, 0), by simp [filW]⟩ : ↥(filW 1)) + x.1.2 • (⟨(0, 1), by simp [filW]⟩ : ↥(filW 1)) :=
    Subtype.ext (Prod.ext (by simp) (by simp))
  rw [hx, map_add, map_smul, map_smul, hk, h]; simp

/-- Witness B: the hypotheses of `theoremA_of_graded_pos` hold with `d₀ = 1`, `Λ = pr₂`; `Hom_L(B, ε) = 0`,
`Λ` vanishes on `B`, `V ≠ B + W_ψ(V)`, and `Hom_{𝔥,L}(V, ψ)` is the line spanned by `Λ|_V`. -/
theorem witnessB :
    homLB (fun _ : Unit => (-1 : ℂ)) (filW 0) ((gradedW 0).stable 0) = ⊥ ∧
    (∀ b ∈ filW 0, (ContinuousLinearMap.snd ℂ ℂ ℂ) b = 0) ∧
    filW 0 ⊔ Wpsi (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
      (fun _ : Unit => (-1 : ℂ)) ≠ ⊤ ∧
    homHL (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
      (fun _ : Unit => (-1 : ℂ)) = ℂ ∙ resInf (LinearMap.id : W →ₗ[ℂ] W) (ContinuousLinearMap.snd ℂ ℂ ℂ) := by
  have hΛ : (ContinuousLinearMap.snd ℂ ℂ ℂ) ∈ homH (sigmaW 0) (psiW (-1)) := by
    intro h x
    rcases h with ⟨⟩ | ⟨⟩ <;> simp [sigmaW, psiW, sgn]
  have hΛ0 : (ContinuousLinearMap.snd ℂ ℂ ℂ) ≠ 0 := fun h => by
    simpa using congrArg (fun f : W →L[ℂ] ℂ => f (0, 1)) h
  obtain ⟨h1, -, -, h4, h5, h6⟩ :=
    theoremA_of_graded_pos (dψ := fun _ : Unit => (0 : ℂ)) (gradedW 0) 1 Nat.one_pos hdB hd0B
      GW (hdiffW 0 (-1)) ⟨hΛ, hΛ0⟩
  exact ⟨h4, fun b hb => by simpa using h5 b hb, h6, h1⟩

end AutomorphicPeriods.HCMultiplicityOne.TheoremA.CoreNV
