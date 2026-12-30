module

public import AutomorphicPeriods.HCMultiplicityOne.Witness.TheoremA.CoreNonVacuity
public import AutomorphicPeriods.HCMultiplicityOne.GGP.TheoremG
public import AutomorphicPeriods.HCMultiplicityOne.Witness.GGP.NonVacuityWords

/-!
# Non-vacuity of `theoremG` (two witnesses, `ψ` trivial, `d₀ = 0` and `d₀ = 1`)

`V = V^∞ = ℂ × ℂ`, `ε = 1`, `ψ = 1` on `H`. As in `Witness/TheoremA/CoreNonVacuity.lean`, the
actions are small non-trivial operators.

* Witness `G0` (`d₀ = 0`): `𝔥 ∩ 𝔰` acts through the nilpotent `X(x, y) = (0, x)`, `L` through the sign
  `sgn(x, y) = (x, -y)`, `Fil_0 = {(x,0)}`, `H = {1+X, sgn}` (unipotent and sign). `Hom_H(V^∞, 1) = ℂ·pr₁`,
  `d_0 = 1`, `d_r = 0` for `r ≥ 1`; conclusion (4): `Hom_L(B,1) ≠ 0`, `V = B + W₁(V)`.
* Witness `G1` (`d₀ = 1`): `𝔥 ∩ 𝔰` acts by `0`, `L` through `sgn`, `Fil_0 = {(0,y)}` (on which `sgn = -1`),
  `H = {sgn}`. `d_0 = 0` (`sgn = -1` on `B`, `ε = 1`), `d_1 = 1`, `d_r = 0` for `r ≥ 2`; `Hom_H(V^∞,1) = ℂ·pr₁`
  vanishes on `B`, `Hom_L(B,1) = 0`, `V ≠ B + W₁(V)` (conclusion (5)).
These satisfy `Deferred.GGPInputNumbers`, density, `hdiff`, `Deferred.AnUnitary`; the conclusions are
non-trivial in both. (`H` does not model a group with the full equivariance of the Lie algebra, as
in stages 10 and 17.)
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP.NV

open AutomorphicPeriods.InducedFunctionals.Route2 AutomorphicPeriods.InducedFunctionals.Datum Module
  AutomorphicPeriods.HCMultiplicityOne.TheoremA AutomorphicPeriods.HCMultiplicityOne.TheoremA.CoreNV AutomorphicPeriods.HCMultiplicityOne

/-! ### Witness G0 -/

/-- `H = Unit ⊕ Unit` acting by `1 + X` and `sgn`. -/
noncomputable def sigmaG0 : Unit ⊕ Unit → W →L[ℂ] W :=
  Sum.elim (fun _ => LinearMap.toContinuousLinearMap (LinearMap.id + Xop))
    (fun _ => LinearMap.toContinuousLinearMap sgn)

theorem numbersG0 : Deferred.GGPInputNumbers (fun _ : Unit => Xop) (fun _ : Unit => sgn) Set.univ
    filW (gradedW Xop) 0 where
  off := hdA
  at_d₀ := by
    refine le_antisymm hd0A ?_
    rw [homGr_zero (gradedW Xop)]
    have h1 := witnessA.2.1
    have hf : Module.Finite ℂ (homLB (fun _ : Unit => (1 : ℂ)) (filW 0) ((gradedW Xop).stable 0)) :=
      Module.finite_of_finrank_pos (by rw [h1]; norm_num)
    have := Module.finrank_eq_rank ℂ (homLB (fun _ : Unit => (1 : ℂ)) (filW 0) ((gradedW Xop).stable 0))
    rw [h1] at this
    rw [← this]; simp

theorem hdiffG0 : ∀ Λ ∈ homH sigmaG0 (fun _ : Unit ⊕ Unit => (1 : ℂ)),
    resInf (LinearMap.id : W →ₗ[ℂ] W) Λ ∈
      homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ)) := by
  intro Λ hΛ i v
  rcases i with ⟨⟩ | ⟨⟩
  · have := hΛ (Sum.inl ()) v
    simp [sigmaG0] at this
    simpa using this
  · simpa [sigmaG0] using hΛ (Sum.inr ()) v

theorem anG0 : Deferred.AnUnitary sigmaG0 := by
  refine ⟨ContinuousLinearMap.fst ℂ ℂ ℂ, ?_, fun h => by
    simpa using congrArg (fun f : W →L[ℂ] ℂ => f (1, 0)) h⟩
  intro h x
  rcases h with ⟨⟩ | ⟨⟩ <;> simp [sigmaG0, Xop, sgn]

/-- Witness `G0`: Theorem G with `d₀ = 0` and non-trivial conclusions. -/
theorem witnessG0 :
    (Module.rank ℂ (homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
        (fun _ : Unit => (1 : ℂ))) = 1 ∧
      Module.rank ℂ (homH sigmaG0 (fun _ : Unit ⊕ Unit => (1 : ℂ))) = 1) ∧
    homLB (fun _ : Unit => (1 : ℂ)) (filW 0) ((gradedW Xop).stable 0) ≠ ⊥ ∧
    filW 0 ⊔ Wpsi (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
      (fun _ : Unit => (1 : ℂ)) = ⊤ := by
  have : FiniteDimensional ℂ ↥(filW 0) := inferInstanceAs (FiniteDimensional ℂ ↥Fil0)
  obtain ⟨h1, -, ⟨h3, -⟩, h4, -, -⟩ := theoremG (hfil := gradedW Xop) numbersG0 GW hdiffG0 anG0
  exact ⟨h1, h4.mp rfl, h3⟩

/-! ### Witness G1 -/

/-- `Fil_0 = {(0, y)}`. -/
def Fil0' : Submodule ℂ W := Submodule.prod ⊥ ⊤

/-- `Fil_0 = Fil0'`, `Fil_{r+1} = V`. -/
def filW' : ℕ → Submodule ℂ W
  | 0 => Fil0'
  | _ + 1 => ⊤

theorem mem_Fil0' {x : W} : x ∈ Fil0' ↔ x.1 = 0 := by simp [Fil0', Submodule.mem_prod]

theorem gradedW' : GradedFiltration (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => sgn)
    Set.univ filW' where
  mono := monotone_nat_of_le_succ fun r => by cases r <;> simp [filW']
  stable r _ x hx := by
    cases r with
    | zero => rw [filW', mem_Fil0'] at hx ⊢; simp [sgn, hx]
    | succ r => simp [filW']
  step r _ _ x _ := by simp [filW']
  exhaustive := top_le_iff.mp (le_iSup filW' 1)

theorem Nsub_top' (r : ℕ) : Nsub (fun _ : Unit => (0 : Module.End ℂ W)) Set.univ filW' (r + 2) = ⊤ :=
  top_le_iff.mp (le_sup_left.trans' (show (⊤ : Submodule ℂ W) ≤ prevFil filW' (r + 2) from le_rfl))

theorem homGr_top' (r : ℕ)
    (hr : Nsub (fun _ : Unit => (0 : Module.End ℂ W)) Set.univ filW' r = ⊤) :
    homGr (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ)) Set.univ
      filW' gradedW'.stable r = ⊥ := by
  refine le_bot_iff.mp (inf_le_left.trans (le_of_eq ?_))
  rw [hr, Submodule.comap_top, Submodule.dualAnnihilator_top]

theorem homLB_G1 : homLB (fun _ : Unit => (1 : ℂ)) (filW' 0) (gradedW'.stable 0) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  ext x
  have h := hφ () x
  have hx : ((sgn : Module.End ℂ W).restrict (gradedW'.stable 0 ()) x : ↥(filW' 0)) = -x := by
    apply Subtype.ext
    have := mem_Fil0'.mp x.2
    ext <;> simp [sgn, this]
  rw [hx, map_neg] at h
  simp only [LinearMap.zero_apply]
  linear_combination (-1 / 2 : ℂ) * h

theorem hdG1 : ∀ r, r ≠ 1 → Module.rank ℂ (homGr (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => sgn)
    (fun _ : Unit => (1 : ℂ)) Set.univ filW' gradedW'.stable r) = 0 := by
  intro r hr
  rcases r with _ | _ | k
  · rw [homGr_zero gradedW', homLB_G1, rank_bot]
  · exact absurd rfl hr
  · rw [homGr_top' (k + 2) (Nsub_top' k), rank_bot]

theorem homGr_one_ne : ∃ φ : Module.Dual ℂ (filW' 1), φ ∈ homGr (fun _ : Unit => (0 : Module.End ℂ W))
    (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ)) Set.univ filW' gradedW'.stable 1 ∧ φ ≠ 0 := by
  let φ : Module.Dual ℂ (filW' 1) := (LinearMap.fst ℂ ℂ ℂ) ∘ₗ (filW' 1).subtype
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
    intro w hw
    have hw' : (w : W) ∈ Nsub (fun _ : Unit => (0 : Module.End ℂ W)) Set.univ filW' 1 := hw
    have hle : Nsub (fun _ : Unit => (0 : Module.End ℂ W)) Set.univ filW' 1 ≤ LinearMap.ker (LinearMap.fst ℂ ℂ ℂ) := by
      refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
      · exact mem_Fil0'.mp (show x ∈ Fil0' from hx)
      · rintro y ⟨i, -, x, -, rfl⟩
        simp
    exact hle hw'
  · intro l x
    simp [φ, sgn]
  · intro h
    have := congrArg (fun f : Module.Dual ℂ (filW' 1) => f ⟨(1, 0), by simp [filW']⟩) h
    simp [φ] at this

theorem hd0G1 : Module.rank ℂ (homGr (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => sgn)
    (fun _ : Unit => (1 : ℂ)) Set.univ filW' gradedW'.stable 1) = 1 := by
  refine le_antisymm ?_ ?_
  · refine rank_le_one_of_eval _ (⟨(1, 0), by simp [filW']⟩ : ↥(filW' 1)) ?_
    intro φ hφ h
    have hk : φ (⟨(0, 1), by simp [filW']⟩ : ↥(filW' 1)) = 0 := by
      have w0 : (⟨(0, 1), by simp [filW']⟩ : ↥(filW' 1)) ∈ Submodule.comap (filW' 1).subtype
          (Nsub (fun _ : Unit => (0 : Module.End ℂ W)) Set.univ filW' 1) := by
        show ((0, 1) : W) ∈ Nsub (fun _ : Unit => (0 : Module.End ℂ W)) Set.univ filW' 1
        exact le_sup_left (a := prevFil filW' 1) (show ((0, 1) : W) ∈ Fil0' by simp [mem_Fil0'])
      exact (Submodule.mem_dualAnnihilator _).mp hφ.1 _ w0
    ext x
    have hx : x = x.1.1 • (⟨(1, 0), by simp [filW']⟩ : ↥(filW' 1)) +
        x.1.2 • (⟨(0, 1), by simp [filW']⟩ : ↥(filW' 1)) :=
      Subtype.ext (Prod.ext (by simp) (by simp))
    rw [hx, map_add, map_smul, map_smul, hk, h]; simp
  · rw [Cardinal.one_le_iff_pos]
    obtain ⟨φ, hφ, hφ0⟩ := homGr_one_ne
    have : Nontrivial (homGr (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => sgn)
        (fun _ : Unit => (1 : ℂ)) Set.univ filW' gradedW'.stable 1) := ⟨⟨⟨φ, hφ⟩, 0, fun h => hφ0 (congrArg Subtype.val h)⟩⟩
    exact rank_pos (R := ℂ)

theorem numbersG1 : Deferred.GGPInputNumbers (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit
    => sgn) Set.univ filW'
    gradedW' 1 where
  off := hdG1
  at_d₀ := hd0G1

/-- `H = Unit` acting by `sgn`. -/
noncomputable def sigmaG1 : Unit → W →L[ℂ] W := fun _ => LinearMap.toContinuousLinearMap sgn

theorem hdiffG1 : ∀ Λ ∈ homH sigmaG1 (fun _ : Unit => (1 : ℂ)),
    resInf (LinearMap.id : W →ₗ[ℂ] W) Λ ∈
      homHL (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
        (fun _ : Unit => (1 : ℂ)) := by
  intro Λ hΛ i v
  rcases i with ⟨⟩ | ⟨⟩
  · simp
  · simpa [sigmaG1] using hΛ () v

theorem anG1 : Deferred.AnUnitary sigmaG1 := by
  refine ⟨ContinuousLinearMap.fst ℂ ℂ ℂ, ?_, fun h => by
    simpa using congrArg (fun f : W →L[ℂ] ℂ => f (1, 0)) h⟩
  intro h x
  simp [sigmaG1, sgn]

/-- Witness `G1`: Theorem G with `d₀ = 1` and non-trivial conclusions: `Hom_L(B,1) = 0`, every invariant
functional vanishes on `B`, `V ≠ B + W₁(V)`. Degenerate in one respect (as witness B of
`Witness/TheoremA/CoreNonVacuity.lean`): the action of
`𝔥 ∩ 𝔰` is `0`, so the jump `Fil_0 ⊊ Fil_1 = V` is not produced by `(𝔥 ∩ 𝔰)`-action; the conclusions of (5) are
nevertheless substantive. -/
theorem witnessG1 :
    (Module.rank ℂ (homHL (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => (0 : ℂ))
        (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ))) = 1 ∧
      Module.rank ℂ (homH sigmaG1 (fun _ : Unit => (1 : ℂ))) = 1) ∧
    homLB (fun _ : Unit => (1 : ℂ)) (filW' 0) (gradedW'.stable 0) = ⊥ ∧
    (∀ Λ ∈ homH sigmaG1 (fun _ : Unit => (1 : ℂ)), ∀ b ∈ filW' 0, Λ ((LinearMap.id : W →ₗ[ℂ] W) b) = 0) ∧
    filW' 0 ⊔ Wpsi (fun _ : Unit => (0 : Module.End ℂ W)) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
      (fun _ : Unit => (1 : ℂ)) ≠ ⊤ := by
  have : FiniteDimensional ℂ ↥(filW' 0) := inferInstanceAs (FiniteDimensional ℂ ↥Fil0')
  obtain ⟨h1, -, -, -, -, h5⟩ := theoremG (hfil := gradedW') numbersG1
    GW hdiffG1 anG1
  exact ⟨h1, h5 Nat.one_pos⟩

/-! ### Theorem O at witness A (`d₀ = 0`, general `ψ = (0, 1)`) -/

/-- `theoremO` at the witness `A` of `Witness/TheoremA/CoreNonVacuity.lean` (`H = {X, sgn}`,
`ψ = (0, 1)`): all conclusions hold and are
non-trivial (`Hom_L(B,1)` and `Hom_{𝔥,L}(V,1)` are lines, restriction to `B` is bijective). -/
theorem witnessO :
    filW 0 ⊔ Wpsi (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
      (fun _ : Unit => (1 : ℂ)) = ⊤ ∧
    finrank ℂ (homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
      (fun _ : Unit => (1 : ℂ))) = 1 ∧
    finrank ℂ (homLB (fun _ : Unit => (1 : ℂ)) (filW 0) ((gradedW Xop).stable 0)) = 1 := by
  have : FiniteDimensional ℂ ↥(filW 0) := inferInstanceAs (FiniteDimensional ℂ ↥Fil0)
  have hΛ : (ContinuousLinearMap.fst ℂ ℂ ℂ) ∈ homH (sigmaW Xop) (psiW 1) := by
    intro h x
    rcases h with ⟨⟩ | ⟨⟩ <;> simp [sigmaW, psiW, Xop, sgn]
  have hΛ0 : (ContinuousLinearMap.fst ℂ ℂ ℂ) ≠ 0 := fun h => by
    simpa using congrArg (fun f : W →L[ℂ] ℂ => f (1, 0)) h
  obtain ⟨h1, -, h3, h4, -⟩ := theoremO (hfil := gradedW Xop) (dψ := fun _ : Unit => (0 : ℂ))
    (ε := fun _ : Unit => (1 : ℂ)) (σ := sigmaW Xop) (ψ := psiW 1)
    hdA numbersG0.at_d₀ GW (hdiffW Xop 1) ⟨_, hΛ, hΛ0⟩
  exact ⟨h1, h3, h4⟩

end AutomorphicPeriods.HCMultiplicityOne.GGP.NV
