module

public import AutomorphicPeriods.InducedFunctionals.Route2.CorC

/-!
# Non-vacuity of the hypothesis bundles of Cor C

A toy family: `V = V^∞ = ℂ`, `j = id`, `𝔥` acting by
`0` with `dψ_s = 0`, `L` empty, `H` trivial, `Λ_s = id`, `η_s = s · id`, and the non-empty exceptional set
`E = ℤ` (one coset). All of the inputs `Hyp.JacquetRankinSelbergFunctionals`,
`Deferred.EtaEquivariant`, `Deferred.EtaFamilyPolynomial`, `Deferred.MultOneOffE`, the density of
`CWGlobalization` and the binder `hdiff` hold, `corC` applies, and its polynomial is `a(s) = s` (so
`a(0) = 0`: the case "`η_{s₀} = 0` where `a(s₀) = 0`" of the remark after Corollary 6.7 of [IndFunct]).
`corCbottom` applies to the variant `η_s = id` (`Η'`), with `B = ⊤`.

The toy witness is degenerate (a non-degenerate one is `PolyEx` below): all actions are trivial, `ψ_s` and `dψ_s` do not depend on `s`, `homHL = ⊤` (so
`hdiff` and the equivariance fields hold vacuously), the dimension is `1` for every `s`, and `E = ℤ` is
exceptional in name only. It shows joint satisfiability of the hypotheses and nothing more. The test of
Lemma 3.3 of [MultOne] on the toy family (`lemma_family` with `B = V`, `b₀ = 1`) is in the [MultOne]
library, `HCMultiplicityOne/TheoremA/FamilyNonVacuity.lean`.
-/

@[expose] public section

noncomputable section

namespace AutomorphicPeriods.InducedFunctionals.Route2.NonVacuity

open Datum Module Polynomial Hyp Deferred

/-- `𝔥` acts on `ℂ` by `0`. -/
abbrev ρh : Unit → Module.End ℂ ℂ := fun _ => 0
/-- `L` is empty. -/
abbrev ρL : Empty → Module.End ℂ ℂ := Empty.elim
abbrev dψ : ℂ → Unit → ℂ := fun _ _ => 0
abbrev ε : Empty → ℂ := Empty.elim
abbrev σ : Unit → ℂ →L[ℂ] ℂ := fun _ => ContinuousLinearMap.id ℂ ℂ
abbrev ψ : ℂ → Unit → ℂ := fun _ _ => 1
abbrev j : ℂ →ₗ[ℂ] ℂ := LinearMap.id

theorem homHL_eq_top (s : ℂ) : homHL ρh (dψ s) ρL ε = ⊤ := by
  ext φ
  simp only [Submodule.mem_top, iff_true]
  rintro (i | i) v
  · simp
  · exact i.elim

theorem rank_le_one {W : Submodule ℂ (Module.Dual ℂ ℂ)} : Module.rank ℂ W ≤ 1 := by
  refine (rank_submodule_le_one_iff' W).2 ⟨LinearMap.id, fun φ _ => ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨φ 1, ?_⟩
  ext; simp

theorem hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf j Λ ∈ homHL ρh (dψ s) ρL ε := by
  intro s _ _; rw [homHL_eq_top]; trivial

/-- `Λ_s = id`, `x₁ = 1`. -/
def J : JacquetFamily ℂ ℂ where
  Λ _ := ContinuousLinearMap.id ℂ ℂ
  x₁ := 1

theorem hJ : JacquetRankinSelbergFunctionals σ ψ j J.Λ J.x₁ where
  equivariant _ _ _ := by simp [J]
  poly v := ⟨C v, fun s => by simp [J]⟩
  normalized _ := rfl

/-- `η_s = s · id`. -/
def Η : EtaFamily ℂ where
  η s := s • LinearMap.id

theorem hΗ : EtaEquivariant ρh ρL dψ ε Η.η :=
  ⟨fun s => by rw [homHL_eq_top]; trivial⟩

theorem hΗp : EtaFamilyPolynomial Η.η :=
  ⟨fun v => ⟨C v * X, fun s => by
    simp only [Η, eval_mul, eval_C, eval_X, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring⟩⟩

/-- `E = ℤ`, a single coset. -/
theorem hE : MultOneOffE ρh ρL dψ ε (cosetUnion (fun _ : Fin 1 => (1 : ℂ)) fun _ => 0) :=
  ⟨⟨1, _, _, fun _ => one_ne_zero, rfl⟩, fun _ _ => rank_le_one⟩

/-- `V^∞ = V = ℂ`, `j = id`. -/
def G : CWGlobalization ℂ ℂ :=
  ⟨j, by simpa [j] using (denseRange_id : DenseRange (id : ℂ → ℂ))⟩

/-- Cor C applies to the toy family, with `a(s) = s`. -/
example : ∃ a : ℂ[X], (∀ s, a.eval s = s) ∧ ∀ s, Η.η s = a.eval s • resInf j (J.Λ s) := by
  obtain ⟨-, -, -, a, heq, hx, -⟩ := corC G hdiff J hJ Η hΗ hΗp hE
  exact ⟨a, fun s => by rw [hx s]; simp [Η, J], heq⟩

/-- `η_s = id`, the variant for `corCbottom`. -/
def Η' : EtaFamily ℂ where
  η _ := LinearMap.id

theorem hΗ' : EtaEquivariant ρh ρL dψ ε Η'.η :=
  ⟨fun _ => by rw [homHL_eq_top]; trivial⟩

theorem hΗp' : EtaFamilyPolynomial Η'.η :=
  ⟨fun v => ⟨C v, fun s => by simp [Η']⟩⟩

/-- `corCbottom` applies to the toy family with `η_s = id` and `B = ⊤`. -/
example : ∃ c : ℂ, c ≠ 0 ∧ ∀ s, Η'.η s = c • resInf j (J.Λ s) ∧ resInf j (J.Λ s) = c⁻¹ • Η'.η s ∧
    ∃ b ∈ (⊤ : Submodule ℂ ℂ), J.Λ s (j b) ≠ 0 :=
  corCbottom G hdiff J hJ Η' hΗ' hΗp' hE ⊤ ⟨fun _ _ _ => rfl⟩ ⟨⟨1, trivial, by simp [Η']⟩⟩


/-! ### The non-degenerate witness `PolyEx`

The non-degenerate witness: `V = V^∞ = ℂ[X]` with the discrete topology, `𝔥` spanned by one operator
(multiplication by `X`) with `dψ_s = s`, `L` empty, `H` indexed by `Unit`, acting by `X` with
`ψ_s = s`, `Λ_s = ev_s`, `η_s = s · ev_s`, `E = ℤ`. Here `homHL` depends on `s`, is a proper subspace
(`homHL_ne_top`) and has dimension `≤ 1` (`rank_le_one`; it contains `ev_s ≠ 0`); `corC`, `corC_hypC` and
`corCbottom` (for `η_s = ev_s`, `B = ℂ·1`) apply. -/
namespace PolyEx

local instance : TopologicalSpace ℂ[X] := ⊥
local instance : DiscreteTopology ℂ[X] := ⟨rfl⟩

def mX : Module.End ℂ ℂ[X] := LinearMap.mulLeft ℂ (X : ℂ[X])
abbrev ρh : Unit → Module.End ℂ ℂ[X] := fun _ => mX
abbrev ρL : Empty → Module.End ℂ ℂ[X] := Empty.elim
abbrev dψ : ℂ → Unit → ℂ := fun s _ => s
abbrev ε : Empty → ℂ := Empty.elim
def mXc : ℂ[X] →L[ℂ] ℂ[X] := ⟨mX, continuous_of_discreteTopology⟩
abbrev σ : Unit → ℂ[X] →L[ℂ] ℂ[X] := fun _ => mXc
abbrev ψ : ℂ → Unit → ℂ := fun s _ => s
abbrev j : ℂ[X] →ₗ[ℂ] ℂ[X] := LinearMap.id
def ev (s : ℂ) : ℂ[X] →L[ℂ] ℂ := ⟨(Polynomial.aeval s).toLinearMap, continuous_of_discreteTopology⟩

@[simp] theorem ev_apply (s : ℂ) (p : ℂ[X]) : ev s p = p.eval s := by
  simp [ev, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

theorem mem_homHL_iff (s : ℂ) (φ : Module.Dual ℂ ℂ[X]) :
    φ ∈ homHL ρh (dψ s) ρL ε ↔ ∀ p : ℂ[X], φ (X * p) = s * φ p := by
  constructor
  · intro h p; exact h (Sum.inl ()) p
  · rintro h (i | i) v
    · exact h v
    · exact i.elim

theorem eq_of_mem {s : ℂ} {φ : Module.Dual ℂ ℂ[X]} (h : φ ∈ homHL ρh (dψ s) ρL ε) (p : ℂ[X]) :
    φ p = p.eval s * φ 1 := by
  rw [mem_homHL_iff] at h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval_add]; ring
  | monomial n a =>
    induction n with
    | zero =>
      have : (monomial 0 a : ℂ[X]) = a • (1 : ℂ[X]) := by
        rw [monomial_zero_left, smul_eq_C_mul, mul_one]
      rw [this, map_smul]; simp
    | succ n ih =>
      have : (monomial (n+1) a : ℂ[X]) = X * monomial n a := by
        rw [X_mul_monomial]
      rw [this, h, ih]; simp [pow_succ]; ring

theorem rank_le_one (s : ℂ) : Module.rank ℂ (homHL ρh (dψ s) ρL ε) ≤ 1 := by
  refine (rank_submodule_le_one_iff' _).2 ⟨resInf j (ev s), fun φ hφ => ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨φ 1, ?_⟩
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.smul_apply, resInf_apply, LinearMap.id_apply, ev_apply, smul_eq_mul]
  rw [eq_of_mem hφ p]; ring

/-- The space is a proper subspace: evaluation at `s+1` is not in it. -/
theorem homHL_ne_top (s : ℂ) : homHL ρh (dψ s) ρL ε ≠ ⊤ := by
  intro h
  have : resInf j (ev (s+1)) ∈ homHL ρh (dψ s) ρL ε := by rw [h]; trivial
  have := (mem_homHL_iff s _).1 this 1
  simp at this

theorem hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf j Λ ∈ homHL ρh (dψ s) ρL ε := by
  intro s Λ hΛ
  rw [mem_homHL_iff]
  intro p
  exact hΛ () p

def J : JacquetFamily ℂ[X] ℂ[X] where
  Λ := ev
  x₁ := 1

theorem hJ : JacquetRankinSelbergFunctionals σ ψ j J.Λ J.x₁ where
  equivariant s _ p := by
    show ev s (X * p) = s * ev s p
    simp
  poly v := ⟨v, fun s => by simp [J]⟩
  normalized s := by simp [J]

def Η : EtaFamily ℂ[X] where
  η s := s • resInf j (ev s)

theorem hΗ : EtaEquivariant ρh ρL dψ ε Η.η :=
  ⟨fun s => Submodule.smul_mem _ _ (hdiff s _ (hJ.equivariant s))⟩

theorem hΗp : EtaFamilyPolynomial Η.η :=
  ⟨fun v => ⟨X * v, fun s => by simp [Η]⟩⟩

theorem hE : MultOneOffE ρh ρL dψ ε (cosetUnion (fun _ : Fin 1 => (1 : ℂ)) fun _ => 0) :=
  ⟨⟨1, _, _, fun _ => one_ne_zero, rfl⟩, fun s _ => rank_le_one s⟩

/-- `V^∞ = V = ℂ[X]`, `j = id`. -/
def G : CWGlobalization ℂ[X] ℂ[X] :=
  ⟨j, by simpa [j] using (denseRange_id : DenseRange (id : ℂ[X] → ℂ[X]))⟩

set_option linter.defProp false
def corC_applies := corC G hdiff J hJ Η hΗ hΗp hE
def hypC_applies := corC_hypC G hdiff J hJ Η hΗ hΗp hE

def Η' : EtaFamily ℂ[X] where
  η s := resInf j (ev s)

theorem hΗ' : EtaEquivariant ρh ρL dψ ε Η'.η :=
  ⟨fun s => hdiff s _ (hJ.equivariant s)⟩

theorem hΗp' : EtaFamilyPolynomial Η'.η :=
  ⟨fun v => ⟨v, fun s => by simp [Η']⟩⟩

/-- Bottom layer `B = ℂ·1`. -/
def corCbottom_applies := corCbottom G hdiff J hJ Η' hΗ' hΗp' hE (Submodule.span ℂ {(1 : ℂ[X])})
  ⟨fun s b hb => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    simp [Η']⟩
  ⟨⟨1, Submodule.mem_span_singleton_self _, by simp [Η']⟩⟩

end PolyEx

end AutomorphicPeriods.InducedFunctionals.Route2.NonVacuity

end
