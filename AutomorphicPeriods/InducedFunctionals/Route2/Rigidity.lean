module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Topology.Algebra.Module.Basic
public import AutomorphicPeriods.Common.Instances

/-!
# Route II rigidity (Theorem 6.4 of [IndFunct])

Paper label: Theorem 6.4 of [IndFunct] (i), (iii), (iv) and the final sentence; (ii) and the
instantiation at `charHom` are in `Route2/CorC.lean`.

Abstraction. `V` is the one fixed `(𝔤,K)`-module, only as a complex vector space (no
dimension hypothesis; the proof of Theorem 6.4 of [IndFunct] uses countable dimension nowhere).
The spaces
`Hom_{𝔥,L}(V, ψ_s)` are an arbitrary family `W s` of subspaces of `Module.Dual ℂ V`; the concrete
model `charHom` (functionals transforming by a character under a family of operators, covering the
`𝔥`-action with `dψ_s` and the `L`-action with `ε`) is a definition only: `route2_rigidity` is not
instantiated at it. `Λ_s|_V` and `η_s` are families
`ℂ → Module.Dual ℂ V` that are entire in `s` for each fixed vector. The exceptional set enters only
through `Dense Eᶜ` (implied by "closed with empty interior", `dense_compl_of_interior_eq_empty`).

The proof is that of Theorem 6.4 of [IndFunct]: the `2 × 2` minors
`Λ_s(v) η_s(w) − Λ_s(w) η_s(v)` are entire, vanish off `E`, hence
everywhere (continuity and density suffice; the identity theorem is not needed); the quotient
`η_s(v₀)/Λ_s(v₀)` is then locally independent of `v₀`, hence entire.

The passage "V dense in `V^∞`, `Λ_s` continuous and non-zero ⇒ `Λ_s|_V ≠ 0`" is
`restrict_ne_zero_of_dense`; the Casselman–Wallach globalization itself is not formalized.
-/

@[expose] public section

open Filter Topology

namespace AutomorphicPeriods.InducedFunctionals.Route2

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The space of functionals `φ` with `φ (ρ i v) = χ i * φ v` for all `i`, `v`: for `ρ` the action of
`𝔥` (resp. of `L`) and `χ = dψ_s` (resp. `ψ_s|_L = ε`) this is `Hom_{𝔥,L}(V, ψ_s)` of
Theorem 6.4 of [IndFunct]
(with the index type `ι = 𝔥 ⊕ L`). `route2_rigidity` is instantiated at it (through `Datum.homHL`)
in `route2_rigidity_charHom` and `rigidity` (`Route2/CorC.lean`). -/
def charHom {ι : Type*} (ρ : ι → Module.End ℂ V) (χ : ι → ℂ) : Submodule ℂ (Module.Dual ℂ V) where
  carrier := {φ | ∀ i v, φ (ρ i v) = χ i * φ v}
  add_mem' {φ ψ} hφ hψ i v := by simp [hφ i v, hψ i v, mul_add]
  zero_mem' i v := by simp
  smul_mem' c φ hφ i v := by simp [hφ i v]; ring

/-- The `2 × 2` minor `Λ(v) η(w) − Λ(w) η(v)` (proof of Theorem 6.4 of [IndFunct]). -/
def minor (Λ η : Module.Dual ℂ V) (v w : V) : ℂ := Λ v * η w - Λ w * η v

/-- In a subspace of dimension `≤ 1` all `2 × 2` minors of two of its elements vanish
(Theorem 6.4 of [IndFunct]: "vanishes for s ∉ E because there Λ_s|_V spans Hom").
-/
theorem minor_eq_zero_of_rank_le_one {W : Submodule ℂ (Module.Dual ℂ V)}
    (hW : Module.rank ℂ W ≤ 1) {Λ η : Module.Dual ℂ V} (hΛ : Λ ∈ W) (hη : η ∈ W) (v w : V) :
    minor Λ η v w = 0 := by
  obtain ⟨φ, -, hle⟩ := (rank_submodule_le_one_iff W).1 hW
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hle hΛ)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hle hη)
  simp only [minor, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A continuous linear functional on a topological vector space that vanishes on a dense subspace
vanishes (Theorem 6.4 of [IndFunct], proof of (iii): "V is dense in V^∞ and Λ_s is continuous and
non-zero, so Λ_s|_V ≠ 0"). -/
theorem restrict_ne_zero_of_dense {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {D : Submodule ℂ X} (hD : Dense (D : Set X)) {Λ : X →L[ℂ] ℂ} (hΛ : Λ ≠ 0) :
    (Λ : X →ₗ[ℂ] ℂ).domRestrict D ≠ 0 := by
  intro h
  apply hΛ
  have hz : ∀ x ∈ (D : Set X), Λ x = (0 : X →L[ℂ] ℂ) x := fun x hx => by
    simpa using LinearMap.congr_fun h ⟨x, hx⟩
  ext x
  exact congrFun (Continuous.ext_on hD Λ.continuous continuous_const hz) x

/-- **Rigidity from vanishing minors** (core of Theorem 6.4 of [IndFunct] (i)). If
`s ↦ Λ_s(v), η_s(v)` are
entire for every `v`, `Λ_s ≠ 0` for every `s`, and all minors vanish for `s` in a dense set, then
`η_s = a(s) Λ_s` for every `s ∈ ℂ` with `a` entire. -/
theorem rigidity_of_minor {Λ η : ℂ → Module.Dual ℂ V}
    (hΛ : ∀ v, Differentiable ℂ fun s => Λ s v) (hη : ∀ v, Differentiable ℂ fun s => η s v)
    (hne : ∀ s, Λ s ≠ 0) {E : Set ℂ} (hE : Dense Eᶜ)
    (hmin : ∀ s ∉ E, ∀ v w, minor (Λ s) (η s) v w = 0) :
    ∃ a : ℂ → ℂ, Differentiable ℂ a ∧ ∀ s, η s = a s • Λ s := by
  -- Step 1: the minors vanish identically.
  have hmin' : ∀ s v w, minor (Λ s) (η s) v w = 0 := by
    intro s v w
    have hc : Continuous fun s => minor (Λ s) (η s) v w :=
      (((hΛ v).mul (hη w)).sub ((hΛ w).mul (hη v))).continuous
    have := Continuous.ext_on hE hc continuous_const (fun s hs => hmin s hs v w)
    exact congrFun this s
  -- Step 2: a choice of `v₀(s)` with `Λ_s(v₀(s)) ≠ 0`.
  have hex : ∀ s, ∃ v, Λ s v ≠ 0 := fun s => by
    by_contra h; push Not at h; exact hne s (LinearMap.ext h)
  choose v₀ hv₀ using hex
  -- For any `v` with `Λ_s(v) ≠ 0`: `η_s(w) = (η_s(v)/Λ_s(v)) Λ_s(w)`.
  have key : ∀ s v, Λ s v ≠ 0 → ∀ w, η s w = η s v / Λ s v * Λ s w := by
    intro s v hv w
    have := hmin' s v w
    simp only [minor, sub_eq_zero] at this
    field_simp
    linear_combination this
  refine ⟨fun s => η s (v₀ s) / Λ s (v₀ s), ?_, ?_⟩
  · intro s₀
    -- near `s₀`, the quotient may be computed with the fixed vector `v₀ s₀`.
    have hopen : ∀ᶠ s in 𝓝 s₀, Λ s (v₀ s₀) ≠ 0 :=
      (hΛ (v₀ s₀)).continuous.continuousAt.eventually_ne (hv₀ s₀)
    have hda : DifferentiableAt ℂ (fun s => η s (v₀ s₀) / Λ s (v₀ s₀)) s₀ :=
      DifferentiableAt.div (hη (v₀ s₀) s₀) (hΛ (v₀ s₀) s₀) (hv₀ s₀)
    refine hda.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with s hs
    have h1 := key s (v₀ s₀) hs (v₀ s)
    -- `η_s(v₀ s) / Λ_s(v₀ s) = η_s(v₀ s₀)/Λ_s(v₀ s₀)`
    rw [h1]; field_simp [hv₀ s]
  · intro s
    ext w
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact key s (v₀ s) (hv₀ s) w

/-- **Theorem 6.4 of [IndFunct] (i), (iii), (iv)**, abstract form. `W s` plays
`Hom_{𝔥,L}(V, ψ_s)`, `Λ s` plays `Λ_s|_V` (non-zero for every `s`, cf. `restrict_ne_zero_of_dense`),
`η s` plays `η_s`. If `dim W s ≤ 1` for `s ∉ E` with `Eᶜ` dense, then there is an entire `a` with
`η_s = a(s) Λ_s` for **every** `s` (including `s ∈ E`); `dim W s ≥ 1` for every `s` (hence `= 1` off
`E`); and `η_{s₀} ≠ 0` implies `a(s₀) ≠ 0` and `Λ_{s₀} = a(s₀)⁻¹ η_{s₀}`.
Part (ii) (extension to `V^∞` as `a(s) Λ_s`) is not formalized: it needs continuity and
`H`-equivariance of `Λ_s` on `V^∞` from (An′). -/
theorem route2_rigidity {W : ℂ → Submodule ℂ (Module.Dual ℂ V)} {Λ η : ℂ → Module.Dual ℂ V}
    (hΛW : ∀ s, Λ s ∈ W s) (hηW : ∀ s, η s ∈ W s)
    (hΛ : ∀ v, Differentiable ℂ fun s => Λ s v) (hη : ∀ v, Differentiable ℂ fun s => η s v)
    (hne : ∀ s, Λ s ≠ 0) {E : Set ℂ} (hE : Dense Eᶜ)
    (hdim : ∀ s ∉ E, Module.rank ℂ (W s) ≤ 1) :
    ∃ a : ℂ → ℂ, Differentiable ℂ a ∧ (∀ s, η s = a s • Λ s) ∧
      (∀ s, 1 ≤ Module.rank ℂ (W s)) ∧
      (∀ s, η s ≠ 0 → a s ≠ 0 ∧ Λ s = (a s)⁻¹ • η s) := by
  obtain ⟨a, ha, heq⟩ := rigidity_of_minor hΛ hη hne hE
    (fun s hs v w => minor_eq_zero_of_rank_le_one (hdim s hs) (hΛW s) (hηW s) v w)
  refine ⟨a, ha, heq, fun s => ?_, fun s hs => ?_⟩
  · have : (⟨Λ s, hΛW s⟩ : W s) ≠ 0 := fun h => hne s (by simpa using congrArg Subtype.val h)
    exact Cardinal.one_le_iff_pos.2 (rank_pos_iff_exists_ne_zero.2 ⟨_, this⟩)
  · have has : a s ≠ 0 := fun h0 => hs (by rw [heq s, h0, zero_smul])
    refine ⟨has, ?_⟩
    rw [heq s, smul_smul, inv_mul_cancel₀ has, one_smul]

/-- Theorem 6.4 of [IndFunct] with the exceptional set as stated there: `E` closed with empty
interior. -/
theorem route2_rigidity_of_interior_eq_empty {W : ℂ → Submodule ℂ (Module.Dual ℂ V)}
    {Λ η : ℂ → Module.Dual ℂ V}
    (hΛW : ∀ s, Λ s ∈ W s) (hηW : ∀ s, η s ∈ W s)
    (hΛ : ∀ v, Differentiable ℂ fun s => Λ s v) (hη : ∀ v, Differentiable ℂ fun s => η s v)
    (hne : ∀ s, Λ s ≠ 0) {E : Set ℂ} (hE : interior E = ∅)
    (hdim : ∀ s ∉ E, Module.rank ℂ (W s) ≤ 1) :
    ∃ a : ℂ → ℂ, Differentiable ℂ a ∧ ∀ s, η s = a s • Λ s :=
  let ⟨a, ha, h, _⟩ := route2_rigidity hΛW hηW hΛ hη hne
    (interior_eq_empty_iff_dense_compl.1 hE) hdim
  ⟨a, ha, h⟩

/-- Theorem 6.4 of [IndFunct], Supplement (first half), with Jacquet's normalization
(*Archimedean
Rankin–Selberg integrals*, 2.7(i)): if a
fixed `v₀` has `Λ_s(v₀) = 1` for all `s`, the hypothesis `Λ_s ≠ 0` holds and `a(s) = η_s(v₀)`. -/
theorem route2_rigidity_normalized {W : ℂ → Submodule ℂ (Module.Dual ℂ V)}
    {Λ η : ℂ → Module.Dual ℂ V}
    (hΛW : ∀ s, Λ s ∈ W s) (hηW : ∀ s, η s ∈ W s)
    (hΛ : ∀ v, Differentiable ℂ fun s => Λ s v) (hη : ∀ v, Differentiable ℂ fun s => η s v)
    {v₀ : V} (hv₀ : ∀ s, Λ s v₀ = 1) {E : Set ℂ} (hE : Dense Eᶜ)
    (hdim : ∀ s ∉ E, Module.rank ℂ (W s) ≤ 1) :
    ∀ s, η s = η s v₀ • Λ s := by
  have hne : ∀ s, Λ s ≠ 0 := fun s h => by simpa [h] using hv₀ s
  obtain ⟨a, -, heq, -⟩ := route2_rigidity hΛW hηW hΛ hη hne hE hdim
  intro s
  have : η s v₀ = a s := by rw [heq s]; simp [hv₀ s]
  rw [this, ← heq s]

end AutomorphicPeriods.InducedFunctionals.Route2
