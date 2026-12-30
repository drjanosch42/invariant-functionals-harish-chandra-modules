module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Engel
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.Span
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Palomar Challenge: [IndFunct], "Continuity and non-vanishing of cohomologically induced functionals"

The theorems listed in `comparator.json` are stated here with the proof `sorry`; `Solution.lean`
imports the library `AutomorphicPeriods.InducedFunctionals`, which proves them under the same names. Every
definition, structure and instance in the closure of these statements is transcribed verbatim from
the library, in import order, together with the `namespace`, `section`, `variable` and `open`
commands of its file, so that the Comparator finds it equal to the library's; the docstrings are
shortened. The named instances `AutomorphicPeriods.Common.*` keep their proofs `inferInstance` and are not
listed in `comparator.json`.
The `Prop`-valued structures and definitions in the namespaces `Hyp` and `Deferred` are hypotheses
of the listed theorems: they are assumed, not proved in general, here or in the library. Other
hypotheses which the paper proves are ordinary binders: the differentiation step `hdiff`
(`rigidity`, `corC`), by which restriction maps `Hom_H(V^∞, ψ_s)` into `Hom_{𝔥,L}(V, ψ_s)`;
`hideal` (`theoremN`, `nzero_real`); the highest weight `hk`, `hlast` of the bottom layer
(`nzero_real`); the isomorphisms `ΘK`, `Θs` (`bc_scalar`, `bc_end_to_end`); and `hsmul`, `haug`,
`hℓ`, `hw`, `hΛ`, `hE` (`bc_end_to_end`); see `DISCREPANCIES.md` of the library.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- AutomorphicPeriods.Common.Instances
namespace AutomorphicPeriods.Common
/-- The multiplications of `ℂ` on itself commute, as a named instance. -/
theorem smulCommClass_complex : SMulCommClass ℂ ℂ ℂ := inferInstance
/-- Scalar multiplication by a fixed complex number is continuous on `ℂ`, as a named instance. -/
theorem continuousConstSMul_complex : ContinuousConstSMul ℂ ℂ := inferInstance
/-- Addition on `ℂ` is continuous, as a named instance. -/
theorem continuousAdd_complex : ContinuousAdd ℂ := inferInstance
/-- `ℂ` acting on itself and on a complex vector space `B` form a scalar tower, as a named
instance. -/
theorem isScalarTower_complex {B : Type*} [AddCommGroup B] [Module ℂ B] : IsScalarTower ℂ ℂ B :=
  inferInstance
/-- Subgroups of `K` are submonoids, as a named instance. -/
theorem submonoidClass_subgroup {K : Type*} [Group K] : SubmonoidClass (Subgroup K) K := inferInstance
/-- The normed commutative ring structure of `ℂ`, the one of the normed field `ℂ`. -/
noncomputable abbrev normedCommRing_complex : NormedCommRing ℂ := NormedField.toNormedCommRing
attribute [instance high] smulCommClass_complex continuousConstSMul_complex continuousAdd_complex normedCommRing_complex
end AutomorphicPeriods.Common

-- AutomorphicPeriods.InducedFunctionals.Route2.Rigidity
open Filter Topology
namespace AutomorphicPeriods.InducedFunctionals.Route2
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- The functionals `φ` on `V` with `φ (ρ i v) = χ i * φ v` for all `i`, `v`. For `ρ` the actions of
`𝔥` and of `L` and `χ` the corresponding character this is `Hom_{𝔥,L}(V, ψ)`. -/
def charHom {ι : Type*} (ρ : ι → Module.End ℂ V) (χ : ι → ℂ) : Submodule ℂ (Module.Dual ℂ V) where
  carrier := {φ | ∀ i v, φ (ρ i v) = χ i * φ v}
  add_mem' {φ ψ} hφ hψ i v := by simp [hφ i v, hψ i v, mul_add]
  zero_mem' i v := by simp
  smul_mem' c φ hφ i v := by simp [hφ i v]; ring
end AutomorphicPeriods.InducedFunctionals.Route2

-- AutomorphicPeriods.InducedFunctionals.Datum
namespace AutomorphicPeriods.InducedFunctionals.Datum
open Route2 Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
section General
variable {ι : Type*} (ρ : ι → Module.End ℂ V) (χ : ι → ℂ)
/-- `W_ψ(V)`: the span of the vectors `ρ i v − χ i • v`. -/
def coinvSpan : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ i v, x = ρ i v - χ i • v}
variable {ρ χ}
end General
section BottomLayer
variable {ιh ιL : Type*} (ρh : ιh → Module.End ℂ V) (dψ : ιh → ℂ)
  (ρL : ιL → Module.End ℂ V) (ε : ιL → ℂ)
/-- `Hom_{𝔥,L}(V, ψ)` for the character `ψ = (dψ, ε)` of `(𝔥, L)`. -/
abbrev homHL : Submodule ℂ (Module.Dual ℂ V) := charHom (Sum.elim ρh ρL) (Sum.elim dψ ε)
variable {ρL} (B : Submodule ℂ V) (hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B)
variable {ρh dψ ε B hB}
end BottomLayer
section Concrete
variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
/-- `Hom_H(V^∞, ψ)`: continuous linear functionals `Λ` with `Λ (σ h x) = ψ h * Λ x`. -/
def homH {H : Type*} (σ : H → Vinf →L[ℂ] Vinf) (ψ : H → ℂ) : Submodule ℂ (Vinf →L[ℂ] ℂ) where
  carrier := {Λ | ∀ h x, Λ (σ h x) = ψ h * Λ x}
  add_mem' {a b} ha hb h x := by simp [ha h x, hb h x, mul_add]
  zero_mem' h x := by simp
  smul_mem' c a ha h x := by simp [ha h x]; ring
/-- Restriction `Λ ↦ Λ ∘ j` of a continuous functional on `V^∞` to `V`. -/
def resInf (j : V →ₗ[ℂ] Vinf) : (Vinf →L[ℂ] ℂ) →ₗ[ℂ] Module.Dual ℂ V where
  toFun Λ := (Λ : Vinf →ₗ[ℂ] ℂ) ∘ₗ j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
end Concrete
end AutomorphicPeriods.InducedFunctionals.Datum

-- AutomorphicPeriods.InducedFunctionals.Route2.Cosets
namespace AutomorphicPeriods.InducedFunctionals.Route2
open Polynomial
/-- `{s ∈ ℂ | q s + b ∈ ℤ}`, a coset of `q⁻¹ℤ` for `q ≠ 0`. -/
def cosetSet (q b : ℂ) : Set ℂ := {s | ∃ k : ℤ, q * s + b = k}
/-- A finite union of sets `cosetSet (q i) (b i)`. -/
def cosetUnion {n : ℕ} (q b : Fin n → ℂ) : Set ℂ := ⋃ i, cosetSet (q i) (b i)
end AutomorphicPeriods.InducedFunctionals.Route2

-- AutomorphicPeriods.InducedFunctionals.Globalization
namespace AutomorphicPeriods.InducedFunctionals
/-- The Casselman–Wallach globalization `V^∞` of `V`: the space `Vinf` with the inclusion
`j : V → V^∞` and the density of `V` in `V^∞`. -/
structure CWGlobalization (V : Type*) [AddCommGroup V] [Module ℂ V] (Vinf : Type*)
    [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf] where
  j : V →ₗ[ℂ] Vinf
  dense : DenseRange j
end AutomorphicPeriods.InducedFunctionals

-- AutomorphicPeriods.InducedFunctionals.Hyp.Generic
namespace AutomorphicPeriods.InducedFunctionals.Hyp
open Datum Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf] {H : Type*}
/-- The archimedean Rankin–Selberg functionals `Λ_s ∈ Hom_H(V^∞, ψ_s)`: equivariant, `s ↦ Λ_s(v)` a
polynomial for `v ∈ V`, and `Λ_s(x₁) = 1` for all `s`, for one `x₁ ∈ V`. -/
structure JacquetRankinSelbergFunctionals (σ : H → Vinf →L[ℂ] Vinf) (ψ : ℂ → H → ℂ)
    (j : V →ₗ[ℂ] Vinf) (Λ : ℂ → Vinf →L[ℂ] ℂ) (x₁ : V) : Prop where
  equivariant : ∀ s, Λ s ∈ homH σ (ψ s)
  poly : ∀ v : V, ∃ p : ℂ[X], ∀ s, Λ s (j v) = p.eval s
  normalized : ∀ s, Λ s (j x₁) = 1
end AutomorphicPeriods.InducedFunctionals.Hyp

-- AutomorphicPeriods.InducedFunctionals.Deferred.Generic
namespace AutomorphicPeriods.InducedFunctionals.Deferred
open Datum Route2 Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ιh ιL : Type*}
/-- `η_s ∈ Hom_{𝔥,L}(V, ψ_s)` for every `s`. -/
structure EtaEquivariant (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V) (dψ : ℂ → ιh → ℂ)
    (ε : ιL → ℂ) (η : ℂ → Module.Dual ℂ V) : Prop where
  mem : ∀ s, η s ∈ homHL ρh (dψ s) ρL ε
/-- `s ↦ η_s(v)` is a polynomial for every `v`. -/
structure EtaFamilyPolynomial (η : ℂ → Module.Dual ℂ V) : Prop where
  poly : ∀ v : V, ∃ p : ℂ[X], ∀ s, η s v = p.eval s
/-- `dim Hom_{𝔥,L}(V, ψ_s) ≤ 1` for `s ∉ E`, where `E` is a finite union of cosets
`{s : q_i s + b_i ∈ ℤ}`, `q_i ≠ 0` (multiplicity one off the exceptional set). -/
structure MultOneOffE (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V) (dψ : ℂ → ιh → ℂ)
    (ε : ιL → ℂ) (E : Set ℂ) : Prop where
  cosets : ∃ (n : ℕ) (q b : Fin n → ℂ), (∀ i, q i ≠ 0) ∧ E = cosetUnion q b
  rank_le_one : ∀ s ∉ E, Module.rank ℂ (homHL ρh (dψ s) ρL ε) ≤ 1
end AutomorphicPeriods.InducedFunctionals.Deferred

-- AutomorphicPeriods.InducedFunctionals.Route2.CorC
namespace AutomorphicPeriods.InducedFunctionals.Route2
open Datum Module Polynomial Hyp Deferred
section Rigidity
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {ρL : ιL → Module.End ℂ V}
  {dψ : ℂ → ιh → ℂ} {ε : ιL → ℂ}
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : ℂ → H → ℂ}
/-- (An″) for the family `Λ`: `Λ_s ∈ Hom_H(V^∞, ψ_s)`, `Λ_s ≠ 0`, and `s ↦ Λ_s(v)` entire for every
`v ∈ V`. -/
def AnSecond (G : CWGlobalization V Vinf) (σ : H → Vinf →L[ℂ] Vinf) (ψ : ℂ → H → ℂ)
    (Λ : ℂ → Vinf →L[ℂ] ℂ) : Prop :=
  (∀ s, Λ s ∈ homH σ (ψ s)) ∧ (∀ s, Λ s ≠ 0) ∧ ∀ v, Differentiable ℂ fun s => Λ s (G.j v)
/-- The rigidity theorem (Theorem 6.4) of [IndFunct], (i)–(iv). Let `V^∞` be the Casselman–Wallach
globalization, assume that restriction maps `Hom_H(V^∞, ψ_s)` into `Hom_{𝔥,L}(V, ψ_s)`, (An″) for
`Λ`, `η_s ∈ Hom_{𝔥,L}(V, ψ_s)` with `s ↦ η_s(v)` entire, and `dim Hom_{𝔥,L}(V, ψ_s) ≤ 1` off a set
`E` with empty interior. Then there is an entire `a` with (i) `η_s = a(s) Λ_s|_V`; (ii) `η_s` is the
restriction of the continuous `H`-equivariant functional `a(s) Λ_s`; (iii)
`dim Hom_{𝔥,L}(V, ψ_s) ≥ 1` for every `s`, `= 1` for `s ∉ E`; (iv) if `η_s ≠ 0`, then `a(s) ≠ 0` and
`Λ_s|_V = a(s)⁻¹ η_s`. -/
theorem rigidity (G : CWGlobalization V Vinf)
    (hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf G.j Λ ∈ homHL ρh (dψ s) ρL ε)
    {Λ : ℂ → Vinf →L[ℂ] ℂ} (hAn : AnSecond G σ ψ Λ)
    {η : ℂ → Module.Dual ℂ V} (hηW : ∀ s, η s ∈ homHL ρh (dψ s) ρL ε)
    (hη : ∀ v, Differentiable ℂ fun s => η s v)
    {E : Set ℂ} (hE : interior E = ∅)
    (hdim : ∀ s ∉ E, Module.rank ℂ (homHL ρh (dψ s) ρL ε) ≤ 1) :
    ∃ a : ℂ → ℂ, Differentiable ℂ a ∧
      (∀ s, η s = a s • resInf G.j (Λ s)) ∧
      (∀ s, a s • Λ s ∈ homH σ (ψ s) ∧ η s = resInf G.j (a s • Λ s)) ∧
      ((∀ s, 1 ≤ Module.rank ℂ (homHL ρh (dψ s) ρL ε)) ∧
        ∀ s ∉ E, Module.rank ℂ (homHL ρh (dψ s) ρL ε) = 1) ∧
      (∀ s, η s ≠ 0 → a s ≠ 0 ∧ resInf G.j (Λ s) = (a s)⁻¹ • η s) := by
  sorry
end Rigidity
section Bundles
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V)
  (dψ : ℂ → ιh → ℂ) (ε : ιL → ℂ)
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} (σ : H → Vinf →L[ℂ] Vinf) (ψ : ℂ → H → ℂ)
/-- The functionals `Λ_s` on `V^∞` and the vector `x₁ ∈ V` of (An″). -/
structure JacquetFamily (V Vinf : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup Vinf]
    [Module ℂ Vinf] [TopologicalSpace Vinf] where
  Λ : ℂ → Vinf →L[ℂ] ℂ
  x₁ : V
/-- The family of functionals `η_s` on `V`. -/
structure EtaFamily (V : Type*) [AddCommGroup V] [Module ℂ V] where
  η : ℂ → Module.Dual ℂ V
variable {ρh ρL dψ ε σ ψ}
/-- Corollary 6.7 of [IndFunct] (Corollary C), from its inputs. From the globalization, the
differentiation step (restriction maps `Hom_H(V^∞, ψ_s)` into `Hom_{𝔥,L}(V, ψ_s)`), the
Rankin–Selberg functionals `Λ_s`, the polynomial family `η_s` and multiplicity one off `E`: `E` is
closed with dense complement; `dim Hom_{𝔥,L}(V, ψ_s) = 1` for `s ∉ E` and `≥ 1` for every `s`; there
is a polynomial `a` with `η_s = a(s) Λ_s|_V` and `a(s) = η_s(x₁)` for every `s`; and `η_s` is the
restriction of the continuous `H`-equivariant functional `a(s) Λ_s`. The printed statement is under
Hypothesis (T); (T) is not expressible in these data and does not occur in the Lean statement; it
enters the proofs of the inputs in the paper. -/
theorem corC (G : CWGlobalization V Vinf)
    (hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf G.j Λ ∈ homHL ρh (dψ s) ρL ε)
    (J : JacquetFamily V Vinf) (hJ : JacquetRankinSelbergFunctionals σ ψ G.j J.Λ J.x₁)
    (Η : EtaFamily V) (hΗ : EtaEquivariant ρh ρL dψ ε Η.η) (hΗp : EtaFamilyPolynomial Η.η)
    {E : Set ℂ} (hE : MultOneOffE ρh ρL dψ ε E) :
    (IsClosed E ∧ Dense Eᶜ) ∧
      (∀ s ∉ E, Module.rank ℂ (homHL ρh (dψ s) ρL ε) = 1) ∧
      (∀ s, 1 ≤ Module.rank ℂ (homHL ρh (dψ s) ρL ε)) ∧
      ∃ a : ℂ[X], (∀ s, Η.η s = a.eval s • resInf G.j (J.Λ s)) ∧
        (∀ s, a.eval s = Η.η s J.x₁) ∧
        (∀ s, a.eval s • J.Λ s ∈ homH σ (ψ s) ∧ Η.η s = resInf G.j (a.eval s • J.Λ s)) := by
  sorry
end Bundles
end AutomorphicPeriods.InducedFunctionals.Route2

-- AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaP
namespace AutomorphicPeriods.InducedFunctionals.TheoremN
open LieModule
variable {𝕜 𝔨 W : Type*} [Field 𝕜] [LieRing 𝔨] [LieAlgebra 𝕜 𝔨]
  [AddCommGroup W] [Module 𝕜 W] [LieRingModule 𝔨 W]
section Defs
variable (𝔫 : LieSubalgebra 𝕜 𝔨)
/-- `𝔫P`: the span of the `⁅x, p⁆`, `x ∈ 𝔫`, `p ∈ P`. -/
def nSpan (P : Submodule 𝕜 W) : Submodule 𝕜 W :=
  Submodule.span 𝕜 {w | ∃ x ∈ 𝔫, ∃ p ∈ P, ⁅x, p⁆ = w}
/-- `𝔫W`, so that `H₀(𝔫; W) = W/𝔫W`. -/
def nW : Submodule 𝕜 W := nSpan 𝔫 ⊤
variable [LieModule 𝕜 𝔨 W]
/-- `W^{(𝔩,χ)}`: the vectors on which `𝔩` acts by `χ`. -/
def eigen (𝔩 : LieSubalgebra 𝕜 𝔨) (χ : 𝔩 → 𝕜) : Submodule 𝕜 W where
  carrier := {w | ∀ x : 𝔩, ⁅(x : 𝔨), w⁆ = χ x • w}
  add_mem' {v w} hv hw x := by simp [lie_add, hv x, hw x, smul_add]
  zero_mem' x := by simp
  smul_mem' c w hw x := by simp [lie_smul, hw x, smul_comm c (χ x) w]
variable (W) in
/-- `W` is a sum of finite-dimensional `𝔨`-submodules on each of which every element of `𝔫` acts
nilpotently. -/
def LocallyFiniteNil : Prop :=
  ∀ w : W, ∃ N : LieSubmodule 𝕜 𝔨 W, w ∈ N ∧ FiniteDimensional 𝕜 N ∧
    ∀ x ∈ 𝔫, ∃ k : ℕ, ∀ m ∈ N, (toEnd 𝕜 𝔨 W x ^ k) m = 0
end Defs
variable [LieModule 𝕜 𝔨 W]
end AutomorphicPeriods.InducedFunctionals.TheoremN

-- AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaA
namespace AutomorphicPeriods.InducedFunctionals.TheoremN
open Route2 Module
variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B]
  (ρ : Representation ℂ K B) (K' L : Subgroup K) (ε : L →* ℂ) (B0 : Submodule ℂ B)
/-- (Coh5): `L · K′ = K`, i.e. `L` meets every coset of `K′` in `K`. -/
def Coh5 : Prop := ∀ g : K, ∃ l ∈ L, ∃ k ∈ K', g = l * k
/-- `Hom_L(B, ε)`. -/
def homL : Submodule ℂ (Dual ℂ B) := charHom (fun l : L => ρ l) (fun l => ε l)
/-- `ε|_{L′}` on `L′ = L ⊓ K′`. -/
def epsRes (l : ↥(L ⊓ K')) : ℂ := ε ⟨l, (Subgroup.mem_inf.mp l.2).1⟩
variable {K' B0} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0)
/-- The action of `L′` on `B°`. -/
def rhoRes (l : ↥(L ⊓ K')) : End ℂ B0 :=
  (ρ l).restrict (fun b hb => hB0 l (Subgroup.mem_inf.mp l.2).2 b hb)
variable (K')
/-- `Hom_{L′}(B°, ε|_{L′})`. -/
def homLres : Submodule ℂ (Dual ℂ B0) := charHom (rhoRes ρ L hB0) (epsRes K' L ε)
variable {ρ K' L ε hB0}
/-- Elements of `K′` map `B°` onto itself. -/
theorem map_eq_of_mem (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) {k : K} (hk : k ∈ K') :
    B0.map (ρ k) = B0 := by
  refine le_antisymm ?_ fun b hb => ?_
  · rintro _ ⟨b, hb, rfl⟩
    exact hB0 k hk b hb
  · refine ⟨ρ k⁻¹ b, hB0 _ (K'.inv_mem hk) b hb, ?_⟩
    change (ρ k * ρ k⁻¹) b = b
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
variable (ρ)
/-- `γB° = ρ(g)B°` for `γ = gK′`. -/
def translate (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) (q : K ⧸ K') : Submodule ℂ B :=
  Quotient.liftOn' q (fun g => B0.map (ρ g)) (by
    intro g h hgh
    have hk : g⁻¹ * h ∈ K' := QuotientGroup.leftRel_apply.mp hgh
    have : h = g * (g⁻¹ * h) := (mul_inv_cancel_left g h).symm
    change B0.map (ρ g) = B0.map (ρ h)
    rw [this, map_mul, Module.End.mul_eq_comp, Submodule.map_comp, map_eq_of_mem hB0 hk])
variable {ρ}
variable (ρ hB0 ε)
variable {ρ ε hB0}
end AutomorphicPeriods.InducedFunctionals.TheoremN

-- AutomorphicPeriods.InducedFunctionals.TheoremN.Fixed
namespace AutomorphicPeriods.InducedFunctionals.TheoremN
open Route2 Module
variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B]
  {ρ : Representation ℂ K B} {K' L : Subgroup K} {ε : L →* ℂ} {B0 : Submodule ℂ B}
  (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0)
attribute [local instance high] AutomorphicPeriods.Common.isScalarTower_complex
  AutomorphicPeriods.Common.submonoidClass_subgroup in
variable (K' L ε) in
/-- `(B°)^{(L′,ε)}`: the vectors of `B°` on which `L′` acts by `ε`. -/
def fixedSub : Submodule ℂ B0 where
  carrier := {v | ∀ l : ↥(L ⊓ K'), rhoRes ρ L hB0 l v = epsRes K' L ε l • v}
  add_mem' {v w} hv hw l := by simp [map_add, hv l, hw l, smul_add]
  zero_mem' l := by simp
  smul_mem' c v hv l := by simp [map_smul, hv l, smul_comm c]
end AutomorphicPeriods.InducedFunctionals.TheoremN

-- AutomorphicPeriods.InducedFunctionals.Deferred.Nonvanishing
namespace AutomorphicPeriods.InducedFunctionals.Deferred
open TheoremN Route2 Datum Module
section Group
variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B]
/-- `B = ind_{K′}^K B°`: the translates `ρ(g)B°`, `gK′ ∈ K/K′`, are independent and span `B`. -/
structure BottomInduced (ρ : Representation ℂ K B) {K' : Subgroup K} {B0 : Submodule ℂ B}
    (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) : Prop where
  indep : iSupIndep (translate ρ hB0)
  iSup_eq_top : iSup (translate ρ hB0) = ⊤
/-- `B° = (B°)^{(L′,ε)} + W_ε(B°)`. -/
structure FixedSplitting {ρ : Representation ℂ K B} (K' L : Subgroup K) (ε : L →* ℂ)
    {B0 : Submodule ℂ B} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) : Prop where
  sup_eq_top : fixedSub K' L ε hB0 ⊔ coinvSpan (rhoRes ρ L hB0) (epsRes K' L ε) = ⊤
/-- `(B°)^{(L′,ε)} ⊆ (B°)^{(𝔩,dε)}`. -/
structure FixedInLieEigen {ρ : Representation ℂ K B} (K' L : Subgroup K) (ε : L →* ℂ)
    {B0 : Submodule ℂ B} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) {𝔨 : Type*} [LieRing 𝔨]
    [LieAlgebra ℂ 𝔨] [LieRingModule 𝔨 B0] [LieModule ℂ 𝔨 B0] (𝔩 : LieSubalgebra ℂ 𝔨)
    (dε : 𝔩 → ℂ) : Prop where
  le : fixedSub K' L ε hB0 ≤ eigen 𝔩 dε
/-- `η_{𝔩,0} ∈ Hom_L(B, ε)`. -/
structure EtaBottomEquivariant (ρ : Representation ℂ K B) (L : Subgroup K) (ε : L →* ℂ)
    (η : Dual ℂ B) : Prop where
  mem : η ∈ homL ρ L ε
/-- `η_{𝔩,0}|_{B°} = c · η°_{𝔩,0}` for a constant `c ≠ 0`. -/
structure EtaBottomRestriction (B0 : Submodule ℂ B) (η : Dual ℂ B) (η0 : Dual ℂ B0) : Prop where
  exists_const : ∃ c : ℂ, c ≠ 0 ∧ ∀ b : B0, η b = c * η0 b
/-- Assumed: an implication of the non-vanishing criterion (Theorem 2.20 of [IndFunct]), for
`(𝔤, K′) ⊇ (𝔥, L′)`: if the map `(B°)^{(L′,ε)} → H₀(𝔫; B°)` is non-zero, then `η°_{𝔩,0} ≠ 0`. The
hypotheses of the printed theorem on the inducing data are not expressible here and are omitted. -/
structure NonvanishingCriterion {ρ : Representation ℂ K B} (K' L : Subgroup K) (ε : L →* ℂ)
    {B0 : Submodule ℂ B} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) {𝔨 : Type*} [LieRing 𝔨]
    [LieAlgebra ℂ 𝔨] [LieRingModule 𝔨 B0] (𝔫 : LieSubalgebra ℂ 𝔨) (η0 : Dual ℂ B0) : Prop where
  ne_zero : (∃ v ∈ fixedSub K' L ε hB0, v ∉ nW (W := B0) 𝔫) → η0 ≠ 0
end Group
section Lie
variable {𝔨 : Type*} [LieRing 𝔨] [LieAlgebra ℂ 𝔨]
/-- `𝔨 = 𝔩 + 𝔟`. -/
structure CompactTransversality (𝔩 𝔟 : LieSubalgebra ℂ 𝔨) : Prop where
  sup_eq_top : 𝔩.toSubmodule ⊔ 𝔟.toSubmodule = ⊤
variable (W : Type*) [AddCommGroup W] [Module ℂ W] [LieRingModule 𝔨 W] [LieModule ℂ 𝔨 W]
variable (𝔨) in
/-- `B°` is completely reducible as a `𝔨`-module. -/
structure BcircCompletelyReducible : Prop where
  complementedLattice : ComplementedLattice (LieSubmodule ℂ 𝔨 W)
/-- `B°` is a sum of finite-dimensional `𝔨`-submodules on which every element of `𝔫` acts
nilpotently. -/
structure BcircNilpotentAction (𝔫 : LieSubalgebra ℂ 𝔨) : Prop where
  locallyFiniteNil : LocallyFiniteNil W 𝔫
end Lie
end AutomorphicPeriods.InducedFunctionals.Deferred

-- AutomorphicPeriods.InducedFunctionals.Hyp.Nonvanishing
namespace AutomorphicPeriods.InducedFunctionals.Hyp
open TheoremN
variable {𝔨 : Type*} [LieRing 𝔨] [LieAlgebra ℂ 𝔨]
variable (W : Type*) [AddCommGroup W] [Module ℂ W] [LieRingModule 𝔨 W] [LieModule ℂ 𝔨 W]
/-- Assumed: `H₀(𝔫; B°) = B°/𝔫B°` has dimension at most one (source: Borel–Bott–Weil). -/
structure BorelBottWeilLine (𝔫 : LieSubalgebra ℂ 𝔨) : Prop where
  rank_le_one : Module.rank ℂ (W ⧸ nW (W := W) 𝔫) ≤ 1
end AutomorphicPeriods.InducedFunctionals.Hyp

-- AutomorphicPeriods.InducedFunctionals.TheoremN.Assembly
namespace AutomorphicPeriods.InducedFunctionals.TheoremN
open Route2 Datum Module Hyp Deferred
variable {K B 𝔨 : Type*} [Group K] [AddCommGroup B] [Module ℂ B] [LieRing 𝔨] [LieAlgebra ℂ 𝔨]
  {ρ : Representation ℂ K B} {K' L : Subgroup K} {ε : L →* ℂ} {B0 : Submodule ℂ B}
  (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0)
variable [LieRingModule 𝔨 B0] [LieModule ℂ 𝔨 B0] {𝔩 𝔟 𝔫 : LieSubalgebra ℂ 𝔨}
/-- Theorem N (Theorem 5.5) of [IndFunct]. Under the hypotheses listed, among them that `𝔟` normalizes
`𝔫`, which holds for the subalgebras of the paper, `dim Hom_L(B, ε) ≤ 1`, and the bottom-layer
functional `η` is non-zero if and only if `Hom_L(B, ε) ≠ 0`. -/
theorem theoremN (hind : BottomInduced ρ hB0)
    (hLK : Coh5 K' L)
    (hsum : CompactTransversality 𝔩 𝔟) (hideal : ∀ b ∈ 𝔟, ∀ n ∈ 𝔫, ⁅b, n⁆ ∈ 𝔫)
    (hcr : BcircCompletelyReducible 𝔨 B0) (hfin : BcircNilpotentAction B0 𝔫) (dε : 𝔩 → ℂ)
    (hcompact : FixedSplitting K' L ε hB0) (hdiff : FixedInLieEigen K' L ε hB0 𝔩 dε)
    (hline : BorelBottWeilLine B0 𝔫)
    (η : Dual ℂ B) (hη : EtaBottomEquivariant ρ L ε η) (η0 : Dual ℂ B0)
    (hR : EtaBottomRestriction B0 η η0) (hcrit : NonvanishingCriterion K' L ε hB0 𝔫 η0) :
    Module.rank ℂ (homL ρ L ε) ≤ 1 ∧ (η ≠ 0 ↔ homL ρ L ε ≠ ⊥) := by
  sorry
end AutomorphicPeriods.InducedFunctionals.TheoremN

-- AutomorphicPeriods.InducedFunctionals.Weights.Branching
namespace AutomorphicPeriods.InducedFunctionals.Weights
open Finset Hyp
/-- The chain `k₁, l₁, k₂, l₂, …` (`c (2j) = k j`, `c (2j + 1) = l j`, `0`-based); it has `n`
terms. -/
def interleave (k l : ℕ → ℤ) (i : ℕ) : ℤ := if i % 2 = 0 then k (i / 2) else l (i / 2)
/-- Condition (e) on `k`, `l`: `k₁ ≥ l₁ ≥ k₂ ≥ l₂ ≥ ⋯`, the last inequality taken with the absolute
value of the last term, i.e. `c₀ ≥ c₁ ≥ ⋯ ≥ c_{n−2} ≥ |c_{n−1}|` for the chain `c = interleave k
l`. -/
def CondE (n : ℕ) (k l : ℕ → ℤ) : Prop :=
  (∀ i, i + 2 < n → interleave k l (i + 1) ≤ interleave k l i) ∧
    (2 ≤ n → |interleave k l (n - 1)| ≤ interleave k l (n - 2))
/-- `k_j = n + 3 − 2j` (`1`-based): the weight `2ρ(𝔲 ∩ 𝔰)` for `GL_{n+1}(ℝ)` at `μ = 0`. -/
def kZero (n : ℕ) (j : ℕ) : ℤ := (n : ℤ) + 1 - 2 * j
/-- `l_j = n + 2 − 2j` (`1`-based): the weight `2ρ(𝔲 ∩ 𝔰)` for `GL_n(ℝ)` at `μ = 0`. -/
def lZero (n : ℕ) (j : ℕ) : ℤ := (n : ℤ) - 2 * j
end AutomorphicPeriods.InducedFunctionals.Weights

-- AutomorphicPeriods.InducedFunctionals.Weights.HighestWeight
namespace AutomorphicPeriods.InducedFunctionals.Weights
variable {𝔨 : Type*} [LieRing 𝔨] [LieAlgebra ℂ 𝔨] (W : Type*) [AddCommGroup W] [Module ℂ W]
  [LieRingModule 𝔨 W]
/-- `w` is a highest weight of `W` with respect to `𝔫` in the coordinates `H`: some `v ≠ 0` in `W`
is annihilated by `𝔫` and satisfies `H i · v = w i v` for `i < m`. -/
def IsHighestWeight (𝔫 : LieSubalgebra ℂ 𝔨) (H : ℕ → 𝔨) (m : ℕ) (w : ℕ → ℤ) : Prop :=
  ∃ v : W, v ≠ 0 ∧ (∀ x ∈ 𝔫, ⁅x, v⁆ = 0) ∧ ∀ i < m, ⁅H i, v⁆ = ((w i : ℤ) : ℂ) • v
end AutomorphicPeriods.InducedFunctionals.Weights

-- AutomorphicPeriods.InducedFunctionals.Deferred.Weights
namespace AutomorphicPeriods.InducedFunctionals.Deferred
open Weights TheoremN
section Bottom
variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B] {𝔨 : Type*} [LieRing 𝔨]
  [LieAlgebra ℂ 𝔨]
/-- `w` is the highest weight of the `𝔨`-module `B°` with respect to `𝔫`, in the coordinates `H`. -/
structure KTypeHighestWeight (B0 : Submodule ℂ B) [LieRingModule 𝔨 B0] (𝔫 : LieSubalgebra ℂ 𝔨)
    (H : ℕ → 𝔨) (m : ℕ) (w : ℕ → ℤ) : Prop where
  isHighestWeight : IsHighestWeight B0 𝔫 H m w
end Bottom
section LCK
variable {K : Type*} [Group K]
/-- `L · K′ = K`, i.e. (Coh5) for the Rankin–Selberg datum. -/
def LCK (K' L : Subgroup K) : Prop := Coh5 K' L
end LCK
end AutomorphicPeriods.InducedFunctionals.Deferred

-- AutomorphicPeriods.InducedFunctionals.Hyp.Branching
namespace AutomorphicPeriods.InducedFunctionals.Hyp
open Weights TheoremN
variable {K B : Type*} [Group K] [AddCommGroup B] [Module ℂ B] {𝔨 : Type*} [LieRing 𝔨]
  [LieAlgebra ℂ 𝔨]
/-- Assumed: the branching law at a real place: if `(k, l)` is the highest weight of `B°` and
satisfies condition (e), then `Hom_{L′}(B°, ε|_{L′}) ≠ 0`. -/
structure BranchingSO (n : ℕ) (k l : ℕ → ℤ) (ρ : Representation ℂ K B) (K' L : Subgroup K)
    (ε : L →* ℂ) {B0 : Submodule ℂ B} (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0) [LieRingModule 𝔨 B0]
    (𝔫 : LieSubalgebra ℂ 𝔨) (H : ℕ → 𝔨) : Prop where
  homLres_ne_bot : IsHighestWeight B0 𝔫 H n (interleave k l) → CondE n k l →
    homLres ρ K' L ε hB0 ≠ ⊥
end AutomorphicPeriods.InducedFunctionals.Hyp

-- AutomorphicPeriods.InducedFunctionals.Weights.Nzero
namespace AutomorphicPeriods.InducedFunctionals.Weights
open TheoremN Route2 Datum Module Hyp Deferred
variable {K B 𝔨 : Type*} [Group K] [AddCommGroup B] [Module ℂ B] [LieRing 𝔨] [LieAlgebra ℂ 𝔨]
  {ρ : Representation ℂ K B} {K' L : Subgroup K} {ε : L →* ℂ} {B0 : Submodule ℂ B}
  (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0)
  [LieRingModule 𝔨 B0] [LieModule ℂ 𝔨 B0] {𝔩 𝔟 𝔫 : LieSubalgebra ℂ 𝔨}
/-- Part of Proposition 5.9 of [IndFunct]: one real place, trivial coefficient system `μ = 0`. If the
bottom layer has the highest weight `(kZero, lZero)` up to the sign of the last coordinate (in the
paper a computation, here the hypotheses `hk`, `hlast`), the bottom-layer functional `η` is
non-zero. Complex places, several places, the twist by characters of `π₀(G)` and the assertion
`Hom_L(B, ε) ≠ 0` are not part of the statement. -/
theorem nzero_real (n : ℕ) (k l : ℕ → ℤ)
    (hk : ∀ i, i + 1 < n → interleave k l i = interleave (kZero n) (lZero n) i)
    (hlast : |interleave k l (n - 1)| = |interleave (kZero n) (lZero n) (n - 1)|)
    (𝔫hw : LieSubalgebra ℂ 𝔨) (H : ℕ → 𝔨) (hhw : KTypeHighestWeight B0 𝔫hw H n (interleave k l))
    (hBrSO : BranchingSO n k l ρ K' L ε hB0 𝔫hw H)
    (hind : BottomInduced ρ hB0)
    (hLK : LCK K' L)
    (hsum : CompactTransversality 𝔩 𝔟) (hideal : ∀ b ∈ 𝔟, ∀ n ∈ 𝔫, ⁅b, n⁆ ∈ 𝔫)
    (hcr : BcircCompletelyReducible 𝔨 B0) (hfin : BcircNilpotentAction B0 𝔫) (dε : 𝔩 → ℂ)
    (hcompact : FixedSplitting K' L ε hB0) (hdiff : FixedInLieEigen K' L ε hB0 𝔩 dε)
    (η : Dual ℂ B) (hη : EtaBottomEquivariant ρ L ε η) (η0 : Dual ℂ B0)
    (hR : EtaBottomRestriction B0 η η0) (hcrit : NonvanishingCriterion K' L ε hB0 𝔫 η0) :
    η ≠ 0 := by
  sorry
end AutomorphicPeriods.InducedFunctionals.Weights

-- AutomorphicPeriods.InducedFunctionals.BC.Mates
open CategoryTheory CategoryTheory.Limits
namespace AutomorphicPeriods.InducedFunctionals.BC
universe v u
/-- A commuting square of categories with forgetful functors `fKC, fKL, fCT, fLT`, right adjoints
`gKC`, `gLT` of `fKC`, `fLT`, and the identification `σ` of the two composites. -/
structure MateSquare (K C L T : Type u) [Category.{v} K] [Category.{v} C] [Category.{v} L]
    [Category.{v} T] where
  fKC : K ⥤ C
  gKC : C ⥤ K
  adjKC : fKC ⊣ gKC
  fKL : K ⥤ L
  fCT : C ⥤ T
  fLT : L ⥤ T
  gLT : T ⥤ L
  adjLT : fLT ⊣ gLT
  σ : fKL ⋙ fLT ⟶ fKC ⋙ fCT
namespace MateSquare
variable {K C L T : Type u} [Category.{v} K] [Category.{v} C] [Category.{v} L] [Category.{v} T]
  (S : MateSquare K C L T)
/-- `β^equi : fKL ∘ gKC ⟶ gLT ∘ fCT`, the mate of `σ`. -/
def beta : S.gKC ⋙ S.fKL ⟶ S.fCT ⋙ S.gLT := mateEquiv S.adjKC S.adjLT S.σ
variable [HasZeroMorphisms L] [HasZeroMorphisms T]
end MateSquare
/-- A transport of one square to another: four equivalences commuting with the forgetful functors,
compatibly with the identifications `σ`, `σ'`. -/
structure MateTransport {K C L T K' C' L' T' : Type u} [Category.{v} K] [Category.{v} C]
    [Category.{v} L] [Category.{v} T] [Category.{v} K'] [Category.{v} C'] [Category.{v} L']
    [Category.{v} T'] (S : MateSquare K C L T) (S' : MateSquare K' C' L' T') where
  eK : K ≌ K'
  eC : C ≌ C'
  eL : L ≌ L'
  eT : T ≌ T'
  τKC : S.fKC ⋙ eC.functor ≅ eK.functor ⋙ S'.fKC
  τKL : S.fKL ⋙ eL.functor ≅ eK.functor ⋙ S'.fKL
  τCT : S.fCT ⋙ eT.functor ≅ eC.functor ⋙ S'.fCT
  τLT : S.fLT ⋙ eT.functor ≅ eL.functor ⋙ S'.fLT
  coh : ∀ k : K, τLT.hom.app (S.fKL.obj k) ≫ S'.fLT.map (τKL.hom.app k) ≫ S'.σ.app (eK.functor.obj k) =
    eT.functor.map (S.σ.app k) ≫ τCT.hom.app (S.fKC.obj k) ≫ S'.fCT.map (τKC.hom.app k)
namespace MateTransport
variable {K C L T K' C' L' T' : Type u} [Category.{v} K] [Category.{v} C]
    [Category.{v} L] [Category.{v} T] [Category.{v} K'] [Category.{v} C'] [Category.{v} L']
    [Category.{v} T'] {S : MateSquare K C L T} {S' : MateSquare K' C' L' T'}
    [HasZeroMorphisms L] [HasZeroMorphisms T] [HasZeroMorphisms L'] [HasZeroMorphisms T']
    (Φ : MateTransport S S')
end MateTransport
end AutomorphicPeriods.InducedFunctionals.BC

-- AutomorphicPeriods.InducedFunctionals.BC.Concentrated
open CategoryTheory CategoryTheory.Limits
namespace AutomorphicPeriods.InducedFunctionals.BC
universe v u
/-- The functor `ι` placing a module in degree `S_𝔮` and the cohomology functor `Hs` in that
degree. -/
structure ConcentratedData (Mod D : Type u) [Category.{v} Mod] [Category.{v} D] where
  ι : Mod ⥤ D
  Hs : D ⥤ Mod
end AutomorphicPeriods.InducedFunctionals.BC

-- AutomorphicPeriods.InducedFunctionals.BC.RhoData
open CategoryTheory CategoryTheory.Limits
namespace AutomorphicPeriods.InducedFunctionals.BC
universe v u
/-- The data attached to one `μ`: the square of equivariant derived categories with forgetful and
Zuckerman functors, the standard module `M`, the passage to modules in degree `S_𝔮`, the restriction
`Res` from `(𝔤,L)`- to `(𝔥,L)`-modules, the base change isomorphism `b`, the Hard Duality
isomorphisms, and the map `ρ`. -/
structure RhoData (K C L T Mod Mod' : Type u) [Category.{v} K] [Category.{v} C] [Category.{v} L]
    [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T] [Category.{v} Mod]
    [HasZeroMorphisms Mod] [Category.{v} Mod'] [HasZeroMorphisms Mod'] where
  S : MateSquare K C L T
  M : C
  cd : ConcentratedData Mod L
  Res : Mod ⥤ Mod'
  resFaithful : Res.Faithful
  resZero : Res.PreservesZeroMorphisms
  V : Mod'
  I : Mod'
  Z : Mod'
  ρ : V ⟶ I
  g : Res.obj (cd.Hs.obj (S.fKL.obj (S.gKC.obj M))) ⟶ Z
  b : Res.obj (cd.Hs.obj (S.gLT.obj (S.fCT.obj M))) ≅ Z
  D1 : V ≅ Res.obj (cd.Hs.obj (S.fKL.obj (S.gKC.obj M)))
  D2 : I ≅ Z
  hρ : ρ = D1.hom ≫ g ≫ D2.inv
end AutomorphicPeriods.InducedFunctionals.BC

-- AutomorphicPeriods.InducedFunctionals.Hyp.Comparison
open CategoryTheory
namespace AutomorphicPeriods.InducedFunctionals.Hyp
open BC
universe v u
section Derived
variable {Mod D : Type u} [Category.{v} Mod] [Category.{v} D]
/-- The functor placing a module in degree `S_𝔮` is fully faithful. -/
structure PlacementFullyFaithful (c : ConcentratedData Mod D) : Prop where
  full : c.ι.Full
  faithful : c.ι.Faithful
end Derived
end AutomorphicPeriods.InducedFunctionals.Hyp

-- AutomorphicPeriods.InducedFunctionals.Deferred.Comparison
open CategoryTheory CategoryTheory.Limits Polynomial
namespace AutomorphicPeriods.InducedFunctionals.Deferred
open BC
universe v u
section Derived
variable {Mod D : Type u} [Category.{v} Mod] [Category.{v} D]
/-- An object with cohomology in the single degree `S_𝔮` is isomorphic to its cohomology placed in
that degree, naturally. -/
structure ConcentratedIso (c : ConcentratedData Mod D) : Prop where
  exists_iso : ∃ iso : ∀ X, c.ι.essImage X → (X ≅ c.ι.obj (c.Hs.obj X)),
    ∀ {X Y : D} (hX : c.ι.essImage X) (hY : c.ι.essImage Y) (f : X ⟶ Y),
      f ≫ (iso Y hY).hom = (iso X hX).hom ≫ c.ι.map (c.Hs.map f)
end Derived
section Rho
variable {K C L T Mod Mod' : Type u} [Category.{v} K] [Category.{v} C] [Category.{v} L]
  [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T] [Category.{v} Mod]
  [HasZeroMorphisms Mod] [Category.{v} Mod'] [HasZeroMorphisms Mod']
/-- Source and target of `β^equi(M)` have their cohomology in the single degree `S_𝔮`. -/
structure ZuckermanSingleDegree (R : RhoData K C L T Mod Mod') : Prop where
  src : R.cd.ι.essImage (R.S.fKL.obj (R.S.gKC.obj R.M))
  tgt : R.cd.ι.essImage (R.S.gLT.obj (R.S.fCT.obj R.M))
/-- `δ∘α₁` is `H^{S_𝔮}` of the mate `β^equi(M)`, followed by the base change isomorphism `b`. -/
structure DeltaAlphaFactorization (R : RhoData K C L T Mod Mod') : Prop where
  eq : R.g = R.Res.map (R.cd.Hs.map (R.S.beta.app R.M)) ≫ R.b.hom
/-- `ρ ≠ 0` at `μ₀ = 0`. -/
structure RhoNonzeroAtZero (R₀ : RhoData K C L T Mod Mod') : Prop where
  ne_zero : R₀.ρ ≠ 0
variable {K' C' L' T' Mod'' : Type u} [Category.{v} K'] [Category.{v} C'] [Category.{v} L']
  [Category.{v} T'] [HasZeroMorphisms L'] [HasZeroMorphisms T'] [Category.{v} Mod'']
  [HasZeroMorphisms Mod'']
/-- The translation equivalence from the square of `μ₀` to that of `μ`, commuting with the forgetful
functors, and carrying the standard module of `μ₀` to that of `μ` after a twist. -/
structure TranslationEquivalence (R₀ : RhoData K C L T Mod Mod')
    (R : RhoData K' C' L' T' Mod'' Mod') : Prop where
  exists_transport : ∃ (Φ : MateTransport R₀.S R.S) (Ξ : MateTransport R.S R.S),
    Nonempty (Ξ.eC.functor.obj (Φ.eC.functor.obj R₀.M) ≅ R.M)
end Rho
section Linear
variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [Linear ℂ 𝒜]
/-- `Hom_{(𝔤,L)}(Γ(𝒳,ℳ), Γ(O_H,𝒩)) = ℂ · ρ_geo`. -/
structure HomLine {Vg Ig : 𝒜} (ρgeo : Vg ⟶ Ig) : Prop where
  exists_smul : ∀ f : Vg ⟶ Ig, ∃ c : ℂ, f = c • ρgeo
end Linear
section Functionals
variable {V Ig I : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Ig] [Module ℂ Ig]
  [AddCommGroup I] [Module ℂ I]
/-- `aug_s ∘ φ` lies in the line spanned by `aug^geo_s`, for every `s`. -/
structure AugGeoLine (φ : Ig ≃ₗ[ℂ] I) (aug : ℂ → Module.Dual ℂ I) (augG : ℂ → Module.Dual ℂ Ig) :
    Prop where
  exists_scalar : ∀ s, ∃ k : ℂ, ∀ x, aug s (φ x) = k * augG s x
/-- `s ↦ aug_s(φ(w))` is the polynomial `p`. -/
structure AugPolynomial (φ : Ig ≃ₗ[ℂ] I) (aug : ℂ → Module.Dual ℂ I) (w : Ig) (p : ℂ[X]) :
    Prop where
  eval_eq : ∀ s, aug s (φ w) = p.eval s
/-- `aug_s ∘ ρ = a(s) Λ_s` and `aug^geo_s ∘ ρ_geo ∘ ι = a'(s) Λ_s` for every `s`. -/
structure EtaProportionalToLambda (ρ : V →ₗ[ℂ] I) (ρG : V →ₗ[ℂ] Ig) (aug : ℂ → Module.Dual ℂ I)
    (augG : ℂ → Module.Dual ℂ Ig) (Λ : ℂ → Module.Dual ℂ V) (a a' : ℂ → ℂ) : Prop where
  eta_eq : ∀ s, (aug s) ∘ₗ ρ = a s • Λ s
  etaGeo_eq : ∀ s, (augG s) ∘ₗ ρG = a' s • Λ s
end Functionals
/-- `a'(s) ≠ 0` for `s ∉ E`. -/
structure GeometricImageNonvanishing (a' : ℂ → ℂ) (E : Set ℂ) : Prop where
  ne_zero : ∀ s ∉ E, a' s ≠ 0
end AutomorphicPeriods.InducedFunctionals.Deferred

-- AutomorphicPeriods.InducedFunctionals.BC.Comparison
open CategoryTheory CategoryTheory.Limits Polynomial
namespace AutomorphicPeriods.InducedFunctionals.BC
open Hyp Deferred
universe v u
/-- The scalar of the base change theorem (Theorem 6.22) of [IndFunct], for given isomorphisms `Θ_K`,
`Θ_*`: for the data `R₀` at `μ₀ = 0` and `R` at `μ`, and if every morphism `Γ(𝒳,ℳ) → Γ(O_H,𝒩)` is a
multiple of `ρ_geo`, the map `β = H^S(β^equi(M))` satisfies `β ∘ Θ_K = c · Θ_* ∘ ρ_geo` for some
`c ≠ 0`. The existence of `Θ_K`, `Θ_*` is not part of the statement. The printed statement is under
Hypothesis (T); (T) is not expressible in these data and does not occur in the Lean statement; it
enters the proofs of the inputs in the paper. -/
theorem bc_scalar {K C L T Mod K' C' L' T' Mod'' Mod' : Type u} [Category.{v} K] [Category.{v} C]
    [Category.{v} L] [Category.{v} T] [HasZeroMorphisms L] [HasZeroMorphisms T]
    [Category.{v} Mod] [HasZeroMorphisms Mod] [Category.{v} Mod']
    [HasZeroMorphisms Mod'] [Category.{v} K'] [Category.{v} C'] [Category.{v} L'] [Category.{v} T']
    [HasZeroMorphisms L'] [HasZeroMorphisms T'] [Category.{v} Mod''] [Preadditive Mod'']
    [Linear ℂ Mod'']
    (R₀ : RhoData K C L T Mod Mod') (R : RhoData K' C' L' T' Mod'' Mod')
    (hff₀ : PlacementFullyFaithful R₀.cd) (hiso₀ : ConcentratedIso R₀.cd)
    (hsd₀ : ZuckermanSingleDegree R₀) (hg₀ : DeltaAlphaFactorization R₀)
    (hff : PlacementFullyFaithful R.cd) (hiso : ConcentratedIso R.cd)
    (hsd : ZuckermanSingleDegree R) (hg : DeltaAlphaFactorization R)
    (htr : TranslationEquivalence R₀ R) (h₀ : RhoNonzeroAtZero R₀) {Vg Ig : Mod''}
    (ΘK : Vg ≅ R.cd.Hs.obj (R.S.fKL.obj (R.S.gKC.obj R.M)))
    (Θs : Ig ≅ R.cd.Hs.obj (R.S.gLT.obj (R.S.fCT.obj R.M)))
    (ρgeo : Vg ⟶ Ig) (hline : HomLine ρgeo) :
    ∃ c : ℂ, c ≠ 0 ∧
      ΘK.hom ≫ R.cd.Hs.map (R.S.beta.app R.M) = c • (ρgeo ≫ Θs.hom) := by
  sorry
end AutomorphicPeriods.InducedFunctionals.BC

-- AutomorphicPeriods.InducedFunctionals.BC.EndToEnd
open CategoryTheory CategoryTheory.Limits
namespace AutomorphicPeriods.InducedFunctionals.BC
open Hyp Deferred
/-- `φ = 𝒟⁻¹ ∘ Θ_L : Res Γ(O_H,𝒩) ≃ I`, `Θ_L` being `Res Θ_*` followed by base change. -/
noncomputable def RhoData.phiGeo {K C L T Mod : Type 1} [Category.{0} K] [Category.{0} C]
    [Category.{0} L] [Category.{0} T] [HasZeroMorphisms L] [HasZeroMorphisms T] [Category.{0} Mod]
    [HasZeroMorphisms Mod] (R : RhoData K C L T Mod (ModuleCat.{0} ℂ)) {Ig : Mod}
    (Θs : Ig ≅ R.cd.Hs.obj (R.S.gLT.obj (R.S.fCT.obj R.M))) :
    ↥(R.Res.obj Ig) ≃ₗ[ℂ] ↥R.I :=
  (R.Res.mapIso Θs ≪≫ R.b ≪≫ R.D2.symm).toLinearEquiv
/-- `ρ_geo ∘ ι : V → Res Γ(O_H,𝒩)`, `ι = Θ_K⁻¹ ∘ 𝒟`. -/
noncomputable def RhoData.rhoGeoIota {K C L T Mod : Type 1} [Category.{0} K] [Category.{0} C]
    [Category.{0} L] [Category.{0} T] [HasZeroMorphisms L] [HasZeroMorphisms T] [Category.{0} Mod]
    [HasZeroMorphisms Mod] (R : RhoData K C L T Mod (ModuleCat.{0} ℂ)) {Vg Ig : Mod}
    (ΘK : Vg ≅ R.cd.Hs.obj (R.S.fKL.obj (R.S.gKC.obj R.M))) (ρgeo : Vg ⟶ Ig) :
    ↥R.V →ₗ[ℂ] ↥(R.Res.obj Ig) :=
  (R.D1.hom ≫ R.Res.map ΘK.inv ≫ R.Res.map ρgeo).hom
/-- Part (ii) of the base change corollary (Corollary 6.23) of [IndFunct], without its assertion on
the bottom layer: under the inputs listed, `a = κ a'` with `κ ≠ 0`, the zeros of `a` lie in `E`, `a`
is not identically zero, and `η_s ≠ 0` for `s ∉ E`. Part (i) is not part of the statement. The
isomorphisms `Θ_K`, `Θ_*`, the linearity of `Res`, `aug_s ≠ 0`, the value `ℓ ≠ 0` of `aug^geo_s` at
`w`, `Λ_s ≠ 0` and the density of the complement of `E` are hypotheses. The printed statement is
under Hypothesis (T); (T) is not expressible in these data and does not occur in the Lean statement;
it enters the proofs of the inputs in the paper. -/
theorem bc_end_to_end {K C L T Mod K' C' L' T' Mod'' : Type 1} [Category.{0} K] [Category.{0} C]
    [Category.{0} L] [Category.{0} T] [HasZeroMorphisms L] [HasZeroMorphisms T]
    [Category.{0} Mod] [HasZeroMorphisms Mod] [Category.{0} K'] [Category.{0} C'] [Category.{0} L']
    [Category.{0} T'] [HasZeroMorphisms L'] [HasZeroMorphisms T'] [Category.{0} Mod'']
    [Preadditive Mod''] [Linear ℂ Mod'']
    (R₀ : RhoData K C L T Mod (ModuleCat.{0} ℂ)) (R : RhoData K' C' L' T' Mod'' (ModuleCat.{0} ℂ))
    (hff₀ : PlacementFullyFaithful R₀.cd) (hiso₀ : ConcentratedIso R₀.cd)
    (hsd₀ : ZuckermanSingleDegree R₀) (hg₀ : DeltaAlphaFactorization R₀)
    (hff : PlacementFullyFaithful R.cd) (hiso : ConcentratedIso R.cd)
    (hsd : ZuckermanSingleDegree R) (hg : DeltaAlphaFactorization R)
    (htr : TranslationEquivalence R₀ R) (h₀ : RhoNonzeroAtZero R₀)
    (hsmul : ∀ {X Y : Mod''} (c : ℂ) (f : X ⟶ Y), R.Res.map (c • f) = c • R.Res.map f)
    {Vg Ig : Mod''}
    (ΘK : Vg ≅ R.cd.Hs.obj (R.S.fKL.obj (R.S.gKC.obj R.M)))
    (Θs : Ig ≅ R.cd.Hs.obj (R.S.gLT.obj (R.S.fCT.obj R.M)))
    (ρgeo : Vg ⟶ Ig) (hline : HomLine ρgeo)
    (aug : ℂ → Module.Dual ℂ R.I) (augG : ℂ → Module.Dual ℂ (R.Res.obj Ig)) (haug : ∀ s, aug s ≠ 0)
    (hlineaug : AugGeoLine (R.phiGeo Θs) aug augG)
    (w : R.Res.obj Ig) (ℓ : ℂ) (hℓ : ℓ ≠ 0) (hw : ∀ s, augG s w = ℓ) (p : Polynomial ℂ)
    (hp : AugPolynomial (R.phiGeo Θs) aug w p)
    {Λ : ℂ → Module.Dual ℂ R.V} (hΛ : ∀ s, Λ s ≠ 0) {a a' : ℂ → ℂ}
    (hprop : EtaProportionalToLambda R.ρ.hom (R.rhoGeoIota ΘK ρgeo) aug augG Λ a a')
    {E : Set ℂ} (hE : Dense Eᶜ) (ha'E : GeometricImageNonvanishing a' E)
    {η : ℂ → Module.Dual ℂ R.V} (hη : ∀ s, η s = a s • Λ s) :
    (∃ κ : ℂ, κ ≠ 0 ∧ ∀ s, a s = κ * a' s) ∧
      (∀ s, a s = 0 → s ∈ E) ∧ (∃ s, a s ≠ 0) ∧ ∀ s ∉ E, η s ≠ 0 := by
  sorry
end AutomorphicPeriods.InducedFunctionals.BC
