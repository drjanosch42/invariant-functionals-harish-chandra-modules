module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Palomar Challenge: [MultOne], "Multiplicity one for Harish-Chandra modules and automatic continuity"

The theorems listed in `comparator.json` are stated here with the proof `sorry`; `Solution.lean`
imports the library `AutomorphicPeriods.HCMultiplicityOne`, which proves them under the same names. Every
definition, structure and instance in the closure of these statements is transcribed verbatim from
the library, in import order, together with the `namespace`, `section`, `variable` and `open`
commands of its file, so that the Comparator finds it equal to the library's; the docstrings are
shortened. The named instances `AutomorphicPeriods.Common.*` keep their proofs `inferInstance` and are not
listed in `comparator.json`.
The `Prop`-valued structures and definitions in the namespaces `Hyp` and `Deferred` are hypotheses
of the listed theorems: they are assumed, not proved in general, here or in the library. Other
hypotheses which the paper proves are ordinary binders: the graded numbers `d_r(ε)` of the
filtration (`AqNumbers`, `hd`, `hd0`), the filtration itself (`hfil`), and the differentiation step
`hdiff`, by which restriction maps `Hom_H(V^∞, ψ)` into `Hom_{𝔥,L}(V, ψ)`; see `DISCREPANCIES.md`
of the library.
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
/-- `n + 1 ≠ 0`, as a named instance. -/
theorem neZero_succ (n : ℕ) : NeZero (n + 1) := inferInstance
/-- The normed commutative ring structure of `ℂ`, the one of the normed field `ℂ`. -/
noncomputable abbrev normedCommRing_complex : NormedCommRing ℂ := NormedField.toNormedCommRing
attribute [instance high] smulCommClass_complex continuousConstSMul_complex continuousAdd_complex normedCommRing_complex
end AutomorphicPeriods.Common

-- AutomorphicPeriods.HCMultiplicityOne.RS.Datum
namespace AutomorphicPeriods.HCMultiplicityOne.RS
open Matrix Complex
/-- `r = ⌊n/2⌋`. -/
abbrev rk (n : ℕ) : ℕ := n / 2
/-- `d = ⌊(n+1)/2⌋`, the length of an isotropic flag in `Q(𝖵)`. -/
abbrev dd (n : ℕ) : ℕ := (n + 1) / 2
/-- Vectors of `𝖵`, of dimension `n + 1`. -/
abbrev Vec (n : ℕ) := Fin (n + 1) → ℂ
/-- Endomorphisms of `𝖵` in the coordinate basis `(e₀, b₁, …, bₙ)`. -/
abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
/-- The coordinate vector with index `i` (`0` if out of range). -/
def coord (n i : ℕ) : Vec n := fun x => if (x : ℕ) = i then 1 else 0
/-- `e₀`. -/
def e0 (n : ℕ) : Vec n := coord n 0
/-- `f_k` for `pos = true`, `f_{-k}` for `pos = false`, `1 ≤ k ≤ r`. -/
def fvec (n k : ℕ) (pos : Bool) : Vec n := coord n (if pos then k else n + 1 - k)
/-- `f₀ = b_{r+1}` (for `n` odd). -/
def f0 (n : ℕ) : Vec n := coord n (rk n + 1)
/-- Gram matrix of the form: `G 0 0 = 1`, `G i k = δ_{i+k,n+1}` for `i, k ≥ 1`. -/
def gram (n : ℕ) : Mat n := fun x y =>
  if (x : ℕ) = 0 ∧ (y : ℕ) = 0 then 1
  else if 1 ≤ (x : ℕ) ∧ 1 ≤ (y : ℕ) ∧ (x : ℕ) + (y : ℕ) = n + 1 then 1 else 0
/-- The symmetric bilinear form `( , )` on `𝖵`. -/
def form (n : ℕ) (u v : Vec n) : ℂ := u ⬝ᵥ (gram n *ᵥ v)
/-- Orthogonal of a subspace for `( , )`. -/
def orth (n : ℕ) (W : Submodule ℂ (Vec n)) : Submodule ℂ (Vec n) where
  carrier := {v | ∀ w ∈ W, form n w v = 0}
  add_mem' := by
    intro a b ha hb w hw
    have h1 := ha w hw
    have h2 := hb w hw
    simp only [form] at h1 h2 ⊢
    rw [Matrix.mulVec_add, dotProduct_add, h1, h2, add_zero]
  zero_mem' := by intro w _; simp [form]
  smul_mem' := by
    intro c a ha w hw
    simp only [form, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at ha ⊢
    rw [ha w hw, mul_zero]
/-- The adjoint `X† = G Xᵀ G`. -/
def adj (n : ℕ) (X : Mat n) : Mat n := gram n * Xᵀ * gram n
/-- `T_L`-weight of the coordinate `x`: `e_a` on `f_{a+1}`, `-e_a` on `f_{-(a+1)}`, `0` on `f₀`,
`e₀`. -/
def wt (n : ℕ) (x : Fin (n + 1)) : Fin (rk n) → ℤ := fun a =>
  if (x : ℕ) = (a : ℕ) + 1 then 1 else if (x : ℕ) = n - (a : ℕ) then -1 else 0
/-- `⟨φ, wt x⟩` for a cocharacter `φ = ∑ φ_a e_a^∨` of `T_L`. -/
def pair (n : ℕ) (φ : Fin (rk n) → ℤ) (x : Fin (n + 1)) : ℤ := ∑ a, φ a * wt n x a
/-- The image `φ(z)` of `z ∈ ℂˣ` under the cocharacter `φ`, as a diagonal matrix. -/
noncomputable def cochar (n : ℕ) (φ : Fin (rk n) → ℤ) (z : ℂˣ) : Mat n :=
  Matrix.diagonal fun x => ((z ^ pair n φ x : ℂˣ) : ℂ)
/-- Representatives `p` of the `B_L`-orbits on `Q(𝖵)`, by the cases of the classification: `pt`
(`n = 0`), `line` (`n = 1`), `A` (first line `ℂ f_{±(a+1)}`, then a representative for `n − 2`),
`B1` (first line `ℂ(α f₀ + e₀)`, `α = ±i`, then lines `f_{±a_k}`), `B2` (first line `ℂ w_{j+1}`,
then iterated insertions into a representative `p_mid`). -/
inductive Rep : ℕ → Type
  | pt : Rep 0
  | line (α : Bool) : Rep 1
  | A {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool) (p' : Rep m) : Rep (m + 2)
  | B1 (s : ℕ) (α : Bool) (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool) :
      Rep (2 * s + 3)
  | B2 {m : ℕ} (j : ℕ) (ins : Fin j → ℕ × Bool)
      (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2)
      (pmid : Rep m) : Rep (m + 2 * (j + 1))
/-- `±i`. -/
def sgnI (α : Bool) : ℂ := if α then I else -I
/-- The coordinates of `𝖵'` in those of `𝖵` in case (A), the positions of `f_{±k}` deleted. -/
def skipA (m k q : ℕ) : ℕ :=
  if q = 0 then 0 else if q < k then q else if q ≤ m + 1 - k then q + 1 else q + 2
/-- The linear embedding of case (A), on coordinate vectors. -/
def embedA (m k : ℕ) (v : Vec m) : Vec (m + 2) :=
  fun x => ∑ q : Fin (m + 1), if (x : ℕ) = skipA m k q then v q else 0
attribute [local instance high] AutomorphicPeriods.Common.neZero_succ in
/-- The linear embedding of case (B2), on coordinate vectors. -/
def embedB2 (m jj : ℕ) (v : Vec m) : Vec (m + 2 * jj) :=
  fun x => (if (x : ℕ) = 0 then v 0 else 0) - (if (x : ℕ) = jj then v 0 else 0) +
    ∑ q : Fin (m + 1), if (q : ℕ) ≠ 0 ∧ (x : ℕ) = jj + q then v q else 0
/-- `w_j = -½ f_j + e₀ + f_{-j}`. -/
noncomputable def wvec (n j : ℕ) : Vec n :=
  (-(1 / 2 : ℂ)) • fvec n j true + e0 n + fvec n j false
/-- The vectors `w₁, …, w_d` spanning the isotropic flag of the representative. -/
noncomputable def flagVecs : {n : ℕ} → Rep n → List (Vec n)
  | _, .pt => []
  | _, .line α => [sgnI α • f0 1 + e0 1]
  | _, @Rep.A m a pos p' =>
      fvec (m + 2) ((a : ℕ) + 1) pos :: (flagVecs p').map (embedA m ((a : ℕ) + 1))
  | _, .B1 s α σ ε =>
      (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3)) ::
        List.ofFn (fun k : Fin (s + 1) => fvec (2 * s + 3) ((σ k : ℕ) + 1) (ε k))
  | _, @Rep.B2 m j ins _ pmid =>
      wvec (m + 2 * (j + 1)) (j + 1) ::
        (List.finRange j).foldr
          (fun a L => L.insertIdx ((ins a).1 - 1) (fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2))
          ((flagVecs pmid).map (embedB2 m (j + 1)))
/-- The full self-dual flag `W₀ ⊂ W₁ ⊂ ⋯ ⊂ W_{n+1} = 𝖵` of `p`: `W_k = ⟨w₁,…,w_k⟩` for `k ≤ d`,
`W_k = W_{n+1-k}^⟂` for `k > d`. -/
noncomputable def fullFlag {n : ℕ} (p : Rep n) (k : ℕ) : Submodule ℂ (Vec n) :=
  if k ≤ dd n then Submodule.span ℂ {v | v ∈ (flagVecs p).take k}
  else orth n (Submodule.span ℂ {v | v ∈ (flagVecs p).take (n + 1 - k)})
/-- `𝔟_p`: endomorphisms preserving every `W_k`. -/
def bp {n : ℕ} (p : Rep n) : Set (Mat n) :=
  {X | ∀ k ≤ n + 1, ∀ v ∈ fullFlag p k, X *ᵥ v ∈ fullFlag p k}
/-- `𝔲_p`: endomorphisms with `X W_k ⊆ W_{k-1}`. -/
def up {n : ℕ} (p : Rep n) : Set (Mat n) :=
  {X | ∀ k, 1 ≤ k → k ≤ n + 1 → ∀ v ∈ fullFlag p k, X *ᵥ v ∈ fullFlag p (k - 1)}
/-- `𝔨_π = {X† = -X}`. -/
def kpi (n : ℕ) : Set (Mat n) := {X | adj n X = -X}
/-- `𝔰_{n+1} = {X† = X}`. -/
def pbig (n : ℕ) : Set (Mat n) := {X | adj n X = X}
/-- `𝔤𝔩(𝖵_n)`: `X(𝖵_n) ⊆ 𝖵_n` and `X e₀ = 0`. -/
def glVn (n : ℕ) : Set (Mat n) := {X | ∀ x, X x 0 = 0 ∧ X 0 x = 0}
/-- `𝔟_{x'}`: elements of `𝔤𝔩(𝖵_n)` upper triangular in the basis `(bᵢ)`. -/
def bx (n : ℕ) : Set (Mat n) := {X | X ∈ glVn n ∧ ∀ x y : Fin (n + 1), y < x → X x y = 0}
/-- `𝔲_{x'}`: elements of `𝔤𝔩(𝖵_n)` strictly upper triangular in the basis `(bᵢ)`. -/
def ux (n : ℕ) : Set (Mat n) := {X | X ∈ glVn n ∧ ∀ x y : Fin (n + 1), y ≤ x → X x y = 0}
/-- `𝔩 = 𝔨_π ∩ 𝔤𝔩(𝖵_n)`. -/
def lL (n : ℕ) : Set (Mat n) := kpi n ∩ glVn n
/-- `𝔰_n = 𝔰_{n+1} ∩ 𝔤𝔩(𝖵_n)`. -/
def psmall (n : ℕ) : Set (Mat n) := pbig n ∩ glVn n
/-- `𝔟_L = 𝔩 ∩ 𝔟_{x'}`. -/
def bL (n : ℕ) : Set (Mat n) := lL n ∩ bx n
/-- `𝔲_L = 𝔩 ∩ 𝔲_{x'}`. -/
def uL (n : ℕ) : Set (Mat n) := lL n ∩ ux n
/-- Orthogonal for the trace form of `𝔤𝔩(𝖵)`. -/
def trOrth (n : ℕ) (S : Set (Mat n)) : Set (Mat n) := {X | ∀ Y ∈ S, Matrix.trace (X * Y) = 0}
/-- `N^*(p) = (𝔲_p ∩ 𝔨_π) ∩ 𝔟_L^⟂`. -/
def Nstar {n : ℕ} (p : Rep n) : Set (Mat n) := up p ∩ kpi n ∩ trOrth n (bL n)
/-- `Z(p) = (𝔲_p ∩ 𝔰_{n+1}) ∩ (𝔰_n ∩ 𝔟_{x'})^⟂`. -/
def Zsp {n : ℕ} (p : Rep n) : Set (Mat n) := up p ∩ pbig n ∩ trOrth n (psmall n ∩ bx n)
/-- `R(p) = 𝔰_n ∩ 𝔟_{x'} ∩ 𝔟_p`. -/
def Rsp {n : ℕ} (p : Rep n) : Set (Mat n) := psmall n ∩ bx n ∩ bp p
/-- `𝔲_C(p) = 𝔲_L ∩ 𝔟_p`. -/
def uC {n : ℕ} (p : Rep n) : Set (Mat n) := uL n ∩ bp p
/-- The matrix `M` maps every `W_k` of the flag of `p` into itself. -/
def Stabilizes {n : ℕ} (p : Rep n) (M : Mat n) : Prop :=
  ∀ k ≤ n + 1, ∀ v ∈ fullFlag p k, M *ᵥ v ∈ fullFlag p k
/-- The coordinate directions of `T_C = T_L ∩ B_p`: those `a` with `e_a^∨(ℂˣ) ⊆ B_p`. -/
def TCcoords {n : ℕ} (p : Rep n) : Set (Fin (rk n)) :=
  {a | ∀ z : ℂˣ, Stabilizes p (cochar n (Pi.single a 1) z)}
/-- Every `E_{x,y}`-component of every `X ∈ S` has `⟨φ, wt x - wt y⟩ ≥ c`, i.e. `⟨φ,β⟩ ≥ c` for
every `T_C`-weight `β` of `S`. -/
def PairsGE {n : ℕ} (φ : Fin (rk n) → ℤ) (S : Set (Mat n)) (c : ℤ) : Prop :=
  ∀ X ∈ S, ∀ x y, X x y ≠ 0 → c ≤ pair n φ x - pair n φ y
end AutomorphicPeriods.HCMultiplicityOne.RS

-- AutomorphicPeriods.HCMultiplicityOne.RS.LP
namespace AutomorphicPeriods.HCMultiplicityOne.RS
set_option linter.unusedVariables false in
/-- The (LP) theorem for the Rankin–Selberg orbits (Theorem 8.10 (i), (ii) of [MultOne]), for `n ≥ 1`
and every representative `p`: if `T_C` is trivial, then `Z(p) = 0`; otherwise there is a cocharacter
`φ` of `T_C` whose non-zero coordinates are a signed permutation of `1, …, dim T_C`, with
`⟨φ,β⟩ ≥ 1` on the `T_C`-weights of `N^*(p)`, `Z(p)` and `⟨φ,β⟩ ≥ 0` on those of `R(p)`,
`𝔲_C(p)`. -/
theorem rslp {n : ℕ} (hn : 1 ≤ n) (p : Rep n) :
    (TCcoords p = ∅ → ∀ X ∈ Zsp p, X = 0) ∧
    (TCcoords p ≠ ∅ → ∃ φ : Fin (rk n) → ℤ,
      (∀ z : ℂˣ, Stabilizes p (cochar n φ z)) ∧
      {a | φ a ≠ 0} = TCcoords p ∧
      Set.BijOn (fun a => (φ a).natAbs) (TCcoords p) (Set.Icc 1 (Nat.card (TCcoords p))) ∧
      PairsGE φ (Nstar p) 1 ∧ PairsGE φ (Zsp p) 1 ∧
      PairsGE φ (Rsp p) 0 ∧ PairsGE φ (uC p) 0) := by
  sorry
end AutomorphicPeriods.HCMultiplicityOne.RS

-- AutomorphicPeriods.HCMultiplicityOne.RS.OrbitBasic
namespace AutomorphicPeriods.HCMultiplicityOne.RS
open Matrix
attribute [local instance high] AutomorphicPeriods.Common.neZero_succ in
/-- `B_L`: the matrices of determinant one preserving the form, fixing `e₀` and `𝖵_n`, upper
triangular. -/
def BL (n : ℕ) : Set (Mat n) :=
  {g | g.det = 1 ∧ gᵀ * gram n * g = gram n ∧ g *ᵥ e0 n = e0 n ∧
    (∀ y : Fin (n + 1), (y : ℕ) ≠ 0 → g 0 y = 0) ∧ ∀ x y : Fin (n + 1), y < x → g x y = 0}
end AutomorphicPeriods.HCMultiplicityOne.RS

-- AutomorphicPeriods.HCMultiplicityOne.RS.OrbitSteps
namespace AutomorphicPeriods.HCMultiplicityOne.RS
open Matrix
/-- The classification of the `B_L`-orbits on `Q(𝖵)`, part of Theorem 8.6 of [MultOne]: for linearly
independent, pairwise orthogonal isotropic vectors `E₁, …, E_d` there is exactly one representative
`p` such that some `g ∈ B_L` maps `⟨E₁,…,E_k⟩` onto `W_k(p)` for every `k ≤ d`. The finiteness of
the set of orbits and the assertions (i)–(iii) of the theorem on stabilizers and open orbits are not
part of the statement. -/
theorem rsorbits {n : ℕ} (E : Fin (dd n) → Vec n) (hE : LinearIndependent ℂ E)
    (hiso : ∀ i j, form n (E i) (E j) = 0) :
    ∃! p : Rep n, ∃ g ∈ BL n, ∀ k ≤ dd n,
      (Submodule.span ℂ (E '' {i | (i : ℕ) < k})).map (Matrix.toLin' g) = fullFlag p k := by
  sorry
end AutomorphicPeriods.HCMultiplicityOne.RS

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
/-- `W_ψ(V)`, the span of the `Xv − dψ(X)v` and `lv − ε(l)v`. -/
abbrev Wpsi : Submodule ℂ V := coinvSpan (Sum.elim ρh ρL) (Sum.elim dψ ε)
variable {ρL} (B : Submodule ℂ V) (hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B)
/-- `Hom_L(B, ε)` for an `L`-stable subspace `B` (the bottom layer). -/
def homLB : Submodule ℂ (Module.Dual ℂ B) :=
  charHom (fun l => (ρL l).restrict (fun b hb => hB l b hb)) ε
/-- Restriction `Hom_{𝔥,L}(V, ψ) → Hom_L(B, ε)`, `φ ↦ φ|_B`. -/
def resB : homHL ρh dψ ρL ε →ₗ[ℂ] homLB ε B hB :=
  (B.subtype.dualMap).restrict (p := homHL ρh dψ ρL ε) (q := homLB ε B hB) (by
    intro φ hφ l b
    have := hφ (Sum.inr l) (b : V)
    simpa [LinearMap.dualMap_apply] using this)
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

-- AutomorphicPeriods.InducedFunctionals.Globalization
namespace AutomorphicPeriods.InducedFunctionals
/-- The Casselman–Wallach globalization `V^∞` of `V`: the space `Vinf` with the inclusion
`j : V → V^∞` and the density of `V` in `V^∞`. -/
structure CWGlobalization (V : Type*) [AddCommGroup V] [Module ℂ V] (Vinf : Type*)
    [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf] where
  j : V →ₗ[ℂ] Vinf
  dense : DenseRange j
end AutomorphicPeriods.InducedFunctionals

-- AutomorphicPeriods.HCMultiplicityOne.TheoremA.Hypotheses
namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA
open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Datum Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf] {H : Type*}
/-- (An): `Λ : V^∞ → ℂ_ψ` is a non-zero continuous `H`-equivariant functional. -/
def An (σ : H → Vinf →L[ℂ] Vinf) (ψ : H → ℂ) (Λ : Vinf →L[ℂ] ℂ) : Prop :=
  Λ ∈ homH σ ψ ∧ Λ ≠ 0
end AutomorphicPeriods.HCMultiplicityOne.TheoremA

-- AutomorphicPeriods.HCMultiplicityOne.TheoremA.MultOne
namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA
open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum
  Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
section Concrete
variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
/-- Multiplicity one and automatic continuity (Proposition 3.1 of [MultOne]). Let `Hom` be a space of
functionals on `V` of dimension at most one, into which restriction maps `Hom_H(V^∞, ψ)`, and let
`Λ` satisfy (An). Then `Hom = ℂ·Λ|_V`, every element of `Hom` is the restriction of a continuous
`H`-equivariant functional `c • Λ`, and restriction `Hom_H(V^∞, ψ) → Hom` is bijective. -/
theorem multone {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}
    (G : CWGlobalization V Vinf) {Hom : Submodule ℂ (Module.Dual ℂ V)}
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ Hom) (hdim : Module.rank ℂ Hom ≤ 1)
    {Λ : Vinf →L[ℂ] ℂ} (hAn : An σ ψ Λ) :
    Hom = ℂ ∙ resInf G.j Λ ∧
      (∀ η ∈ Hom, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      Function.Bijective (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : Hom)) := by
  sorry
end Concrete
end AutomorphicPeriods.HCMultiplicityOne.TheoremA

-- AutomorphicPeriods.HCMultiplicityOne.TheoremA.Core
namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA
open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum
  Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} (ρh : ιh → Module.End ℂ V) (dψ : ιh → ℂ) (ρL : ιL → Module.End ℂ V) (ε : ιL → ℂ)
  (S : Set ιh) (Fil : ℕ → Submodule ℂ V)
/-- (F1)–(F3): `Fil_r` is increasing, `L`-stable, `(𝔥 ∩ 𝔰) Fil_r ⊆ Fil_{r+1}`, and `⋃ Fil_r = V`. -/
structure GradedFiltration : Prop where
  mono : Monotone Fil
  stable : ∀ r l, ∀ x ∈ Fil r, ρL l x ∈ Fil r
  step : ∀ r, ∀ i ∈ S, ∀ x ∈ Fil r, ρh i x ∈ Fil (r + 1)
  exhaustive : ⨆ r, Fil r = ⊤
/-- (R1), the part expressed here: a filtration of `V` with (F1)–(F3) and `Fil_0 = B`. -/
structure Realization (B : Submodule ℂ V) : Prop where
  filtration : GradedFiltration ρh ρL S Fil
  bottom : Fil 0 = B
/-- `Fil_{r-1}`, with `Fil_{-1} = 0`. -/
def prevFil : ℕ → Submodule ℂ V
  | 0 => ⊥
  | r + 1 => Fil r
/-- `Fil_{r-1} + (𝔥 ∩ 𝔰) Fil_{r-1}`. -/
def Nsub (r : ℕ) : Submodule ℂ V :=
  prevFil Fil r ⊔ Submodule.span ℂ {y | ∃ i ∈ S, ∃ x ∈ prevFil Fil r, y = ρh i x}
/-- `Hom_L((gr V/(𝔥∩𝔰) gr V)_r, ε)`: functionals on `Fil_r` vanishing on `Nsub r` and
`ε`-equivariant for `L`; `d_r(ε)` is its rank. -/
def homGr (hF : ∀ r l, ∀ x ∈ Fil r, ρL l x ∈ Fil r) (r : ℕ) : Submodule ℂ (Module.Dual ℂ (Fil r)) :=
  (Submodule.comap (Fil r).subtype (Nsub ρh S Fil r)).dualAnnihilator ⊓
    charHom (fun l => (ρL l).restrict (hF r l)) ε
variable {ρh dψ ρL ε S Fil}
end AutomorphicPeriods.HCMultiplicityOne.TheoremA

-- AutomorphicPeriods.HCMultiplicityOne.TheoremU.Core
namespace AutomorphicPeriods.HCMultiplicityOne.TheoremU
/-- The linear-algebra datum of Theorem U: a symmetric non-degenerate form `B` on `𝔤'`, an
involution `θ` preserving it, a `θ`-stable non-degenerate subspace `𝔥'` with the orthogonal
projection `pr`, and subspaces `𝔟_π`, `𝔟_σ`, `𝔲_π`, `𝔲_σ`, with the properties listed as fields. -/
structure UDatum (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V] where
  B : V →ₗ[K] V →ₗ[K] K
  θ : V →ₗ[K] V
  h : Submodule K V
  pr : V →ₗ[K] V
  bπ : Submodule K V
  bσ : Submodule K V
  uπ : Submodule K V
  uσ : Submodule K V
  B_symm : ∀ x y, B x y = B y x
  B_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0
  θ_invol : ∀ x, θ (θ x) = x
  θ_inv : ∀ x y, B (θ x) (θ y) = B x y
  h_θ : ∀ x ∈ h, θ x ∈ h
  h_nondeg : ∀ x ∈ h, (∀ y ∈ h, B x y = 0) → x = 0
  pr_mem : ∀ x, pr x ∈ h
  pr_id : ∀ x ∈ h, pr x = x
  pr_B : ∀ x, ∀ y ∈ h, B (pr x) y = B x y
  bπ_θ : ∀ x ∈ bπ, θ x ∈ bπ
  bσ_θ : ∀ x ∈ bσ, θ x ∈ bσ
  bσ_le : bσ ≤ h
  uπ_mem : ∀ x, x ∈ uπ ↔ ∀ y ∈ bπ, B x y = 0
  uσ_mem : ∀ x, x ∈ uσ ↔ x ∈ h ∧ ∀ y ∈ bσ, B x y = 0
namespace UDatum
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (D : UDatum K V)
/-- `𝔨'`, the `+1`-eigenspace of `θ`. -/
def kk : Submodule K V := LinearMap.ker (D.θ - LinearMap.id)
/-- `𝔰'`, the `-1`-eigenspace of `θ`. -/
def ss : Submodule K V := LinearMap.ker (D.θ + LinearMap.id)
/-- `𝔩' = 𝔥' ∩ 𝔨'`. -/
def l : Submodule K V := D.h ⊓ D.kk
/-- `𝔰_{H'} = 𝔥' ∩ 𝔰'`. -/
def sH : Submodule K V := D.h ⊓ D.ss
/-- `𝔥'_y = 𝔥' ∩ 𝔟_π ∩ 𝔟_σ`. -/
def hy : Submodule K V := D.h ⊓ D.bπ ⊓ D.bσ
/-- `𝔩' ∩ 𝔟_π ∩ 𝔟_σ`, in the paper identified with the Lie algebra of `S_𝒞`. -/
def LieS : Submodule K V := D.l ⊓ D.bπ ⊓ D.bσ
/-- `(𝔟_π ∩ 𝔰') × (𝔟_σ ∩ 𝔰_{H'})` in `𝔰' × 𝔰_{H'}`. -/
def Wsub : Submodule K (D.ss × D.sH) :=
  (D.bπ.comap D.ss.subtype).prod (D.bσ.comap D.sH.subtype)
/-- `N_y = 𝔰'/(𝔰' ∩ 𝔟_π) ⊕ 𝔰_{H'}/(𝔰_{H'} ∩ 𝔟_σ)`. -/
abbrev Ny : Type _ := (D.ss × D.sH) ⧸ D.Wsub
/-- `F : 𝔰_{H'} → N_y`, `x ↦ (x, -x)`. -/
def Fq : D.sH →ₗ[K] D.Ny :=
  D.Wsub.mkQ ∘ₗ LinearMap.prod (Submodule.inclusion (inf_le_right : D.sH ≤ D.ss)) (-LinearMap.id)
/-- `R_y = ker F ⊆ 𝔰_{H'}`, viewed in `𝔤'`. -/
def Ry : Submodule K V := (LinearMap.ker D.Fq).map D.sH.subtype
/-- Theorem U (1) (Theorem 7.1 (1)) of [MultOne], for the datum `UDatum`: `𝔥'_y` is `θ`-stable,
`𝔥'_y ∩ 𝔩' = LieS`, `𝔥'_y ∩ 𝔰_{H'} = R_y` and `𝔥'_y = LieS ⊕ R_y`. Here `LieS` is `𝔩' ∩ 𝔟_π ∩ 𝔟_σ`
by definition; its identification with the Lie algebra of the stabilizer `S_𝒞` is not formalized. -/
theorem thmU_one :
    (∀ x ∈ D.hy, D.θ x ∈ D.hy) ∧ D.hy ⊓ D.l = D.LieS ∧ D.hy ⊓ D.sH = D.Ry ∧
      D.hy = D.LieS ⊔ D.Ry ∧ Disjoint D.LieS D.Ry := by
  sorry
end UDatum
end AutomorphicPeriods.HCMultiplicityOne.TheoremU

-- AutomorphicPeriods.HCMultiplicityOne.Localization.Weights
namespace AutomorphicPeriods.HCMultiplicityOne.Localization
open MvPolynomial Finset
/-- The `T_𝒞`-weights at a non-open orbit, in a character lattice `M`: the coordinates of the slice,
the rows and columns of the invertible minor `A_{I₀J₀}`, the weights of `R_y`, of `Z_y^*` and of
`𝔲_𝒞`, the fibre weight of `𝓛'`, and the minor over `ℂ[t_1, …, t_c]`. -/
structure SliceWeights (M : Type*) [AddCommGroup M] where
  c : ℕ
  k : ℕ
  m' : ℕ
  r : ℕ
  u : ℕ
  tw : Fin c → M
  ω₀ : Fin k → M
  ω' : Fin m' → M
  κ₀ : Fin k → M
  κ' : Fin r → M
  uw : Fin u → M
  wtL' : M
  A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin c) ℂ)
namespace SliceWeights
variable {M : Type*} [AddCommGroup M] (D : SliceWeights M)
/-- The fibre weight of `𝓛 = 𝓛' ⊗ det N` at `y`. -/
def wtL : M := D.wtL' + (∑ b, D.κ₀ b + ∑ b, D.κ' b)
/-- The weights of the vectors `ξ_P ⊗ t^{-1-α} c_{J'}^β e_S ⊗ v`, for all `P`, `α ∈ ℕ^c`,
`β ∈ ℕ^{J'}`, `S ⊆ I'`. -/
def displayed : Set M :=
  {x | ∃ (P : Finset (Fin D.u)) (α : Fin D.c → ℕ) (β : Fin D.r → ℕ) (S : Finset (Fin D.m')),
    x = -(∑ j ∈ P, D.uw j) - ∑ l, (α l + 1) • D.tw l + ∑ b, β b • D.κ' b + ∑ s ∈ S, D.ω' s + D.wtL}
/-- (Ω): the weights of `F = I₀ ⊔ I'`, with multiplicity, sum to `0`. -/
def Omega : Prop := ∑ a, D.ω₀ a + ∑ s, D.ω' s = 0
/-- The entries of the minor `A_{I₀J₀}` are weighted homogeneous of weight `ω_a - κ_b`, and
`A_{I₀J₀}(0)` is invertible. -/
structure SchurMinor : Prop where
  schur_hom : ∀ a b, IsWeightedHomogeneous D.tw (D.A a b) (D.ω₀ a - D.κ₀ b)
  schur_inv : (D.A.map constantCoeff).det ≠ 0
/-- (LP′)(a)–(d) for `φ`: (a) `φ > 0` on `N_𝒞^*`; (b) `φ > 0` on `Z_y`; (c) `φ ≥ 0` on `R_y`; (d)
`φ ≥ 0` on `𝔲_𝒞`. -/
structure LPad (φ : M →+ ℤ) : Prop where
  a : ∀ l, 0 < φ (D.tw l)
  b : ∀ b, φ (D.κ' b) < 0
  c : ∀ s, 0 ≤ φ (D.ω' s)
  d : ∀ j, 0 ≤ φ (D.uw j)
/-- (M): `⟨φ, wt 𝓛'_y⟩ ≤ 0`. -/
def CondM (φ : M →+ ℤ) : Prop := φ D.wtL' ≤ 0
/-- (M⁺): `⟨φ, wt 𝓛'_y⟩ < ⟨φ, wt det N_𝒞^*⟩ + ⟨φ, wt det Z_y⟩`. -/
def CondMplus (φ : M →+ ℤ) : Prop :=
  φ D.wtL' < ∑ l, φ (D.tw l) + ∑ b, -φ (D.κ' b)
variable {D}
end SliceWeights
end AutomorphicPeriods.HCMultiplicityOne.Localization

-- AutomorphicPeriods.HCMultiplicityOne.Localization.Data
namespace AutomorphicPeriods.HCMultiplicityOne.Localization
open Module Cardinal MvPolynomial
/-- The data at a non-open orbit `𝒞`: the slice weights in `X^*(T_𝒞) = ℤ^n` and a cocharacter
`φ_𝒞`. -/
structure OrbitInput where
  n : ℕ
  W : SliceWeights (Fin n → ℤ)
  φ : (Fin n → ℤ) →+ ℤ
section Conditions
variable {ι : Type}
/-- (G2): (Ω) at every non-open orbit. -/
def G2 (O : ι → OrbitInput) : Prop := ∀ C, (O C).W.Omega
/-- (G4): `φ_𝒞` satisfies (LP′)(a)–(d) at every non-open orbit `𝒞`. -/
def G4 (O : ι → OrbitInput) : Prop := ∀ C, (O C).W.LPad (O C).φ
/-- (G5): `φ_𝒞` satisfies (M) or (M⁺) for the twisted line bundle at every non-open orbit `𝒞`. -/
def G5 (O : ι → OrbitInput) : Prop :=
  ∀ C, (O C).W.CondM (O C).φ ∨ (O C).W.CondMplus (O C).φ
end Conditions
/-- The localization data: the dimensions `inv d = dim ℍ^0(𝒳, 𝒦_d ⊗ ε'^{-1})^{G₀}` and
`openTerm d = dim ℍ^0(S₀, 𝒦_d(y₀) ⊗ ε'^{-1})`, and at each non-open orbit the local weights. -/
structure LocalizationData (ι : Type) (O : ι → OrbitInput) where
  inv : ℕ → Cardinal.{0}
  openTerm : ℕ → Cardinal.{0}
  localWeights : (C : ι) → Set (Fin (O C).n → ℤ)
end AutomorphicPeriods.HCMultiplicityOne.Localization

-- AutomorphicPeriods.HCMultiplicityOne.Deferred.Localization
namespace AutomorphicPeriods.HCMultiplicityOne.Deferred
open Module MvPolynomial AutomorphicPeriods.HCMultiplicityOne.Localization
    AutomorphicPeriods.HCMultiplicityOne.TheoremA
section Localization
variable {ι : Type} {O : ι → OrbitInput}
/-- Assumed: the localization theorem in dimensions: if no local weight at a non-open orbit is `0`
and `φ_𝒞` contracts the slice, then `inv d = openTerm d` for all `d`. -/
structure Localization (B : LocalizationData ι O) : Prop where
  iso : (∀ C, (∀ l, 0 < (O C).φ ((O C).W.tw l)) ∧ ∀ x ∈ B.localWeights C, x ≠ 0) →
    ∀ d, B.inv d = B.openTerm d
/-- Every local weight at a non-open orbit is a displayed weight. -/
structure SliceLocalWeights (B : LocalizationData ι O) : Prop where
  sub : ∀ C, B.localWeights C ⊆ (O C).W.displayed
end Localization
section Koszul
variable {ι : Type} {O : ι → OrbitInput} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {ρL : ιL → Module.End ℂ V} {S : Set ιh}
  {Fil : ℕ → Submodule ℂ V}
end Koszul
section Numbers
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ιh ιL : Type*}
/-- `d_r(1) = δ_{r,d₀}`: `dim Hom_L((gr V/(𝔥∩𝔰) gr V)_r, 1)` is `1` at `r = d₀` and `0`
otherwise. -/
structure GGPInputNumbers (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V) (S : Set ιh)
    (Fil : ℕ → Submodule ℂ V) (hfil : GradedFiltration ρh ρL S Fil) (d₀ : ℕ) : Prop where
  off : ∀ r, r ≠ d₀ →
    Module.rank ℂ (homGr ρh ρL (fun _ : ιL => (1 : ℂ)) S Fil hfil.stable r) = 0
  at_d₀ : Module.rank ℂ (homGr ρh ρL (fun _ : ιL => (1 : ℂ)) S Fil hfil.stable d₀) = 1
end Numbers
end AutomorphicPeriods.HCMultiplicityOne.Deferred

-- AutomorphicPeriods.HCMultiplicityOne.Deferred.GGP
namespace AutomorphicPeriods.HCMultiplicityOne.Deferred
open AutomorphicPeriods.HCMultiplicityOne.TheoremA
variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf] {H : Type*}
/-- (An) for `V = π ⊗ σ` and `ψ` trivial: there is a non-zero continuous `H`-invariant functional on
`V^∞`. -/
def AnUnitary (σ : H → Vinf →L[ℂ] Vinf) : Prop :=
  ∃ Λ, An σ (fun _ : H => (1 : ℂ)) Λ
end AutomorphicPeriods.HCMultiplicityOne.Deferred

-- AutomorphicPeriods.HCMultiplicityOne.GGP.TheoremG
namespace AutomorphicPeriods.HCMultiplicityOne.GGP
open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum Module
  AutomorphicPeriods.HCMultiplicityOne.TheoremA AutomorphicPeriods.HCMultiplicityOne
section Assembly
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {ρL : ιL → Module.End ℂ V}
  {S : Set ιh} {Fil : ℕ → Submodule ℂ V}
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf}
variable [FiniteDimensional ℂ (Fil 0)]
/-- Theorem G (Theorem 7.11) of [MultOne]. Let `V = π ⊗ σ` carry a graded filtration with
`Fil_0 = B`, `d_r(1) = δ_{r,d₀}`, and assume the differentiation step and (An). Then (1)
`dim Hom_{𝔥,L}(V, 1) = dim Hom_H(V^∞, 1) = 1`; (2) every invariant functional on `V` is the
restriction of a unique continuous `H`-invariant one; (3) `V = Fil_{d₀} + W_1(V)`, and invariant
functionals vanish on `Fil_{d₀-1}`; (4) `d₀ = 0` if and only if `Hom_L(B, 1) ≠ 0`, and then non-zero
invariant functionals are non-zero on `B`, `V = B + W_1(V)`, and the restriction maps are
isomorphisms of lines; (5) if `d₀ > 0`, invariant functionals vanish on `B` and `V ≠ B + W_1(V)`. -/
theorem theoremG {hfil : GradedFiltration ρh ρL S Fil} {d₀ : ℕ} (hn : Deferred.GGPInputNumbers ρh
    ρL S Fil hfil d₀)
    (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)),
      resInf G.j Λ ∈ homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)))
    (hAn : Deferred.AnUnitary σ) :
    (Module.rank ℂ (homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ))) = 1 ∧
      Module.rank ℂ (homH σ (fun _ : H => (1 : ℂ))) = 1) ∧
    ((∀ η ∈ homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)),
        ∃ Λ' ∈ homH σ (fun _ : H => (1 : ℂ)), resInf G.j Λ' = η) ∧
      ∀ Λ₁ ∈ homH σ (fun _ : H => (1 : ℂ)), ∀ Λ₂ ∈ homH σ (fun _ : H => (1 : ℂ)),
        resInf G.j Λ₁ = resInf G.j Λ₂ → Λ₁ = Λ₂) ∧
    (Fil d₀ ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) = ⊤ ∧
      ∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), prevFil Fil d₀ ≤ LinearMap.ker (resInf G.j Λ)) ∧
    (d₀ = 0 ↔ homLB (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0) ≠ ⊥) ∧
    (d₀ = 0 →
      (∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) ∧
      Fil 0 ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) = ⊤ ∧
      Function.Bijective (fun Λ' : homH σ (fun _ : H => (1 : ℂ)) =>
        (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ :
          homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)))) ∧
      Function.Bijective (resB ρh (fun _ : ιh => (0 : ℂ)) (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0))) ∧
    (0 < d₀ →
      homLB (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0) = ⊥ ∧
      (∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), ∀ b ∈ Fil 0, Λ (G.j b) = 0) ∧
      Fil 0 ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) ≠ ⊤) := by
  sorry
end Assembly
section TheoremO
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {ρL : ιL → Module.End ℂ V}
  {S : Set ιh} {Fil : ℕ → Submodule ℂ V}
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}
variable [FiniteDimensional ℂ (Fil 0)] {dψ : ιh → ℂ} {ε : ιL → ℂ}
omit [FiniteDimensional ℂ (Fil 0)] in
/-- (An) as an existence statement: there is a functional `Λ` satisfying (An). -/
def AnOGGP (σ : H → Vinf →L[ℂ] Vinf) (ψ : H → ℂ) : Prop :=
  ∃ Λ : Vinf →L[ℂ] ℂ, An σ ψ Λ
omit [FiniteDimensional ℂ (Fil 0)] in
/-- Theorem O (2) (Theorem 8.81 (2)) of [MultOne], without (An). Given the graded numbers
`d_r(ε) = δ_{r,0}`, which follow from assertion (1) of the theorem by (R3) (not proved here):
`V = B + W_ψ(V)`, `dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B, ε) = 1`, and restriction to `B` is
injective. -/
theorem theoremO_two {hfil : GradedFiltration ρh ρL S Fil}
    (hd : ∀ r, r ≠ 0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) = 1) :
    Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧
    Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
    Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) = 1 ∧
    Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) := by
  sorry
/-- Theorem O (3), (4) (Theorem 8.81 (3), (4)) of [MultOne]. Given the graded numbers
`d_r(ε) = δ_{r,0}`, which follow from assertion (1) of the theorem by (R3) (not proved here), the
differentiation step and (An): `V = B + W_ψ(V)`, `dim Hom_{𝔥,L}(V, ψ) ≤ 1 = dim Hom_L(B, ε)`,
restriction to `B` is injective, `dim Hom_H(V^∞, ψ) = 1`, `Hom_{𝔥,L}(V, ψ) = ℂ·Λ|_V` with every
element continuous, the restriction maps are isomorphisms of lines and `Λ|_B ≠ 0`. Assertion (2),
contained in the conclusion, is proved without (An) in `theoremO_two`. -/
theorem theoremO {hfil : GradedFiltration ρh ρL S Fil}
    (hd : ∀ r, r ≠ 0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) = 1)
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε)
    (hAn : AnOGGP σ ψ) :
    Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧
    finrank ℂ (homHL ρh dψ ρL ε) ≤ finrank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
    finrank ℂ (homHL ρh dψ ρL ε) = 1 ∧ finrank ℂ (homLB ε (Fil 0) (hfil.stable 0)) = 1 ∧
    Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
    Module.rank ℂ (homH σ ψ) = 1 ∧
    Function.Bijective (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : homHL ρh dψ ρL ε)) ∧
    Function.Bijective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
    ∃ Λ : Vinf →L[ℂ] ℂ, Λ ∈ homH σ ψ ∧ Λ ≠ 0 ∧ homHL ρh dψ ρL ε = ℂ ∙ resInf G.j Λ ∧
      (∀ η ∈ homHL ρh dψ ρL ε, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0 := by
  sorry
end TheoremO
end AutomorphicPeriods.HCMultiplicityOne.GGP

-- AutomorphicPeriods.HCMultiplicityOne.TheoremAq.Parity
namespace AutomorphicPeriods.HCMultiplicityOne.TheoremAq
open Matrix Module
/-- The Iverson bracket `[p] ∈ ℕ`. -/
noncomputable def iverson (p : Prop) : ℕ := @ite _ p (Classical.propDecidable p) 1 0
/-- `[k_1 ≡ ⋯ ≡ k_n ≡ e mod 2]`. -/
noncomputable def parityInd {N : ℕ} (k : Fin N → ℤ) (e : ℤ) : ℕ := iverson (∀ i, k i % 2 = e % 2)
section Character
/-- The orthogonal group `O(n, ℂ)` as a set of matrices. -/
def OrthC (n : ℕ) : Type := {A : Matrix (Fin n) (Fin n) ℂ // Aᵀ * A = 1}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Character
section Fixed
/-- The fixed vectors of the line `ℂ` under the character `χ`. -/
def fixedLine {G : Type*} (χ : G → ℂ) : Submodule ℂ ℂ where
  carrier := {v | ∀ g, χ g * v = v}
  add_mem' {a b} ha hb g := by simp [mul_add, ha g, hb g]
  zero_mem' g := by simp
  smul_mem' c v hv g := by
    simp only [smul_eq_mul, Set.mem_ofPred_eq] at hv ⊢
    rw [mul_left_comm, hv g]
end Fixed
end AutomorphicPeriods.HCMultiplicityOne.TheoremAq

-- AutomorphicPeriods.HCMultiplicityOne.Deferred.Sp
namespace AutomorphicPeriods.HCMultiplicityOne.Deferred
/-- The coordinates of `k` are those of `μ_K` up to order and sign: `k_i = s_i μ(blk (e i))` for a
permutation `e` and signs `s_i = ±1`. -/
structure SpBottomCoordinates {ι : Type*} {N : ℕ} (blk : Fin N → ι) (μ : ι → ℤ) (k : Fin N → ℤ) :
    Prop where
  coord : ∃ (e : Fin N ≃ Fin N) (s : Fin N → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ i, k i = s i * μ (blk (e i))
end AutomorphicPeriods.HCMultiplicityOne.Deferred

-- AutomorphicPeriods.HCMultiplicityOne.TheoremAq.Core
namespace AutomorphicPeriods.HCMultiplicityOne.TheoremAq
open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum Module
  AutomorphicPeriods.HCMultiplicityOne.TheoremA AutomorphicPeriods.HCMultiplicityOne
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {dψ : ιh → ℂ} {ρL : ιL → Module.End ℂ V} {ε : ιL → ℂ}
  {S : Set ιh} {Fil : ℕ → Submodule ℂ V}
section Numbers
/-- Assumed in `theoremAq_one`: the graded numbers of a datum on `𝒳_𝔮`, `d_r(ε) = 0` for `r ≠ d₀`
and `d_{d₀}(ε) ≤ 1`. -/
structure AqNumbers (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V) (ε : ιL → ℂ) (S : Set ιh)
    (Fil : ℕ → Submodule ℂ V) (hfil : GradedFiltration ρh ρL S Fil) (d₀ : ℕ) : Prop where
  off : ∀ r, r ≠ d₀ → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0
  at_d₀ : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable d₀) ≤ 1
end Numbers
section Assembly
variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}
/-- Given the graded numbers `d_r(ε) = 0` for `r ≥ 1` and `d_0(ε) ≤ 1` (in the paper a consequence
of (G1)–(G7)), the conclusions of Theorem A (1) for a datum on `𝒳_𝔮` (Theorem 6.9 of [MultOne]): (C0)
`d_r(ε) = 0` for `r ≥ 1` and `dim Hom_L(B, ε) ≤ 1`; (C1) `V = B + W_ψ(V)`; (C2)
`dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B, ε)` and `dim Hom_H(V^∞, ψ) ≤ 1`; (C4) restriction to `B` is
injective, and every non-zero element of `Hom_H(V^∞, ψ)` is non-zero on `B`. -/
theorem theoremAq_one {hfil : GradedFiltration ρh ρL S Fil} (hn : AqNumbers ρh ρL ε S Fil hfil 0)
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    ((∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0) ∧
        Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ 1) ∧
      (Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤) ∧
      (Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
        Module.rank ℂ (homH σ ψ) ≤ 1) ∧
      (Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
        ∀ Λ ∈ homH σ ψ, Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) := by
  sorry
/-- The bound of Theorem 8.67 of [MultOne] (Theorem Sp), for `Sp_{2n}(ℝ)`: given `d_r(ε) = 0` for
`r ≥ 1`, the bound of `d_0(ε)` by the open orbit (both proved in the paper, hypotheses here), and
the bottom-layer coordinates `k`, the conclusions (C1), (C2), (C4) hold, with
`dim Hom_L(B, ε) ≤ [k_1 ≡ ⋯ ≡ k_n ≡ e mod 2]`, and both `Hom` spaces vanish if the parity fails. -/
theorem theoremSp {hfil : GradedFiltration ρh ρL S Fil}
    (hd : ∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → ℕ) (hn : ∀ j, 0 < n j)
    (blk : Fin N → ι) (hblk : Function.Surjective blk) (μ : ι → ℤ) (k : Fin N → ℤ)
    (hk : Deferred.SpBottomCoordinates blk μ k) (e : ℤ)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) ≤
      (Module.finrank ℂ (fixedLine (fun g : ∀ j, OrthC (n j) => ∏ j, (g j).1.det ^ (μ j + e))) : Cardinal))
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧
      Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
      Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ (parityInd k e : Cardinal) ∧
      Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
      Module.rank ℂ (homH σ ψ) ≤ 1 ∧
      (parityInd k e = 0 → homHL ρh dψ ρL ε = ⊥ ∧ homH σ ψ = ⊥) ∧
      (∀ Λ ∈ homH σ ψ, Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) := by
  sorry
end Assembly
end AutomorphicPeriods.HCMultiplicityOne.TheoremAq

-- AutomorphicPeriods.HCMultiplicityOne.Localization.Assembly
namespace AutomorphicPeriods.HCMultiplicityOne.Localization
open Module Cardinal MvPolynomial AutomorphicPeriods.HCMultiplicityOne.TheoremA
    AutomorphicPeriods.HCMultiplicityOne.GGP
  AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
      AutomorphicPeriods.InducedFunctionals.Datum
  AutomorphicPeriods.HCMultiplicityOne
variable {ι : Type} {O : ι → OrbitInput}
/-- (G6): `ℍ^0(S₀, 𝒦_d(y₀) ⊗ ε'^{-1}) = 0` for `d ≥ 1`, and its dimension is at most `1` for
`d = 0`. -/
def G6 (B : LocalizationData ι O) : Prop :=
  (∀ d, 1 ≤ d → B.openTerm d = 0) ∧ B.openTerm 0 ≤ 1
section TheoremA
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {dψ : ιh → ℂ} {ρL : ιL → Module.End ℂ V} {ε : ιL → ℂ}
  {S : Set ιh} {Fil : ℕ → Submodule ℂ V}
/-- (G7): `d_r(ε) ≤ dim ℍ^0(𝒳, 𝒦_r ⊗ ε'^{-1})^{G₀}`. -/
def G7 (B : LocalizationData ι O) (hfil : GradedFiltration ρh ρL S Fil) (ε : ιL → ℂ) : Prop :=
  ∀ r, Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) ≤ B.inv r
/-- Theorem A (1), (2) (Theorem 6.2 (1), (2)) of [MultOne]. Given the localization data with their
inputs, the bottom layer `B`, (R1), (G2), (G4)–(G7), the minor of (G3) and the differentiation step:
(1) (C0) `d_r(ε) = 0` for `r ≥ 1` and `dim Hom_L(B, ε) ≤ 1`; (C1) `V = B + W_ψ(V)`, restriction to
`B` is injective; (C2) `dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B, ε)` and `dim Hom_H(V^∞, ψ) ≤ 1`; (C4)
non-zero elements of either space are non-zero on `B`; (2) if `Λ` satisfies (An): (C3)
`Hom_{𝔥,L}(V, ψ) = ℂ·Λ|_V`, every element the restriction of a continuous `H`-equivariant one; (C5)
the restriction maps are bijections of lines and `Λ|_B ≠ 0`. -/
theorem theoremA_of_geometry (X : LocalizationData ι O) (hloc : Deferred.Localization X)
    (hsl : Deferred.SliceLocalWeights X) {B : Submodule ℂ V} [FiniteDimensional ℂ B]
    {hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B} (hR : Realization ρh ρL S Fil B)
    (hG2 : G2 O) (hS : ∀ C, (O C).W.SchurMinor) (hG4 : G4 O) (hG5 : G5 O) (hc : ∀ C, 1 ≤ (O C).W.c)
    (h6 : G6 X) (h7 : G7 X hR.filtration ε)
    {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
    {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    (((∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hR.filtration.stable r) = 0) ∧
        Module.rank ℂ (homLB ε B hB) ≤ 1) ∧
      (B ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧ Function.Injective (resB ρh dψ ε B hB)) ∧
      (Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε B hB) ∧
        Module.rank ℂ (homH σ ψ) ≤ 1) ∧
      ((∀ φ ∈ homHL ρh dψ ρL ε, B ≤ LinearMap.ker φ → φ = 0) ∧
        ∀ Λ ∈ homH σ ψ, Λ ≠ 0 → ∃ b ∈ B, Λ (G.j b) ≠ 0)) ∧
    ∀ Λ : Vinf →L[ℂ] ℂ, An σ ψ Λ →
      (homHL ρh dψ ρL ε = ℂ ∙ resInf G.j Λ ∧
        ∀ η ∈ homHL ρh dψ ρL ε, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      (Function.Bijective
          (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : homHL ρh dψ ρL ε)) ∧
        Function.Bijective (resB ρh dψ ε B hB) ∧
        finrank ℂ (homHL ρh dψ ρL ε) = 1 ∧ finrank ℂ (homLB ε B hB) = 1 ∧
        ∃ b ∈ B, Λ (G.j b) ≠ 0) := by
  sorry
end TheoremA
end AutomorphicPeriods.HCMultiplicityOne.Localization
