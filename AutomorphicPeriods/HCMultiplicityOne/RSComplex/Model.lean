module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Orbits
public import AutomorphicPeriods.HCMultiplicityOne.GGP.OrbitsOpen

/-!
# The concrete weight model for the Rankin–Selberg pair at a complex place

Paper labels: Section 8.3.2 of [MultOne],
Proposition 8.27 of [MultOne], with Corollary 8.30 of [MultOne],
Section 8.4.3 of [MultOne] (`N^{+,*}`), Theorem 8.32 of [MultOne].

Honest meaning. The orbit datum `(k₀, ς, 𝖲)` of Corollary 8.30 of [MultOne] with `p = n`
(`GGP.OrbitDatum`) is used as it stands. We model, over an arbitrary field `K`, the two
`T_𝒞`-modules of
the paper as explicit subspaces of coordinate spaces, so that their weights are *computed* and not assumed:
* `N^{+,*} = {ξ ∈ 𝔲_{y₊} : pr∘ξ|_{V₂⁺} ∈ 𝔫_p}` (`Nstar`), in the basis `c_k ⊗ c_m^*` (`k < m`) of `𝔲_{y₊}`, `(c_k)` the
  basis of the flag `y₊` (`c_{k₀} = e₀ + Σ_{i∈𝖲} v_i`, `c_k = v_{ς(k)}`). Positions are `Option (Fin p)`: `none` is `k₀`,
  `some i` is `ς⁻¹(i)`. The condition `pr∘ξ|_{V₂⁺} ∈ 𝔫_p` is the equation `A_{ij} = 0` for `j ≤ i`, with
  `A_{ij} = x_{ς⁻¹ i, ς⁻¹ j}[ς⁻¹ i < ς⁻¹ j] + [i ∈ 𝖲][k₀ < ς⁻¹ j] x_{k₀, ς⁻¹ j}` (`eqN`); this follows from
  `pr c_{k₀} = Σ_{i∈𝖲} v_i`, `pr c_k = v_{ς(k)}` and `c_m^*(v_j) = δ_{ς(m),j}`.
* `𝔲_𝒞 = Lie U_𝒞⁺` (`Ustar`), in the coordinates `E_{ij}`, `i ≺ j`, with the linear conditions of
  Corollary 8.30 of [MultOne].
The `T_𝒞`-weights are in `X^*(T_𝒞⁺) ⊆ ℤ^p` (`Wt p`): `e_i = ev i` (`0` for `i ∈ 𝖲`), the weight of the entry `(a, b)` is
`w a - w b`, `w none = 0`, `w (some i) = e_i`. The multiplicity of a weight `β` is the dimension of the intersection of
the subspace with the span of the coordinates of weight `β` (`multN`, `multU`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RSComplex

open AutomorphicPeriods.HCMultiplicityOne.GGP

/-- The character lattice `ℤ^p ⊇ X^*(T_𝒞⁺)`. -/
abbrev Wt (p : ℕ) := Fin p → ℤ

variable {p : ℕ}

/-- `e_i ∈ X^*(T_𝒞⁺)`: the coordinate character of `T_p`, `0` for `i ∈ 𝖲` (the torus `T_𝒞⁺` has `t_i = 1` there).
-/
def ev (d : OrbitDatum p) (i : Fin p) : Wt p := if (i : ℕ) ∈ d.S then 0 else Pi.single i 1

/-- The position `k` of the basis vector `c_k`: `none ↦ k₀`, `some i ↦ ς⁻¹(i)`. -/
def posn (d : OrbitDatum p) : Option (Fin p) → ℕ
  | none => d.k0
  | some i => d.sinv i

/-- The weight of `c_k`: `0` for `c_{k₀}` (all `e_i`, `i ∈ 𝖲`, vanish), `e_{ς(k)}` otherwise. -/
def wpos (d : OrbitDatum p) : Option (Fin p) → Wt p
  | none => 0
  | some i => ev d i

/-- Coordinates `x_{km}` of an endomorphism in the basis `c_k ⊗ c_m^*` of `𝔤𝔩(V₁⁺)`. -/
abbrev Coef (p : ℕ) (K : Type*) := Option (Fin p) → Option (Fin p) → K

/-- Coordinates `X_{ij}` of an endomorphism of `V₂⁺` in the basis `E_{ij}`. -/
abbrev CoefU (p : ℕ) (K : Type*) := Fin p → Fin p → K

instance (d : OrbitDatum p) (i j : ℕ) : Decidable (d.prec i j) :=
  inferInstanceAs (Decidable (i < j ∧ d.sinv i < d.sinv j))

section Spaces

variable (d : OrbitDatum p) (K : Type*) [Field K]

/-- The equation `A_{ij} = 0` (`i ≥ j`) expressing `pr∘ξ|_{V₂⁺} ∈ 𝔫_p`. -/
def eqN (x : Coef p K) (i j : Fin p) : K :=
  (if d.sinv i < d.sinv j then x (some i) (some j) else 0) +
    (if (i : ℕ) ∈ d.S ∧ d.k0 < d.sinv j then x none (some j) else 0)

theorem eqN_add (x y : Coef p K) (i j : Fin p) : eqN d K (x + y) i j = eqN d K x i j + eqN d K y i j := by
  unfold eqN; split_ifs <;> simp; ring

theorem eqN_smul (c : K) (x : Coef p K) (i j : Fin p) : eqN d K (c • x) i j = c * eqN d K x i j := by
  unfold eqN; split_ifs <;> simp [mul_add]

/-- `N^{+,*}_𝒞`, in the coordinates `x_{km}`, `k < m`: `ξ ∈ 𝔲_{y₊}` (support condition) with `pr∘ξ|_{V₂⁺} ∈ 𝔫_p`
(`eqN = 0` for `j ≤ i`). Defined in Section 8.4.3 of [MultOne],
Section 8.3.2 of [MultOne].
Source: Section 8.4.3 of [MultOne]; Proposition 8.27 of [MultOne]. -/
def Nstar : Submodule K (Coef p K) where
  carrier := {x | (∀ a b, ¬ posn d a < posn d b → x a b = 0) ∧ ∀ i j : Fin p, j ≤ i → eqN d K x i j = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun a b h => by simp [hx1 a b h, hy1 a b h], fun i j hij => ?_⟩
    rw [eqN_add, hx2 i j hij, hy2 i j hij, add_zero]
  zero_mem' := by
    refine ⟨fun a b _ => rfl, fun i j _ => ?_⟩
    simp [eqN]
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨fun a b h => by simp [hx1 a b h], fun i j hij => ?_⟩
    rw [eqN_smul, hx2 i j hij, mul_zero]

/-- The weight space of weight `β`: the coordinates `x_{ab}` with `w a - w b = β`. -/
def Wsp (β : Wt p) : Submodule K (Coef p K) where
  carrier := {x | ∀ a b, x a b ≠ 0 → wpos d a - wpos d b = β}
  add_mem' := by
    intro x y hx hy a b hab
    by_cases h : x a b = 0
    · apply hy; intro h'; apply hab; simp [h, h']
    · exact hx a b h
  zero_mem' := by intro a b h; simp at h
  smul_mem' := by
    intro c x hx a b hab
    apply hx
    intro h; apply hab; simp [h]

/-- Multiplicity of the weight `β` in `N^{+,*}_𝒞`. -/
noncomputable def multN (β : Wt p) : ℕ := Module.finrank K ↥(Nstar d K ⊓ Wsp d K β)

/-- `𝔲_𝒞 = Lie U_𝒞⁺ ⊆ 𝔤𝔩(V₂⁺)`, in the coordinates `X_{ij}`: `X_{ij} = 0` unless `i ≺ j`, and
`Σ_{j∈𝖲, i≺j} X_{ij} = 0` for `i ∈ J ∖ 𝖲` (Corollary 8.30 of [MultOne]).
Source: Corollary 8.30 of [MultOne]. -/
def Ustar : Submodule K (CoefU p K) where
  carrier := {X | (∀ i j : Fin p, ¬ d.prec i j → X i j = 0) ∧
    ∀ i : Fin p, d.k0 < d.sinv i → (i : ℕ) ∉ d.S →
      ∑ j ∈ Finset.univ.filter (fun j : Fin p => (j : ℕ) ∈ d.S ∧ d.prec i j), X i j = 0}
  add_mem' := by
    rintro X Y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun i j h => by simp [hx1 i j h, hy1 i j h], fun i hi hiS => ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx2 i hi hiS, hy2 i hi hiS, add_zero]
  zero_mem' := by
    refine ⟨fun i j _ => rfl, fun i _ _ => ?_⟩
    simp
  smul_mem' := by
    rintro c X ⟨hx1, hx2⟩
    refine ⟨fun i j h => by simp [hx1 i j h], fun i hi hiS => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx2 i hi hiS, mul_zero]

/-- Weight space of `𝔲_𝒞`-coordinates: `E_{ij}` has weight `e_i - e_j`. -/
def WspU (β : Wt p) : Submodule K (CoefU p K) where
  carrier := {X | ∀ i j, X i j ≠ 0 → ev d i - ev d j = β}
  add_mem' := by
    intro x y hx hy a b hab
    by_cases h : x a b = 0
    · apply hy; intro h'; apply hab; simp [h, h']
    · exact hx a b h
  zero_mem' := by intro a b h; simp at h
  smul_mem' := by
    intro c x hx a b hab
    apply hx
    intro h; apply hab; simp [h]

/-- Multiplicity of the weight `β` in `𝔲_𝒞`. -/
noncomputable def multU (β : Wt p) : ℕ := Module.finrank K ↥(Ustar d K ⊓ WspU d K β)

end Spaces

end AutomorphicPeriods.HCMultiplicityOne.RSComplex
