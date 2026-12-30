module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Abelian
public import AutomorphicPeriods.InducedFunctionals.Hyp.Centre
public import AutomorphicPeriods.InducedFunctionals.Deferred.Centre

/-!
# The algebraic half of the centre dictionary (Lemma 6.17 of [IndFunct],
Lemma 6.18 of [IndFunct])

Source: [IndFunct]:
Lemma 6.17 of [IndFunct], (i) and (iii), and the twist of (ii);
Lemma 6.18 of [IndFunct], the algebraic step of the proof of (ii) (an unmapped helper; Lemma 6.18 of [IndFunct] itself is not formalized).

Abstraction. `𝔤 = 𝔷 ⊕ 𝔤′` is the external product `Z × G'` of Lie algebras over a commutative
ring `k`; `ψ : 𝔷 → k` is the character by which `𝔷` acts. In `centre_acts` `𝔷` is abelian
(`[IsLieAbelian Z]`), as the centre of `𝔤` in [IndFunct], so that `ψ` vanishes on brackets; the helpers
(`centre_acts_of_lie_eq_zero`, `evPsi`, the twist) assume only that `ψ` vanishes on brackets. A representation of `𝔤` on `W` is a Lie homomorphism into `End W`; its action
of `U(𝔤)` is `lift`. The paper's `Z(𝔤) = S(𝔷) ⊗ Z(𝔤′)` is **not** used: the proof below shows directly that
every central element of `U(𝔤)` acts by `χ′ ∘ evPsi ψ` (the character `ψ ⊗ χ′`), by means of the surjection
`evPsi ψ : U(𝔤) → U(𝔤′)`, `(z, g) ↦ ψ(z) + g`, which has the section `j : U(𝔤′) → U(𝔤)`.

In `centre_acts`, `centre_acts_twist` the hypotheses `hρ`
(`𝔷` acts by `ψ`) and `hχ` (`Z(𝔤′)` acts by `χ′`) are `Deferred.CentreActsByPsi`,
`Hyp.CentreActsByCharacter`; `repU_eq`, `repU_incA_mul_secB` keep `hρ` raw (lemmas about the action
under that assumption).
-/

@[expose] public section

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AutomorphicPeriods.InducedFunctionals.Centre

open Hyp Deferred

variable {k : Type*} [CommRing k] {Z G' W : Type*} [LieRing Z] [LieAlgebra k Z] [LieRing G']
  [LieAlgebra k G']

omit [LieRing Z] [LieAlgebra k Z] in
theorem lie_algebraMap_left {A : Type*} [Ring A] [Algebra k A] (c : k) (a : A) :
    ⁅algebraMap k A c, a⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, Algebra.commutes, sub_self]

omit [LieRing Z] [LieAlgebra k Z] in
theorem lie_algebraMap_right {A : Type*} [Ring A] [Algebra k A] (c : k) (a : A) :
    ⁅a, algebraMap k A c⁆ = 0 := by
  rw [← lie_skew, lie_algebraMap_left, neg_zero]

/-- A linear form `ψ` vanishing on brackets is a Lie homomorphism to the abelian Lie algebra `k`
(the character by which `𝔷` acts). -/
def charHom (ψ : Z →ₗ[k] k) (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0) : Z →ₗ⁅k⁆ k :=
  { ψ with
    map_lie' := fun {x y} => by
      simp only [LinearMap.toFun_eq_coe, hψ, LieRing.of_associative_ring_bracket, mul_comm, sub_self] }

/-- The Lie homomorphism `(z, g) ↦ ψ(z) + ι g` into `U(𝔤′)`. -/
def evLie (ψ : Z →ₗ[k] k) (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0) :
    Z × G' →ₗ⁅k⁆ UniversalEnvelopingAlgebra k G' where
  toFun p := algebraMap k _ (ψ p.1) + ι k p.2
  map_add' x y := by simp only [Prod.fst_add, map_add, Prod.snd_add]; abel
  map_smul' c x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul,
      map_mul, Algebra.smul_def, mul_add]
  map_lie' {x y} := by
    simp only [LieAlgebra.Prod.bracket_apply, hψ, map_zero, zero_add, LieHom.map_lie,
      lie_add, add_lie, lie_algebraMap_left, lie_algebraMap_right]

variable (k Z G')

/-- The section `j : U(𝔤′) → U(𝔷 × 𝔤′)`. -/
def secB : UniversalEnvelopingAlgebra k G' →ₐ[k] UniversalEnvelopingAlgebra k (Z × G') :=
  lift k ((ι k).comp (LieHom.inr k Z G'))

/-- The inclusion `U(𝔷) → U(𝔷 × 𝔤′)`. -/
def incA : UniversalEnvelopingAlgebra k Z →ₐ[k] UniversalEnvelopingAlgebra k (Z × G') :=
  lift k ((ι k).comp (LieHom.inl k Z G'))

variable {k Z G'}

/-- `evPsi ψ : U(𝔷 × 𝔤′) → U(𝔤′)`, `(z, g) ↦ ψ(z) + g`: the evaluation of `S(𝔷)` at the character `ψ`. -/
def evPsi (ψ : Z →ₗ[k] k) (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0) :
    UniversalEnvelopingAlgebra k (Z × G') →ₐ[k] UniversalEnvelopingAlgebra k G' :=
  lift k (evLie ψ hψ)

theorem evPsi_ι (ψ : Z →ₗ[k] k) (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0) (p : Z × G') :
    evPsi ψ hψ (ι k p) = algebraMap k _ (ψ p.1) + ι k p.2 := by
  rw [evPsi, lift_ι_apply]; rfl

theorem evPsi_secB (ψ : Z →ₗ[k] k) (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0) (b : UniversalEnvelopingAlgebra k G') :
    evPsi ψ hψ (secB k Z G' b) = b := by
  have : (evPsi ψ hψ).comp (secB k Z G') = AlgHom.id k _ := by
    refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun g => ?_)
    show evPsi ψ hψ (secB k Z G' (ι k g)) = ι k g
    rw [secB, lift_ι_apply]
    show evPsi ψ hψ (ι k ((0 : Z), g)) = ι k g
    rw [evPsi_ι]; simp
  exact congrArg (fun f => f b) this

theorem evPsi_incA (ψ : Z →ₗ[k] k) (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0) (a : UniversalEnvelopingAlgebra k Z) :
    evPsi ψ hψ (incA k Z G' a) = algebraMap k _ (lift k (charHom ψ hψ) a) := by
  have : (evPsi ψ hψ).comp (incA k Z G') =
      (Algebra.ofId k (UniversalEnvelopingAlgebra k G')).comp (lift k (charHom ψ hψ)) := by
    refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun z => ?_)
    show evPsi ψ hψ (incA k Z G' (ι k z)) = algebraMap k _ (lift k (charHom ψ hψ) (ι k z))
    rw [incA, lift_ι_apply, lift_ι_apply]
    show evPsi ψ hψ (ι k (z, (0 : G'))) = algebraMap k _ (ψ z)
    rw [evPsi_ι]; simp
  exact congrArg (fun f => f a) this

section Representations

variable [AddCommGroup W] [Module k W]

/-- The action of `U(𝔤)` attached to a representation `ρ : 𝔤 → End W`. -/
noncomputable def repU (ρ : Z × G' →ₗ⁅k⁆ Module.End k W) :
    UniversalEnvelopingAlgebra k (Z × G') →ₐ[k] Module.End k W :=
  lift k ρ

/-- The action of `U(𝔤′)` through `𝔤′ ⊆ 𝔤`. -/
noncomputable def repB (ρ : Z × G' →ₗ⁅k⁆ Module.End k W) :
    UniversalEnvelopingAlgebra k G' →ₐ[k] Module.End k W :=
  lift k (ρ.comp (LieHom.inr k Z G'))

/-- If `𝔷` acts on `W` by the character `ψ`, then `U(𝔤)` acts through `evPsi ψ` and the action of `U(𝔤′)`:
`z · w = (evPsi ψ z) · w`. This is the algebraic content of "`Z(𝔤) = S(𝔷) ⊗ Z(𝔤′)` acts by `ψ ⊗ χ′`".
-/
theorem repU_eq (ρ : Z × G' →ₗ⁅k⁆ Module.End k W) (ψ : Z →ₗ[k] k) (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0)
    (hρ : ∀ z, ρ (z, 0) = algebraMap k _ (ψ z)) (u : UniversalEnvelopingAlgebra k (Z × G')) :
    repU ρ u = repB ρ (evPsi ψ hψ u) := by
  have : repU ρ = (repB ρ).comp (evPsi ψ hψ) := by
    refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun p => ?_)
    show repU ρ (ι k p) = repB ρ (evPsi ψ hψ (ι k p))
    rw [repU, lift_ι_apply, evPsi_ι, map_add, repB, lift_ι_apply, AlgHom.commutes]
    have : p = (p.1, 0) + (0, p.2) := by simp
    conv_lhs => rw [this, map_add, hρ]
    rfl
  exact congrArg (fun f => f u) this

/-- The algebraic half of Lemma 6.17 of [IndFunct](i) for an arbitrary Lie algebra `Z` and a
linear form `ψ` vanishing on brackets: if `𝔷` acts by `ψ` and the centre of `U(𝔤′)` acts by `χ′`,
every central element `z` of `U(𝔤)` acts by `χ′(evPsi ψ z)`. -/
theorem centre_acts_of_lie_eq_zero (ρ : Z × G' →ₗ⁅k⁆ Module.End k W) (ψ : Z →ₗ[k] k)
    (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0) (hρ : CentreActsByPsi ρ ψ)
    (χ' : UniversalEnvelopingAlgebra k G' → k)
    (hχ : CentreActsByCharacter ρ χ')
    {z : UniversalEnvelopingAlgebra k (Z × G')} (hz : ∀ u, u * z = z * u) :
    repU ρ z = algebraMap k _ (χ' (evPsi ψ hψ z)) := by
  rw [repU_eq ρ ψ hψ hρ.acts]
  apply hχ.acts
  intro b
  have h := hz (secB k Z G' b)
  have := congrArg (evPsi ψ hψ) h
  simpa [map_mul, evPsi_secB] using this

/-- A linear form on an abelian Lie algebra vanishes on brackets. -/
theorem lie_eq_zero_of_isLieAbelian [IsLieAbelian Z] (ψ : Z →ₗ[k] k) (x y : Z) :
    ψ ⁅x, y⁆ = 0 := by
  rw [trivial_lie_zero Z Z x y, map_zero]

/-- **Lemma 6.17 of [IndFunct](i), algebraic half.** Let `𝔤 = 𝔷 ⊕ 𝔤′`, `𝔷` abelian, act on `W`
so that `𝔷` acts by the character `ψ` and the centre of `U(𝔤′)` acts by `χ′`. Then every central
element `z` of `U(𝔤)` acts on `W` by the scalar `χ′(evPsi ψ z)`, the character `ψ ⊗ χ′`, the
character on `𝔷` being `ψ` by hypothesis (`hρ`), not a shift computed in Lean.
Trust: d/c* (open gap D-InducedFunctionals-23; omitted part D-InducedFunctionals-30).
`Hyp` inputs: `CentreActsByCharacter`. `Deferred` inputs: `CentreActsByPsi`
(T-InducedFunctionals-21). (The paper's `Z(𝔤) = S(𝔷) ⊗ Z(𝔤′)` is not needed; see the module
docstring.) -/
theorem centre_acts [IsLieAbelian Z] (ρ : Z × G' →ₗ⁅k⁆ Module.End k W) (ψ : Z →ₗ[k] k)
    (hρ : CentreActsByPsi ρ ψ)
    (χ' : UniversalEnvelopingAlgebra k G' → k)
    (hχ : CentreActsByCharacter ρ χ')
    {z : UniversalEnvelopingAlgebra k (Z × G')} (hz : ∀ u, u * z = z * u) :
    repU ρ z = algebraMap k _ (χ' (evPsi ψ (lie_eq_zero_of_isLieAbelian ψ) z)) :=
  centre_acts_of_lie_eq_zero ρ ψ _ hρ χ' hχ hz

/-- On `S(𝔷) ⊗ Z(𝔤′)`: `a · c` acts by `ψ̃(a) χ′(c)`, `ψ̃ : U(𝔷) → k` the extension of `ψ`. -/
theorem repU_incA_mul_secB (ρ : Z × G' →ₗ⁅k⁆ Module.End k W) (ψ : Z →ₗ[k] k)
    (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0) (hρ : ∀ z, ρ (z, 0) = algebraMap k _ (ψ z))
    (a : UniversalEnvelopingAlgebra k Z) (c : UniversalEnvelopingAlgebra k G') :
    repU ρ (incA k Z G' a * secB k Z G' c) =
      algebraMap k _ (lift k (charHom ψ hψ) a) * repB ρ c := by
  rw [repU_eq ρ ψ hψ hρ, map_mul, evPsi_incA, evPsi_secB, map_mul, AlgHom.commutes]

end Representations

section Twist

variable [AddCommGroup W] [Module k W] {L : Type*} [LieRing L] [LieAlgebra k L]

/-- The twist of a representation by a character `φ` of `𝔩` (`φ` vanishing on brackets):
`x ↦ ρ(x) + φ(x)`. This is `T_χ` of Lemma 6.17 of [IndFunct](iii) on the underlying vector space
(`∂_ξ ↦ ∂_ξ + dχ(ξ)`),
`Γ(𝒳, T_χ ℱ) = Γ(𝒳, ℱ) ⊗ χ`. -/
def twistRep (ρ : L →ₗ⁅k⁆ Module.End k W) (φ : L →ₗ[k] k) (hφ : ∀ x y : L, φ ⁅x, y⁆ = 0) :
    L →ₗ⁅k⁆ Module.End k W where
  toFun x := ρ x + algebraMap k _ (φ x)
  map_add' x y := by simp only [map_add]; abel
  map_smul' c x := by
    simp only [RingHom.id_apply, map_smul, smul_add, Algebra.algebraMap_eq_smul_one, smul_assoc]
  map_lie' {x y} := by
    simp only [hφ, map_zero, add_zero, LieHom.map_lie, lie_add, add_lie, lie_algebraMap_left,
      lie_algebraMap_right]

theorem twistRep_apply (ρ : L →ₗ⁅k⁆ Module.End k W) (φ : L →ₗ[k] k) (hφ : ∀ x y : L, φ ⁅x, y⁆ = 0)
    (x : L) : twistRep ρ φ hφ x = ρ x + algebraMap k _ (φ x) := rfl

/-- `T_{−χ}` is the inverse of `T_χ` (Lemma 6.17 of [IndFunct](ii)/(iii), quasi-inverse). -/
theorem twistRep_neg (ρ : L →ₗ⁅k⁆ Module.End k W) (φ : L →ₗ[k] k) (hφ : ∀ x y : L, φ ⁅x, y⁆ = 0) :
    twistRep (twistRep ρ φ hφ) (-φ) (fun x y => by simp [hφ]) = ρ := by
  ext x : 1
  simp [twistRep_apply]

/-- `T_χ` commutes with the forgetful functors: a linear map intertwining `ρ` and `ρ'` intertwines the
twists. -/
theorem twistRep_intertwines {W' : Type*} [AddCommGroup W'] [Module k W']
    (ρ : L →ₗ⁅k⁆ Module.End k W) (ρ' : L →ₗ⁅k⁆ Module.End k W') (f : W →ₗ[k] W')
    (hf : ∀ x w, f (ρ x w) = ρ' x (f w)) (φ : L →ₗ[k] k) (hφ : ∀ x y : L, φ ⁅x, y⁆ = 0)
    (x : L) (w : W) : f (twistRep ρ φ hφ x w) = twistRep ρ' φ hφ x (f w) := by
  simp [twistRep_apply, hf, Algebra.algebraMap_eq_smul_one]

/-- **Lemma 6.17 of [IndFunct](iii) (and the 𝔷-shift of (ii)), algebraic half.** Twisting by a
character `φ` of
`𝔤 = 𝔷 ⊕ 𝔤′`, with `φ|_{𝔤′} = 0`, leaves the action of `𝔤′` unchanged and replaces the character `ψ` of `𝔷`
by `ψ + φ|_𝔷`; every central element of `U(𝔤)` then acts by `χ′(evPsi (ψ + φ|_𝔷) z)`: the character `ψ ⊗ χ′`
becomes `(ψ + dχ|_𝔷) ⊗ χ′`, with the same `χ′`. Trust: d/c* (Q2
D-InducedFunctionals-39: `χ′` free). `Hyp` inputs: `CentreActsByCharacter`. `Deferred` inputs:
`CentreActsByPsi` (T-InducedFunctionals-21). -/
theorem centre_acts_twist (ρ : Z × G' →ₗ⁅k⁆ Module.End k W) (ψ : Z →ₗ[k] k)
    (hψ : ∀ x y : Z, ψ ⁅x, y⁆ = 0) (hρ : CentreActsByPsi ρ ψ)
    (χ' : UniversalEnvelopingAlgebra k G' → k)
    (hχ : CentreActsByCharacter ρ χ')
    (φ : Z × G' →ₗ[k] k) (hφ : ∀ x y : Z × G', φ ⁅x, y⁆ = 0) (hφ' : ∀ g, φ (0, g) = 0)
    {z : UniversalEnvelopingAlgebra k (Z × G')} (hz : ∀ u, u * z = z * u) :
    repU (twistRep ρ φ hφ) z = algebraMap k _
      (χ' (evPsi (ψ + φ.comp (LinearMap.inl k Z G')) (fun x y => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply, hψ, zero_add]
        simpa using hφ (x, 0) (y, 0)) z)) := by
  have hρ' : ∀ z, twistRep ρ φ hφ (z, 0) = algebraMap k _ ((ψ + φ.comp (LinearMap.inl k Z G')) z) := by
    intro z
    simp [twistRep_apply, hρ.acts, map_add]
  refine centre_acts_of_lie_eq_zero (twistRep ρ φ hφ) _ _ ⟨hρ'⟩ χ' ⟨?_⟩ hz
  intro c hc
  have : repB (twistRep ρ φ hφ) = repB ρ := by
    refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun g => ?_)
    show repB (twistRep ρ φ hφ) (ι k g) = repB ρ (ι k g)
    simp [repB, twistRep_apply, hφ']
  rw [show lift k ((twistRep ρ φ hφ).comp (LieHom.inr k Z G')) c =
    repB (twistRep ρ φ hφ) c from rfl, this]
  exact hχ.acts c hc

end Twist

section Generated

/-- A central element `z` of a ring `A` acts by a central scalar `c` on a module generated by a set
on which it does so. This is the step "being central, on `M_x` by the same character" of the proof of
Lemma 6.18 of [IndFunct](ii) (from `X` to `M_x = U(𝔤) ⊗_{U(𝔮̄)} X`, generated by
`1 ⊗ X`, and likewise for `Z(𝔤)` and `χ_λ`); not a statement of [IndFunct]. -/
theorem central_scalar_of_generated {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {z c : A} (hz : ∀ a, a * z = z * a) (hc : ∀ a, a * c = c * a) {S : Set M}
    (hS : Submodule.span A S = ⊤) (h : ∀ s ∈ S, z • s = c • s) (m : M) : z • m = c • m := by
  have hm : m ∈ Submodule.span A S := hS ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [smul_add, hx, hy]
  | smul a x _ hx =>
    rw [← mul_smul, ← hz a, mul_smul, hx, ← mul_smul, hc a, mul_smul]

/-- `ι x` is central in `U(𝔩)` if `x` is central in `𝔩`. -/
theorem iota_central {L : Type*} [LieRing L] [LieAlgebra k L] (x : L) (hx : ∀ y : L, ⁅x, y⁆ = 0)
    (u : UniversalEnvelopingAlgebra k L) : u * ι k x = ι k x * u := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom k L t = u := by
    obtain ⟨t, ht⟩ := Quotient.exists_rep u
    exact ⟨t, ht⟩
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι y =>
    have h : ι k ⁅y, x⁆ = 0 := by rw [← lie_skew, hx, neg_zero, map_zero]
    have h2 : ι k ⁅y, x⁆ = ι k y * ι k x - ι k x * ι k y := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    show ι k y * ι k x = ι k x * ι k y
    rw [h2] at h
    exact sub_eq_zero.1 h
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

/-- **Lemma 6.18 of [IndFunct](ii), `𝔷`-part.** If `z ∈ 𝔷` is central in `𝔤 = 𝔷 ⊕ 𝔤′`
and acts by the
scalar `c` on a generating set of the `U(𝔤)`-module `M` (for `M_x`: on `1 ⊗ X`, `X` the character
`μ|_𝔷`), it acts by `c` on `M`. -/
theorem liez_acts_on_generated {M : Type*} [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra k (Z × G')) M] (z : Z) (hz : ∀ z' : Z, ⁅z, z'⁆ = 0) (c : k)
    {S : Set M} (hS : Submodule.span (UniversalEnvelopingAlgebra k (Z × G')) S = ⊤)
    (h : ∀ s ∈ S, ι k (z, (0 : G')) • s =
      algebraMap k (UniversalEnvelopingAlgebra k (Z × G')) c • s) (m : M) :
    ι k (z, (0 : G')) • m = algebraMap k (UniversalEnvelopingAlgebra k (Z × G')) c • m :=
  central_scalar_of_generated (iota_central (L := Z × G') (z, 0)
    (fun y => by ext <;> simp [hz]))
    (fun a => (Algebra.commutes c a).symm) hS h m

end Generated

end AutomorphicPeriods.InducedFunctionals.Centre
