module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Core
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Finite products of data, Lemma 2.1 of [MultOne] and Theorem 6.2 of [MultOne]
(5)

Paper labels: Lemma 2.1 of [MultOne], Theorem 6.2 of [MultOne] (5).

Abstraction. A finite product of data is a family `V v`, `v ∈ S` (`S` a `Fintype`), of
complex vector spaces with the actions `ρh v`, `ρL v` of `𝔥_v`, `L_v` (families of operators, i.e. generating sets,
as in `TheoremA/MultOne.lean`) and the characters `(dψ v, ε v)`; `V = ⨂ V v` is `PiTensorProduct`.
The actions of the product
are factorwise (`opAt`): `𝔥 = ⨁ 𝔥_v` and `L = ∏ L_v` are given by the generating families `Σ v, ιh v`,
`Σ v, ιL v` acting on the `v`-th factor, with the characters `dψ v`, `ε v` on the generators of the `v`-th
summand (`ψ = ⨂ ψ_v`). Hence `W_ψ(V)` (`Wpsi`) and `Hom_{𝔥,L}(V, ψ)` (`homHL`) are those of
`InducedFunctionals/Datum.lean` for the
product families, and the paper's identity `l₁l₂v − ψ(l₁l₂)v = l₁(l₂v − ψ(l₂)v) + ψ(l₂)(l₁v − ψ(l₁)v)`
(reduction of `L = ∏ L_v` to generators) is built into the abstraction. `B = ⨂ B_v` is the image of
`⨂ B_v → ⨂ V_v` (`prodB`, equal to the span of the pure tensors of `B_v`-vectors).

Formalized:
* `localglobal_sup` : the "in particular" of Lemma 2.1 of [MultOne]:
  `V_v = B_v + W_{ψ_v}(V_v)` for all `v`
  implies `V = B + W_ψ(V)`. The first assertion `V/W_ψ(V) = ⨂ V_v/W_{ψ_v}(V_v)` is not formalized (`⨂` does not
  commute with quotients in Mathlib); only what (5) uses, the surjectivity, is.
* `rank_homLB_prod_le_one` : `dim Hom_L(B, ε) ≤ 1` for the product if it holds at every place (the paper:
  `= ∏_v dim Hom_{L_v}(B_v, ε_v)`; only `≤ 1` is formalized). Finite-dimensionality of the `B_v` (as in
  `TheoremA/Core.lean`) is used.
* `theoremA_five_algebraic` : Theorem 6.2 of [MultOne] (5), (C1), (C2) for `(𝔥, L)`-functionals, (C4),
  and the bound for
  `Hom_H(V^∞, ψ)`, from the hypotheses of (1) at every place.
* `theoremA_five` : (C3), (C5) of the product, from (An) at every place, for `V^∞` given by
  `TensorGlobalization`.

`TensorGlobalization` (the datum "`V^∞ = ⨂̂ V_v^∞`" of (2) of [MultOne],
encoded,
D-HCMultiplicityOne-04): a `CWGlobalization` of every factor, a map `j : ⨂ V_v → V^∞`, and the
universal property of the completed projective tensor product: continuous `Λ_v` on `V_v^∞` have a
continuous tensor product `Λ` on `V^∞` with `Λ(⨂ x_v) = ∏ Λ_v(x_v)`. The density of `⨂ V_v` in `V^∞`
and the `H`-equivariance of `Λ` for equivariant `Λ_v` are steps of the printed proof, the class
(iii) binders `hdense`, `hequiv` (D-HCMultiplicityOne-11); the differentiation step for the product
is the binder `hdiff` (D-HCMultiplicityOne-01). Not formalized:
the completed projective tensor product, the identification `V^∞ = ⨂̂ V_v^∞` (a part of the datum,
the locator being open in the paper). Non-vacuity: `TensorGlobalization.of_unit`,
`NVProduct2.of_two`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum Module
  PiTensorProduct Function
open scoped TensorProduct

section Swap

/-- Swap induction: `P b` and `P z → P (update z a (x a))` for `z a = b a` give `P x`. -/
theorem mix_induction {S : Type*} [Fintype S] [DecidableEq S] {X : S → Type*} (P : (∀ v, X v) → Prop)
    (x b : ∀ v, X v) (h0 : P b)
    (hs : ∀ z a, z a = b a → P z → P (update z a (x a))) : P x := by
  have key : ∀ s : Finset S, P (fun w => if w ∈ s then x w else b w) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      have h := hs _ a (by simp [ha]) ih
      convert h using 1
      funext w
      by_cases hw : w = a
      · subst hw; simp
      · simp [hw]
  have := key Finset.univ
  simpa using this

end Swap

section Product

variable {S : Type*} [Fintype S] [DecidableEq S] {V : S → Type*} [∀ v, AddCommGroup (V v)]
  [∀ v, Module ℂ (V v)] {ιh ιL : S → Type*}

/-- The operator acting by `f` on the `v`-th factor of `⨂ V`. -/
noncomputable def opAt (v : S) (f : Module.End ℂ (V v)) : Module.End ℂ (⨂[ℂ] w, V w) :=
  PiTensorProduct.map (update (fun w => (LinearMap.id : Module.End ℂ (V w))) v f)

-- binder kept: printed hypothesis
set_option linter.unusedSectionVars false in
theorem opAt_tprod (v : S) (f : Module.End ℂ (V v)) (x : ∀ w, V w) :
    opAt v f (tprod ℂ x) = tprod ℂ (update x v (f (x v))) := by
  unfold opAt
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext w
  by_cases hw : w = v
  · subst hw; simp
  · simp [hw]

variable (ρh : ∀ v, ιh v → Module.End ℂ (V v)) (ρL : ∀ v, ιL v → Module.End ℂ (V v))

/-- The product action of `𝔥 = ⨁ 𝔥_v`. -/
noncomputable def ρhP : (Σ v, ιh v) → Module.End ℂ (⨂[ℂ] w, V w) := fun i => opAt i.1 (ρh i.1 i.2)

/-- The product action of `L = ∏ L_v`. -/
noncomputable def ρLP : (Σ v, ιL v) → Module.End ℂ (⨂[ℂ] w, V w) := fun i => opAt i.1 (ρL i.1 i.2)

variable {ρh ρL}

/-- A multilinear function of the `a`-th coordinate is linear in it. -/
noncomputable def tprodUpdate (z : ∀ w, V w) (a : S) : V a →ₗ[ℂ] ⨂[ℂ] w, V w where
  toFun u := tprod ℂ (update z a u)
  map_add' u u' := MultilinearMap.map_update_add (tprod ℂ) z a u u'
  map_smul' c u := MultilinearMap.map_update_smul (tprod ℂ) z a c u

-- binder kept: printed hypothesis
set_option linter.unusedSectionVars false in
theorem tprodUpdate_apply (z : ∀ w, V w) (a : S) (u : V a) :
    tprodUpdate z a u = tprod ℂ (update z a u) := rfl

section LocalGlobal

variable {dψ : ∀ v, ιh v → ℂ} {ε : ∀ v, ιL v → ℂ}

/-- A product functional restricted to the `a`-th coordinate is `(ρh a, ρL a)`-equivariant. -/
theorem tprodUpdate_charHom {φ : Module.Dual ℂ (⨂[ℂ] w, V w)}
    (hφ : φ ∈ homHL (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL) (fun i : Σ v, ιL v => ε i.1 i.2))
    (z : ∀ w, V w) (a : S) :
    φ.comp (tprodUpdate z a) ∈ homHL (ρh a) (dψ a) (ρL a) (ε a) := by
  rintro (i | i) u
  · have := hφ (Sum.inl ⟨a, i⟩) (tprod ℂ (update z a u))
    simp only [Sum.elim_inl, ρhP, opAt_tprod, update_idem, update_self] at this
    simpa [tprodUpdate_apply] using this
  · have := hφ (Sum.inr ⟨a, i⟩) (tprod ℂ (update z a u))
    simp only [Sum.elim_inr, ρLP, opAt_tprod, update_idem, update_self] at this
    simpa [tprodUpdate_apply] using this

/-- **Lemma 2.1 of [MultOne], "in particular"**: if `V_v = B_v + W_{ψ_v}(V_v)` for every
`v`, then `⨂ V_v = ⨂ B_v + W_ψ(⨂ V_v)`. Trust: a. The identity
`V/W_ψ(V) = ⨂ V_v/W_{ψ_v}(V_v)` is not formalized (omitted part, D-HCMultiplicityOne-25). -/
theorem localglobal_sup (B : ∀ v, Submodule ℂ (V v))
    (hB : ∀ v, B v ⊔ Wpsi (ρh v) (dψ v) (ρL v) (ε v) = ⊤) :
    LinearMap.range (PiTensorProduct.map fun v => (B v).subtype) ⊔
      Wpsi (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL) (fun i : Σ v, ιL v => ε i.1 i.2) = ⊤ := by
  rw [sup_coinvSpan_eq_top_iff]
  intro φ hφ hker
  have hspan : ∀ b : ∀ v, B v, φ (tprod ℂ fun v => (b v : V v)) = 0 := by
    intro b
    apply hker
    exact ⟨tprod ℂ b, by simp⟩
  have hall : ∀ x : ∀ v, V v, φ (tprod ℂ x) = 0 := by
    intro x
    have hdec : ∀ v, ∃ b ∈ B v, ∃ w ∈ Wpsi (ρh v) (dψ v) (ρL v) (ε v), x v = b + w := fun v => by
      have : x v ∈ B v ⊔ Wpsi (ρh v) (dψ v) (ρL v) (ε v) := by rw [hB v]; trivial
      obtain ⟨b, hb, w, hw, h⟩ := Submodule.mem_sup.mp this
      exact ⟨b, hb, w, hw, h.symm⟩
    choose b hb w hw hxbw using hdec
    refine mix_induction (fun z => φ (tprod ℂ z) = 0) x (fun v => b v) (hspan fun v => ⟨b v, hb v⟩) ?_
    intro z a hza hz
    have hχ := (mem_charHom_iff_le_ker _ _ _).mp (tprodUpdate_charHom hφ z a)
    have h1 : φ.comp (tprodUpdate z a) (w a) = 0 := hχ (hw a)
    have h2 : φ.comp (tprodUpdate z a) (b a) = 0 := by
      simp only [LinearMap.comp_apply, tprodUpdate_apply, ← hza, update_eq_self]
      exact hz
    have := congrArg (φ.comp (tprodUpdate z a)) (hxbw a)
    rw [map_add, h1, h2, add_zero] at this
    simpa [tprodUpdate_apply] using this
  refine LinearMap.ext fun t => ?_
  have := LinearMap.congr_fun (PiTensorProduct.ext (φ₁ := φ) (φ₂ := 0) (by
    ext x; simpa using hall x)) t
  simpa using this

end LocalGlobal

section BottomProduct

variable (B : ∀ v, Submodule ℂ (V v))

/-- `B = ⨂ B_v`, as a subspace of `⨂ V_v` (the image of `⨂ B_v → ⨂ V_v`). -/
noncomputable def prodB : Submodule ℂ (⨂[ℂ] w, V w) :=
  LinearMap.range (PiTensorProduct.map fun v => (B v).subtype)

-- binder kept: printed hypothesis
set_option linter.unusedSectionVars false in
theorem tprod_mem_prodB (z : ∀ v, B v) : tprod ℂ (fun v => (z v : V v)) ∈ prodB B :=
  ⟨tprod ℂ z, by simp⟩

-- binder kept: printed hypothesis
set_option linter.unusedSectionVars false in
theorem prodB_eq_span :
    prodB B = Submodule.span ℂ {t | ∃ m : ∀ v, B v, tprod ℂ (fun v => (m v : V v)) = t} := by
  unfold prodB
  rw [PiTensorProduct.map_range_eq_span_tprod]
  rfl

variable {B}

theorem prodB_stable {ρL : ∀ v, ιL v → Module.End ℂ (V v)} (hBL : ∀ v i, ∀ b ∈ B v, ρL v i b ∈ B v) :
    ∀ l : Σ v, ιL v, ∀ b ∈ prodB B, ρLP ρL l b ∈ prodB B := by
  intro l b hb
  rw [prodB_eq_span] at hb ⊢
  induction hb using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, rfl⟩ := ht
    refine Submodule.subset_span ⟨update m l.1 ⟨ρL l.1 l.2 (m l.1), hBL _ _ _ (m l.1).2⟩, ?_⟩
    simp only [ρLP, opAt_tprod]
    congr 1
    funext w
    by_cases hw : w = l.1
    · subst hw; simp
    · simp [hw]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- For a finite-dimensional `B_v` with `dim Hom_{L_v}(B_v, ε_v) ≤ 1`, the quotient of `B_v` by
`W_{ε_v}(B_v)` is spanned by one vector. -/
theorem exists_spanning_vector {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ι : Type*} (ρ : ι → Module.End ℂ W) (χ : ι → ℂ) (h : Module.rank ℂ (charHom ρ χ) ≤ 1) :
    ∃ b0 : W, ∀ b : W, ∃ c : ℂ, b - c • b0 ∈ coinvSpan ρ χ := by
  set N := coinvSpan ρ χ
  have hann : charHom ρ χ = N.dualAnnihilator := by
    ext φ
    rw [mem_charHom_iff_le_ker, Submodule.mem_dualAnnihilator]
    exact ⟨fun hh w hw => hh hw, fun hh w hw => hh w hw⟩
  rw [hann] at h
  have hfin : finrank ℂ N.dualAnnihilator ≤ 1 := by
    have := Module.finrank_eq_rank (R := ℂ) (M := N.dualAnnihilator)
    exact_mod_cast (this ▸ h : (finrank ℂ N.dualAnnihilator : Cardinal) ≤ 1)
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq N
  have h2 := Submodule.finrank_quotient_add_finrank N
  have hq : finrank ℂ (W ⧸ N) ≤ 1 := by omega
  obtain ⟨q, hq⟩ := finrank_le_one_iff.mp hq
  obtain ⟨b0, rfl⟩ := Submodule.Quotient.mk_surjective N q
  refine ⟨b0, fun b => ?_⟩
  obtain ⟨c, hc⟩ := hq (Submodule.Quotient.mk b)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hc, sub_self]

theorem rank_le_one_of_eval {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : Submodule ℂ (Module.Dual ℂ M)) (v : M) (h : ∀ φ ∈ T, φ v = 0 → φ = 0) :
    Module.rank ℂ T ≤ 1 := by
  let f : T →ₗ[ℂ] ℂ := (LinearMap.applyₗ v).comp T.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    exact Subtype.ext (h φ.1 φ.2 hφ)
  simpa using LinearMap.lift_rank_le_of_injective f hinj

variable {ρL : ∀ v, ιL v → Module.End ℂ (V v)} {ε : ∀ v, ιL v → ℂ}
  (hBL : ∀ v i, ∀ b ∈ B v, ρL v i b ∈ B v)

/-- The `a`-th coordinate map into `⨂ B_v`, `u ↦ ⨂ (z with z_a replaced by u)`. -/
noncomputable def tprodUpdateB (z : ∀ v, B v) (a : S) : B a →ₗ[ℂ] prodB B :=
  LinearMap.codRestrict (prodB B) (tprodUpdate (fun v => (z v : V v)) a ∘ₗ (B a).subtype) (fun u => by
    have := tprod_mem_prodB B (update z a u)
    convert this using 1
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, tprodUpdate_apply]
    congr 1
    funext w
    by_cases hw : w = a
    · subst hw; simp
    · simp [hw])

theorem tprodUpdateB_apply (z : ∀ v, B v) (a : S) (u : B a) :
    (tprodUpdateB z a u : ⨂[ℂ] w, V w) = tprod ℂ (fun v => ((update z a u v : B v) : V v)) := by
  simp only [tprodUpdateB, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    tprodUpdate_apply]
  congr 1
  funext w
  by_cases hw : w = a
  · subst hw; simp
  · simp [hw]

/-- **`dim Hom_L(B, ε) ≤ 1` for a finite product** (Theorem 6.2 of [MultOne] (5), "As `L` is compact,
`dim Hom_L(B, ε) = ∏_v dim Hom_{L_v}(B_v, ε_v) ≤ 1`"): if every `B_v` is finite-dimensional with
`dim Hom_{L_v}(B_v, ε_v) ≤ 1`, then `dim Hom_L(⨂ B_v, ε) ≤ 1`. Only the inequality is proved (not the
product formula). -/
theorem rank_homLB_prod_le_one [∀ v, FiniteDimensional ℂ (B v)]
    (hLB : ∀ v, Module.rank ℂ (homLB (ε v) (B v) (hBL v)) ≤ 1) :
    Module.rank ℂ (homLB (fun i : Σ v, ιL v => ε i.1 i.2) (prodB B) (prodB_stable hBL)) ≤ 1 := by
  have hloc : ∀ v, ∃ b0 : B v, ∀ b : B v, ∃ c : ℂ,
      b - c • b0 ∈ coinvSpan (fun i => (ρL v i).restrict (fun b hb => hBL v i b hb)) (ε v) :=
    fun v => exists_spanning_vector _ _ (hLB v)
  choose b0 hb0 using hloc
  refine rank_le_one_of_eval _ ⟨tprod ℂ (fun v => (b0 v : V v)), tprod_mem_prodB B b0⟩ ?_
  intro φ hφ hφ0
  have hall : ∀ m : ∀ v, B v, φ ⟨tprod ℂ (fun v => (m v : V v)), tprod_mem_prodB B m⟩ = 0 := by
    intro m
    choose c hc using fun v (b : B v) => hb0 v b
    refine mix_induction (fun z : ∀ v, B v => φ ⟨tprod ℂ (fun v => (z v : V v)), tprod_mem_prodB B z⟩ = 0)
      m (fun v => c v (m v) • b0 v) ?_ ?_
    · have : (⟨tprod ℂ (fun v => ((c v (m v) • b0 v : B v) : V v)), tprod_mem_prodB B _⟩ : prodB B) =
          (∏ v, c v (m v)) • ⟨tprod ℂ (fun v => (b0 v : V v)), tprod_mem_prodB B b0⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_smul]
        exact MultilinearMap.map_smul_univ (tprod ℂ) (fun v => c v (m v)) (fun v => (b0 v : V v))
      rw [this, map_smul, hφ0, smul_zero]
    · intro z a hza hz
      have hψ : φ ∘ₗ tprodUpdateB z a ∈
          charHom (fun i => (ρL a i).restrict (fun b hb => hBL a i b hb)) (ε a) := by
        intro i u
        have := hφ ⟨a, i⟩ (tprodUpdateB z a u)
        have e : (fun l => (ρLP ρL l).restrict (prodB_stable hBL l)) ⟨a, i⟩ (tprodUpdateB z a u) =
            tprodUpdateB z a ((ρL a i).restrict (fun b hb => hBL a i b hb) u) := by
          apply Subtype.ext
          simp only [LinearMap.coe_restrict_apply, ρLP, opAt_tprod, tprodUpdateB_apply]
          congr 1
          funext w
          by_cases hw : w = a
          · subst hw; simp
          · simp [hw]
        simpa [e] using this
      have hk := (mem_charHom_iff_le_ker _ _ _).mp hψ (hc a (m a))
      have hb : (φ ∘ₗ tprodUpdateB z a) (c a (m a) • b0 a) = 0 := by
        have : tprodUpdateB z a (c a (m a) • b0 a) = ⟨tprod ℂ (fun v => (z v : V v)), tprod_mem_prodB B z⟩ := by
          apply Subtype.ext
          rw [tprodUpdateB_apply]
          have hz' : update z a (c a (m a) • b0 a) = z := by rw [← hza]; exact update_eq_self a z
          rw [hz']
        simp only [LinearMap.comp_apply, this]
        exact hz
      have hm : φ (tprodUpdateB z a (m a)) = 0 := by
        have hk' : (φ ∘ₗ tprodUpdateB z a) (m a - c a (m a) • b0 a) = 0 := hk
        have := map_add (φ ∘ₗ tprodUpdateB z a) (m a - c a (m a) • b0 a) (c a (m a) • b0 a)
        rw [sub_add_cancel, hk', hb, add_zero] at this
        exact this
      have : tprodUpdateB z a (m a) = ⟨tprod ℂ (fun v => ((update z a (m a) v : B v) : V v)),
          tprod_mem_prodB B _⟩ := Subtype.ext (tprodUpdateB_apply z a (m a))
      rw [this] at hm
      exact hm
  have hspan : ∀ x, x ∈ Submodule.span ℂ {t | ∃ m : ∀ v, B v, tprod ℂ (fun v => (m v : V v)) = t} →
      ∀ h : x ∈ prodB B, φ ⟨x, h⟩ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨m, rfl⟩ := ht
      intro h
      exact hall m
    | zero => intro h; exact (show (⟨0, h⟩ : prodB B) = 0 from rfl) ▸ map_zero φ
    | add x y hx hy ihx ihy =>
      intro h
      have hx' : x ∈ prodB B := by rw [prodB_eq_span]; exact hx
      have hy' : y ∈ prodB B := by rw [prodB_eq_span]; exact hy
      have : (⟨x + y, h⟩ : prodB B) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [this, map_add, ihx hx', ihy hy', add_zero]
    | smul c x hx ihx =>
      intro h
      have hx' : x ∈ prodB B := by rw [prodB_eq_span]; exact hx
      have : (⟨c • x, h⟩ : prodB B) = c • ⟨x, hx'⟩ := rfl
      rw [this, map_smul, ihx hx', smul_zero]
  refine LinearMap.ext fun ⟨x, hx⟩ => ?_
  rw [LinearMap.zero_apply]
  exact hspan x (by rw [← prodB_eq_span]; exact hx) hx

end BottomProduct

section Globalization

variable {Vinfv : S → Type*} [∀ v, AddCommGroup (Vinfv v)] [∀ v, Module ℂ (Vinfv v)]
  [∀ v, TopologicalSpace (Vinfv v)] {Hv : S → Type*}
  (Gv : ∀ v, CWGlobalization (V v) (Vinfv v)) (σv : ∀ v, Hv v → Vinfv v →L[ℂ] Vinfv v) (ψv : ∀ v,
      Hv v → ℂ)
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} (σ : H → Vinf →L[ℂ] Vinf) (ψ : H → ℂ)
  (ρh : ∀ v, ιh v → Module.End ℂ (V v)) (ρL : ∀ v, ιL v → Module.End ℂ (V v))
  (dψ : ∀ v, ιh v → ℂ) (ε : ∀ v, ιL v → ℂ)

/-- **The globalization of a finite product** ((2) of [MultOne]:
"`V^∞ = ⨂̂_v V_v^∞` for finite products over places", taken as part of the datum), encoded: a
Casselman–Wallach globalization of every factor (`Gv`), a linear map `j : ⨂ V_v → V^∞`, and the
property `tensor`: for continuous functionals `Λ_v` on `V_v^∞` there is a continuous `Λ` on `V^∞`
with `Λ(⨂ x_v) = ∏ Λ_v(x_v)` (the universal property of the completed projective tensor product for
the continuous multilinear form `(w_v) ↦ ∏ Λ_v(w_v)`, part of its definition), restricted to `V`.
Encoding property, class `i-enc` (D-HCMultiplicityOne-04). The density of `V = ⨂ V_v` in `V^∞` and
the `H`-equivariance of the extension are steps
of the proof of Theorem A (5), not properties of the datum: they are the class (iii) binders
`hdense`, `hequiv` of `theoremA_five_algebraic`, `theoremA_five` (D-HCMultiplicityOne-11). The
differentiation step is the class (iii) binder `hdiff` (D-HCMultiplicityOne-01). -/
structure TensorGlobalization where
  /-- The map `V = ⨂ V_v → V^∞`. -/
  j : (⨂[ℂ] w, V w) →ₗ[ℂ] Vinf
  tensor : ∀ Λ : ∀ v, Vinfv v →L[ℂ] ℂ,
    ∃ Λ' : Vinf →L[ℂ] ℂ, ∀ x : ∀ v, V v, Λ' (j (tprod ℂ x)) = ∏ v, Λ v ((Gv v).j (x v))

variable {Gv σv ψv σ ψ ρh ρL dψ ε}

/-- **Theorem 6.2 of [MultOne] (5), algebraic part** (C1), (C2), (C4) and the bound for
`Hom_H(V^∞, ψ)`, for the product
of data satisfying the hypotheses of (1) at every place (graded filtration, `d_r(ε_v) = 0` for `r ≥ 1`,
`d_0(ε_v) ≤ 1`, `Fil_0 = B_v` finite-dimensional), with `B = ⨂ B_v`. Conclusions: `V = B + W_ψ(V)` (C1);
`dim Hom_L(B, ε) ≤ 1` and `dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B, ε)` (C2) with injective restriction to `B`;
`dim Hom_H(V^∞, ψ) ≤ 1` (C2); every non-zero element of `Hom_H(V^∞, ψ)` is non-zero on `B` (C4).
`T` encodes `V^∞ = ⨂̂ V_v^∞` (D-HCMultiplicityOne-04); `hd`, `hd0` per place stand
for the hypotheses of (1) per place. Trust: a* (no input; open gaps `hdense`
(D-HCMultiplicityOne-11), `hdiff` (D-HCMultiplicityOne-01), the numbers `hd`, `hd0`
(D-HCMultiplicityOne-03)). -/
theorem theoremA_five_algebraic {Sh : ∀ v, Set (ιh v)} {Fil : ∀ v, ℕ → Submodule ℂ (V v)}
    (hfil : ∀ v, GradedFiltration (ρh v) (ρL v) (Sh v) (Fil v))
    (hd : ∀ v r, r ≠ 0 → Module.rank ℂ (homGr (ρh v) (ρL v) (ε v) (Sh v) (Fil v) (hfil v).stable r) = 0)
    (hd0 : ∀ v, Module.rank ℂ (homGr (ρh v) (ρL v) (ε v) (Sh v) (Fil v) (hfil v).stable 0) ≤ 1)
    [hfd : ∀ v, FiniteDimensional ℂ (Fil v 0)]
    (T : TensorGlobalization Gv (Vinf := Vinf)) (hdense : DenseRange T.j)
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf T.j Λ ∈
      homHL (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL) (fun i : Σ v, ιL v => ε i.1 i.2)) :
    (prodB (fun v => Fil v 0) ⊔ Wpsi (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL)
        (fun i : Σ v, ιL v => ε i.1 i.2) = ⊤) ∧
      Module.rank ℂ (homLB (fun i : Σ v, ιL v => ε i.1 i.2) (prodB (fun v => Fil v 0))
        (prodB_stable (fun v i b hb => (hfil v).stable 0 i b hb))) ≤ 1 ∧
      Module.rank ℂ (homHL (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL)
        (fun i : Σ v, ιL v => ε i.1 i.2)) ≤ 1 ∧
      Function.Injective (resB (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (fun i : Σ v, ιL v => ε i.1 i.2)
        (prodB (fun v => Fil v 0)) (prodB_stable (fun v i b hb => (hfil v).stable 0 i b hb))) ∧
      Module.rank ℂ (homH σ ψ) ≤ 1 ∧
      (∀ Λ ∈ homH σ ψ, Λ ≠ 0 → ∃ b ∈ prodB (fun v => Fil v 0), Λ (T.j b) ≠ 0) := by
  let G : CWGlobalization (⨂[ℂ] w, V w) Vinf := ⟨T.j, hdense⟩
  have hBL : ∀ v i, ∀ b ∈ Fil v 0, ρL v i b ∈ Fil v 0 := fun v i b hb => (hfil v).stable 0 i b hb
  have hV : ∀ v, Fil v 0 ⊔ Wpsi (ρh v) (dψ v) (ρL v) (ε v) = ⊤ := fun v =>
    ((prop_core (dψ := dψ v) (hfil v) 0 (hd v) (hd0 v)).2.2.1 rfl).2.1.1
  have hLB : ∀ v, Module.rank ℂ (homLB (ε v) (Fil v 0) (hBL v)) ≤ 1 := fun v =>
    ((prop_core (dψ := dψ v) (hfil v) 0 (hd v) (hd0 v)).2.2.1 rfl).1.2
  have hVP := localglobal_sup (ρh := ρh) (ρL := ρL) (dψ := dψ) (ε := ε) (fun v => Fil v 0) hV
  have hLBP := rank_homLB_prod_le_one (B := fun v => Fil v 0) hBL hLB
  have : FiniteDimensional ℂ (prodB (fun v => Fil v 0)) := by
    unfold prodB; infer_instance
  have hfin : FiniteDimensional ℂ (homLB (fun i : Σ v, ιL v => ε i.1 i.2) (prodB (fun v => Fil v 0))
      (prodB_stable hBL)) := by unfold homLB; infer_instance
  have hLB1 : finrank ℂ (homLB (fun i : Σ v, ιL v => ε i.1 i.2) (prodB (fun v => Fil v 0))
      (prodB_stable hBL)) ≤ 1 := by
    rw [← Module.finrank_eq_rank] at hLBP
    exact_mod_cast hLBP
  exact ⟨hVP, hLBP, (rank_homHL_le_one hVP hLB1), resB_injective hVP,
    rank_homH_le_one hVP hLB1 G hdiff,
    fun Λ hΛ hΛ0 => homH_ne_zero_on_B hVP G hdiff hΛ hΛ0⟩

/-- **Theorem 6.2 of [MultOne] (5), (C3) and (C5)**: if in addition (An) holds at every place (non-zero
continuous
`Λ_v ∈ Hom_{H_v}(V_v^∞, ψ_v)`, with `V_v` dense in `V_v^∞` via `jv v`), then (An) holds for the product, with
`Λ(⨂ x_v) = ∏ Λ_v(x_v)`, and (C3), (C5) hold: `Hom_{𝔥,L}(V, ψ) = ℂ·Λ|_V`, every element is the restriction
of a continuous equivariant functional, and restriction `Hom_H(V^∞, ψ) → Hom_{𝔥,L}(V, ψ) → Hom_L(B, ε)` consists
of bijections of lines (both maps bijective, `Hom_{𝔥,L}(V, ψ)` and `Hom_L(B, ε)` of dimension `1`).
(An) at every place is `hAn` (class (i)); `T : TensorGlobalization` encodes
`V^∞ = ⨂̂ V_v^∞` and the factors (D-HCMultiplicityOne-04, -02). Trust: a* (no input; open gaps
`hdense`, `hequiv` (D-HCMultiplicityOne-11), `hdiff` (D-HCMultiplicityOne-01), the numbers `hd`,
`hd0` (D-HCMultiplicityOne-03)). -/
theorem theoremA_five {Sh : ∀ v, Set (ιh v)} {Fil : ∀ v, ℕ → Submodule ℂ (V v)}
    (hfil : ∀ v, GradedFiltration (ρh v) (ρL v) (Sh v) (Fil v))
    (hd : ∀ v r, r ≠ 0 → Module.rank ℂ (homGr (ρh v) (ρL v) (ε v) (Sh v) (Fil v) (hfil v).stable r) = 0)
    (hd0 : ∀ v, Module.rank ℂ (homGr (ρh v) (ρL v) (ε v) (Sh v) (Fil v) (hfil v).stable 0) ≤ 1)
    [hfd : ∀ v, FiniteDimensional ℂ (Fil v 0)]
    (T : TensorGlobalization Gv (Vinf := Vinf)) (hdense : DenseRange T.j)
    (hequiv : ∀ Λ : ∀ v, Vinfv v →L[ℂ] ℂ, (∀ v, Λ v ∈ homH (σv v) (ψv v)) → ∀ Λ' : Vinf →L[ℂ] ℂ,
      (∀ x : ∀ v, V v, Λ' (T.j (tprod ℂ x)) = ∏ v, Λ v ((Gv v).j (x v))) → Λ' ∈ homH σ ψ)
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf T.j Λ ∈
      homHL (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL) (fun i : Σ v, ιL v => ε i.1 i.2))
    {Λv : ∀ v, Vinfv v →L[ℂ] ℂ} (hAn : ∀ v, An (σv v) (ψv v) (Λv v)) :
    ∃ Λ ∈ homH σ ψ, Λ ≠ 0 ∧ (∀ x : ∀ v, V v, Λ (T.j (tprod ℂ x)) = ∏ v, Λv v ((Gv v).j (x v))) ∧
      homHL (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL) (fun i : Σ v, ιL v => ε i.1 i.2) =
        ℂ ∙ resInf T.j Λ ∧
      (∀ η ∈ homHL (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL) (fun i : Σ v, ιL v => ε i.1 i.2),
        ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf T.j (c • Λ)) ∧
      Function.Bijective (fun Λ' : homH σ ψ => (⟨resInf T.j Λ', hdiff _ Λ'.2⟩ : homHL (ρhP ρh)
        (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL) (fun i : Σ v, ιL v => ε i.1 i.2))) ∧
      Function.Bijective (resB (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2)
        (fun i : Σ v, ιL v => ε i.1 i.2) (prodB (fun v => Fil v 0))
        (prodB_stable (fun v i b hb => (hfil v).stable 0 i b hb))) ∧
      finrank ℂ (homHL (ρhP ρh) (fun i : Σ v, ιh v => dψ i.1 i.2) (ρLP ρL)
        (fun i : Σ v, ιL v => ε i.1 i.2)) = 1 ∧
      finrank ℂ (homLB (fun i : Σ v, ιL v => ε i.1 i.2) (prodB (fun v => Fil v 0))
        (prodB_stable (fun v i b hb => (hfil v).stable 0 i b hb))) = 1 ∧
      ∃ b ∈ prodB (fun v => Fil v 0), Λ (T.j b) ≠ 0 := by
  have hΛH : ∀ v, Λv v ∈ homH (σv v) (ψv v) := fun v => (hAn v).1
  have hΛ0 : ∀ v, Λv v ≠ 0 := fun v => (hAn v).2
  obtain ⟨Λ, hprod⟩ := T.tensor Λv
  have hΛ := hequiv Λv hΛH Λ hprod
  let G : CWGlobalization (⨂[ℂ] w, V w) Vinf := ⟨T.j, hdense⟩
  have hx : ∀ v, ∃ y : V v, Λv v ((Gv v).j y) ≠ 0 := fun v => by
    by_contra h
    push Not at h
    exact resInf_ne_zero (Gv v).dense (hΛ0 v) (LinearMap.ext fun y => by simpa using h y)
  choose x hx using hx
  have hne : Λ ≠ 0 := by
    intro h0
    have := hprod x
    rw [h0] at this
    simp only [zero_apply] at this
    exact (Finset.prod_ne_zero_iff.mpr fun v _ => hx v) this.symm
  obtain ⟨hVP, hLBP, -, -, -, -⟩ := theoremA_five_algebraic hfil hd hd0 T hdense hdiff
  have hBL : ∀ v i, ∀ b ∈ Fil v 0, ρL v i b ∈ Fil v 0 := fun v i b hb => (hfil v).stable 0 i b hb
  have : FiniteDimensional ℂ (prodB (fun v => Fil v 0)) := by
    unfold prodB; infer_instance
  have hfin : FiniteDimensional ℂ (homLB (fun i : Σ v, ιL v => ε i.1 i.2) (prodB (fun v => Fil v 0))
      (prodB_stable hBL)) := by unfold homLB; infer_instance
  have hLB1 : finrank ℂ (homLB (fun i : Σ v, ιL v => ε i.1 i.2) (prodB (fun v => Fil v 0))
      (prodB_stable hBL)) ≤ 1 := by
    rw [← Module.finrank_eq_rank] at hLBP
    exact_mod_cast hLBP
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9⟩ :=
    theoremA_algebraic_core (hB := prodB_stable hBL) hVP hLB1 G hdiff ⟨hΛ, hne⟩
  exact ⟨Λ, hΛ, hne, hprod, h3, h4, h5, h6, h7, h8, h9⟩

end Globalization

end Product

end AutomorphicPeriods.HCMultiplicityOne.TheoremA
