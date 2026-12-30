module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.BottomLayer
public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Hypotheses

/-!
# Theorem A, multiplicity one ⇒ continuity (Prop Proposition 3.1 of [MultOne])

Paper label: Proposition 3.1 of [MultOne]; first map of Corollary 3.2 of [MultOne].

Abstraction.
* `multone_abstract`: "continuous" is membership in an arbitrary subspace `C` of `Module.Dual ℂ V`. The only
  property of continuity used by Prop Proposition 3.1 of [MultOne] is that the continuous
  functionals form a subspace
  (closed under scalar multiples), so this is the statement in full generality.
* `multone`: the concrete form. `V^∞` is any topological space `Vinf` with a complex module
  structure, with `G : CWGlobalization V Vinf` ([IndFunct]'s structure: `G.j : V →ₗ Vinf` with dense range,
  an encoding property of the standing assumption of Section 3 of [MultOne],
  D-HCMultiplicityOne-02); "continuous for `V^∞`" means `= Λ' ∘ j` for a continuous linear
  `Λ' : Vinf →L ℂ`. `H` acts on `Vinf` by any family `σ : H → (Vinf →L Vinf)` (no group structure
  used), `Hom_H(V^∞, ψ)` is `homH σ ψ`. (An) is the pair `An σ ψ Λ` (statement `def`, class (i)).
  The step "differentiating the `H`-equivariance of `Λ` along one-parameter subgroups shows that
  `Λ|_V` is `(𝔥, L)`-equivariant" (proof of Proposition 3.1 of [MultOne]) is the binder `hdiff`, a
  formalization gap (class (iii), D-HCMultiplicityOne-01); smooth vectors and the derivative are not
  formalized.

Now `homH`, `resInf`, `resInf_apply`, `resInf_injective`, `resInf_ne_zero` are in
`InducedFunctionals/Datum.lean` ([IndFunct], (3) of [IndFunct]).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum
  Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Prop Proposition 3.1 of [MultOne], algebraic form.** If `dim Hom ≤ 1` and `Λ₀ ∈ Hom` is
non-zero and lies in the
subspace `C` (the continuous functionals), then `Hom = ℂ·Λ₀` and every element of `Hom` lies in `C`.
`dim ≤ 1` is `Module.rank ℂ Hom ≤ 1` (`finrank ≤ 1` would be vacuous for infinite dimension). -/
theorem multone_abstract {Hom C : Submodule ℂ (Module.Dual ℂ V)} (hdim : Module.rank ℂ Hom ≤ 1)
    {Λ₀ : Module.Dual ℂ V} (hΛHom : Λ₀ ∈ Hom) (hΛC : Λ₀ ∈ C) (hΛ0 : Λ₀ ≠ 0) :
    Hom = ℂ ∙ Λ₀ ∧ Hom ≤ C := by
  have hfin : FiniteDimensional ℂ Hom :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hdim Cardinal.one_lt_aleph0)
  have hle : ℂ ∙ Λ₀ ≤ Hom := (Submodule.span_singleton_le_iff_mem _ _).mpr hΛHom
  have hfr : finrank ℂ Hom ≤ 1 := by
    have := Module.finrank_eq_rank (R := ℂ) (M := Hom)
    exact_mod_cast (this ▸ hdim : (finrank ℂ Hom : Cardinal) ≤ 1)
  have heq : ℂ ∙ Λ₀ = Hom :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hΛ0]; exact hfr)
  refine ⟨heq.symm, ?_⟩
  rw [← heq]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hΛC

section Concrete

variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]

/-- **Prop Proposition 3.1 of [MultOne]** (Theorem 6.2 of [MultOne] (2), (C3), and the first map of
(C5)). Let `Hom = Hom_{𝔥,L}(V, ψ)` with `dim Hom ≤ 1` ((a), `hdim`), `V^∞` the Casselman–Wallach
globalization (`G`, standing assumption of Section 3 of [MultOne]; density an encoding
property, D-HCMultiplicityOne-02), and assume restriction maps `Hom_H(V^∞, ψ)` into `Hom` (`hdiff`,
the differentiation step of the printed proof; formalization gap D-HCMultiplicityOne-01). Given
(An), (b) (`hAn`, class (i)), a non-zero `Λ ∈ Hom_H(V^∞, ψ)`:
* `Hom = ℂ·Λ|_V`;
* every `η ∈ Hom` is `(c • Λ)|_V` for some `c`, with `c • Λ` continuous and `H`-equivariant (continuity and
  `H`-equivariant extension, (C3));
* restriction `Hom_H(V^∞, ψ) → Hom` is bijective (first isomorphism of (C5)).
Trust: a* (no input; open gap D-HCMultiplicityOne-01). -/
theorem multone {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}
    (G : CWGlobalization V Vinf) {Hom : Submodule ℂ (Module.Dual ℂ V)}
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ Hom) (hdim : Module.rank ℂ Hom ≤ 1)
    {Λ : Vinf →L[ℂ] ℂ} (hAn : An σ ψ Λ) :
    Hom = ℂ ∙ resInf G.j Λ ∧
      (∀ η ∈ Hom, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      Function.Bijective (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : Hom)) := by
  obtain ⟨hΛH, hΛ0⟩ := hAn
  obtain ⟨heq, -⟩ := multone_abstract (C := ⊤) hdim (hdiff Λ hΛH) Submodule.mem_top
    (resInf_ne_zero G.dense hΛ0)
  have hext : ∀ η ∈ Hom, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ) := by
    intro η hη
    rw [heq] at hη
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hη
    exact ⟨c, Submodule.smul_mem _ c hΛH, (map_smul _ c Λ).symm⟩
  refine ⟨heq, hext, ?_, ?_⟩
  · intro a b h
    exact Subtype.ext (resInf_injective G.dense (congrArg Subtype.val h))
  · rintro ⟨η, hη⟩
    obtain ⟨c, hc, rfl⟩ := hext η hη
    exact ⟨⟨c • Λ, hc⟩, rfl⟩

/-- The continuous elements of `Hom_{𝔥,L}(V, ψ)`: under the hypotheses of `multone` every element of
`Hom` is the restriction of a continuous functional, i.e. `Hom ≤ range (resInf G.j)` ((C3), "every
element is continuous for `V^∞`"). Trust: a* (D-HCMultiplicityOne-01). -/
theorem multone_le_range {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}
    (G : CWGlobalization V Vinf) {Hom : Submodule ℂ (Module.Dual ℂ V)}
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ Hom) (hdim : Module.rank ℂ Hom ≤ 1)
    {Λ : Vinf →L[ℂ] ℂ} (hAn : An σ ψ Λ) :
    Hom ≤ LinearMap.range (resInf G.j) :=
  (multone_abstract hdim (hdiff Λ hAn.1) (LinearMap.mem_range_self _ Λ)
    (resInf_ne_zero G.dense hAn.2)).2

end Concrete

end AutomorphicPeriods.HCMultiplicityOne.TheoremA
