module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.MultOne

/-!
# Theorem A, assembly of the algebraic core

Paper label: Corollary 3.2 of [MultOne]; Theorem 6.2 of [MultOne] (1)–(2), algebraic core.

Combines `BottomLayer.lean` (bottom-layer
generation ⇒ injectivity of restriction) and `MultOne.lean` (Prop Proposition 3.1 of [MultOne]). The
hypotheses of
Corollary 3.2 of [MultOne] — bottom-layer generation and `dim Hom_L(B, ε) ≤ 1`, which Theorem A
derives as (C1), (C0) from (R1), (G1)–(G7) — are the hypotheses `hV`, `hLB`; `V^∞` is
`G : CWGlobalization V Vinf` (encoding, D-HCMultiplicityOne-02), the differentiation step is the
binder `hdiff` (formalization gap D-HCMultiplicityOne-01), and (An) is the statement `def` `An`
(class (i)).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum
  Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {dψ : ιh → ℂ} {ρL : ιL → Module.End ℂ V} {ε : ιL → ℂ}
  {B : Submodule ℂ V} {hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B}
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}

/-- (C4) for `Hom_H(V^∞, ψ)`: under bottom-layer generation, density and the differentiation step, every
non-zero element of `Hom_H(V^∞, ψ)` is non-zero on `B` (Theorem 6.2 of [MultOne] (1), (C4)). Trust: a*
(no input; `G` encodes `V^∞` (D-HCMultiplicityOne-02); open gap
`hdiff` (D-HCMultiplicityOne-01)). -/
theorem homH_ne_zero_on_B (hV : B ⊔ Wpsi ρh dψ ρL ε = ⊤) (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε)
    {Λ : Vinf →L[ℂ] ℂ} (hΛH : Λ ∈ homH σ ψ) (hΛ0 : Λ ≠ 0) : ∃ b ∈ B, Λ (G.j b) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  exact resInf_ne_zero G.dense hΛ0 (eq_zero_of_restrict_eq_zero hV (hdiff Λ hΛH) fun b hb => by
      simpa using h b hb)

/-- **(C2) for `Hom_H(V^∞, ψ)`**: under bottom-layer generation, `dim Hom_L(B, ε) ≤ 1`, density and the
differentiation step, `dim Hom_H(V^∞, ψ) ≤ 1`: restriction embeds `Hom_H(V^∞, ψ)` into
`Hom_{𝔥,L}(V, ψ)` (the density argument of Lemma 4.1 of [MultOne] (iv)). Neither (An) nor (C5)
is used.
Trust: a* (no input; `G` encodes `V^∞` (D-HCMultiplicityOne-02); open gap `hdiff`
(D-HCMultiplicityOne-01)). -/
theorem rank_homH_le_one [FiniteDimensional ℂ B] (hV : B ⊔ Wpsi ρh dψ ρL ε = ⊤)
    (hLB : finrank ℂ (homLB ε B hB) ≤ 1) (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    Module.rank ℂ (homH σ ψ) ≤ 1 := by
  have := finiteDimensional_homHL (hB := hB) hV
  let f : homH σ ψ →ₗ[ℂ] homHL ρh dψ ρL ε := (resInf G.j).restrict hdiff
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (resInf_injective G.dense (congrArg Subtype.val h))
  have : FiniteDimensional ℂ (homH σ ψ) := Module.Finite.of_injective f hf
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (LinearMap.finrank_le_finrank_of_injective hf).trans ((finrank_homHL_le hV).trans hLB)

/-- **Corollary lines** (Corollary 3.2 of [MultOne]), with the algebraic core of Theorem A (1)–(2)
(Theorem 6.2 of [MultOne]). Assume `V = B + W_ψ(V)`, `B` finite-dimensional and `L`-stable (the bottom
layer of the datum) with `dim Hom_L(B, ε) ≤ 1`, `V` dense in `V^∞`, the differentiation step
`hdiff`, and (An) ((b) of Proposition 3.1 of [MultOne]): a non-zero `Λ ∈ Hom_H(V^∞, ψ)`. Then
* (C1)/(C4) restriction `Hom_{𝔥,L}(V, ψ) → Hom_L(B, ε)` is injective (this is the hypothesis `hV` in
  equivalent form, `sup_Wpsi_eq_top_of_injective`);
* (C2) `dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B, ε)`;
* (C3) `Hom_{𝔥,L}(V, ψ) = ℂ·Λ|_V`, and every element is `(c • Λ)|_V` with `c • Λ ∈ Hom_H(V^∞, ψ)` continuous;
* (C5) `Hom_H(V^∞, ψ) → Hom_{𝔥,L}(V, ψ) → Hom_L(B, ε)` are bijections of lines, and `Λ|_B ≠ 0`.
The last two items are the conclusion of Corollary 3.2 of [MultOne]. `hV`, `hLB` and
(An) (`hAn`, statement `def`) are the printed hypotheses of the corollary (class (i)); `hB`,
`[FiniteDimensional ℂ B]` are the bottom layer of the datum of Section 3 of [MultOne] (class
(i)); hypothesis (a) of Proposition 3.1 of [MultOne] is not needed (it is derived). In Theorem A,
`hV`, `hLB` are (C1), (C0), conclusions of (1); its principal declaration is
`Localization.theoremA_of_geometry`. Trust: a* (no input; `G` encodes `V^∞`
(D-HCMultiplicityOne-02); open gap `hdiff` (D-HCMultiplicityOne-01)). -/
theorem theoremA_algebraic_core [FiniteDimensional ℂ B] (hV : B ⊔ Wpsi ρh dψ ρL ε = ⊤)
    (hLB : finrank ℂ (homLB ε B hB) ≤ 1) (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε)
    {Λ : Vinf →L[ℂ] ℂ} (hAn : An σ ψ Λ) :
    Function.Injective (resB ρh dψ ε B hB) ∧
      finrank ℂ (homHL ρh dψ ρL ε) ≤ finrank ℂ (homLB ε B hB) ∧
      homHL ρh dψ ρL ε = ℂ ∙ resInf G.j Λ ∧
      (∀ η ∈ homHL ρh dψ ρL ε, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      Function.Bijective (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : homHL ρh dψ ρL ε)) ∧
      Function.Bijective (resB ρh dψ ε B hB) ∧
      finrank ℂ (homHL ρh dψ ρL ε) = 1 ∧ finrank ℂ (homLB ε B hB) = 1 ∧
      ∃ b ∈ B, Λ (G.j b) ≠ 0 := by
  obtain ⟨hΛH, hΛ0⟩ := hAn
  obtain ⟨h1, h2, h3⟩ := multone G hdiff (rank_homHL_le_one hV hLB) ⟨hΛH, hΛ0⟩
  have hne : homHL ρh dψ ρL ε ≠ ⊥ := by
    intro hbot
    have hm := hdiff Λ hΛH
    rw [hbot, Submodule.mem_bot] at hm
    exact resInf_ne_zero G.dense hΛ0 hm
  obtain ⟨hbij, hr1, hr2⟩ := resB_bijective_of_ne_bot hV hLB hne
  exact ⟨resB_injective hV, finrank_homHL_le hV, h1, h2, h3, hbij, hr1, hr2,
    homH_ne_zero_on_B hV G hdiff hΛH hΛ0⟩

end AutomorphicPeriods.HCMultiplicityOne.TheoremA
