module

public import AutomorphicPeriods.InducedFunctionals.Route2.Cosets
public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Assembly

/-!
# Lemma 3.3 of [MultOne]

Source: Lemma 3.3 of [MultOne] and its proof, which uses the proof of
Proposition 3.1 of [MultOne] and the injectivity of restriction under bottom-layer generation
((1) of [MultOne]).

Abstraction: that of `TheoremA/MultOne.lean` (`homHL`, `homLB`, `resB`, `Wpsi`, `homH`, `resInf`, in
`InducedFunctionals/Datum.lean`),
with a family of characters `(dψ s, ε)` of `(𝔥, L)` with `ε` independent of `s` (`ψ_s|_L = ε`) and a family
of characters `ψ s` of `H` on `V^∞`. `dim Hom_L(B, ε) ≤ 1` is stated with `Module.rank` (no finiteness
hypothesis on `B` is needed). The differentiation step is the binder `hdiff` (as in
`TheoremA/MultOne.lean`;
formalization gap D-HCMultiplicityOne-01), `V^∞` is given by `G : CWGlobalization V Vinf` (encoding,
D-HCMultiplicityOne-02).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum Module Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {dψ : ℂ → ιh → ℂ} {ρL : ιL → Module.End ℂ V}
  {ε : ιL → ℂ} {B : Submodule ℂ V} {hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B}
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : ℂ → H → ℂ}

/-- In a space of functionals of dimension `≤ 1`, a non-zero element does not vanish where another
element does not vanish. -/
theorem apply_ne_zero_of_rank_le_one {M : Type*} [AddCommGroup M] [Module ℂ M]
    {W : Submodule ℂ (Module.Dual ℂ M)} (hW : Module.rank ℂ W ≤ 1) {φ θ : Module.Dual ℂ M}
    (hφ : φ ∈ W) (hθ : θ ∈ W) (hθ0 : θ ≠ 0) {b : M} (hφb : φ b ≠ 0) : θ b ≠ 0 := by
  obtain ⟨φ₀, -, hle⟩ := (rank_submodule_le_one_iff W).1 hW
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 (hle hφ)
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 (hle hθ)
  have hy : y ≠ 0 := fun h => hθ0 (by rw [h, zero_smul])
  simp only [LinearMap.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hφb ⊢
  exact ⟨hy, hφb.2⟩

/-- **Lemma 3.3 of [MultOne]**. Let `(ψ_s)` be a family of characters
with `ψ_s|_L = ε` for all `s` (built into `homHL ρh (dψ s) ρL ε`), and `0 ≠ Λ_s ∈ Hom_H(V^∞, ψ_s)` for every
`s`. Assume `V = B + W_{ψ_s}(V)` for every `s` (`hV`) and `dim Hom_L(B, ε) ≤ 1` (`hLB`), and let `b₀ ∈ B`
with `φ(b₀) ≠ 0` for some `φ ∈ Hom_L(B, ε)` (`hφ`). Then `Λ_s(b₀) ≠ 0` for every `s ∈ ℂ`; if
`s ↦ Λ_s(b₀)` is a polynomial, it is a non-zero constant. The printed hypotheses
of Lemma 3.3 of [MultOne] are the binders (class (i)); `G` encodes `V^∞`
(D-HCMultiplicityOne-02); `hdiff`
is the differentiation step (gap D-HCMultiplicityOne-01). Trust: a* (no input; open
gap D-HCMultiplicityOne-01). -/
theorem lemma_family (G : CWGlobalization V Vinf)
    (hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf G.j Λ ∈ homHL ρh (dψ s) ρL ε)
    {Λ : ℂ → Vinf →L[ℂ] ℂ} (hΛH : ∀ s, Λ s ∈ homH σ (ψ s)) (hΛ0 : ∀ s, Λ s ≠ 0)
    (hV : ∀ s, B ⊔ Wpsi ρh (dψ s) ρL ε = ⊤) (hLB : Module.rank ℂ (homLB ε B hB) ≤ 1)
    {b₀ : B} {φ : Module.Dual ℂ B} (hφL : φ ∈ homLB ε B hB) (hφ : φ b₀ ≠ 0) :
    (∀ s, Λ s (G.j b₀) ≠ 0) ∧
      ∀ p : ℂ[X], (∀ s, Λ s (G.j b₀) = p.eval s) → ∃ c : ℂ, c ≠ 0 ∧ ∀ s, Λ s (G.j b₀) = c := by
  have hne : ∀ s, Λ s (G.j b₀) ≠ 0 := by
    intro s
    -- `Λ_s|_V ∈ Hom_{𝔥,L}(V, ψ_s)` and `Λ_s|_V ≠ 0` (density)
    set θ : homHL ρh (dψ s) ρL ε := ⟨resInf G.j (Λ s), hdiff s _ (hΛH s)⟩
    -- `Λ_s|_B ≠ 0` by bottom-layer generation
    have hθB : (resB ρh (dψ s) ε B hB θ : Module.Dual ℂ B) ≠ 0 := by
      intro h0
      have : θ = 0 := resB_injective (hV s) (Subtype.ext (by simpa using h0))
      exact resInf_ne_zero G.dense (hΛ0 s) (congrArg Subtype.val this)
    have := apply_ne_zero_of_rank_le_one hLB hφL (resB ρh (dψ s) ε B hB θ).2 hθB hφ
    simpa [θ] using this
  refine ⟨hne, fun p hp => ?_⟩
  obtain ⟨c, hc, hpc⟩ := exists_const_of_forall_eval_ne_zero (p := p) fun s => (hp s) ▸ hne s
  exact ⟨c, hc, fun s => (hp s).trans (hpc s)⟩

end AutomorphicPeriods.HCMultiplicityOne.TheoremA
