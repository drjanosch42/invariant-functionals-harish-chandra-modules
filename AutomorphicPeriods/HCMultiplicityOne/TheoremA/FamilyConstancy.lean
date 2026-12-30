module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Core
public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Family
public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Hypotheses

/-!
# Theorem 6.2 of [MultOne] (4)

Paper label: Theorem 6.2 of [MultOne] (4), which applies
Lemma 3.3 of [MultOne] (Lean: `lemma_family`) under the hypotheses of (1).

Statement in the paper. Assume the hypotheses of (1) and let `(ψ_s, Λ_s)_{s ∈ ℂ}` and `b₀` be as in
(An′): `ψ_s|_L = ε` for all `s`, `0 ≠ Λ_s ∈ Hom_H(V^∞, ψ_s)`, `s ↦ Λ_s(b₀)` a
polynomial, `b₀ ∈ B` with `λ(b₀) ≠ 0` for some `λ ∈ Hom_L(B, ε)`. Then `Λ_s(b₀)` is independent of `s` and
non-zero.

Abstraction. As in `TheoremA/Core.lean`: the hypotheses of (1) enter through the numbers `d_r(ε)`
(`hd`, `hd0`), which depend
on `ε`, `ρL`, `S`, `Fil`, `ρh` but not on `dψ`; so one pair `(hd, hd0)` serves every `ψ_s`, which is the
paper's "(1) holds for every `ψ_s`" (`ψ_s|_L = ε`). The family of characters of `(𝔥, L)` is `dψ s` with
the common `ε`; the family of characters of `H` is `ψ s`. Hypotheses as in `TheoremA/MultOne.lean`
and `TheoremA/Family.lean`: the globalization `G`, the differentiation step `hdiff` (for every `s`).
(An′) is the statement `def`
`AnFamily` (class (i), key (An$'$) in Section 5.6 of [MultOne]), including its polynomiality clause.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum Module Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {dψ : ℂ → ιh → ℂ} {ρL : ιL → Module.End ℂ V}
  {ε : ιL → ℂ} {S : Set ιh} {Fil : ℕ → Submodule ℂ V}
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : ℂ → H → ℂ}

/-- **Theorem 6.2 of [MultOne] (4)**. Under the hypotheses of (1) for every character of the family,
here their
consequence `d_r(ε) = 0` for `r ≥ 1`, `d_0(ε) ≤ 1` (`hd`, `hd0`; the printed (R1), (G1)–(G7) are not
expressible on the datum, formalization gap D-HCMultiplicityOne-03), with `V^∞` the
Casselman–Wallach globalization (`G`, D-HCMultiplicityOne-02), the differentiation step (`hdiff`,
gap D-HCMultiplicityOne-01), and `(ψ_s, Λ_s)`, `b₀` as in (An′) (`hAn'`, class (i)): `Λ_s(b₀)` does
not depend on `s` and is non-zero. Trust: a* (no input; open gaps
D-HCMultiplicityOne-01, -03). -/
theorem theoremA_four (hfil : GradedFiltration ρh ρL S Fil)
    (hd : ∀ r, r ≠ 0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) ≤ 1)
    (G : CWGlobalization V Vinf)
    (hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf G.j Λ ∈ homHL ρh (dψ s) ρL ε)
    {Λ : ℂ → Vinf →L[ℂ] ℂ} {b₀ : Fil 0} (hAn' : AnFamily G σ ψ Λ ε (Fil 0) (hfil.stable 0) b₀) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, Λ s (G.j b₀) = c := by
  obtain ⟨hΛH, hΛ0, ⟨p, hp⟩, φ, hφL, hφ⟩ := hAn'
  have hV : ∀ s, Fil 0 ⊔ Wpsi ρh (dψ s) ρL ε = ⊤ := fun s =>
    ((prop_core (dψ := dψ s) hfil 0 hd hd0).2.2.1 rfl).2.1.1
  have hLB : Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ 1 :=
    (((prop_core (dψ := dψ 0) hfil 0 hd hd0).2.2.1 rfl).1).2
  exact (lemma_family (hB := hfil.stable 0) (ρh := ρh) (dψ := dψ) (ρL := ρL) (ε := ε) G hdiff hΛH
      hΛ0
    hV hLB hφL hφ).2 p hp

end AutomorphicPeriods.HCMultiplicityOne.TheoremA
