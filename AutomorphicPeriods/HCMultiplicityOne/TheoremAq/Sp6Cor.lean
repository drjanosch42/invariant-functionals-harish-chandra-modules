module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremAq.Core
public import AutomorphicPeriods.HCMultiplicityOne.TheoremAq.Sp6

/-!
# Corollary 8.68 of [MultOne]

Paper label: Corollary 8.68 of [MultOne].

`n = 3`, `ξ ∈ {(1,1,-1), (1,-1,-1), (1,0,-1)}`, `π = A_𝔮(tξ)`, `ψ = |det|^s sgn(det)^e` (`e ∈ ℤ`, only its parity
matters), bottom layer of highest weight `k = bottomK t ξ`. Input: the bound of
Theorem 8.67 of [MultOne],
`d_0(ε) ≤ [k_1 ≡ k_2 ≡ k_3 ≡ e mod 2]` (hypothesis `hd0`, the output of Theorem A$_𝔮$ with the open orbit; its derivation
from `S_0` is `theoremSp`, `invDim_eq_parityInd`) and `d_r(ε) = 0`, `r ≥ 1`. Conclusions: (i) for `L_𝔮 ≅ U(2,1)`
(`ξ₁`, `ξ₂`): `Hom_{𝔥,L}(π, ψ) = 0 = Hom_H(π^∞, ψ)` for every `ψ`; (ii) for `U(1,1) × Sp_2(ℝ)` (`ξ₃`):
`dim Hom_{𝔥,L} ≤ [t odd][e even]`, `π = τ + W_ψ(π)`, the same bound for `Hom_H`, non-zero elements are non-zero on `τ`.
Existence (Proposition 8.72 of [MultOne], Sun 2019 Theorem 1.10) and
continuity
(Proposition 8.73 of [MultOne], Brylinski–Delorme Théorème 1, Sun 2019 Theorem 1.1) are named
hypotheses of the paper, not used here.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremAq

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum Module
  AutomorphicPeriods.HCMultiplicityOne.TheoremA

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {dψ : ιh → ℂ} {ρL : ιL → Module.End ℂ V} {ε : ιL → ℂ}
  {S : Set ιh} {Fil : ℕ → Submodule ℂ V}
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}

/-- **Corollary 8.68 of [MultOne] (i)**, `ξ ∈ {ξ₁, ξ₂}`: `Hom_{𝔥,L}(π, ψ) = 0` and
`Hom_H(π^∞, ψ) = 0`. Counterpart: `spsix_ii` ((ii)). Trust: d/c* (`hd0` is the bound of
Theorem 8.67 of [MultOne], `bottomK` and
`hfil` come from Lemma 8.62 of [MultOne]: untracked [d] entries of the row; `G` encodes
`V^∞` (D-HCMultiplicityOne-02); open gaps `hdiff` (D-HCMultiplicityOne-01), the numbers `hd`, `hd0`
(D-HCMultiplicityOne-03), `hfil` (D-HCMultiplicityOne-18)). -/
theorem spsix_i {hfil : GradedFiltration ρh ρL S Fil} (ξ : Wt) (hξ : ξ = ξ₁ ∨ ξ = ξ₂) (t e : ℤ)
    (hd : ∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) ≤
      (parityInd (coordsW (bottomK t ξ)) e : Cardinal))
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    homHL ρh dψ ρL ε = ⊥ ∧ homH σ ψ = ⊥ := by
  have hz : parityInd (coordsW (bottomK t ξ)) e = 0 := by
    rcases hξ with rfl | rfl
    · exact parity_ξ₁ t e
    · exact parity_ξ₂ t e
  exact (theoremSp_of_parity (hfil := hfil) (dψ := dψ) (σ := σ) (ψ := ψ) hd _ e hd0 G
      hdiff).2.2.2.2.2.1 hz

/-- **Corollary 8.68 of [MultOne] (ii)**, `ξ = ξ₃`: `π = τ + W_ψ(π)`,
`dim Hom_{𝔥,L} ≤ [t odd][e even]`, the same bound for
`Hom_H`, and non-zero elements of either space are non-zero on `τ` (for `Hom_{𝔥,L}`: restriction to `τ` is
injective; for `Hom_H`: `hC4`). Trust: a* (no input; `G` encodes `V^∞`
(D-HCMultiplicityOne-02); open gaps `hdiff` (D-HCMultiplicityOne-01), the numbers `hd`, `hd0`
(D-HCMultiplicityOne-03)). -/
theorem spsix_ii {hfil : GradedFiltration ρh ρL S Fil} (t e : ℤ)
    (hd : ∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) ≤
      (parityInd (coordsW (bottomK t ξ₃)) e : Cardinal))
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧
      Module.rank ℂ (homHL ρh dψ ρL ε) ≤ ((iverson (Odd t) * iverson (Even e) : ℕ) : Cardinal) ∧
      Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
      (iverson (Odd t) * iverson (Even e) = 0 → homH σ ψ = ⊥) ∧
      Module.rank ℂ (homH σ ψ) ≤ 1 ∧
      (∀ Λ ∈ homH σ ψ, Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) := by
  obtain ⟨hV, hC2, hLB, hinj, hH, hz, hC4⟩ :=
    theoremSp_of_parity (hfil := hfil) (dψ := dψ) (σ := σ) (ψ := ψ) hd _ e hd0 G hdiff
  rw [parity_ξ₃] at hLB hz
  exact ⟨hV, hC2.trans hLB, hinj, fun h => (hz h).2, hH, hC4⟩

end AutomorphicPeriods.HCMultiplicityOne.TheoremAq
