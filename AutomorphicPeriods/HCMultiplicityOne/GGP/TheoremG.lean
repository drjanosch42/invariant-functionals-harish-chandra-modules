module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Core
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Words
public import AutomorphicPeriods.HCMultiplicityOne.Deferred.Localization
public import AutomorphicPeriods.HCMultiplicityOne.Deferred.GGP

/-!
# Theorem G and Theorem O, assembly

Paper labels: Theorem 7.11 of [MultOne], Proposition 7.10 of [MultOne], Proposition 8.41 of [MultOne],
Theorem 7.8 of [MultOne],
Proposition 8.80 of [MultOne], Theorem 8.81 of [MultOne], Remark 8.82 of [MultOne].

Honest meaning. The proof of Theorem G in the paper is the assembly
(`Proposition ggpinput` ⇒ `(R1), (G1)–(G7)`, hence the numbers `d_r(1) = δ_{r,d₀}` of the Koszul homology;
`Proposition Anunitary` ⇒ `(An)`; `Theorem A (3)`). Here:
* the numbers `d_r(1) = δ_{r,d₀}` are the `Deferred` input `Deferred.GGPInputNumbers` (the
  conclusion of `Proposition ggpinput`, proved on paper by localization, not formalized;
  T-HCMultiplicityOne-01; derived from the geometry in `Localization.ggpNumbers_of_geometry`);
* `(An)` is the `Deferred` input `Deferred.AnUnitary` (trust d; effective d/c*: GGP 2012, §2, and Wallach 1992, Chapter 11,
  are `c`; the `*` is D-HCMultiplicityOne-30): a non-zero `H`-invariant continuous
  functional on `V^∞`; on paper it is `Proposition Anunitary`, from He, Invent. Math. 209 (2017),
  Theorem 1.1, p. 840 (published), the dictionary `Lemma hedictionary`
  (formalized: `HCOrder.hedictionary`; He's parameters compared with the journal version, pp. 838,
  854–855, 873), and the Cauchy–Schwarz argument of Proposition 7.10 of [MultOne] (not formalized: Hilbert
  completions and the projective tensor product are not modelled);
* `V^∞` is `G : CWGlobalization V Vinf` (encoding, D-HCMultiplicityOne-02), the differentiation step
  the binder `hdiff` (gap D-HCMultiplicityOne-01), as in `TheoremA/MultOne.lean` and
  `TheoremA/Core.lean`;
* the graded filtration is the data `GradedFiltration` of `TheoremA/Core.lean`; `B = Fil 0`
  finite-dimensional.
The conclusions (1)–(5) of Theorem G are then proved, with `ψ` trivial (`dψ = 0`, `ε = 1`).
For Theorem O (`d₀ = 0`, with (An) the printed hypothesis of (3), (4), `AnOGGP σ ψ`), see
`theoremO`. -/

@[expose] public section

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

/-- **Theorem G (Theorem 7.11 of [MultOne])**, algebraic and analytic assembly. Let `V = π ⊗ σ` carry a
graded filtration
with `Fil 0 = B = τ_π ⊗ τ_σ`, `d_r(1) = δ_{r,d₀}`, density, the differentiation step, and (An). Then:
(1) `dim Hom_{𝔥,L}(V, 1) = dim Hom_H(V^∞, 1) = 1`;
(2) every `(𝔥,L)`-invariant functional is the restriction of a unique continuous `H`-invariant functional;
(3) `V = Fil_{d₀} + W_1(V)`, and every invariant functional vanishes on `Fil_{d₀-1}`;
(4) `d₀ = 0 ↔ Hom_L(B, 1) ≠ 0`; then every non-zero invariant functional is non-zero on `B`,
`V = B + W_1(V)`, and the restriction maps are isomorphisms of lines;
(5) if `d₀ > 0`, every invariant functional vanishes on `B` and `V ≠ B + W_1(V)`.
Inputs: `hn`, the `Deferred` wrapper `GGPInputNumbers`
(Proposition 8.41 of [MultOne],
T-HCMultiplicityOne-01), and `hAn`, the `Deferred` wrapper `AnUnitary` (Proposition 7.10 of [MultOne]).
Trust: d/c* (`G` encodes `V^∞` (D-HCMultiplicityOne-02); open gaps `hdiff` (D-HCMultiplicityOne-01),
`hfil` (D-HCMultiplicityOne-18); `GGPInputNumbers` d/c*, its use leaves `S` free, Q2,
D-HCMultiplicityOne-05). -/
theorem theoremG {hfil : GradedFiltration ρh ρL S Fil} {d₀ : ℕ} (hn : Deferred.GGPInputNumbers ρh
    ρL S Fil hfil d₀)
    (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)),
      resInf G.j Λ ∈ homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)))
    (hAn : Deferred.AnUnitary σ) :
    -- (1)
    (Module.rank ℂ (homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ))) = 1 ∧
      Module.rank ℂ (homH σ (fun _ : H => (1 : ℂ))) = 1) ∧
    -- (2)
    ((∀ η ∈ homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)),
        ∃ Λ' ∈ homH σ (fun _ : H => (1 : ℂ)), resInf G.j Λ' = η) ∧
      ∀ Λ₁ ∈ homH σ (fun _ : H => (1 : ℂ)), ∀ Λ₂ ∈ homH σ (fun _ : H => (1 : ℂ)),
        resInf G.j Λ₁ = resInf G.j Λ₂ → Λ₁ = Λ₂) ∧
    -- (3)
    (Fil d₀ ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) = ⊤ ∧
      ∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), prevFil Fil d₀ ≤ LinearMap.ker (resInf G.j Λ)) ∧
    -- (4)
    (d₀ = 0 ↔ homLB (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0) ≠ ⊥) ∧
    (d₀ = 0 →
      (∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) ∧
      Fil 0 ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) = ⊤ ∧
      Function.Bijective (fun Λ' : homH σ (fun _ : H => (1 : ℂ)) =>
        (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ :
          homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)))) ∧
      Function.Bijective (resB ρh (fun _ : ιh => (0 : ℂ)) (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0))) ∧
    -- (5)
    (0 < d₀ →
      homLB (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0) = ⊥ ∧
      (∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), ∀ b ∈ Fil 0, Λ (G.j b) = 0) ∧
      Fil 0 ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) ≠ ⊤) := by
  obtain ⟨Λ, hΛH, hΛ0⟩ := hAn
  have hd := hn.off
  have hd0 : Module.rank ℂ (homGr ρh ρL (fun _ : ιL => (1 : ℂ)) S Fil hfil.stable d₀) ≤ 1 := hn.at_d₀.le
  obtain ⟨hrk, ⟨hV, hvan⟩, -, -⟩ := prop_core (dψ := fun _ : ιh => (0 : ℂ)) hfil d₀ hd hd0
  obtain ⟨hrkH, -, -⟩ := prop_core_homH (dψ := fun _ : ιh => (0 : ℂ)) (σ := σ)
    (ψ := fun _ : H => (1 : ℂ)) hfil d₀ hd hd0 G hdiff
  have hne : homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) ≠ ⊥ := by
    intro hbot
    have hm := hdiff Λ hΛH
    rw [hbot, Submodule.mem_bot] at hm
    exact resInf_ne_zero G.dense hΛ0 hm
  have hrk1 : Module.rank ℂ (homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ))) = 1 := by
    refine le_antisymm hrk ?_
    rw [Cardinal.one_le_iff_pos, rank_pos_iff_exists_ne_zero]
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
    exact ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩
  have hrkH1 : Module.rank ℂ (homH σ (fun _ : H => (1 : ℂ))) = 1 := by
    refine le_antisymm hrkH ?_
    rw [Cardinal.one_le_iff_pos]
    have : Nontrivial (homH σ (fun _ : H => (1 : ℂ))) :=
      ⟨⟨⟨Λ, hΛH⟩, 0, fun h => hΛ0 (congrArg Subtype.val h)⟩⟩
    exact rank_pos (R := ℂ) (M := homH σ (fun _ : H => (1 : ℂ)))
  obtain ⟨hm1, hm2, hm3⟩ := multone G hdiff hrk ⟨hΛH, hΛ0⟩
  have hext : ∀ η ∈ homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)),
      ∃ Λ' ∈ homH σ (fun _ : H => (1 : ℂ)), resInf G.j Λ' = η := by
    intro η hη
    obtain ⟨c, hc, he⟩ := hm2 η hη
    exact ⟨c • Λ, hc, he.symm⟩
  have hhom : (d₀ = 0 → ∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) ∧
      (0 < d₀ → ∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), ∀ b ∈ Fil 0, Λ (G.j b) = 0) := by
    obtain ⟨-, h2, h3⟩ := prop_core_homH (dψ := fun _ : ιh => (0 : ℂ)) (σ := σ)
      (ψ := fun _ : H => (1 : ℂ)) hfil d₀ hd hd0 G hdiff
    exact ⟨h2, h3⟩
  refine ⟨⟨hrk1, hrkH1⟩, ⟨hext, fun Λ₁ _ Λ₂ _ h => resInf_injective G.dense h⟩,
    ⟨hV, fun Λ' hΛ' => hvan _ (hdiff Λ' hΛ')⟩,
    d0_eq_zero_iff (dψ := fun _ : ιh => (0 : ℂ)) hfil hd hd0 hne, ?_, ?_⟩
  · intro h0
    subst h0
    obtain ⟨-, -, -, -, hb1, hb2, -, -, -⟩ := theoremA_of_graded_zero (dψ := fun _ : ιh => (0 : ℂ))
      (σ := σ) (ψ := fun _ : H => (1 : ℂ)) hfil hd hd0 G hdiff ⟨hΛH, hΛ0⟩
    exact ⟨hhom.1 rfl, hV, hb1, hb2⟩
  · intro hpos
    obtain ⟨-, -, -, hLB0, -, hnt⟩ := theoremA_of_graded_pos (dψ := fun _ : ιh => (0 : ℂ))
      (σ := σ) (ψ := fun _ : H => (1 : ℂ)) hfil d₀ hpos hd hd0 G hdiff ⟨hΛH, hΛ0⟩
    exact ⟨hLB0, hhom.2 hpos, hnt⟩


/-- **Theorem G with the Harish-Chandra order**: `theoremG` for the `d₀` *defined* by equation
(9) of [MultOne]
from a GGP order with `+`-interlacing (`hd : (d₀ : ℚ) = o.d0`). The order enters only through `hd`, which also
gives `d₀ = Σ_b |⌊μ'⁻_{π,b} - μ'⁻_{σ*,b}⌋|` (`HCOrder.d0_natCast`); the numbers
`Deferred.GGPInputNumbers … d₀` remain the input standing for Proposition 8.41 of [MultOne].
Trust: d/c* (as `theoremG`). -/
theorem theoremG_of_order {p q : ℕ} (o : HCOrder p q) (hg : o.IsGGP) (hi : o.PlusInterlacing)
    {hfil : GradedFiltration ρh ρL S Fil} {d₀ : ℕ} (hd : (d₀ : ℚ) = o.d0)
    (hn : Deferred.GGPInputNumbers ρh ρL S Fil hfil d₀) (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)),
      resInf G.j Λ ∈ homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)))
    (hAn : Deferred.AnUnitary σ) :
    d₀ = ∑ b ∈ Finset.range q, (⌊o.muPi b - o.muSig b⌋).natAbs ∧
    -- (1)
    (Module.rank ℂ (homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ))) = 1 ∧
      Module.rank ℂ (homH σ (fun _ : H => (1 : ℂ))) = 1) ∧
    -- (2)
    ((∀ η ∈ homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)),
        ∃ Λ' ∈ homH σ (fun _ : H => (1 : ℂ)), resInf G.j Λ' = η) ∧
      ∀ Λ₁ ∈ homH σ (fun _ : H => (1 : ℂ)), ∀ Λ₂ ∈ homH σ (fun _ : H => (1 : ℂ)),
        resInf G.j Λ₁ = resInf G.j Λ₂ → Λ₁ = Λ₂) ∧
    -- (3)
    (Fil d₀ ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) = ⊤ ∧
      ∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), prevFil Fil d₀ ≤ LinearMap.ker (resInf G.j Λ)) ∧
    -- (4)
    (d₀ = 0 ↔ homLB (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0) ≠ ⊥) ∧
    (d₀ = 0 →
      (∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) ∧
      Fil 0 ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) = ⊤ ∧
      Function.Bijective (fun Λ' : homH σ (fun _ : H => (1 : ℂ)) =>
        (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ :
          homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)))) ∧
      Function.Bijective (resB ρh (fun _ : ιh => (0 : ℂ)) (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0))) ∧
    -- (5)
    (0 < d₀ →
      homLB (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0) = ⊥ ∧
      (∀ Λ ∈ homH σ (fun _ : H => (1 : ℂ)), ∀ b ∈ Fil 0, Λ (G.j b) = 0) ∧
      Fil 0 ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) ≠ ⊤) := by
  refine ⟨?_, theoremG hn G hdiff hAn⟩
  have h := HCOrder.d0_natCast o hg hi
  rw [← hd] at h
  exact_mod_cast h

-- binder kept: printed hypothesis
set_option linter.unusedSectionVars false in
/-- **Corollary 8.42 of [MultOne]**: for a GGP order with `+`-interlacing and `d₀ = d₀(𝔒)`
(equation `ggpdzero`),
`d₀ = Σ_b |μ'⁻_{π,b} - μ'⁻_{σ*,b}|`, and `d₀ = 0` iff `μ'⁻_π = μ'⁻_{σ*}` iff `Hom_L(τ_π ⊗ τ_σ, ℂ) ≠ 0`.
The first two equivalences are `HCOrder.d0_eq_sum_abs`, `HCOrder.d0_eq_zero_iff`; the last follows,
as in the paper, from the numbers `d_r(1) = δ_{r,d₀}` of Proposition ggpinput and
`d_0(1) = dim Hom_L(B,1)` (`homGr_zero`).
Trust: d/c* (input `hn`, the `Deferred` wrapper `GGPInputNumbers`, T-HCMultiplicityOne-01, row value
d/c*; its use leaves `ρh`, `ρL`, `S`, `Fil`, `d₀` free, Q2, D-HCMultiplicityOne-05; open gaps `hfil`
(D-HCMultiplicityOne-18) and the fields of `HCOrder` (D-HCMultiplicityOne-32)). -/
theorem cor_ggpdzero {p q : ℕ} (o : HCOrder p q) (hg : o.IsGGP) (hi : o.PlusInterlacing)
    {hfil : GradedFiltration ρh ρL S Fil} {d₀ : ℕ} (hd : o.d0 = d₀)
    (hn : Deferred.GGPInputNumbers ρh ρL S Fil hfil d₀) :
    (o.d0 = ∑ b ∈ Finset.range q, |o.muPi b - o.muSig b|) ∧
    (d₀ = 0 ↔ ∀ b < q, o.muPi b = o.muSig b) ∧
    (d₀ = 0 ↔ homLB (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0) ≠ ⊥) := by
  have h0 := homGr_zero (ε := fun _ : ιL => (1 : ℂ)) hfil
  refine ⟨HCOrder.d0_eq_sum_abs o hg hi, ?_, ?_⟩
  · rw [← HCOrder.d0_eq_zero_iff o hg hi, hd]
    simp
  · constructor
    · rintro rfl hbot
      have h1 := hn.at_d₀
      rw [h0, hbot] at h1
      simp at h1
    · intro hne
      by_contra hd0
      have h1 := hn.off 0 (Ne.symm hd0)
      rw [h0, Submodule.rank_eq_zero] at h1
      exact hne h1

end Assembly

section TheoremO

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {ρL : ιL → Module.End ℂ V}
  {S : Set ιh} {Fil : ℕ → Submodule ℂ V}
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}

variable [FiniteDimensional ℂ (Fil 0)] {dψ : ιh → ℂ} {ε : ιL → ℂ}

omit [FiniteDimensional ℂ (Fil 0)] in
/-- The hypothesis (An) of Theorem O, as displayed in (An) in Section 8.8 of [MultOne]: there is
a non-zero continuous `H`-equivariant
functional `Λ : π^∞ ⊗̂ σ^∞ → ℂ_ψ`. It is the (An) of Section 5.6 of [MultOne] for this datum
(`TheoremA.An`), existentially quantified. Statement `def` of a named condition (class (i)); trust
`-`. -/
def AnOGGP (σ : H → Vinf →L[ℂ] Vinf) (ψ : H → ℂ) : Prop :=
  ∃ Λ : Vinf →L[ℂ] ℂ, An σ ψ Λ

omit [FiniteDimensional ℂ (Fil 0)] in
/-- **Theorem O (2) (Theorem 8.81 of [MultOne])**, without (An): with `d_r(ε) = δ_{r,0}`,
`V = B + W_ψ(V)`,
`dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B, ε) = 1` and restriction to `B` is injective. As on paper, this does not
use the preprints of Luo and Chen–Luo; (An) enters only in `theoremO` (existence in (3), (4)).
`hd`, `hd0` stand for Theorem O (1) at `i = 0` with (R3) (formalization gap
D-HCMultiplicityOne-03). Trust: a* (no input; open gap D-HCMultiplicityOne-03). -/
theorem theoremO_two {hfil : GradedFiltration ρh ρL S Fil}
    (hd : ∀ r, r ≠ 0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) = 1) :
    Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧
    Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
    Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) = 1 ∧
    Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) := by
  obtain ⟨-, -, h3, -⟩ := prop_core (dψ := dψ) hfil 0 hd hd0.le
  obtain ⟨-, ⟨hV, hinj⟩, hle, -⟩ := h3 rfl
  exact ⟨hV, hle, homGr_zero (ε := ε) hfil ▸ hd0, hinj⟩

/-- **Theorem O (Theorem 8.81 of [MultOne]) (2)–(4)**, assembly (conjuncts depending on (An): all but
`V = B + W_ψ`, the `finrank` bound, and injectivity,
which are `theoremO_two`). With `d_r(ε) = δ_{r,0}` (Theorem O (1) at `i = 0` with (R3), for
the character `ε`), density, the differentiation step and (An): `V = B + W_ψ(V)`,
`dim Hom_{𝔥,L}(V, ψ) ≤ 1 = dim Hom_L(B, ε)`, restriction to `B` is injective; `dim Hom_H(V^∞, ψ) = 1`,
`Hom_{𝔥,L}(V, ψ) = ℂ·Λ|_V` with every element continuous; the restriction maps are isomorphisms of lines and
`Λ|_B ≠ 0`. (1) is not formalized beyond the numbers. (An) is `hAn : AnOGGP σ ψ`
(the display of class (i), "if (An) holds"; on paper it follows from the
preprints of Luo and Chen–Luo, Proposition 8.80 of [MultOne], not an input here). Trust: d/c* (`hd`, `hd0`
carry Theorem O (1) through Proposition axiomsG, Corollary openorbitreductive, Proposition openorbitterm, and `hfil`
carries Lemma oggprealization: untracked [d] entries of the row;
`G` encodes `V^∞` (D-HCMultiplicityOne-02); open gaps `hdiff` (D-HCMultiplicityOne-01), the numbers
`hd`, `hd0` (D-HCMultiplicityOne-03), `hfil` (D-HCMultiplicityOne-18)). -/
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
  obtain ⟨Λ, hΛ, hΛ0⟩ := hAn
  have hd0' := hd0.le
  obtain ⟨-, ⟨hV, -⟩, -, -⟩ := prop_core (dψ := dψ) hfil 0 hd hd0'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    theoremA_of_graded_zero (dψ := dψ) (σ := σ) (ψ := ψ) hfil hd hd0' G hdiff ⟨hΛ, hΛ0⟩
  have hne : homHL ρh dψ ρL ε ≠ ⊥ := by
    intro hbot
    have hm := hdiff Λ hΛ
    rw [hbot, Submodule.mem_bot] at hm
    exact resInf_ne_zero G.dense hΛ0 hm
  have hrkH : Module.rank ℂ (homH σ ψ) = 1 := by
    obtain ⟨hr, -, -⟩ := prop_core_homH (dψ := dψ) (σ := σ) (ψ := ψ) hfil 0 hd hd0' G hdiff
    refine le_antisymm hr ?_
    rw [Cardinal.one_le_iff_pos]
    have : Nontrivial (homH σ ψ) := ⟨⟨⟨Λ, hΛ⟩, 0, fun h => hΛ0 (congrArg Subtype.val h)⟩⟩
    exact rank_pos (R := ℂ) (M := homH σ ψ)
  exact ⟨hV, h2, h7, h8, h1, hrkH, h5, h6, Λ, hΛ, hΛ0, h3, h4, h9⟩

end TheoremO

end AutomorphicPeriods.HCMultiplicityOne.GGP
