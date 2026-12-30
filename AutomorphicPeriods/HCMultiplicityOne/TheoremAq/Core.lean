module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Core
public import AutomorphicPeriods.HCMultiplicityOne.TheoremAq.Parity
public import AutomorphicPeriods.HCMultiplicityOne.Deferred.Sp

/-!
# Theorem A$_𝔮$ (Theorem 6.9 of [MultOne]) and the bound of Theorem 8.67 of [MultOne]

Paper labels: Section 6.5 of [MultOne], Lemma 6.8 of [MultOne], Theorem 6.9 of [MultOne];
Theorem 8.67 of [MultOne].

Honest meaning. The algebraic core of Theorem A (`TheoremA/Core.lean`: `prop_core`,
`prop_core_homH`,
`theoremA_of_graded_zero/pos`) does not mention the realization variety: `V` enters through the filtration `Fil` of
(R1) (`GradedFiltration`) and the numbers `d_r(ε)` (`homGr`); `𝒳` enters only through the *output* of
Proposition 5.16 of [MultOne], the Koszul numbers `d_r(ε) = 0` for `r ≠ d₀`, `d_{d₀}(ε) ≤ 1`
(hypothesis `AqNumbers`). This is
exactly the paper's proof of Theorem A$_𝔮$: "sections 6.1 and 4.2 do not involve 𝒳", and the four places where the flag
variety enters have counterparts on `𝒳_𝔮`. So `theoremAq_one/two/three` are the assembly of
`TheoremA/Core.lean` applied to
`AqNumbers`;
what changes for `𝔮 ≠ 𝔟` is the geometric proof of `AqNumbers` (big cell
Lemma 6.8 of [MultOne] for `P_y`, (G1) for partial
flag varieties, the centre in every parabolic, (G7) on `Q_𝔮`), **not formalized**: it stays the
binder `AqNumbers` (formalization gap D-HCMultiplicityOne-03)
(its locator: Proposition 5.16 of [MultOne] for `𝔇` a datum on `𝒳_𝔮`, Theorem 6.9 of [MultOne]). The
one piece of the third counterpart that is
linear algebra is `centre_image_zero` (`𝔷 ⊆ 𝔮_y` implies `𝔰 ∩ 𝔷` maps to zero in `𝔰/(𝔰 ∩ 𝔮_y)`).
Corollary 6.4 of [MultOne] is not part of Theorem A$_𝔮$ (as in the paper);
Lemma 6.3 of [MultOne] is not formalized.

Absorbed into `AqNumbers`, not separately named: the 𝔮-specific content of Theorem A$_𝔮$, namely
that Proposition 5.16 of [MultOne]
holds on `Q_𝔮`: (i) Lemma 6.8 of [MultOne] ⇒ (G3); (ii) Lemma 5.15 of [MultOne] for
partial flag varieties ⇒ (G1);
(iii) `𝔷 ⊆ 𝔮_y` ⇒ (R3)/(Γ) on `Q_𝔮` (only `centre_image_zero` is proved); (iv)
Lemma 6.3 of [MultOne] for connected
`Q_𝔮` ⇒ (G7). No Lean statement distinguishes `𝔮` from `𝔟`; `theoremAq_*` are the algebraic core of
Theorem A applied to `AqNumbers`. Not formalized in Theorem A$_𝔮$ either: Prop
Proposition 5.16 of [MultOne] for `𝔇` itself, Theorem A (4) (`lemma_family` applies
verbatim, not restated), Theorem A (5) (products), Cor Corollary 6.5 of [MultOne], the (G3)
clause for tori in
`S_𝒞^0 ∩ T_{P_y}`. In `theoremSp` the block sizes `n : ι → ℕ` are independent of `blk` (the paper has
`n_j = |blk⁻¹(j)|`): a harmless generalization.

`theoremSp`: the bound `dim Hom_{𝔥,L}(π, ψ) ≤ dim Hom_L(τ, ε) ≤ [k_1 ≡ ⋯ ≡ k_n ≡ e mod 2]` and its consequences for
`Hom_H(π^∞, ψ)`, with the input `d_0(ε) ≤ dim (𝓛 ⊗ det^{-e})^{S_0}` (the open orbit,
Corollary 5.7 of [MultOne])
converted by `invDim_eq_parityInd`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremAq

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum Module
  AutomorphicPeriods.HCMultiplicityOne.TheoremA AutomorphicPeriods.HCMultiplicityOne

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {dψ : ιh → ℂ} {ρL : ιL → Module.End ℂ V} {ε : ιL → ℂ}
  {S : Set ιh} {Fil : ℕ → Submodule ℂ V}

section Numbers

/-- Assumed in `theoremAq_one`: the graded numbers `d_r(ε)` (left side of (G7)) of a datum on `𝒳_𝔮`,
i.e. the conclusion of
Proposition 5.16 of [MultOne]
combined with (G7) for `𝒳 = Q_𝔮`: `d_r(ε) = 0` for `r ≠ d₀` and `d_{d₀}(ε) ≤ 1`. Class (iii)
(D-HCMultiplicityOne-03): the printed hypotheses of Theorem A$_𝔮$ are those of Theorem A for a datum
on `𝒳_𝔮`, not expressible on the Lean data; these numbers are derived in the printed proof (not a
separately stated result). Used as a binder.
-/
structure AqNumbers (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V) (ε : ιL → ℂ) (S : Set ιh)
    (Fil : ℕ → Submodule ℂ V) (hfil : GradedFiltration ρh ρL S Fil) (d₀ : ℕ) : Prop where
  off : ∀ r, r ≠ d₀ → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0
  at_d₀ : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable d₀) ≤ 1

/-- `𝔷 ⊆ 𝔮_y` implies that `𝔰 ∩ 𝔷` maps to zero in `N_{𝔮,y} = 𝔰/(𝔰 ∩ 𝔮_y)` (third counterpart in the proof of
Theorem 6.9 of [MultOne]). -/
theorem centre_image_zero {g : Type*} [AddCommGroup g] [Module ℂ g] (s q z : Submodule ℂ g) (hz : z ≤ q)
    (x : g) (hx : x ∈ s ⊓ z) :
    (Submodule.Quotient.mk (⟨x, hx.1⟩ : s) : s ⧸ (q.comap s.subtype)) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact hz hx.2

end Numbers

section Assembly

variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}

/-- **Theorem A$_𝔮$ (1)** (the case `d₀ = 0`). Given the graded numbers `d_r(ε) = 0` for `r ≥ 1` and
`d_0(ε) ≤ 1` (in the paper a consequence of (G1)–(G7)): `(C0)`, `(C1)`, `(C2)` (both
bounds) and `(C4)` for a datum on `𝒳_𝔮`.
`AqNumbers` stands for the printed hypotheses of Theorem A$_𝔮$ (class (iii),
D-HCMultiplicityOne-03). Trust: d/c* (`AqNumbers` carries Proposition axiomsG for the datum on `𝒳_𝔮`, recorded
as an untracked [d] entry of the row; `G` encodes `V^∞` (D-HCMultiplicityOne-02); open gaps
`hdiff` (D-HCMultiplicityOne-01), `AqNumbers` (D-HCMultiplicityOne-03), `hfil` (D-HCMultiplicityOne-18)). -/
theorem theoremAq_one {hfil : GradedFiltration ρh ρL S Fil} (hn : AqNumbers ρh ρL ε S Fil hfil 0)
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    ((∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0) ∧
        Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ 1) ∧
      (Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤) ∧
      (Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
        Module.rank ℂ (homH σ ψ) ≤ 1) ∧
      (Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
        ∀ Λ ∈ homH σ ψ, Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) := by
  obtain ⟨-, -, h3, -⟩ := prop_core (dψ := dψ) hfil 0 hn.off hn.at_d₀
  obtain ⟨⟨hC0, hLB⟩, ⟨hV, hinj⟩, hC2, -⟩ := h3 rfl
  obtain ⟨hH, hC4, -⟩ := prop_core_homH (dψ := dψ) (σ := σ) (ψ := ψ) hfil 0 hn.off hn.at_d₀ G hdiff
  exact ⟨⟨hC0, hLB⟩, hV, ⟨hC2, hH⟩, ⟨hinj, hC4 rfl⟩⟩

/-- **Theorem A$_𝔮$ (2)** (`d₀ = 0` and (An)): `(C3)` and `(C5)`, as `theoremA_of_graded_zero`.
(An) is `hAn` (class (i)); `AqNumbers` as in `theoremAq_one`. Trust: a* (no input;
`G` encodes `V^∞` (D-HCMultiplicityOne-02); open gaps `hdiff` (D-HCMultiplicityOne-01), `AqNumbers`
(D-HCMultiplicityOne-03)). -/
theorem theoremAq_two {hfil : GradedFiltration ρh ρL S Fil} (hn : AqNumbers ρh ρL ε S Fil hfil 0)
    [FiniteDimensional ℂ (Fil 0)] (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε)
    {Λ : Vinf →L[ℂ] ℂ} (hAn : An σ ψ Λ) :
    homHL ρh dψ ρL ε = ℂ ∙ resInf G.j Λ ∧
      (∀ η ∈ homHL ρh dψ ρL ε, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      Function.Bijective (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : homHL ρh dψ ρL ε)) ∧
      Function.Bijective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
      finrank ℂ (homHL ρh dψ ρL ε) = 1 ∧ finrank ℂ (homLB ε (Fil 0) (hfil.stable 0)) = 1 ∧
      ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0 := by
  obtain ⟨hΛH, hΛ0⟩ := hAn
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9⟩ :=
    theoremA_of_graded_zero (dψ := dψ) hfil hn.off hn.at_d₀ G hdiff ⟨hΛH, hΛ0⟩
  exact ⟨h3, h4, h5, h6, h7, h8, h9⟩

/-- **Theorem A$_𝔮$ (3)**, without (An) (any `d₀`): `dim Hom_{𝔥,L} ≤ 1`, `dim Hom_H ≤ 1`,
`V = Fil_{d₀} + W_ψ(V)`, every `(𝔥,L)`-invariant functional vanishes on `Fil_{d₀-1}`; for `d₀ > 0`: `Hom_L(B, ε) = 0`,
every `Hom_H`-element vanishes on `B`, and `V = B + W_ψ(V)` iff `Hom_{𝔥,L} = 0`.
`AqNumbers` as in `theoremAq_one`. Trust: a* (no input; `G` encodes `V^∞` (D-HCMultiplicityOne-02);
open gaps `hdiff` (D-HCMultiplicityOne-01), `AqNumbers` (D-HCMultiplicityOne-03)). -/
theorem theoremAq_three {hfil : GradedFiltration ρh ρL S Fil} {d₀ : ℕ}
    (hn : AqNumbers ρh ρL ε S Fil hfil d₀) (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    Module.rank ℂ (homHL ρh dψ ρL ε) ≤ 1 ∧ Module.rank ℂ (homH σ ψ) ≤ 1 ∧
      Fil d₀ ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧
      (∀ φ ∈ homHL ρh dψ ρL ε, prevFil Fil d₀ ≤ LinearMap.ker φ) ∧
      (0 < d₀ → homLB ε (Fil 0) (hfil.stable 0) = ⊥ ∧ (∀ Λ ∈ homH σ ψ, ∀ b ∈ Fil 0, Λ (G.j b) = 0) ∧
        (Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ↔ homHL ρh dψ ρL ε = ⊥)) := by
  obtain ⟨h1, ⟨h2, h3⟩, -, h4⟩ := prop_core (dψ := dψ) hfil d₀ hn.off hn.at_d₀
  obtain ⟨hH, -, hv⟩ := prop_core_homH (dψ := dψ) (σ := σ) (ψ := ψ) hfil d₀ hn.off hn.at_d₀ G hdiff
  exact ⟨h1, hH, h2, h3, fun hpos => by
    obtain ⟨a, -, c⟩ := h4 hpos
    exact ⟨a, hv hpos, c⟩⟩

/-- **Theorem A$_𝔮$ (3), `d₀ > 0`, under (An)** (Theorem 6.9 of [MultOne]): as `theoremA_of_graded_pos`.
(An) is `hAn` (class (i)); `AqNumbers` as in `theoremAq_one`. Trust: a* (no input; `G` encodes `V^∞`
(D-HCMultiplicityOne-02); open gaps `hdiff` (D-HCMultiplicityOne-01), `AqNumbers`
(D-HCMultiplicityOne-03)). -/
theorem theoremAq_three_pos {hfil : GradedFiltration ρh ρL S Fil} {d₀ : ℕ} (hpos : 0 < d₀)
    (hn : AqNumbers ρh ρL ε S Fil hfil d₀) (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε)
    {Λ : Vinf →L[ℂ] ℂ} (hAn : An σ ψ Λ) :
    homHL ρh dψ ρL ε = ℂ ∙ resInf G.j Λ ∧
      (∀ η ∈ homHL ρh dψ ρL ε, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      Function.Bijective (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : homHL ρh dψ ρL ε)) ∧
      homLB ε (Fil 0) (hfil.stable 0) = ⊥ ∧ (∀ b ∈ Fil 0, Λ (G.j b) = 0) ∧
      Fil 0 ⊔ Wpsi ρh dψ ρL ε ≠ ⊤ :=
  theoremA_of_graded_pos (dψ := dψ) hfil d₀ hpos hn.off hn.at_d₀ G hdiff hAn

/-! ### The bound of Theorem 8.67 of [MultOne] -/

/-- **Theorem 8.67 of [MultOne], the bound, in terms of the bracket.** Let `Fil` be a filtration (R1),
`d_r(ε) = 0` for `r ≥ 1`
and `d_0(ε) ≤ [k_1 ≡ ⋯ ≡ k_n ≡ e mod 2]`. Then `V = Fil_0 + W_ψ(V)`,
`dim Hom_{𝔥,L}(π, ψ) ≤ dim Hom_L(τ, ε) ≤ [k ≡ e]`, restriction to `τ = Fil_0` is injective,
`dim Hom_H(π^∞, ψ) ≤ 1`, and if the bracket is `0`, both `Hom_{𝔥,L}(π, ψ)` and `Hom_H(π^∞, ψ)` vanish; every
non-zero `Λ ∈ Hom_H(π^∞, ψ)` is non-zero on `τ`. `hd`, `hd0` stand for the printed
datum of Theorem 8.67 of [MultOne] and the open orbit. Trust: a* (no input; `G` encodes `V^∞`
(D-HCMultiplicityOne-02); open gaps `hdiff` (D-HCMultiplicityOne-01), the numbers `hd`, `hd0`
(D-HCMultiplicityOne-03)). -/
theorem theoremSp_of_parity {hfil : GradedFiltration ρh ρL S Fil}
    (hd : ∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    {N : ℕ} (k : Fin N → ℤ) (e : ℤ)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) ≤ (parityInd k e : Cardinal))
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧
      Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
      Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ (parityInd k e : Cardinal) ∧
      Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
      Module.rank ℂ (homH σ ψ) ≤ 1 ∧
      (parityInd k e = 0 → homHL ρh dψ ρL ε = ⊥ ∧ homH σ ψ = ⊥) ∧
      (∀ Λ ∈ homH σ ψ, Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) := by
  have hle1 : ((parityInd k e : ℕ) : Cardinal) ≤ 1 := by
    have := iverson_le_one (∀ i, k i % 2 = e % 2)
    exact_mod_cast this
  have hnum : AqNumbers ρh ρL ε S Fil hfil 0 :=
    ⟨fun r hr => hd r (Nat.one_le_iff_ne_zero.mpr hr), hd0.trans hle1⟩
  obtain ⟨-, hV, ⟨hC2, hH⟩, ⟨hinj, hC4⟩⟩ := theoremAq_one (dψ := dψ) (σ := σ) (ψ := ψ) hnum G hdiff
  have hG := homGr_zero (ρh := ρh) (ε := ε) hfil
  have hLB : Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ (parityInd k e : Cardinal) := hG ▸ hd0
  refine ⟨hV, hC2, hLB, hinj, hH, fun hz => ?_, hC4⟩
  have hbot : homHL ρh dψ ρL ε = ⊥ := by
    have h0 : Module.rank ℂ (homHL ρh dψ ρL ε) ≤ 0 := by
      have := hC2.trans hLB
      rwa [hz, Nat.cast_zero] at this
    rw [nonpos_iff_eq_zero, rank_zero_iff] at h0
    exact (Submodule.eq_bot_iff _).mpr fun x hx => congrArg Subtype.val
      (Subsingleton.elim (⟨x, hx⟩ : homHL ρh dψ ρL ε) 0)
  refine ⟨hbot, (Submodule.eq_bot_iff _).mpr fun Λ hΛ => ?_⟩
  have := hdiff Λ hΛ
  rw [hbot, Submodule.mem_bot] at this
  exact resInf_injective G.dense (by rw [this, map_zero])

/-- **Theorem 8.67 of [MultOne], the bound, from the open orbit.** As `theoremSp_of_parity`, with the
input
`d_0(ε) ≤ dim (𝓛 ⊗ det^{-e})^{S_0}` (the open orbit, Corollary 5.7 of [MultOne], for the
block data of
Lemma 8.66 of [MultOne]; the coordinates `k_i` of the bottom layer agree mod 2 with the block
values `μ^{(j)}`,
Lemma 8.62 of [MultOne]), converted by `invDim_eq_parityInd`. `hk` is the
`Deferred`
input `SpBottomCoordinates` (Lemma sprealization: the coordinates of `k` are those of `μ_K` up to
order and sign, T-HCMultiplicityOne-10), from which the parity is derived; `hd`, `hd0` as in
`theoremSp_of_parity`. Trust: d/c* (`Deferred.SpBottomCoordinates` is d/c*, its use here free, Q2,
D-HCMultiplicityOne-12; `G` encodes `V^∞` (D-HCMultiplicityOne-02); open gaps `hdiff`
(D-HCMultiplicityOne-01), the numbers `hd`, `hd0` (D-HCMultiplicityOne-03), `hfil` (D-HCMultiplicityOne-18),
the blocks `hn`, `hblk` (D-HCMultiplicityOne-42)). -/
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
  obtain ⟨π, sg, hsg, hkμ⟩ := hk.coord
  have hpar : ∀ i, k i % 2 = μ ((blk ∘ π) i) % 2 := fun i => by
    rw [hkμ i, Function.comp_apply]
    rcases hsg i with h | h <;> simp [h, Int.neg_emod_two]
  rw [invDim_eq_parityInd n hn (blk ∘ π) (hblk.comp π.surjective) μ k hpar e] at hd0
  exact theoremSp_of_parity (hfil := hfil) (dψ := dψ) (σ := σ) (ψ := ψ) hd k e hd0 G hdiff

end Assembly

end AutomorphicPeriods.HCMultiplicityOne.TheoremAq
