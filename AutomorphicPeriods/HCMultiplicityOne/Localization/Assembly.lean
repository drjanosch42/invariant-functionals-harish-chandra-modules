module

public import AutomorphicPeriods.HCMultiplicityOne.Localization.Data
public import AutomorphicPeriods.HCMultiplicityOne.Deferred.Localization
public import AutomorphicPeriods.HCMultiplicityOne.GGP.TheoremG

/-!
# (G1)–(G7) ⇒ the numbers `d_r(ε)`

Paper labels: Proposition 5.16 of [MultOne], Theorem 6.2 of [MultOne] (1), (2) (`theoremA_of_geometry`),
(3) (algebraic part),
Proposition 8.41 of [MultOne] (the numbers `d_r(1) = δ_{r,d₀}`).

Honest meaning. In `prop_core` the numbers `d_r(ε)` are hypotheses (`hd`, `hd0`), in `theoremG` the
wrapper `Deferred.GGPInputNumbers`. Here they are derived from
* the combinatorial hypotheses (G2) `(Ω)`, (G4) (LP')(a)–(d), (G5) (M) or (M⁺) at every non-open
  orbit (the statement `def`s `G2`, `G4`, `G5`), `c ≥ 1`, and the Schur minor data of the slice
  weights (entries of `A_{I₀J₀}` weighted homogeneous, `A_{I₀J₀}(0)` invertible);
* (G6) or (G6_{d₀}) on the open orbit term, or, for the GGP pair, the open orbit computation `rank_H0_ggp`
  (proved), under the identification `hopen` of `ℍ^0(S₀, 𝒦_d(y₀) ⊗ ε'^{-1})` with the weight part
  `H0` (`Deferred.GGPOpenOrbitTerm`);
* (G7), relating `d_r(ε)` to `dim ℍ^0(𝒳, 𝒦_r ⊗ ε'^{-1})^{G₀}` (an inequality; an equality for the GGP pair,
  Lemma ggpkoszul);
* the data `LocalizationData` (`Data.lean`) with two `Deferred` inputs (results of [MultOne], trust d,
  `DEFERRED.md`): (1) Theorem localization (Theorem 5.5 of [MultOne]) in the form "if every
  non-open
  orbit satisfies (Sl_𝒞) (contraction by `φ_𝒞`, implied by (a)) and (LV_𝒞), then `ℍ^0(𝒳, 𝒦_d ⊗
  ε'^{-1})^{G₀} ≅ ℍ^0(S₀, 𝒦_d(y₀) ⊗ ε'^{-1})`" (`Deferred.Localization`); (2) Lemmas schur (iii) and
  slicelocalcoh: every `T_𝒞`-weight of `Λ^a 𝔲_𝒞^* ⊗ ℍ^p_y(Σ, 𝒦_d|_Σ)` is a displayed weight
  (`Deferred.SliceLocalWeights`). These are sheaf-theoretic (equivariant local cohomology, the
  slice, Lemma homogeneousbundles, local cohomology of a polynomial ring) and are not formalized;
  (G1), (G3) are what the paper uses to prove them. The proved content:
`SliceWeights.lv_of_lp`, `lv_of_mplus` give (LV_𝒞) from (G2), (G4), (G5) and Lemma schur (i)
(`schur_weight_identity`, proved from the determinant); hence `prop_axiomsG` and the numbers.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.Localization

open Module Cardinal MvPolynomial AutomorphicPeriods.HCMultiplicityOne.TheoremA
    AutomorphicPeriods.HCMultiplicityOne.GGP
  AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
      AutomorphicPeriods.InducedFunctionals.Datum
  AutomorphicPeriods.HCMultiplicityOne

variable {ι : Type} {O : ι → OrbitInput}

/-! ### Theorem lpweightbound and Lemma mplus for the `T_𝒞`-weights -/

/-- **Theorem lpweightbound** (Theorem 5.11 of [MultOne]). Let `X` be localization data
with the `Deferred` input `hsl` (Lemmas 5.8 of [MultOne] (iii),
Lemma 5.9 of [MultOne]: every `T_𝒞`-weight of `Λ^a 𝔲_𝒞^* ⊗ ℍ^p_y(Σ, (𝒦_d ⊗ ε'^{-1})|_Σ)`,
the set `X.localWeights C`, is a displayed weight). Under (Ω) and (LP′) at the non-open orbit `C`
(`h` is (a)–(d), `hM` is (M)), every `T_𝒞`-weight `x` satisfies
`⟨φ, x⟩ ≤ -Σ_l ⟨φ, wt t_l⟩ - Σ_{β ∈ wt Z_y} ⟨φ, β⟩ ≤ -(c + r_𝒞)`, and, if `c ≥ 1`, `⟨φ, x⟩ ≤ -1` and
`x ≠ 0` ((LV_𝒞)). Proof: `SliceWeights.lpweightbound` (the inequality for the displayed weights,
the printed computation) through `hsl`. `hΩ`, `h`, `hM` are printed (class (i));
`hA` carries D-HCMultiplicityOne-20 (the weights `κ'`, `ω'` as those of `Z_y^*`, `R_y`) and, through
its fields, D-HCMultiplicityOne-21; the contraction clause and (Sl_𝒞) of the conclusion are not
stated, and `≤ -1` is conditional on `c ≥ 1` (D-HCMultiplicityOne-26).
Trust: d* (input `Deferred.SliceLocalWeights`, Q2 use with `localWeights` free,
D-HCMultiplicityOne-05; open gaps D-HCMultiplicityOne-20, -21 through `hA`). -/
theorem lpweightbound_localWeights (X : LocalizationData ι O) (hsl : Deferred.SliceLocalWeights X)
    (C : ι) (hΩ : (O C).W.Omega) (hA : (O C).W.SchurMinor) {φ : (Fin (O C).n → ℤ) →+ ℤ}
    (h : (O C).W.LPad φ) (hM : (O C).W.CondM φ) {x : Fin (O C).n → ℤ}
    (hx : x ∈ X.localWeights C) :
    φ x ≤ -(∑ l, φ ((O C).W.tw l)) - ∑ b, -φ ((O C).W.κ' b) ∧
      -(∑ l, φ ((O C).W.tw l)) - ∑ b, -φ ((O C).W.κ' b) ≤ -(((O C).W.c : ℤ) + (O C).W.r) ∧
      (1 ≤ (O C).W.c → φ x ≤ -1 ∧ x ≠ 0) :=
  have H := SliceWeights.lpweightbound hΩ hA h hM (hsl.sub C hx)
  ⟨H.1, H.2.1, fun hc => ⟨H.2.2 hc, SliceWeights.lv_of_lp hΩ hA h hM hc (hsl.sub C hx)⟩⟩

/-- **Lemma mplus** (Lemma 5.12 of [MultOne]). With `X`, `hsl` as in `lpweightbound_localWeights`:
under (Ω), (a)–(d) of Definition 5.10 of [MultOne] and (M⁺) at the non-open orbit `C`, every `T_𝒞`-weight
`x` (`X.localWeights C`) satisfies `⟨φ, x⟩ ≤ -1` and `x ≠ 0` ((LV_𝒞)). Proof: `SliceWeights.mplus`
through `hsl`. `hΩ`, `h`, `hM` are printed (class (i)); `hA` as in
`lpweightbound_localWeights` (D-HCMultiplicityOne-20, -21); the contraction clause and (Sl_𝒞) are
not stated (D-HCMultiplicityOne-26).
Trust: d* (input `Deferred.SliceLocalWeights`, Q2 use with `localWeights` free,
D-HCMultiplicityOne-05; open gaps D-HCMultiplicityOne-20, -21 through `hA`). -/
theorem mplus_localWeights (X : LocalizationData ι O) (hsl : Deferred.SliceLocalWeights X)
    (C : ι) (hΩ : (O C).W.Omega) (hA : (O C).W.SchurMinor) {φ : (Fin (O C).n → ℤ) →+ ℤ}
    (h : (O C).W.LPad φ) (hM : (O C).W.CondMplus φ) {x : Fin (O C).n → ℤ}
    (hx : x ∈ X.localWeights C) :
    φ x ≤ -1 ∧ x ≠ 0 :=
  ⟨SliceWeights.mplus hΩ hA h hM (hsl.sub C hx), SliceWeights.lv_of_mplus hΩ hA h hM (hsl.sub C hx)⟩

/-- **Proposition axiomsG**, first assertion (Proposition 5.16 of [MultOne]): under (G2)–(G5) at
every non-open orbit, `ℍ^0(𝒳, 𝒦_d ⊗ ε'^{-1})^{G₀} ≅ ℍ^0(S₀, 𝒦_d(y₀) ⊗ ε'^{-1})` for all `d` (dimensions; relative to
the bundle). `hG2`, `hG4`, `hG5` are the printed (G2), (G4), (G5) (statement `def`s,
class (i)); `hc` (`c ≥ 1`) and the Schur minor `hS` are gaps (D-HCMultiplicityOne-21);
inputs: `hloc`
(`Deferred.Localization`, Theorem localization) and `hsl` (`Deferred.SliceLocalWeights`). Trust:
d/c* (the mark: `Deferred.Localization` is stronger than print and (G1), (G3) are not hypotheses,
D-HCMultiplicityOne-09). -/
theorem prop_axiomsG (B : LocalizationData ι O) (hloc : Deferred.Localization B)
    (hsl : Deferred.SliceLocalWeights B) (hG2 : G2 O) (hS : ∀ C, (O C).W.SchurMinor) (hG4 : G4 O)
    (hG5 : G5 O) (hc : ∀ C, 1 ≤ (O C).W.c) (d : ℕ) :
    B.inv d = B.openTerm d :=
  hloc.iso (fun C => ⟨(hG4 C).a, fun _x hx => lv_of_G hG2 hS hG4 hG5 hc C (hsl.sub C hx)⟩) d

/-- (G6_{d₀}) ((G6$_{d_0}$) in Section 5.5 of [MultOne]): the open orbit term is concentrated in degree `d₀`,
of dimension `≤ 1`. -/
def G6d0 (B : LocalizationData ι O) (d₀ : ℕ) : Prop :=
  (∀ d, d ≠ d₀ → B.openTerm d = 0) ∧ B.openTerm d₀ ≤ 1

/-- (G6) ((G6) in Section 5.5 of [MultOne]): `ℍ^0(S₀, 𝒦_d(y₀) ⊗ ε'^{-1}) = 0` for `d ≥ 1`, and its
dimension is at most `1` for `d = 0`. Statement `def` of a named condition (class (i)); trust `-`.
-/
def G6 (B : LocalizationData ι O) : Prop :=
  (∀ d, 1 ≤ d → B.openTerm d = 0) ∧ B.openTerm 0 ≤ 1

/-- (G6) is (G6_{d₀}) with `d₀ = 0`. -/
theorem G6.G6d0 {B : LocalizationData ι O} (h : G6 B) : G6d0 B 0 :=
  ⟨fun d hd => h.1 d (Nat.one_le_iff_ne_zero.mpr hd), h.2⟩

/-- **Proposition axiomsG**, second assertion, with (G6_{d₀}) ((G6) is `d₀ = 0`).
Trust: d/c* (as `prop_axiomsG`: D-HCMultiplicityOne-09). -/
theorem prop_axiomsG_G6 (B : LocalizationData ι O) (hloc : Deferred.Localization B)
    (hsl : Deferred.SliceLocalWeights B) (hG2 : G2 O) (hS : ∀ C, (O C).W.SchurMinor) (hG4 : G4 O)
    (hG5 : G5 O) (hc : ∀ C, 1 ≤ (O C).W.c) {d₀ : ℕ} (h6 : G6d0 B d₀) :
    (∀ d, d ≠ d₀ → B.inv d = 0) ∧ B.inv d₀ ≤ 1 := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [prop_axiomsG B hloc hsl hG2 hS hG4 hG5 hc d]; exact h6.1 d hd
  · rw [prop_axiomsG B hloc hsl hG2 hS hG4 hG5 hc d₀]; exact h6.2

section TheoremA

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {dψ : ιh → ℂ} {ρL : ιL → Module.End ℂ V} {ε : ιL → ℂ}
  {S : Set ιh} {Fil : ℕ → Submodule ℂ V}

/-- (G7) ((G7) in Section 5.5 of [MultOne]): `d_r(ε) ≤ dim ℍ^0(𝒳, 𝒦_r ⊗ ε'^{-1})^{G₀}`. `hfil` is the
filtration of (R1), presupposed by (G7) (D-HCMultiplicityOne-18). -/
def G7 (B : LocalizationData ι O) (hfil : GradedFiltration ρh ρL S Fil) (ε : ιL → ℂ) : Prop :=
  ∀ r, Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) ≤ B.inv r

/-- **The numbers `d_r(ε)` from (G1)–(G7)** (proof of Theorem 6.2 of [MultOne] (1), (3)): `d_r(ε) = 0`
for `r ≠ d₀` and
`d_{d₀}(ε) ≤ 1`; these are the hypotheses `hd`, `hd0` of `prop_core`. (G2)–(G5),
(G6_{d₀}), (G7) as in `prop_axiomsG` (`hS`, `hc`: D-HCMultiplicityOne-21; `hfil`:
D-HCMultiplicityOne-18). Trust: d/c* (as `prop_axiomsG`: D-HCMultiplicityOne-09). -/
theorem numbers_of_geometry (B : LocalizationData ι O) (hloc : Deferred.Localization B)
    (hsl : Deferred.SliceLocalWeights B) (hG2 : G2 O) (hS : ∀ C, (O C).W.SchurMinor) (hG4 : G4 O)
    (hG5 : G5 O) (hc : ∀ C, 1 ≤ (O C).W.c) {d₀ : ℕ} (h6 : G6d0 B d₀)
    (hfil : GradedFiltration ρh ρL S Fil) (h7 : G7 B hfil ε) :
    (∀ r, r ≠ d₀ → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0) ∧
      Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable d₀) ≤ 1 := by
  obtain ⟨h1, h2⟩ := prop_axiomsG_G6 B hloc hsl hG2 hS hG4 hG5 hc h6
  exact ⟨fun r hr => le_antisymm ((h7 r).trans (h1 r hr).le) zero_le, (h7 d₀).trans h2⟩

/-- **Theorem A (3), algebraic part, from the geometry** (Theorem 6.2 of [MultOne] (3); (1) is
`d₀ = 0`): under
the localization data with its two `Deferred` inputs, (G2)–(G5), (G6_{d₀}) and (G7), the conclusions
of Proposition 6.1 of [MultOne]. (R1) as `hfil`, (G2)–(G5), (G6_{d₀}), (G7) are class
(i). Trust: d/c* (as `prop_axiomsG`: D-HCMultiplicityOne-09). -/
theorem prop_core_of_geometry (B : LocalizationData ι O) (hloc : Deferred.Localization B)
    (hsl : Deferred.SliceLocalWeights B) (hG2 : G2 O) (hS : ∀ C, (O C).W.SchurMinor) (hG4 : G4 O)
    (hG5 : G5 O) (hc : ∀ C, 1 ≤ (O C).W.c) {d₀ : ℕ} (h6 : G6d0 B d₀)
    (hfil : GradedFiltration ρh ρL S Fil) (h7 : G7 B hfil ε) :
    Module.rank ℂ (homHL ρh dψ ρL ε) ≤ 1 ∧
    (Fil d₀ ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧ ∀ φ ∈ homHL ρh dψ ρL ε, prevFil Fil d₀ ≤ LinearMap.ker φ) ∧
    (d₀ = 0 →
      ((∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0) ∧
        Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ 1) ∧
      (Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧
        Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0))) ∧
      Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
      (∀ φ ∈ homHL ρh dψ ρL ε, Fil 0 ≤ LinearMap.ker φ → φ = 0)) ∧
    (0 < d₀ →
      homLB ε (Fil 0) (hfil.stable 0) = ⊥ ∧ (∀ φ ∈ homHL ρh dψ ρL ε, Fil 0 ≤ LinearMap.ker φ) ∧
      (Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ↔ homHL ρh dψ ρL ε = ⊥)) := by
  obtain ⟨hd, hd0⟩ := numbers_of_geometry B hloc hsl hG2 hS hG4 hG5 hc h6 hfil h7
  exact prop_core (dψ := dψ) hfil d₀ hd hd0

/-- **Theorem A (1), (2)** (Theorem 6.2 of [MultOne]). Let `X` be the localization data of the
realization variety, with its two `Deferred` inputs (Theorem 5.5 of [MultOne] and
Lemmas 5.8 of [MultOne] (iii), Lemma 5.9 of [MultOne]), `B` the
finite-dimensional `L`-stable bottom layer of the datum, and assume (R1) (`hR`) and (G2), (G4),
(G5), (G6), (G7). Then
* (1) (C0) `d_r(ε) = 0` for `r ≥ 1` and `dim Hom_L(B, ε) ≤ 1`; (C1) `V = B + W_ψ(V)`, and
  restriction `Hom_{𝔥,L}(V, ψ) → Hom_L(B, ε)` is injective; (C2) `dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B,
  ε)` and `dim Hom_H(V^∞, ψ) ≤ 1`; (C4) every non-zero element of `Hom_{𝔥,L}(V, ψ)`, or of
  `Hom_H(V^∞, ψ)`, is non-zero on `B`;
* (2) if in addition (An) holds for `Λ`: (C3) `Hom_{𝔥,L}(V, ψ) = ℂ·Λ|_V`, every element being `(c •
  Λ)|_V` with `c • Λ ∈ Hom_H(V^∞, ψ)`; (C5) the restriction maps `Hom_H(V^∞, ψ) → Hom_{𝔥,L}(V, ψ) →
  Hom_L(B, ε)` are bijections of one-dimensional spaces, and `Λ|_B ≠ 0`.
The proof is the printed one: Proposition 5.16 of [MultOne] with (G6), and (G7), give the
numbers (`numbers_of_geometry`), and Proposition 6.1 of [MultOne] with `d₀ = 0`,
Proposition 3.1 of [MultOne] and Corollary 3.2 of [MultOne] give the claims (`prop_core`,
`prop_core_homH`, `theoremA_of_graded_zero`). Further counterparts of Theorem 6.2 of [MultOne]: (3),
algebraic part, `prop_core_of_geometry`; (4), (5) `TheoremA.theoremA_four`, `TheoremA.theoremA_five`
on number hypotheses (D-HCMultiplicityOne-03). `hG2`, `hG4`, `hG5`, `h6`, `h7` are
the printed (G2), (G4)–(G7) (statement `def`s, class (i)); `hR` is (R1) through its expressible part
(`TheoremA.Realization`, gap D-HCMultiplicityOne-18); `hB`, `[FiniteDimensional ℂ B]` are the datum
of Section 6 of [MultOne] (class (i)); `hc` (`c ≥ 1`) and the Schur minor `hS` are gaps
(D-HCMultiplicityOne-21); `G` encodes `V^∞` (D-HCMultiplicityOne-02); `hdiff` is a gap
(D-HCMultiplicityOne-01). (G1) and (G3) are not hypotheses: the statement of `Deferred.Localization`
drops them (D-HCMultiplicityOne-09). Trust: d/c*
(the `Deferred` input `Deferred.Localization` is stronger than print, D-HCMultiplicityOne-09; (G1),
(G3) dropped there; open gaps `hR`, `hc`, `hS`, `hdiff`). -/
theorem theoremA_of_geometry (X : LocalizationData ι O) (hloc : Deferred.Localization X)
    (hsl : Deferred.SliceLocalWeights X) {B : Submodule ℂ V} [FiniteDimensional ℂ B]
    {hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B} (hR : Realization ρh ρL S Fil B)
    (hG2 : G2 O) (hS : ∀ C, (O C).W.SchurMinor) (hG4 : G4 O) (hG5 : G5 O) (hc : ∀ C, 1 ≤ (O C).W.c)
    (h6 : G6 X) (h7 : G7 X hR.filtration ε)
    {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
    {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    -- (1)
    (((∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hR.filtration.stable r) = 0) ∧
        Module.rank ℂ (homLB ε B hB) ≤ 1) ∧
      (B ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧ Function.Injective (resB ρh dψ ε B hB)) ∧
      (Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε B hB) ∧
        Module.rank ℂ (homH σ ψ) ≤ 1) ∧
      ((∀ φ ∈ homHL ρh dψ ρL ε, B ≤ LinearMap.ker φ → φ = 0) ∧
        ∀ Λ ∈ homH σ ψ, Λ ≠ 0 → ∃ b ∈ B, Λ (G.j b) ≠ 0)) ∧
    -- (2)
    ∀ Λ : Vinf →L[ℂ] ℂ, An σ ψ Λ →
      (homHL ρh dψ ρL ε = ℂ ∙ resInf G.j Λ ∧
        ∀ η ∈ homHL ρh dψ ρL ε, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      (Function.Bijective
          (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : homHL ρh dψ ρL ε)) ∧
        Function.Bijective (resB ρh dψ ε B hB) ∧
        finrank ℂ (homHL ρh dψ ρL ε) = 1 ∧ finrank ℂ (homLB ε B hB) = 1 ∧
        ∃ b ∈ B, Λ (G.j b) ≠ 0) := by
  obtain ⟨hfil, rfl⟩ := hR
  obtain ⟨hd, hd0⟩ := numbers_of_geometry X hloc hsl hG2 hS hG4 hG5 hc h6.G6d0 hfil h7
  obtain ⟨-, -, h3, -⟩ := prop_core (dψ := dψ) hfil 0 hd hd0
  obtain ⟨hC0, hC1, hC2, hC4⟩ := h3 rfl
  obtain ⟨hH, hH4, -⟩ := prop_core_homH (dψ := dψ) (σ := σ) (ψ := ψ) hfil 0 hd hd0 G hdiff
  refine ⟨⟨hC0, hC1, ⟨hC2, hH⟩, hC4, hH4 rfl⟩, fun Λ hAn => ?_⟩
  obtain ⟨-, -, h3', h4', h5', h6', h7', h8', h9'⟩ :=
    theoremA_of_graded_zero (dψ := dψ) hfil hd hd0 G hdiff hAn
  exact ⟨⟨h3', h4'⟩, h5', h6', h7', h8', h9'⟩

end TheoremA

/-! ### The GGP pair -/

section GGP

variable {q : ℕ}

/-- **The numbers of Proposition 8.41 of [MultOne]** (numbers part; the Tor identification and
`i > 0` are not
formalized), `d_r(1) = δ_{r,d₀}`, `d₀ = Σ_b |W_b|`. The printed hypotheses (the GGP datum) are not
expressible on the Lean data; the inputs of the printed proof are carried as wrappers: Theorem
localization and Lemmas schur (iii), slicelocalcoh (`hloc`, `hsl`), (G2)–(G5) with (M⁺) at the
non-open orbits (`hO`), the open orbit (`hwt`, `hW`, `hopen`, paragraph "The open orbit" of
Section 8.4.5 of [MultOne] and Proposition openorbitterm) and (G7) with equality (`h7`, Lemma
ggpkoszul). The adapted coordinates `f` spanning the coordinates of `im F` (`hf`) are an encoding
property of the open-orbit datum, class (iii) in the binder list
(D-HCMultiplicityOne-35). The conclusion is the statement of the
wrapper `Deferred.GGPInputNumbers`, stated inline (a wrapper does not head a conclusion, conventions
§4.0). Trust: d/c* (the `Deferred` inputs `Localization` (d/c*, stronger than print,
D-HCMultiplicityOne-09) and `GGPKoszulEq` (d/c); `DEFERRED.md`). Further counterpart: `rank_H0_ggp`
(the open orbit computation, `Localization/OpenOrbit.lean`). -/
theorem ggpNumbers_of_geometry (B : LocalizationData ι O) (hloc : Deferred.Localization B)
    (hsl : Deferred.SliceLocalWeights B) (hO : Deferred.GGPOrbitConditions O)
    {σ ιF : Type} (f : ιF → MvPolynomial (σ ⊕ Fin q) ℂ)
    (hf : Submodule.span ℂ (Set.range f) =
      Submodule.span ℂ (Set.range fun i : σ => (X (Sum.inl i) : MvPolynomial (σ ⊕ Fin q) ℂ)))
    (wt : σ ⊕ Fin q → (Fin q → ℤ)) (δ : Fin q → Bool) (hwt : Deferred.GGPOpenOrbitWeights wt δ)
    (W : Fin q → ℤ) (hW : Deferred.GGPOpenOrbitSigns δ W)
    (hopen : Deferred.GGPOpenOrbitTerm B f wt W)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {ρL : ιL → Module.End ℂ V}
    {S : Set ιh} {Fil : ℕ → Submodule ℂ V} (hfil : GradedFiltration ρh ρL S Fil)
    (h7 : Deferred.GGPKoszulEq B hfil) :
    (∀ r, r ≠ ∑ b, (W b).natAbs →
      Module.rank ℂ (homGr ρh ρL (fun _ : ιL => (1 : ℂ)) S Fil hfil.stable r) = 0) ∧
    Module.rank ℂ (homGr ρh ρL (fun _ : ιL => (1 : ℂ)) S Fil hfil.stable (∑ b, (W b).natAbs)) = 1
        := by
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [h7.eq, prop_axiomsG B hloc hsl hO.G2 hO.schur hO.G4 hO.G5 hO.nonopen, hopen.eq,
      rank_H0_ggp f hf wt δ hwt.eq W hW.nonpos hW.nonneg r]
    simp [hr]
  · rw [h7.eq, prop_axiomsG B hloc hsl hO.G2 hO.schur hO.G4 hO.G5 hO.nonopen, hopen.eq,
      rank_H0_ggp f hf wt δ hwt.eq W hW.nonpos hW.nonneg]
    simp

/-- **Theorem G from the geometry (Theorem 7.11 of [MultOne])**: the full conclusion (1)–(5) of
`theoremG`, with `d₀ = ∑ b, |W b|`
and the input `Deferred.GGPInputNumbers` replaced by its derivation `ggpNumbers_of_geometry`.
Inputs as in `ggpNumbers_of_geometry`, and `hAn` (`Deferred.AnUnitary`). Trust: d/c* (`G`
encodes `V^∞` (D-HCMultiplicityOne-02); open gap `hdiff` (D-HCMultiplicityOne-01);
`Deferred.Localization` d/c*, D-HCMultiplicityOne-09). -/
theorem theoremG_of_geometry (B : LocalizationData ι O) (hloc : Deferred.Localization B)
    (hsl : Deferred.SliceLocalWeights B) (hO : Deferred.GGPOrbitConditions O)
    {σ ιF : Type} (f : ιF → MvPolynomial (σ ⊕ Fin q) ℂ)
    (hf : Submodule.span ℂ (Set.range f) =
      Submodule.span ℂ (Set.range fun i : σ => (X (Sum.inl i) : MvPolynomial (σ ⊕ Fin q) ℂ)))
    (wt : σ ⊕ Fin q → (Fin q → ℤ)) (δ : Fin q → Bool) (hwt : Deferred.GGPOpenOrbitWeights wt δ)
    (W : Fin q → ℤ) (hW : Deferred.GGPOpenOrbitSigns δ W)
    (hopen : Deferred.GGPOpenOrbitTerm B f wt W)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {ρL : ιL → Module.End ℂ V}
    {S : Set ιh} {Fil : ℕ → Submodule ℂ V} [FiniteDimensional ℂ (Fil 0)]
    {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
    {H : Type*} {σH : H → Vinf →L[ℂ] Vinf}
    (hfil : GradedFiltration ρh ρL S Fil)
    (h7 : Deferred.GGPKoszulEq B hfil)
    (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σH (fun _ : H => (1 : ℂ)),
      resInf G.j Λ ∈ homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)))
    (hAn : Deferred.AnUnitary σH) :
    -- (1)
    (Module.rank ℂ (homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ))) = 1 ∧
      Module.rank ℂ (homH σH (fun _ : H => (1 : ℂ))) = 1) ∧
    -- (2)
    ((∀ η ∈ homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)),
        ∃ Λ' ∈ homH σH (fun _ : H => (1 : ℂ)), resInf G.j Λ' = η) ∧
      ∀ Λ₁ ∈ homH σH (fun _ : H => (1 : ℂ)), ∀ Λ₂ ∈ homH σH (fun _ : H => (1 : ℂ)),
        resInf G.j Λ₁ = resInf G.j Λ₂ → Λ₁ = Λ₂) ∧
    -- (3)
    (Fil (∑ b, (W b).natAbs) ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) = ⊤ ∧
      ∀ Λ ∈ homH σH (fun _ : H => (1 : ℂ)), prevFil Fil (∑ b, (W b).natAbs) ≤ LinearMap.ker (resInf
          G.j Λ)) ∧
    -- (4)
    ((∑ b, (W b).natAbs) = 0 ↔ homLB (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0) ≠ ⊥) ∧
    ((∑ b, (W b).natAbs) = 0 →
      (∀ Λ ∈ homH σH (fun _ : H => (1 : ℂ)), Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) ∧
      Fil 0 ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) = ⊤ ∧
      Function.Bijective (fun Λ' : homH σH (fun _ : H => (1 : ℂ)) =>
        (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ :
          homHL ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)))) ∧
      Function.Bijective (resB ρh (fun _ : ιh => (0 : ℂ)) (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0))) ∧
    -- (5)
    (0 < (∑ b, (W b).natAbs) →
      homLB (fun _ : ιL => (1 : ℂ)) (Fil 0) (hfil.stable 0) = ⊥ ∧
      (∀ Λ ∈ homH σH (fun _ : H => (1 : ℂ)), ∀ b ∈ Fil 0, Λ (G.j b) = 0) ∧
      Fil 0 ⊔ Wpsi ρh (fun _ : ιh => (0 : ℂ)) ρL (fun _ : ιL => (1 : ℂ)) ≠ ⊤) := by
  obtain ⟨hoff, hat⟩ := ggpNumbers_of_geometry B hloc hsl hO f hf wt δ hwt W hW hopen hfil h7
  exact theoremG (hfil := hfil) ⟨hoff, hat⟩ G hdiff hAn

end GGP

end AutomorphicPeriods.HCMultiplicityOne.Localization
