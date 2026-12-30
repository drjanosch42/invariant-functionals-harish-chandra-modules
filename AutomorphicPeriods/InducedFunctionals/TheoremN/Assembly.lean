module

public import AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaP
public import AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaA
public import AutomorphicPeriods.InducedFunctionals.Hyp.Nonvanishing
public import AutomorphicPeriods.InducedFunctionals.Deferred.Nonvanishing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The algebraic core of Theorem N of (Theorem 5.5 of [IndFunct])

Paper label: Theorem 5.5 of [IndFunct]; it uses Lemma 5.3 of [IndFunct],
Lemma 5.1 of [IndFunct], Lemma 5.4 of [IndFunct] and the criterion Theorem 2.20 of [IndFunct].

Statement of [IndFunct]: under (Coh1)–(Coh6), (i) `dim Hom_L(B, ε) ≤ 1`; (ii) `η_{𝔩,0} ≠ 0` iff `Hom_L(B, ε) ≠ 0`.

What is formalized: the deduction of (i) and (ii) from Lemma A and Lemma P (both proved in
Lean, `LemmaA.lean`, `LemmaP.lean`) and the following inputs, each a named hypothesis of the theorems below.

| hypothesis | stands for | status |
|---|---|---|
| `hindep`, `htop` | `B = ind_{K′}^K B° = ⊕_{γ ∈ K/K′} γB°` ((27) of [IndFunct]) | proved on paper in [IndFunct] (from (20) of [IndFunct] and (22) of [IndFunct]) |
| `hLK` | (Coh5) `L · K′ = K` | hypothesis of Theorem N (class (i), statement `def` `Coh5`)
| | `hsum` | `𝔨_ℂ = 𝔩_ℂ + 𝔮̄ ∩ 𝔨_ℂ` | derived on paper from (Coh2) |
| `hideal` | `𝔫 = 𝔲̄ ∩ 𝔨_ℂ` is an ideal of `𝔟 = 𝔮̄ ∩ 𝔨_ℂ` | standard (`𝔲̄` is an ideal of `𝔮̄`) |
| `[ComplementedLattice …]`, `hfin` | `B°` completely reducible, locally finite, `𝔫` acting nilpotently | `hfin`, hypothesis `[ComplementedLattice …]`: complete reducibility of `B°` as a `𝔨_ℂ`-module is Lemma 5.2 of [IndFunct]: `B°` is an irreducible representation of the compact group `K′` or zero (Theorem 2.11 of [IndFunct]), hence finite-dimensional, and completely reducible for `K⁰` hence for `𝔨`. Nilpotent elements of the reductive `𝔨_ℂ` act nilpotently |
| `hcompact` | `Hom_{L′}(B°, ε)` is the dual of `(B°)^{(L′,ε)}` (proof of Theorem N (i)), in the form `B° = (B°)^{(L′,ε)} + W_ε(B°)` | proof of Theorem N (i): `B°` is a finite-dimensional, hence completely reducible, representation of the compact group `L′` (by Lemma 5.2 of [IndFunct]) |
| `hdiff` | `(B°)^{(L′,ε)} ⊆ (B°)^{(𝔩,dε)}` | `L′ = L ∩ K′` is open in `L` (`K′` open in `K`), so `𝔩` is the complexified Lie algebra of `L′` and acts on `B°` by the differential of `L′` |
| `hline` | `H₀(𝔲̄ ∩ 𝔨; B°)` has dimension `≤ 1` (a line if `B° ≠ 0`) | Theorem 2.11 of [IndFunct] for `K′`; in print: Knapp–Vogan 1995, Ch. IV, Prop. 4.173
(print-checked) | | `hη` ((ii)) | `η_{𝔩,0} ∈ Hom_L(B, ε)` (Proposition 2.13 of [IndFunct]) | proved on paper in [IndFunct] | | `hR` ((ii)) | Lemma R: `η_{𝔩,0}|_{B°}
= c · η°_{𝔩,0}`, `c ≠ 0` (Lemma 5.4 of [IndFunct]) | proved on paper in [IndFunct] | | `hcrit` ((ii)) |
Theorem 2.20 of [IndFunct] for `(𝔤, K′) ⊇ (𝔥, L′)`: condition (iii) ⇒ `η°_{𝔩,0} ≠ 0` |
proved on paper in [IndFunct] (Part 0 machinery) |

The inputs of the table are the structures
`Deferred.BottomInduced` (`hindep`, `htop`), `Deferred.CompactTransversality` (`hsum`),
`Deferred.BcircCompletelyReducible`,
`Deferred.BcircNilpotentAction` (`hfin`), `Deferred.FixedSplitting` (`hcompact`),
`Deferred.FixedInLieEigen` (`hdiff`), `Hyp.BorelBottWeilLine` (`hline`),
`Deferred.EtaBottomEquivariant` (`hη`), `Deferred.EtaBottomRestriction` (`hR`),
`Deferred.NonvanishingCriterion` (`hcrit`). `hLK` is (Coh5), a hypothesis of the printed
statement, and stays an ordinary binder (class (i)) of type `Coh5 K' L`, the statement `def` in
`TheoremN/LemmaA.lean`; `hideal` (`𝔫` an ideal of `𝔟`) is a formalization gap
(D-InducedFunctionals-01). `fixedSub` is in
`TheoremN/Fixed.lean`.

No `axiom`; the `(𝔤, K)`-module structure, `(Coh1)`–`(Coh4)`, `(Coh6)` and the construction of `η` are not
formalized. The `𝔨`-action is needed only on `B°` (instances on the subtype `↥B0`); its relation to the
`K′`-action enters only through `hdiff`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.TheoremN

open Route2 Datum Module Hyp Deferred

/-- A space of dimension `≤ 1` has a dual of dimension `≤ 1`. -/
theorem rank_dual_le_one {V : Type*} [AddCommGroup V] [Module ℂ V] (h : Module.rank ℂ V ≤ 1) :
    Module.rank ℂ (Dual ℂ V) ≤ 1 := by
  classical
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt h Cardinal.one_lt_aleph0)
  rw [← (Module.Free.chooseBasis ℂ V).toDualEquiv.rank_eq]
  exact h

variable {K B 𝔨 : Type*} [Group K] [AddCommGroup B] [Module ℂ B] [LieRing 𝔨] [LieAlgebra ℂ 𝔨]
  {ρ : Representation ℂ K B} {K' L : Subgroup K} {ε : L →* ℂ} {B0 : Submodule ℂ B}
  (hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρ g b ∈ B0)

/-- `Hom_{L′}(B°, ε) → (B°)^{(L′,ε)*}` is injective when `B° = (B°)^{(L′,ε)} + W_ε(B°)`.
Trust: d/c (`FixedSplitting` rests on (27) of [IndFunct], Knapp–Vogan 1995 Prop. 4.173
[c]). `Deferred` inputs: `FixedSplitting` (T-InducedFunctionals-09). -/
theorem restrict_fixed_injective (hcompact : FixedSplitting K' L ε hB0) :
    Function.Injective (((fixedSub K' L ε hB0).subtype.dualMap).comp
      (homLres ρ K' L ε hB0).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨ψ, hψ⟩ h
  refine Subtype.ext (eq_zero_of_restrict_eq_zero hcompact.sup_eq_top hψ fun v hv => ?_)
  have := congrArg (fun f : Dual ℂ (fixedSub K' L ε hB0) => f ⟨v, hv⟩) h
  simpa [LinearMap.dualMap_apply] using this

variable [LieRingModule 𝔨 B0] [LieModule ℂ 𝔨 B0] {𝔩 𝔟 𝔫 : LieSubalgebra ℂ 𝔨}

/-- Lemma P on `B°` with `hdiff`: `(B°)^{(L′,ε)} → H₀(𝔫; B°)` is injective (Theorem 5.5 of [IndFunct]).
Trust: d/c* (`BcircCompletelyReducible` rests on (27) of [IndFunct], Knapp–Vogan 1995
Prop. 4.173 [c]). `Deferred` inputs: `BcircCompletelyReducible` (T-InducedFunctionals-15),
`CompactTransversality` (T-InducedFunctionals-14), `BcircNilpotentAction` (T-InducedFunctionals-16),
`FixedInLieEigen` (T-InducedFunctionals-10). Formalization gaps: `hideal` (D-InducedFunctionals-01).
-/
theorem fixed_to_H0_injective (hcr : BcircCompletelyReducible 𝔨 B0)
    (hsum : CompactTransversality 𝔩 𝔟) (hideal : ∀ b ∈ 𝔟, ∀ n ∈ 𝔫, ⁅b, n⁆ ∈ 𝔫)
    (hfin : BcircNilpotentAction B0 𝔫) (dε : 𝔩 → ℂ) (hdiff : FixedInLieEigen K' L ε hB0 𝔩 dε) :
    Function.Injective ((nW (W := B0) 𝔫).mkQ.comp (fixedSub K' L ε hB0).subtype) := by
  have := hcr.complementedLattice
  have h := lemmaP_injective (W := B0) hsum.sup_eq_top hideal hfin.locallyFiniteNil dε
  have : (nW (W := B0) 𝔫).mkQ.comp (fixedSub K' L ε hB0).subtype =
      ((nW (W := B0) 𝔫).mkQ.comp (eigen 𝔩 dε).subtype).comp (Submodule.inclusion hdiff.le) := rfl
  rw [this]
  exact h.comp (Submodule.inclusion_injective hdiff.le)

/-- **Theorem N (i)** (Theorem 5.5 of [IndFunct] (i), [IndFunct] proof):
`dim Hom_L(B, ε) ≤ 1`. Proved from Lemma A, Lemma P (both in Lean) and the hypotheses in the module
docstring. Trust: d/c*. `Hyp` inputs: `BorelBottWeilLine`. `Deferred` inputs: `BottomInduced`
(T-InducedFunctionals-08), `CompactTransversality` (T-InducedFunctionals-14),
`BcircCompletelyReducible` (T-InducedFunctionals-15), `BcircNilpotentAction`
(T-InducedFunctionals-16), `FixedSplitting` (T-InducedFunctionals-09), `FixedInLieEigen`
(T-InducedFunctionals-10). Formalization gaps: `hideal` (D-InducedFunctionals-01); (Coh1)–(Coh4),
(Coh6) not bound (D-InducedFunctionals-12). -/
theorem theoremN_i (hind : BottomInduced ρ hB0)
    (hLK : Coh5 K' L)
    (hsum : CompactTransversality 𝔩 𝔟) (hideal : ∀ b ∈ 𝔟, ∀ n ∈ 𝔫, ⁅b, n⁆ ∈ 𝔫)
    (hcr : BcircCompletelyReducible 𝔨 B0) (hfin : BcircNilpotentAction B0 𝔫) (dε : 𝔩 → ℂ)
    (hcompact : FixedSplitting K' L ε hB0) (hdiff : FixedInLieEigen K' L ε hB0 𝔩 dε)
    (hline : BorelBottWeilLine B0 𝔫) :
    Module.rank ℂ (homL ρ L ε) ≤ 1 := by
  rw [(lemmaAEquiv (ε := ε) hind.indep hind.iSup_eq_top hLK).rank_eq]
  have h1 := LinearMap.rank_le_of_injective _ (restrict_fixed_injective hB0 hcompact)
  have h2 := LinearMap.rank_le_of_injective _
    (fixed_to_H0_injective hB0 hcr hsum hideal hfin dε hdiff)
  exact h1.trans (rank_dual_le_one (h2.trans hline.rank_le_one))

/-- **Theorem N (ii)** (Theorem 5.5 of [IndFunct] (ii), proof): `η_{𝔩,0} ≠ 0` iff `Hom_L(B, ε) ≠ 0`.
Proved from Lemma A, Lemma P and the hypotheses of (i) (without `hline`), plus `hη` (Proposition 2.13 of [IndFunct]), `hR` (Lemma R, Lemma 5.4 of [IndFunct]) and `hcrit` (Theorem 2.20 of [IndFunct] for `K′ = CK⁰`). Trust: d/c* (the `Deferred` inputs rest on (c)
inputs, `DEFERRED.md`). `Deferred` inputs: `BottomInduced` (T-InducedFunctionals-08),
`CompactTransversality` (T-InducedFunctionals-14), `BcircCompletelyReducible`
(T-InducedFunctionals-15), `BcircNilpotentAction` (T-InducedFunctionals-16), `FixedSplitting`
(T-InducedFunctionals-09), `FixedInLieEigen` (T-InducedFunctionals-10), `EtaBottomEquivariant`
(T-InducedFunctionals-11), `EtaBottomRestriction` (T-InducedFunctionals-12), `NonvanishingCriterion`
(T-InducedFunctionals-13). Formalization gaps: `hideal` (D-InducedFunctionals-01); (Coh1)–(Coh4),
(Coh6) not bound (D-InducedFunctionals-12). -/
theorem theoremN_ii (hind : BottomInduced ρ hB0)
    (hLK : Coh5 K' L)
    (hsum : CompactTransversality 𝔩 𝔟) (hideal : ∀ b ∈ 𝔟, ∀ n ∈ 𝔫, ⁅b, n⁆ ∈ 𝔫)
    (hcr : BcircCompletelyReducible 𝔨 B0) (hfin : BcircNilpotentAction B0 𝔫) (dε : 𝔩 → ℂ)
    (hcompact : FixedSplitting K' L ε hB0) (hdiff : FixedInLieEigen K' L ε hB0 𝔩 dε)
    (η : Dual ℂ B) (hη : EtaBottomEquivariant ρ L ε η) (η0 : Dual ℂ B0)
    (hR : EtaBottomRestriction B0 η η0) (hcrit : NonvanishingCriterion K' L ε hB0 𝔫 η0) :
    η ≠ 0 ↔ homL ρ L ε ≠ ⊥ := by
  have := hcr.complementedLattice
  constructor
  · intro hne hbot
    apply hne
    have : η ∈ (⊥ : Submodule ℂ (Dual ℂ B)) := hbot ▸ hη.mem
    simpa using this
  · intro hne
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    set ψ := lemmaAEquiv (ε := ε) hind.indep hind.iSup_eq_top hLK ⟨φ, hφ⟩
    have hψ0 : (ψ : Dual ℂ B0) ≠ 0 := by
      intro h0
      have : ψ = 0 := Subtype.ext h0
      have := (LinearEquiv.map_eq_zero_iff _).mp this
      exact hφ0 (congrArg Subtype.val this)
    -- `(B°)^{(L′,ε)} ≠ 0`
    have hfix : ∃ v ∈ fixedSub K' L ε hB0, v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hψ0
      refine eq_zero_of_restrict_eq_zero hcompact.sup_eq_top ψ.2 fun v hv => ?_
      rw [hcon v hv, LinearMap.mem_ker, map_zero]
    obtain ⟨v, hv, hv0⟩ := hfix
    have hvn : v ∉ nW (W := B0) 𝔫 := by
      intro hvn
      have : v ∈ eigen 𝔩 dε ⊓ nW (W := B0) 𝔫 := Submodule.mem_inf.mpr ⟨hdiff.le hv, hvn⟩
      rw [lemmaP (W := B0) hsum.sup_eq_top hideal hfin.locallyFiniteNil dε,
        Submodule.mem_bot] at this
      exact hv0 this
    have h0 := hcrit.ne_zero ⟨v, hv, hvn⟩
    obtain ⟨b, hb⟩ : ∃ b, η0 b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (LinearMap.ext hcon)
    obtain ⟨c, hc, hRc⟩ := hR.exists_const
    intro hη0
    have := hRc b
    rw [hη0, LinearMap.zero_apply] at this
    exact mul_ne_zero hc hb this.symm

/-- **Theorem N**, both parts (Theorem 5.5 of [IndFunct]). Proved from the hypotheses of `theoremN_i`
and `theoremN_ii`. Trust: d/c*. The inputs of `theoremN_i` and `theoremN_ii`. Formalization gaps:
`hideal` (D-InducedFunctionals-01); (Coh1)–(Coh4), (Coh6) not bound (D-InducedFunctionals-12). -/
theorem theoremN (hind : BottomInduced ρ hB0)
    (hLK : Coh5 K' L)
    (hsum : CompactTransversality 𝔩 𝔟) (hideal : ∀ b ∈ 𝔟, ∀ n ∈ 𝔫, ⁅b, n⁆ ∈ 𝔫)
    (hcr : BcircCompletelyReducible 𝔨 B0) (hfin : BcircNilpotentAction B0 𝔫) (dε : 𝔩 → ℂ)
    (hcompact : FixedSplitting K' L ε hB0) (hdiff : FixedInLieEigen K' L ε hB0 𝔩 dε)
    (hline : BorelBottWeilLine B0 𝔫)
    (η : Dual ℂ B) (hη : EtaBottomEquivariant ρ L ε η) (η0 : Dual ℂ B0)
    (hR : EtaBottomRestriction B0 η η0) (hcrit : NonvanishingCriterion K' L ε hB0 𝔫 η0) :
    Module.rank ℂ (homL ρ L ε) ≤ 1 ∧ (η ≠ 0 ↔ homL ρ L ε ≠ ⊥) :=
  ⟨theoremN_i hB0 hind hLK hsum hideal hcr hfin dε hcompact hdiff hline,
    theoremN_ii hB0 hind hLK hsum hideal hcr hfin dε hcompact hdiff η hη η0 hR hcrit⟩

end AutomorphicPeriods.InducedFunctionals.TheoremN
