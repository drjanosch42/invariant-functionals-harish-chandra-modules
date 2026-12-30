module

public import AutomorphicPeriods.InducedFunctionals.Datum
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Theorem A, bottom-layer generation ⇒ injectivity of restriction

Paper label: (1) of [MultOne] and the equivalence after it; second map of
Corollary 3.2 of [MultOne]; Theorem A (C1), (C2), (C4) of Theorem 6.2 of [MultOne]. [IndFunct] repeats the datum
as (1) of [IndFunct].

The linear algebra behind Lemma 4.1 of [MultOne] (ii)–(iii) and Corollary 3.2 of [MultOne].

Abstraction. `V` is a complex vector space (no dimension hypothesis). The actions of `𝔥`
and of `L` are families of operators `ρh : ιh → End V`, `ρL : ιL → End V`; the character `ψ` of `(𝔥, L)`
is `dψ : ιh → ℂ` together with `ε : ιL → ℂ`. No bracket or group relations are used, so these are any
generating sets of the actions. `W_ψ(V)` is `coinvSpan` (the span of the `ρ i v − χ i v`), and
`Hom_{𝔥,L}(V, ψ)` is `Route2.charHom` for the combined family `Sum.elim`. The bottom layer
is a finite-dimensional `ρL`-stable subspace `B`; `Hom_L(B, ε)` is `charHom` for the restricted operators.

Now the definitions and the (C1) lemmas (`coinvSpan` … `sup_Wpsi_eq_top_of_injective`) are in
`InducedFunctionals/Datum.lean` (Section 2.1 of [IndFunct]); this file keeps (C2) and the lines.

The graded part of Lemma 4.1 of [MultOne] ((F1)–(F3), `d_r(ε) = 0` for `r ≥ 1` ⇒
`V = τ + W_ψ(V)`) is not formalized; bottom-layer generation `B ⊔ W_ψ(V) = ⊤` is the hypothesis
here.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA

open AutomorphicPeriods.InducedFunctionals.Route2 AutomorphicPeriods.InducedFunctionals.Datum Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

section BottomLayer

variable {ιh ιL : Type*} (ρh : ιh → Module.End ℂ V) (dψ : ιh → ℂ)
  (ρL : ιL → Module.End ℂ V) (ε : ιL → ℂ)

variable {ρL} (B : Submodule ℂ V) (hB : ∀ l, ∀ b ∈ B, ρL l b ∈ B)

variable {ρh dψ ε B hB}

variable [FiniteDimensional ℂ B]

include hB in
/-- **(C2)**: `V = B + W_ψ(V)` with `B` finite-dimensional gives `Hom_{𝔥,L}(V, ψ)` finite-dimensional
and `dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B, ε)` (Theorem 6.2 of [MultOne] (1), (C2), first inequality;
Lemma 4.1 of [MultOne] (iii)). -/
theorem finiteDimensional_homHL (hV : B ⊔ Wpsi ρh dψ ρL ε = ⊤) :
    FiniteDimensional ℂ (homHL ρh dψ ρL ε) :=
  Module.Finite.of_injective _ (resB_injective (hB := hB) hV)

/-- **(C2)**, first inequality: `dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B, ε)` (as `finrank`; the left-hand side
is finite-dimensional by `finiteDimensional_homHL`; Lemma 4.1 of [MultOne] (iii), first half).
-/
theorem finrank_homHL_le (hV : B ⊔ Wpsi ρh dψ ρL ε = ⊤) :
    finrank ℂ (homHL ρh dψ ρL ε) ≤ finrank ℂ (homLB ε B hB) :=
  LinearMap.finrank_le_finrank_of_injective (resB_injective hV)

/-- **(C2)** with `dim Hom_L(B, ε) ≤ 1` ((C0)): `dim Hom_{𝔥,L}(V, ψ) ≤ 1`, as a statement on `Module.rank`
(which, unlike `finrank`, is not `0` on infinite-dimensional spaces). -/
theorem rank_homHL_le_one (hV : B ⊔ Wpsi ρh dψ ρL ε = ⊤) (hLB : finrank ℂ (homLB ε B hB) ≤ 1) :
    Module.rank ℂ (homHL ρh dψ ρL ε) ≤ 1 := by
  have := finiteDimensional_homHL (hB := hB) hV
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (finrank_homHL_le hV).trans hLB

/-- The second map of Corollary 3.2 of [MultOne], linear algebra without `V^∞`: if `V = B + W_ψ(V)`,
`dim Hom_L(B, ε) ≤ 1` and `Hom_{𝔥,L}(V, ψ) ≠ 0`, then restriction `Hom_{𝔥,L}(V, ψ) → Hom_L(B, ε)` is
an isomorphism of lines ((C5), second map). `hne` is the step "`Λ|_V ≠ 0` spans the middle space" of
the printed proof. The corollary itself is `theoremA_algebraic_core`. -/
theorem resB_bijective_of_ne_bot (hV : B ⊔ Wpsi ρh dψ ρL ε = ⊤)
    (hLB : finrank ℂ (homLB ε B hB) ≤ 1) (hne : homHL ρh dψ ρL ε ≠ ⊥) :
    Function.Bijective (resB ρh dψ ε B hB) ∧ finrank ℂ (homHL ρh dψ ρL ε) = 1 ∧
      finrank ℂ (homLB ε B hB) = 1 := by
  have := finiteDimensional_homHL (hB := hB) hV
  have hinj := resB_injective (hB := hB) hV
  have : Nontrivial (homHL ρh dψ ρL ε) := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
    exact ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  have hpos : 0 < finrank ℂ (homHL ρh dψ ρL ε) := Module.finrank_pos
  · have hle := finrank_homHL_le (hB := hB) hV
    have h1 : finrank ℂ (homHL ρh dψ ρL ε) = 1 := by omega
    have h2 : finrank ℂ (homLB ε B hB) = 1 := by omega
    refine ⟨⟨hinj, ?_⟩, h1, h2⟩
    have hr : LinearMap.range (resB ρh dψ ε B hB) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj, h1, h2]
    exact LinearMap.range_eq_top.mp hr

end BottomLayer

end AutomorphicPeriods.HCMultiplicityOne.TheoremA
