module

public import AutomorphicPeriods.InducedFunctionals.Route2.Cosets
public import AutomorphicPeriods.InducedFunctionals.Datum
public import AutomorphicPeriods.InducedFunctionals.Globalization
public import AutomorphicPeriods.InducedFunctionals.Hyp.Generic
public import AutomorphicPeriods.InducedFunctionals.Deferred.Generic

/-!
# Rigidity on `V^∞` and the assembly of Corollary C

Source: [IndFunct]:
* Theorem 6.4 of [IndFunct], (i)–(iv) and the final sentence;
* Corollary 6.7 of [IndFunct] and its proof;
* Corollary 6.8 of [IndFunct], without the inclusion into `Image(Ind)` (Corollary 4.3 of [IndFunct]);
* the inputs, as hypothesis bundles: (An″) in the form supplied by
  Lemma 2.31 of [IndFunct] — `JacquetFamily`;
  Lemma 2.29 of [IndFunct] — `EtaFamily`;
  Corollary 6.3 of [IndFunct] (ii) with the exceptional set of
  Theorem 6.1 of [IndFunct] — `MultOneOffE`.

Abstraction. As in stages 8 and 10: `V` is a complex vector space; the `(𝔥, L)`-action is a
pair of operator families `ρh`, `ρL`; the family of characters `ψ_s` of `(𝔥, L)` is `(dψ s, ε)` with `ε`
independent of `s` (`ψ_s|_L = ε`, Section 6.1 of [IndFunct]); `Hom_{𝔥,L}(V, ψ_s)` is
`Datum.homHL ρh (dψ s) ρL ε`.
`V^∞` is a topological `ℂ`-module `Vinf` with `j : V →ₗ Vinf` of dense range, the structure
`CWGlobalization` (`Globalization.lean`, encoding property, D-InducedFunctionals-09); `H` acts on
`Vinf` by `σ`, and `Hom_H(V^∞, ψ_s)` is `Datum.homH σ (ψ s)` (continuous by construction). The
differentiation step "`Λ ∈ Hom_H(V^∞, ψ_s)` ⇒ `Λ|_V ∈ Hom_{𝔥,L}(V, ψ_s)`" (the restriction map
(3) of [IndFunct]) is the binder `hdiff`, for every `s`, as in
`HCMultiplicityOne/TheoremA/MultOne.lean`:
a formalization gap
(D-InducedFunctionals-10). The affine dependence `dψ_s = dψ_0 + s c dν` is not used: `dψ` is an
arbitrary function of `s`.

Inputs and binders (conventions §4.0): in `rigidity`, (An″) is printed as a hypothesis ("`Λ_s` as
in (An″)"), a class (i) binder of the statement `def` `AnSecond`. In `corC` the properties of `Λ_s`
and `η_s`, multiplicity one off `E`, `hbottom` and `hB0` are inputs, the `Hyp` structure
`JacquetRankinSelbergFunctionals` and the `Deferred` structures `EtaEquivariant`,
`EtaFamilyPolynomial`, `MultOneOffE`, `EtaBottomConstant`, `EtaBottomNonzero`; `JacquetFamily` and
`EtaFamily` carry the data only.

What is proved here is the logic and algebra of Theorem 6.4 of [IndFunct] (all four parts and the
supplement) and
of Corollary 6.7 of [IndFunct]. The geometric input (generic vanishing and
Corollary 6.3 of [IndFunct], i.e. (Orb), (Tr_ν), (Re),
(Op) and the `D`-module facts (St1)–(St8)) enters only through `MultOneOffE`; Jacquet's integrals only
through `JacquetFamily`; the construction of `η_s` only through `EtaFamily` and its inputs.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Route2

open Datum Module Polynomial Hyp Deferred

section Rigidity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} {ρh : ιh → Module.End ℂ V} {ρL : ιL → Module.End ℂ V}
  {dψ : ℂ → ιh → ℂ} {ε : ιL → ℂ}
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : ℂ → H → ℂ}

/-- `route2_rigidity` (`Route2/Rigidity.lean`) instantiated at the concrete model
`Hom_{𝔥,L}(V, ψ_s) = homHL ρh (dψ s) ρL ε`
(= `charHom` for the combined family), with `Λ_s|_V = resInf j (Λ s)`. -/
theorem route2_rigidity_charHom {Λ : ℂ → Module.Dual ℂ V} {η : ℂ → Module.Dual ℂ V}
    (hΛW : ∀ s, Λ s ∈ homHL ρh (dψ s) ρL ε) (hηW : ∀ s, η s ∈ homHL ρh (dψ s) ρL ε)
    (hΛ : ∀ v, Differentiable ℂ fun s => Λ s v) (hη : ∀ v, Differentiable ℂ fun s => η s v)
    (hne : ∀ s, Λ s ≠ 0) {E : Set ℂ} (hE : Dense Eᶜ)
    (hdim : ∀ s ∉ E, Module.rank ℂ (homHL ρh (dψ s) ρL ε) ≤ 1) :
    ∃ a : ℂ → ℂ, Differentiable ℂ a ∧ (∀ s, η s = a s • Λ s) ∧
      (∀ s, 1 ≤ Module.rank ℂ (homHL ρh (dψ s) ρL ε)) ∧
      (∀ s, η s ≠ 0 → a s ≠ 0 ∧ Λ s = (a s)⁻¹ • η s) :=
  route2_rigidity (W := fun s => homHL ρh (dψ s) ρL ε) hΛW hηW hΛ hη hne hE hdim

/-- (An″) (Section 6.1 of [IndFunct], key (An$''$) in Section 6.1 of [IndFunct] l.
59), for a given family: `Λ_s ∈ Hom_H(V^∞, ψ_s)`, `s ∈ ℂ`, continuous (by type) and non-zero, with
`s ↦ Λ_s(v)` entire for every `v ∈ V`. The printed (An″) asserts that such a family exists;
Theorem 6.4 of [IndFunct] fixes one ("`Λ_s` as in (An″)"), so the statement `def` takes the
family as a parameter. Statement `def` of a named hypothesis (conventions §4.0, class (i)); trust
`-`. -/
def AnSecond (G : CWGlobalization V Vinf) (σ : H → Vinf →L[ℂ] Vinf) (ψ : ℂ → H → ℂ)
    (Λ : ℂ → Vinf →L[ℂ] ℂ) : Prop :=
  (∀ s, Λ s ∈ homH σ (ψ s)) ∧ (∀ s, Λ s ≠ 0) ∧ ∀ v, Differentiable ℂ fun s => Λ s (G.j v)

/-- **Theorem 6.4 of [IndFunct]**, (i)–(iv).
Hypotheses: `V^∞` the Casselman–Wallach globalization (`G`, standing assumption of
Section 6.1 of [IndFunct], density an encoding property, D-InducedFunctionals-09); the
differentiation step (`hdiff`, formalization gap D-InducedFunctionals-10); (An″) for `Λ` (`hAn`,
class (i)); `η_s ∈ Hom_{𝔥,L}(V, ψ_s)` with
`s ↦ η_s(v)` entire; `dim Hom_{𝔥,L}(V, ψ_s) ≤ 1` for `s ∉ E`, `E` with empty interior (closedness of `E`
is not needed). Conclusions: there is an entire `a` with
* (i) `η_s = a(s) Λ_s|_V` for every `s`;
* (ii) `η_s` extends to the continuous `H`-equivariant functional `a(s) Λ_s` on `V^∞`;
* (iii) `dim Hom_{𝔥,L}(V, ψ_s) ≥ 1` for every `s`, `= 1` for `s ∉ E`;
* (iv) `η_{s₀} ≠ 0` ⇒ `a(s₀) ≠ 0` and `Λ_{s₀}|_V = a(s₀)⁻¹ η_{s₀}`.
Trust: a* (no input; open formalization gap
D-InducedFunctionals-10). Conditional on: (An″). -/
theorem rigidity (G : CWGlobalization V Vinf)
    (hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf G.j Λ ∈ homHL ρh (dψ s) ρL ε)
    {Λ : ℂ → Vinf →L[ℂ] ℂ} (hAn : AnSecond G σ ψ Λ)
    {η : ℂ → Module.Dual ℂ V} (hηW : ∀ s, η s ∈ homHL ρh (dψ s) ρL ε)
    (hη : ∀ v, Differentiable ℂ fun s => η s v)
    {E : Set ℂ} (hE : interior E = ∅)
    (hdim : ∀ s ∉ E, Module.rank ℂ (homHL ρh (dψ s) ρL ε) ≤ 1) :
    ∃ a : ℂ → ℂ, Differentiable ℂ a ∧
      (∀ s, η s = a s • resInf G.j (Λ s)) ∧
      (∀ s, a s • Λ s ∈ homH σ (ψ s) ∧ η s = resInf G.j (a s • Λ s)) ∧
      ((∀ s, 1 ≤ Module.rank ℂ (homHL ρh (dψ s) ρL ε)) ∧
        ∀ s ∉ E, Module.rank ℂ (homHL ρh (dψ s) ρL ε) = 1) ∧
      (∀ s, η s ≠ 0 → a s ≠ 0 ∧ resInf G.j (Λ s) = (a s)⁻¹ • η s) := by
  obtain ⟨hΛH, hΛ0, hΛ⟩ := hAn
  obtain ⟨a, ha, heq, hge, hiv⟩ := route2_rigidity_charHom (Λ := fun s => resInf G.j (Λ s))
    (fun s => hdiff s _ (hΛH s)) hηW hΛ hη
    (fun s => resInf_ne_zero G.dense (hΛ0 s))
    (interior_eq_empty_iff_dense_compl.1 hE) hdim
  refine ⟨a, ha, heq, fun s => ⟨Submodule.smul_mem _ _ (hΛH s), by rw [heq s, map_smul]⟩,
    ⟨hge, fun s hs => le_antisymm (hdim s hs) (hge s)⟩, hiv⟩

/-- **Theorem 6.4 of [IndFunct], final sentence** (supplement). If moreover `Λ_s(v₀) = 1` for all
`s`, then
`a(s) = η_s(v₀)`; in particular `a` is a polynomial if `s ↦ η_s(v₀)` is. Here `a` is any function with
`η_s = a(s) Λ_s|_V` for all `s` (as produced by `rigidity`). -/
theorem rigidity_supplement {j : V →ₗ[ℂ] Vinf} {Λ : ℂ → Vinf →L[ℂ] ℂ} {η : ℂ → Module.Dual ℂ V}
    {a : ℂ → ℂ}
    (heq : ∀ s, η s = a s • resInf j (Λ s)) {v₀ : V} (hv₀ : ∀ s, Λ s (j v₀) = 1) :
    (∀ s, a s = η s v₀) ∧ (∀ p : ℂ[X], (∀ s, η s v₀ = p.eval s) → ∀ s, a s = p.eval s) := by
  have h : ∀ s, a s = η s v₀ := fun s => by rw [heq s]; simp [hv₀ s]
  exact ⟨h, fun p hp s => (h s).trans (hp s)⟩

end Rigidity

section Bundles

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V)
  (dψ : ℂ → ιh → ℂ) (ε : ιL → ℂ)
  {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} (σ : H → Vinf →L[ℂ] Vinf) (ψ : ℂ → H → ℂ)

/-- The data of (An″) (Lemma 2.31 of [IndFunct]): the functionals `Λ_s` on `V^∞`, continuous
by type, and the vector `x₁ ∈ V`. Their properties (a)–(c) are the input
`Hyp.JacquetRankinSelbergFunctionals`. -/
structure JacquetFamily (V Vinf : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup Vinf]
    [Module ℂ Vinf] [TopologicalSpace Vinf] where
  /-- the functionals `Λ_s` on `V^∞`, continuous by type -/
  Λ : ℂ → Vinf →L[ℂ] ℂ
  /-- (b): the vector `x₁ ∈ V` -/
  x₁ : V

/-- The family `η_s = η_{𝔥,0}` attached to `χ_s` (Lemma 2.29 of [IndFunct]). Its properties
are the inputs `Deferred.EtaEquivariant`, `Deferred.EtaFamilyPolynomial`,
`Deferred.EtaBottomConstant`, `Deferred.EtaBottomNonzero`. -/
structure EtaFamily (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- the family `η_s = η_{𝔥,0}` attached to `χ_s` -/
  η : ℂ → Module.Dual ℂ V

variable {ρh ρL dψ ε σ ψ}

/-- The exceptional set of `Deferred.MultOneOffE` is closed, with dense complement and empty
interior (from `cosetUnion_props`). Trust: d/c* (its use of `MultOneOffE` leaves
`ρh`, `ρL`, `dψ`, `ε` free: Q2, D-InducedFunctionals-13).
-/
theorem isClosed_dense_of_multOneOffE {E : Set ℂ} (hE : MultOneOffE ρh ρL dψ ε E) :
    IsClosed E ∧ Dense Eᶜ ∧ interior E = ∅ := by
  obtain ⟨n, q, b, hq, rfl⟩ := hE.cosets
  obtain ⟨h1, -, h2, h3⟩ := cosetUnion_props hq b
  exact ⟨h1, h2, h3⟩

/-- **Corollary 6.7 of [IndFunct]**, assembly. From the globalization (`G`,
D-InducedFunctionals-09), the differentiation step (`hdiff`, formalization gap
D-InducedFunctionals-10), Jacquet's family (`J`, `hJ`: Lemma 2.31 of [IndFunct], through
which (An″) holds with `x₁`), the polynomial family
`η_s` (`Η`, `hΗ`, `hΗp`) and multiplicity one off `E` (`hE`):
* `E` is closed with dense complement (and empty interior);
* `dim Hom_{𝔥,L}(V, ψ_s) = 1` for `s ∉ E`, and `≥ 1` for every `s`;
* there is a polynomial `a` with `η_s = a(s) Λ_s|_V` for every `s ∈ ℂ` and `a(s) = η_s(x₁)`;
* for every `s`, `η_s` extends to the continuous `H`-equivariant functional `a(s) Λ_s` on `V^∞`.
`corC_hypC` extracts (C) at `s = 0`. That `a ≠ 0` is not claimed ([IndFunct]: Corollary 6.23 of [IndFunct] (ii),
not formalized). The printed Hypothesis (T) is not expressible on these data and not a hypothesis
(D-InducedFunctionals-48).
Trust: d/c*. `Hyp` inputs: `JacquetRankinSelbergFunctionals`.
`Deferred` inputs: `EtaEquivariant` (T-InducedFunctionals-03), `EtaFamilyPolynomial`
(T-InducedFunctionals-04), `MultOneOffE` (T-InducedFunctionals-05). Formalization gap:
`hdiff` (D-InducedFunctionals-10). -/
theorem corC (G : CWGlobalization V Vinf)
    (hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf G.j Λ ∈ homHL ρh (dψ s) ρL ε)
    (J : JacquetFamily V Vinf) (hJ : JacquetRankinSelbergFunctionals σ ψ G.j J.Λ J.x₁)
    (Η : EtaFamily V) (hΗ : EtaEquivariant ρh ρL dψ ε Η.η) (hΗp : EtaFamilyPolynomial Η.η)
    {E : Set ℂ} (hE : MultOneOffE ρh ρL dψ ε E) :
    (IsClosed E ∧ Dense Eᶜ) ∧
      (∀ s ∉ E, Module.rank ℂ (homHL ρh (dψ s) ρL ε) = 1) ∧
      (∀ s, 1 ≤ Module.rank ℂ (homHL ρh (dψ s) ρL ε)) ∧
      ∃ a : ℂ[X], (∀ s, Η.η s = a.eval s • resInf G.j (J.Λ s)) ∧
        (∀ s, a.eval s = Η.η s J.x₁) ∧
        (∀ s, a.eval s • J.Λ s ∈ homH σ (ψ s) ∧ Η.η s = resInf G.j (a.eval s • J.Λ s)) := by
  obtain ⟨hEc, hEd, hEi⟩ := isClosed_dense_of_multOneOffE hE
  have hΛ0 : ∀ s, J.Λ s ≠ 0 := fun s h => by simpa [h] using hJ.normalized s
  have hΛent : ∀ v, Differentiable ℂ fun s => J.Λ s (G.j v) := fun v => by
    obtain ⟨p, hp⟩ := hJ.poly v
    simpa only [hp] using p.differentiable
  have hηent : ∀ v, Differentiable ℂ fun s => Η.η s v := fun v => by
    obtain ⟨p, hp⟩ := hΗp.poly v
    simpa only [hp] using p.differentiable
  obtain ⟨a, -, heq, -, ⟨hge, hone⟩, -⟩ :=
    rigidity G hdiff ⟨hJ.equivariant, hΛ0, hΛent⟩ hΗ.mem hηent hEi hE.rank_le_one
  obtain ⟨hsup, hpoly⟩ := rigidity_supplement heq hJ.normalized
  obtain ⟨p, hp⟩ := hΗp.poly J.x₁
  have hap : ∀ s, a s = p.eval s := hpoly p hp
  refine ⟨⟨hEc, hEd⟩, hone, hge, p, fun s => by rw [← hap s]; exact heq s,
    fun s => by rw [← hap s]; exact hsup s, fun s => ?_⟩
  rw [← hap s]
  exact ⟨Submodule.smul_mem _ _ (hJ.equivariant s), by rw [heq s, map_smul]⟩

/-- **(C)**, the "in particular" of Corollary 6.7 of [IndFunct]: `η_{𝔥,0} = η_0` extends to a continuous
`H`-equivariant
functional on `V^∞` (namely `a(0) Λ_0`). Trust: d/c*; the inputs
and the formalization gap of `corC`. -/
theorem corC_hypC (G : CWGlobalization V Vinf)
    (hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf G.j Λ ∈ homHL ρh (dψ s) ρL ε)
    (J : JacquetFamily V Vinf) (hJ : JacquetRankinSelbergFunctionals σ ψ G.j J.Λ J.x₁)
    (Η : EtaFamily V) (hΗ : EtaEquivariant ρh ρL dψ ε Η.η) (hΗp : EtaFamilyPolynomial Η.η)
    {E : Set ℂ} (hE : MultOneOffE ρh ρL dψ ε E) :
    ∃ Λ' ∈ homH σ (ψ 0), Η.η 0 = resInf G.j Λ' := by
  obtain ⟨-, -, -, a, -, -, hext⟩ := corC G hdiff J hJ Η hΗ hΗp hE
  exact ⟨_, (hext 0).1, (hext 0).2⟩

/-- **Corollary 6.8 of [IndFunct]**, without "`⊆ Image(Ind)`" (that is
Corollary 4.3 of [IndFunct], not formalized). Under the hypotheses of `corC`, if the restriction of
`η_s` to the bottom
layer `B` does not depend on `s` (`hbottom`, second assertion of Lemma 2.29 of [IndFunct])
and is non-zero
(`hB0`, from Theorem 5.7 of [IndFunct] when `Hom_L(B, ε) ≠ 0`; a hypothesis here), then `a` is a
non-zero constant `c`,
and for every `s`: `η_s = c Λ_s|_V`, `Λ_s|_V = c⁻¹ η_s`, and `Λ_s|_B ≠ 0`. Trust: d/c*; the inputs
and the formalization gap of `corC`, and the `Deferred` inputs
`EtaBottomConstant` (T-InducedFunctionals-06), `EtaBottomNonzero` (T-InducedFunctionals-07).
`EtaBottomNonzero` replaces the printed hypothesis `Hom_L(B, ε) ≠ 0` (D-InducedFunctionals-03). -/
theorem corCbottom (G : CWGlobalization V Vinf)
    (hdiff : ∀ s, ∀ Λ ∈ homH σ (ψ s), resInf G.j Λ ∈ homHL ρh (dψ s) ρL ε)
    (J : JacquetFamily V Vinf) (hJ : JacquetRankinSelbergFunctionals σ ψ G.j J.Λ J.x₁)
    (Η : EtaFamily V) (hΗ : EtaEquivariant ρh ρL dψ ε Η.η) (hΗp : EtaFamilyPolynomial Η.η)
    {E : Set ℂ} (hE : MultOneOffE ρh ρL dψ ε E) (B : Submodule ℂ V)
    (hbottom : EtaBottomConstant Η.η B) (hB0 : EtaBottomNonzero Η.η B) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, Η.η s = c • resInf G.j (J.Λ s) ∧ resInf G.j (J.Λ s) = c⁻¹ • Η.η s ∧
      ∃ b ∈ B, J.Λ s (G.j b) ≠ 0 := by
  obtain ⟨-, -, -, a, heq, -, -⟩ := corC G hdiff J hJ Η hΗ hΗp hE
  obtain ⟨b, hb, hb0⟩ := hB0.exists_ne_zero
  have hne : ∀ s, a.eval s ≠ 0 := fun s h0 => by
    have := LinearMap.congr_fun (heq s) b
    rw [h0, zero_smul, hbottom.restrict_eq s b hb] at this
    exact hb0 this
  obtain ⟨c, hc, hac⟩ := exists_const_of_forall_eval_ne_zero hne
  refine ⟨c, hc, fun s => ?_⟩
  have h1 : Η.η s = c • resInf G.j (J.Λ s) := by rw [heq s, hac s]
  refine ⟨h1, by rw [h1, smul_smul, inv_mul_cancel₀ hc, one_smul], b, hb, fun h => hb0 ?_⟩
  have := LinearMap.congr_fun h1 b
  rw [← hbottom.restrict_eq s b hb, this]
  simp [h]

end Bundles

end AutomorphicPeriods.InducedFunctionals.Route2
