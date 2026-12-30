module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Additivity of the trace on short exact sequences

Linear-algebra input for the `𝔰𝔩₂` argument of Lemma 2.26 of [IndFunct]
(`Sl2String.lean`), which computes
`tr(ad H_α | U)` by peeling off subspaces and quotients. Mathlib (v4.35 tree) has the trace of a direct sum of
invariant subspaces (`LinearMap.trace_eq_sum_trace_restrict`) but not the trace of an endomorphism with an invariant
subspace in terms of the subspace and the quotient; it is proved here from a complement
(`Submodule.quotientEquivOfIsCompl`).

* `trace_eq_restrict_add_mapQ`: `tr f = tr(f|_W) + tr(f on V/W)` for `W` invariant.
* `trace_eq_add_of_exact`: the same for an abstract short exact sequence `0 → W' → V → V' → 0` with intertwiners.
* `finrank_map_add_finrank_inf_ker`: rank–nullity for the restriction of a map to a submodule.
* `trace_restrict_eq_kernel_add`: the recursion
  `tr(H|_X) = tr(H|_{X ∩ ker E}) + tr(H|_{E X}) − 2 dim E X` when `HE − EH = 2E` and `X` is `H`, `E`-stable.

No hypothesis, no `axiom`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Weights

open Module LinearMap

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Trace of a restriction does not depend on the proof of invariance, and is transported along an equality of
submodules. -/
theorem trace_restrict_congr (f : End k V) {p q : Submodule k V} (h : p = q) (hp : p ≤ p.comap f)
    (hq : q ≤ q.comap f) : trace k p (f.restrict hp) = trace k q (f.restrict hq) := by
  subst h; rfl

/-- The subspaces in `trace_restrict_eq_kernel_add` are `H`-stable. -/
theorem inf_ker_stable (H E : End k V) (hHE : ∀ v, H (E v) = E (H v) + (2 : k) • E v)
    (X : Submodule k V) (hXH : X ≤ X.comap H) : X ⊓ ker E ≤ (X ⊓ ker E).comap H := by
  intro x hx
  obtain ⟨hxX, hxk⟩ := Submodule.mem_inf.mp hx
  rw [mem_ker] at hxk
  refine Submodule.mem_comap.mpr (Submodule.mem_inf.mpr ⟨hXH hxX, ?_⟩)
  have h := hHE x
  rw [hxk, map_zero, smul_zero, add_zero] at h
  rw [mem_ker]
  exact h.symm

/-- `E X` is `H`-stable. -/
theorem map_stable (H E : End k V) (hHE : ∀ v, H (E v) = E (H v) + (2 : k) • E v)
    (X : Submodule k V) (hXH : X ≤ X.comap H) : X.map E ≤ (X.map E).comap H := by
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.mem_comap.mpr ?_
  rw [hHE]
  exact Submodule.add_mem _ (Submodule.mem_map_of_mem (hXH hx))
    (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hx))

variable [FiniteDimensional k V]

/-- **Additivity of the trace.** For `W` invariant under `f`, `tr f = tr(f|_W) + tr(f̄)`, `f̄` the induced map on
`V/W`. -/
theorem trace_eq_restrict_add_mapQ (f : End k V) (W : Submodule k V) (hW : W ≤ W.comap f) :
    trace k V f = trace k W (f.restrict hW) + trace k (V ⧸ W) (W.mapQ W f hW) := by
  obtain ⟨C, hC⟩ := W.exists_isCompl
  set pW := W.projectionOnto C hC
  set pC := C.projectionOnto W hC.symm
  have hid := Submodule.subtype_comp_projectionOnto_add_eq_id hC
  have h1 : trace k V f = trace k V (f ∘ₗ (W.subtype ∘ₗ pW)) + trace k V (f ∘ₗ (C.subtype ∘ₗ pC)) := by
    rw [← map_add, ← comp_add, hid, comp_id]
  have h2 : trace k V (f ∘ₗ (W.subtype ∘ₗ pW)) = trace k W (f.restrict hW) := by
    rw [← comp_assoc, trace_comp_comm']
    congr 1
    ext x
    simp only [coe_comp, Function.comp_apply, Submodule.coe_subtype, coe_restrict_apply, pW]
    rw [Submodule.projectionOnto_apply_of_mem_left hC (hW x.2)]
  have h3 : trace k V (f ∘ₗ (C.subtype ∘ₗ pC)) = trace k (V ⧸ W) (W.mapQ W f hW) := by
    rw [← comp_assoc, trace_comp_comm', ← trace_conj' (W.mapQ W f hW) (Submodule.quotientEquivOfIsCompl W C hC)]
    congr 1
  rw [h1, h2, h3]

/-- **Additivity of the trace on a short exact sequence.** Let `ι : W' → V` be injective, `q : V → V'` surjective
with `range ι = ker q`, and `fW`, `f`, `f'` endomorphisms intertwined by `ι` and `q`. Then
`tr f = tr fW + tr f'`. -/
theorem trace_eq_add_of_exact {W' V' : Type*} [AddCommGroup W'] [Module k W'] [AddCommGroup V'] [Module k V']
    (ι : W' →ₗ[k] V) (q : V →ₗ[k] V') (hι : Function.Injective ι) (hq : Function.Surjective q)
    (hex : range ι = ker q) (fW : End k W') (f : End k V) (f' : End k V')
    (hιf : ∀ w, ι (fW w) = f (ι w)) (hqf : ∀ v, q (f v) = f' (q v)) :
    trace k V f = trace k W' fW + trace k V' f' := by
  have hW : ker q ≤ (ker q).comap f := fun v hv => by
    simp only [Submodule.mem_comap, mem_ker] at hv ⊢
    rw [hqf, hv, map_zero]
  rw [trace_eq_restrict_add_mapQ f (ker q) hW]
  congr 1
  · -- `W' ≃ ker q`
    let e : W' ≃ₗ[k] ker q := (LinearEquiv.ofInjective ι hι).trans (LinearEquiv.ofEq _ _ hex)
    rw [← trace_conj' fW e]
    congr 1
    ext x
    obtain ⟨w, rfl⟩ := e.surjective x
    simp only [LinearEquiv.conj_apply, coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, coe_restrict_apply]
    simp [e, hιf]
  · let e : (V ⧸ ker q) ≃ₗ[k] V' := q.quotKerEquivOfSurjective hq
    rw [← trace_conj' (Submodule.mapQ (ker q) (ker q) f hW) e]
    congr 1
    ext x
    obtain ⟨v, rfl⟩ := hq x
    have hv : e.symm (q v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [LinearEquiv.conj_apply, coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hv,
      Submodule.mapQ_apply]
    exact hqf v

/-- **Rank–nullity on a submodule**: `dim f(X) + dim (X ∩ ker f) = dim X`. -/
theorem finrank_map_add_finrank_inf_ker {V₂ : Type*} [AddCommGroup V₂] [Module k V₂] (f : V →ₗ[k] V₂)
    (X : Submodule k V) : finrank k (X.map f) + finrank k ↥(X ⊓ ker f) = finrank k X := by
  have h := finrank_range_add_finrank_ker (f.domRestrict X)
  rw [range_domRestrict] at h
  rw [← h]
  congr 1
  rw [ker_domRestrict]
  have : X ⊓ ker f = ((ker f).comap X.subtype).map X.subtype := by
    rw [Submodule.map_comap_subtype]
  rw [this, Submodule.finrank_map_subtype_eq]

/-- Trace of a scalar restriction. -/
theorem trace_restrict_eq_smul (f : End k V) (c : k) (X : Submodule k V) (hX : X ≤ X.comap f)
    (hc : ∀ x ∈ X, f x = c • x) : trace k X (f.restrict hX) = c * finrank k X := by
  have : f.restrict hX = c • (1 : End k X) := by
    ext x; simp [hc x x.2]
  rw [this, map_smul, trace_one, smul_eq_mul]

/-- **The kernel recursion.** Let `H E : End V` with `HE − EH = 2E` and `X` stable under `H` and `E`. Then `X ∩ ker E`
and `E X` are `H`-stable and
`tr(H|_X) = tr(H|_{X ∩ ker E}) + tr(H|_{E X}) − 2 dim E X`.
(`E : X/(X ∩ ker E) ≅ E X` intertwines `H + 2` with `H`.) -/
theorem trace_restrict_eq_kernel_add (H E : End k V) (hHE : ∀ v, H (E v) = E (H v) + (2 : k) • E v)
    (X : Submodule k V) (hXH : X ≤ X.comap H)
    (hK : X ⊓ ker E ≤ (X ⊓ ker E).comap H) (hR : X.map E ≤ (X.map E).comap H) :
    trace k X (H.restrict hXH) =
      trace k ↥(X ⊓ ker E) (H.restrict hK) + trace k ↥(X.map E) (H.restrict hR)
        - 2 * finrank k ↥(X.map E) := by
  have hrec := trace_eq_add_of_exact (W' := ↥(X ⊓ ker E)) (V' := ↥(X.map E))
    (Submodule.inclusion inf_le_left) (E.submoduleMap X) (Submodule.inclusion_injective _)
    (E.submoduleMap_surjective X) ?_ (H.restrict hK) (H.restrict hXH)
    (H.restrict hR - (2 : k) • 1) ?_ ?_
  · rw [hrec, map_sub, map_smul, trace_one, smul_eq_mul]; ring
  · ext x
    simp only [mem_range, mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      simpa [LinearMap.submoduleMap] using (Submodule.mem_inf.mp y.2).2
    · intro hx
      refine ⟨⟨x, Submodule.mem_inf.mpr ⟨x.2, ?_⟩⟩, rfl⟩
      have := congrArg Subtype.val hx
      simpa [LinearMap.submoduleMap] using this
  · intro w; rfl
  · intro v
    apply Subtype.ext
    simp [LinearMap.submoduleMap, hHE]

end Field

end AutomorphicPeriods.InducedFunctionals.Weights
