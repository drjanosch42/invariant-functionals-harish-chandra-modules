module

public import AutomorphicPeriods.InducedFunctionals.Weights.Sl2String
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Lemma 2.26 of [IndFunct]

Paper label: Lemma 2.26 of [IndFunct].

Statement of [IndFunct]: `𝔤` complex reductive with an involution `θ`, `𝔤 = 𝔨 ⊕ 𝔰`, `𝔮′ = 𝔩′ ⊕ 𝔲′` a `θ`-stable parabolic,
`𝔱 ⊆ 𝔩′ ∩ 𝔨` a Cartan subalgebra of `𝔨`, `2ρ(𝔲′ ∩ 𝔰)` the sum of the weights of `𝔱` on `𝔲′ ∩ 𝔰` with multiplicity.
Then `2ρ(𝔲′ ∩ 𝔰)(H_α) ≥ 0` for every `α ∈ Δ(𝔲′ ∩ 𝔨, 𝔱)`.

Lean form (`rhodominant`, `rhodominant_weights`):

| [IndFunct] | Lean |
|---|---|
| `𝔤` complex reductive | `𝔤` a finite-dimensional Lie algebra over an algebraically closed field `k` of characteristic `0` (reductivity is not used) |
| `θ` an involution, `𝔨`, `𝔰` its eigenspaces | `θ : 𝔤 →ₗ⁅k⁆ 𝔤` a Lie algebra endomorphism, `kFix θ = {θx = x}`, `sFix θ = {θx = −x}` (`θ² = 1` is not used) |
| `𝔮′ = 𝔩′ ⊕ 𝔲′` `θ`-stable parabolic | subspaces `𝔩′`, `𝔲′` with `[𝔩′, 𝔲′] ⊆ 𝔲′`, `[𝔲′, 𝔲′] ⊆ 𝔲′` (parabolicity and `θ`-stability are not used) |
| `𝔱 ⊆ 𝔩′ ∩ 𝔨` Cartan in `𝔨` | a subspace `𝔱 ≤ 𝔩′ ⊓ kFix θ` (the Cartan property is used in [IndFunct] only to produce the triple, which is a hypothesis here) |
| `α ∈ Δ(𝔲′ ∩ 𝔨, 𝔱)`, an `𝔰𝔩₂`-triple `(E, H_α, F)`, `E ∈ 𝔨_α`, `F ∈ 𝔨_{−α}` | `IsSl2Triple H E F` (Mathlib) with `H ∈ 𝔱`, `E ∈ 𝔲′ ⊓ kFix θ`; `F ∈ 𝔤` arbitrary (`F ∈ 𝔨` is not used) |
| `2ρ(𝔲′ ∩ 𝔰)(H_α) = tr(ad H_α | U) ≥ 0` | `∃ n : ℕ, tr(ad H | 𝔲′ ⊓ sFix θ) = n` (`rhodominant`); and, for a weight-space decomposition `U = ⊕_β U_β` of `𝔱`, `Σ_β dim U_β · β(H) = tr(ad H | U)` (`sum_weights_eq_trace`), so `2ρ(𝔲′ ∩ 𝔰)(H) ∈ ℕ` (`rhodominant_weights`) |

The existence of the triple for a root `α` of the Cartan subalgebra `𝔱` of the reductive `𝔨` in `𝔲′ ∩ 𝔨` is standard
structure theory, not a literature input of [IndFunct]; it is an explicit argument here. The proof differs from [IndFunct]'s (which
uses bijectivity of `(ad E)^j : 𝔰_{−j} → 𝔰_j`, i.e. complete reducibility): it is the `𝔰𝔩₂` trace theorem
`trace_restrict_nat` of `Sl2String.lean`, applied to `ad` on all of `𝔤`.

No `axiom`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Weights

open Module LinearMap LieAlgebra

variable {k 𝔤 : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- `𝔨`: the fixed points of `θ`. -/
def kFix (θ : 𝔤 →ₗ⁅k⁆ 𝔤) : Submodule k 𝔤 := ker ((θ : 𝔤 →ₗ[k] 𝔤) - LinearMap.id)

/-- `𝔰`: the `(−1)`-eigenspace of `θ`. -/
def sFix (θ : 𝔤 →ₗ⁅k⁆ 𝔤) : Submodule k 𝔤 := ker ((θ : 𝔤 →ₗ[k] 𝔤) + LinearMap.id)

theorem mem_kFix {θ : 𝔤 →ₗ⁅k⁆ 𝔤} {x : 𝔤} : x ∈ kFix θ ↔ θ x = x := by
  simp [kFix, sub_eq_zero]

theorem mem_sFix {θ : 𝔤 →ₗ⁅k⁆ 𝔤} {x : 𝔤} : x ∈ sFix θ ↔ θ x = -x := by
  simp [sFix, add_eq_zero_iff_eq_neg]

/-- `[𝔨, 𝔰] ⊆ 𝔰`. -/
theorem lie_mem_sFix {θ : 𝔤 →ₗ⁅k⁆ 𝔤} {x y : 𝔤} (hx : x ∈ kFix θ) (hy : y ∈ sFix θ) : ⁅x, y⁆ ∈ sFix θ := by
  rw [mem_kFix] at hx; rw [mem_sFix] at hy ⊢
  rw [LieHom.map_lie, hx, hy, lie_neg]

/-- `ad` of an `𝔰𝔩₂`-triple is an `𝔰𝔩₂`-triple of operators. -/
theorem isSl2Ops_ad {H E F : 𝔤} (t : IsSl2Triple H E F) : IsSl2Ops (ad k 𝔤 H) (ad k 𝔤 E) (ad k 𝔤 F) where
  hE v := by
    simp only [ad_apply]
    rw [leibniz_lie H E v, t.lie_h_e_smul k, smul_lie, add_comm]
  hF v := by
    simp only [ad_apply]
    rw [leibniz_lie H F v, t.lie_lie_smul_f k, neg_lie, smul_lie, neg_add_eq_sub]
  hEF v := by
    simp only [ad_apply]
    rw [leibniz_lie E F v, t.lie_e_f, add_comm]

/-- `U = 𝔲′ ∩ 𝔰` is `ad H`-stable for `H ∈ 𝔱 ⊆ 𝔩′ ∩ 𝔨`. -/
theorem adH_stable (θ : 𝔤 →ₗ⁅k⁆ 𝔤) {𝔩' 𝔲' 𝔱 : Submodule k 𝔤} (hlu : ∀ x ∈ 𝔩', ∀ y ∈ 𝔲', ⁅x, y⁆ ∈ 𝔲')
    (ht : 𝔱 ≤ 𝔩' ⊓ kFix θ) {H : 𝔤} (hH : H ∈ 𝔱) :
    𝔲' ⊓ sFix θ ≤ (𝔲' ⊓ sFix θ).comap (ad k 𝔤 H) := by
  intro y hy
  obtain ⟨hyu, hys⟩ := Submodule.mem_inf.mp hy
  obtain ⟨hHl, hHk⟩ := Submodule.mem_inf.mp (ht hH)
  exact Submodule.mem_inf.mpr ⟨hlu H hHl y hyu, lie_mem_sFix hHk hys⟩

/-- `U = 𝔲′ ∩ 𝔰` is `ad E`-stable for `E ∈ 𝔲′ ∩ 𝔨`. -/
theorem adE_stable (θ : 𝔤 →ₗ⁅k⁆ 𝔤) {𝔲' : Submodule k 𝔤} (huu : ∀ x ∈ 𝔲', ∀ y ∈ 𝔲', ⁅x, y⁆ ∈ 𝔲')
    {E : 𝔤} (hE : E ∈ 𝔲' ⊓ kFix θ) : 𝔲' ⊓ sFix θ ≤ (𝔲' ⊓ sFix θ).comap (ad k 𝔤 E) := by
  intro y hy
  obtain ⟨hyu, hys⟩ := Submodule.mem_inf.mp hy
  obtain ⟨hEu, hEk⟩ := Submodule.mem_inf.mp hE
  exact Submodule.mem_inf.mpr ⟨huu E hEu y hyu, lie_mem_sFix hEk hys⟩

/-- **Lemma 2.26 of [IndFunct]**, trace form:
`tr(ad H_α | 𝔲′ ∩ 𝔰) ∈ ℕ`, in particular `≥ 0`. See the module docstring for the dictionary.
Trust: a* (open gap D-InducedFunctionals-20). -/
theorem rhodominant [IsAlgClosed k] [CharZero k] [FiniteDimensional k 𝔤] (θ : 𝔤 →ₗ⁅k⁆ 𝔤)
    {𝔩' 𝔲' 𝔱 : Submodule k 𝔤} (hlu : ∀ x ∈ 𝔩', ∀ y ∈ 𝔲', ⁅x, y⁆ ∈ 𝔲')
    (huu : ∀ x ∈ 𝔲', ∀ y ∈ 𝔲', ⁅x, y⁆ ∈ 𝔲') (ht : 𝔱 ≤ 𝔩' ⊓ kFix θ)
    {H E F : 𝔤} (t : IsSl2Triple H E F) (hH : H ∈ 𝔱) (hE : E ∈ 𝔲' ⊓ kFix θ) :
    ∃ n : ℕ, trace k ↥(𝔲' ⊓ sFix θ) ((ad k 𝔤 H).restrict (adH_stable θ hlu ht hH)) = n :=
  trace_restrict_nat (isSl2Ops_ad t) _ _ (adE_stable θ huu hE)

/-- **`2ρ(U)(H)` is the trace.** If `U = ⊕_β U_β` (internal direct sum of finitely many subspaces, `Fintype ι`) and
`f` acts on `U_β` by the scalar `c β`, then `tr(f|_U) = Σ_β c β · dim U_β`. With `c β = β(H)` for the weights `β` of
`𝔱` this is "`2ρ(U)(H) = tr(ad H | U)`", the first equality of the display in the proof of
Lemma 2.26 of [IndFunct]. -/
theorem sum_weights_eq_trace {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : End k V) (N : ι → Submodule k V) (hN : DirectSum.IsInternal N)
    (c : ι → k) (hc : ∀ i, ∀ x ∈ N i, f x = c i • x) :
    trace k V f = ∑ i, c i * finrank k (N i) := by
  have hf : ∀ i, Set.MapsTo f (N i) (N i) := fun i x hx => by
    rw [SetLike.mem_coe, hc i x hx]; exact Submodule.smul_mem _ _ hx
  rw [trace_eq_sum_trace_restrict hN hf]
  exact Finset.sum_congr rfl fun i _ => trace_restrict_eq_smul f (c i) (N i) (hf i) (hc i)

/-- **Lemma 2.26 of [IndFunct]**, weight form: for a decomposition `𝔲′ ∩ 𝔰 = ⊕_β U_β`
into weight spaces of
`𝔱` (`[t, x] = β(t) x` for `t ∈ 𝔱`, `x ∈ U_β`), `2ρ(𝔲′ ∩ 𝔰)(H_α) = Σ_β dim U_β · β(H_α)` is a natural number.
-/
theorem rhodominant_weights [IsAlgClosed k] [CharZero k] [FiniteDimensional k 𝔤] (θ : 𝔤 →ₗ⁅k⁆ 𝔤)
    {𝔩' 𝔲' 𝔱 : Submodule k 𝔤} (hlu : ∀ x ∈ 𝔩', ∀ y ∈ 𝔲', ⁅x, y⁆ ∈ 𝔲')
    (huu : ∀ x ∈ 𝔲', ∀ y ∈ 𝔲', ⁅x, y⁆ ∈ 𝔲') (ht : 𝔱 ≤ 𝔩' ⊓ kFix θ)
    {H E F : 𝔤} (t : IsSl2Triple H E F) (hH : H ∈ 𝔱) (hE : E ∈ 𝔲' ⊓ kFix θ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → 𝔤 → k) (N : ι → Submodule k ↥(𝔲' ⊓ sFix θ))
    (hN : DirectSum.IsInternal N) (hβ : ∀ i, ∀ s ∈ 𝔱, ∀ x ∈ N i, ⁅s, (x : 𝔤)⁆ = β i s • (x : 𝔤)) :
    ∃ n : ℕ, ∑ i, β i H * finrank k (N i) = n := by
  obtain ⟨n, hn⟩ := rhodominant θ hlu huu ht t hH hE
  refine ⟨n, ?_⟩
  rw [← hn, sum_weights_eq_trace _ N hN (fun i => β i H)]
  intro i x hx
  apply Subtype.ext
  simp [hβ i H hH x hx]

end AutomorphicPeriods.InducedFunctionals.Weights
