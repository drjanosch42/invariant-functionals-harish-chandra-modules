module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The exceptional set and polynomials

Source: [IndFunct]:
Theorem 6.1 of [IndFunct] (the exceptional set `E` is a finite union of cosets of
the groups `(c m_y)⁻¹ℤ`, `E_y = {s : s c m_y + c_y ∈ ℤ}`), Theorem 6.4 of [IndFunct] (`E` closed
with empty interior), Corollary 6.7 of [IndFunct] (`E` a finite union of cosets of `ℤ`), and the sentence
"a polynomial without zeros in `ℂ` is constant" (proofs of Lemma 3.3 of [MultOne], and
Corollary 6.8 of [IndFunct]).

* `cosetSet q b = {s | ∃ k : ℤ, q * s + b = k}`; for `q ≠ 0` it is the coset `(k − b)/q`, `k ∈ ℤ`, of
  `q⁻¹ℤ`. With `q = c m_y`, `b = c_y` it is `E_y` of the proof of
  Theorem 6.1 of [IndFunct].
* `cosetUnion`: a finite union of such sets (indexed by `Fin n`); it is closed, countable, and has dense
  complement (hence empty interior).
* `eq_C_of_forall_eval_ne_zero`: a complex polynomial without zeros is constant (FTA, `Complex.exists_root`).
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Route2

open Polynomial

/-- `{s ∈ ℂ | q s + b ∈ ℤ}`: for `q = c m_y`, `b = c_y` the set `E_y` of the proof of
Theorem 6.1 of [IndFunct], a coset of `(c m_y)⁻¹ℤ`. -/
def cosetSet (q b : ℂ) : Set ℂ := {s | ∃ k : ℤ, q * s + b = k}

/-- A finite union of sets `cosetSet (q i) (b i)`. -/
def cosetUnion {n : ℕ} (q b : Fin n → ℂ) : Set ℂ := ⋃ i, cosetSet (q i) (b i)

theorem cosetSet_eq_range {q : ℂ} (hq : q ≠ 0) (b : ℂ) :
    cosetSet q b = Set.range fun k : ℤ => ((k : ℂ) - b) / q := by
  ext s
  simp only [cosetSet, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk]; field_simp; ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by field_simp; ring⟩

/-- For `q ≠ 0`, `cosetSet q b` is countable. -/
theorem cosetSet_countable {q : ℂ} (hq : q ≠ 0) (b : ℂ) : (cosetSet q b).Countable := by
  rw [cosetSet_eq_range hq]
  exact Set.countable_range _

/-- `cosetSet q b` is closed: the preimage of the closed set `ℤ ⊂ ℂ` under `s ↦ q s + b`. -/
theorem cosetSet_isClosed (q b : ℂ) : IsClosed (cosetSet q b) := by
  have : cosetSet q b = (fun s => q * s + b) ⁻¹' Set.range ((↑) : ℤ → ℂ) := by
    ext s; simp [cosetSet, eq_comm]
  rw [this]
  exact Complex.isClosed_range_intCast.preimage (by fun_prop)

/-- **Coset lemma.** A finite union `E` of cosets `cosetSet (q i) (b i)` with all `q i ≠ 0` is closed,
countable, has dense complement and empty interior (Theorem 6.1 of [IndFunct]: "a
discrete set, a finite
union of cosets", as it enters Theorem 6.4 of [IndFunct]: "closed with empty interior"). -/
theorem cosetUnion_props {n : ℕ} {q : Fin n → ℂ} (hq : ∀ i, q i ≠ 0) (b : Fin n → ℂ) :
    IsClosed (cosetUnion q b) ∧ (cosetUnion q b).Countable ∧ Dense (cosetUnion q b)ᶜ ∧
      interior (cosetUnion q b) = ∅ := by
  have hc : (cosetUnion q b).Countable := Set.countable_iUnion fun i => cosetSet_countable (hq i) (b i)
  have hd : Dense (cosetUnion q b)ᶜ := hc.dense_compl ℂ
  exact ⟨isClosed_iUnion_of_finite fun i => cosetSet_isClosed _ _, hc, hd,
    interior_eq_empty_iff_dense_compl.2 hd⟩

/-- A complex polynomial without zeros is constant (proofs of Lemma 3.3 of [MultOne] and
Corollary 6.8 of [IndFunct]). -/
theorem eq_C_of_forall_eval_ne_zero {p : ℂ[X]} (hp : ∀ s, p.eval s ≠ 0) : p = C (p.coeff 0) := by
  refine eq_C_of_degree_le_zero (not_lt.1 fun hdeg => ?_)
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  exact hp z hz

/-- Variant: a polynomial function `s ↦ p(s)` without zeros is a non-zero constant. -/
theorem exists_const_of_forall_eval_ne_zero {p : ℂ[X]} (hp : ∀ s, p.eval s ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, p.eval s = c := by
  have hC := eq_C_of_forall_eval_ne_zero hp
  refine ⟨p.coeff 0, ?_, fun s => ?_⟩
  · have := hp 0
    rwa [hC, eval_C] at this
  · rw [hC, eval_C, coeff_C_zero]

end AutomorphicPeriods.InducedFunctionals.Route2
