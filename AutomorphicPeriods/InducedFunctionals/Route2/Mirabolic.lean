module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fin.Rev

/-!
# (Tr) for Rankin–Selberg — the mirabolic normal form

Paper label: Lemma 6.5 of [IndFunct], normal-form part.

All statements are over an arbitrary field `K` and for every `N` (Lemma 6.5 of [IndFunct]:
`K = ℂ`, `N = n + 1`).
Coordinates: `𝔟` = upper triangular matrices (`BlockTriangular X id`); for a
permutation `σ` of `Fin N`, `Ad(w)𝔟` = `{X | BlockTriangular X σ.symm}`, i.e. `X(σ i, σ j) = 0` for
`j < i` (`blockTriangular_symm_iff`); so `bw σ` is `𝔟 ∩ Ad(w)𝔟`, the Lie algebra of the stabilizer
`B ∩ wBw⁻¹` of the pair of flags `(F_std, wF_std)`, and the group stabilizer is `bw σ` intersected
with `GL_N`. `𝟙_β` is `ind β`.

Formalized: the stabilizer computation of the proof completely (rank-one trace-one idempotent `X` in
`𝔟 ∩ Ad(w)𝔟` killing `𝟙_β`, the cocharacter `τ(t) = 1 + (t−1)X` with values in the stabilizer and
`det τ(t) = t`, when `(w, β) ≠ (w₀, [N])`; trivial stabilizer, in the group and in the Lie algebra,
when `(w, β) = (w₀, [N])`); the torus normalization; the determinant identity of the first paragraph
of the proof. Hence (Tr) with `m_y = 1` is proved on normal forms; (Tr) for RS holds modulo the
items below. Not formalized: `Lie Stab(F_std, wF_std, 𝟙_β) =
{X ∈ 𝔟 ∩ Ad(w)𝔟 : X 𝟙_β = 0}` (a step of the proof); uniqueness of the open orbit and
"Conjugate back" (transport of `τ`, of the trivial stabilizer and of `det` to an arbitrary point of `S`,
and from general `(v, P)` to `(e_N, K^n)`, i.e. transitivity of `GL_N` on pairs `v ∉ P`);
the product over places; the Bruhat decomposition of `GL_N`-orbits on `Fl × Fl`,
the identification of flag stabilizers with `B ∩ wBw⁻¹`, the orbit bijection of the first paragraph
of the proof, the orbit count `N!·2^N`, openness of the `(w₀, [N])` orbit by dimension, and the
passage to `GL_n(ℂ)²` at complex places (a factor-wise statement, `τ = (τ₁, 1)`).
-/

@[expose] public section

open Matrix

namespace AutomorphicPeriods.InducedFunctionals.Route2

variable {K : Type*} [Field K] {N : ℕ}

/-- `𝔟 ∩ Ad(w)𝔟` for the permutation `σ` (Lemma 6.5 of [IndFunct]): upper triangular, and
upper triangular
after conjugation by `σ`. -/
def bw (σ : Equiv.Perm (Fin N)) (X : Matrix (Fin N) (Fin N) K) : Prop :=
  X.BlockTriangular id ∧ X.BlockTriangular σ.symm

/-- The second condition of `bw` is upper triangularity of `X(σ i, σ j)` (conjugation by the
permutation matrix of `σ`). -/
theorem blockTriangular_symm_iff (σ : Equiv.Perm (Fin N)) (X : Matrix (Fin N) (Fin N) K) :
    X.BlockTriangular σ.symm ↔ (X.submatrix σ σ).BlockTriangular id := by
  constructor
  · intro h i j hij
    simpa using h (i := σ i) (j := σ j) (by simpa using hij)
  · intro h i j hij
    simpa using h (i := σ.symm i) (j := σ.symm j) hij

/-- `𝔟 ∩ Ad(w)𝔟` is a unital associative subalgebra (Lemma 6.5 of [IndFunct]).
-/
theorem bw_one (σ : Equiv.Perm (Fin N)) : bw σ (1 : Matrix (Fin N) (Fin N) K) :=
  ⟨blockTriangular_one, blockTriangular_one⟩

theorem bw_mul {σ : Equiv.Perm (Fin N)} {X Y : Matrix (Fin N) (Fin N) K} (hX : bw σ X)
    (hY : bw σ Y) : bw σ (X * Y) :=
  ⟨hX.1.mul hY.1, hX.2.mul hY.2⟩

theorem bw_add {σ : Equiv.Perm (Fin N)} {X Y : Matrix (Fin N) (Fin N) K} (hX : bw σ X)
    (hY : bw σ Y) : bw σ (X + Y) :=
  ⟨hX.1.add hY.1, hX.2.add hY.2⟩

theorem bw_smul {σ : Equiv.Perm (Fin N)} (c : K) {X : Matrix (Fin N) (Fin N) K} (hX : bw σ X) :
    bw σ (c • X) :=
  ⟨fun _ _ h => by simp [hX.1 h], fun _ _ h => by simp [hX.2 h]⟩

/-- The torus lies in `B ∩ wBw⁻¹`. -/
theorem bw_diagonal (σ : Equiv.Perm (Fin N)) (d : Fin N → K) : bw σ (diagonal d) :=
  ⟨blockTriangular_diagonal d, blockTriangular_diagonal d⟩

/-- `𝟙_β = Σ_{i ∈ β} e_i` (Lemma 6.5 of [IndFunct]). -/
def ind (β : Finset (Fin N)) : Fin N → K := fun i => if i ∈ β then 1 else 0

/-- A rank-one idempotent: `X = u wᵀ` with `wᵀu = 1`. -/
def IsRankOneIdem (X : Matrix (Fin N) (Fin N) K) : Prop :=
  ∃ u w : Fin N → K, X = vecMulVec u w ∧ w ⬝ᵥ u = 1

theorem IsRankOneIdem.mul_self {X : Matrix (Fin N) (Fin N) K} (h : IsRankOneIdem X) :
    X * X = X := by
  obtain ⟨u, w, rfl, hwu⟩ := h
  ext i j
  simp only [mul_apply, vecMulVec_apply]
  calc ∑ k, u i * w k * (u k * w j) = u i * (∑ k, w k * u k) * w j := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = u i * w j := by rw [show ∑ k, w k * u k = w ⬝ᵥ u from rfl, hwu, mul_one]

theorem IsRankOneIdem.trace_eq_one {X : Matrix (Fin N) (Fin N) K} (h : IsRankOneIdem X) :
    X.trace = 1 := by
  obtain ⟨u, w, rfl, hwu⟩ := h
  rw [trace_vecMulVec, dotProduct_comm, hwu]

theorem IsRankOneIdem.rank_eq_one {X : Matrix (Fin N) (Fin N) K} (h : IsRankOneIdem X) :
    X.rank = 1 := by
  obtain ⟨u, w, rfl, hwu⟩ := h
  refine le_antisymm (rank_vecMulVec_le u w) ?_
  rw [Nat.one_le_iff_ne_zero, Matrix.rank, Ne, Submodule.finrank_eq_zero]
  intro hbot
  have hmem : (vecMulVec u w) *ᵥ u ∈ LinearMap.range (vecMulVec u w).mulVecLin := ⟨u, rfl⟩
  rw [hbot, Submodule.mem_bot, vecMulVec_mulVec, hwu] at hmem
  have hu : u = 0 := by simpa using hmem
  simp [hu] at hwu

/-- The matrix determinant lemma for `τ(t) = 1 + (t−1)X`: `det τ(t) = t`. -/
theorem IsRankOneIdem.det_tau {X : Matrix (Fin N) (Fin N) K} (h : IsRankOneIdem X) (t : K) :
    (1 + (t - 1) • X).det = t := by
  obtain ⟨u, w, rfl, hwu⟩ := h
  have : (t - 1) • vecMulVec u w = replicateCol Unit ((t - 1) • u) * replicateRow Unit w := by
    rw [← vecMulVec_eq]; ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [this, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hwu]
  simp

theorem tau_mul {X : Matrix (Fin N) (Fin N) K} (hX : X * X = X) (s t : K) :
    (1 + (s - 1) • X) * (1 + (t - 1) • X) = 1 + (s * t - 1) • X := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hX, add_assoc]
  rw [← add_smul, ← add_smul]
  congr 2; ring

/-- The cocharacter `τ : K^× → GL_N(K)`, `τ(t) = 1 + (t−1)X`, for an idempotent `X`. -/
noncomputable def tauHom (X : Matrix (Fin N) (Fin N) K) (hX : X * X = X) :
    Kˣ →* GL (Fin N) K where
  toFun t :=
    { val := 1 + ((t : K) - 1) • X
      inv := 1 + ((t⁻¹ : Kˣ) - 1 : K) • X
      val_inv := by rw [tau_mul hX]; simp
      inv_val := by rw [tau_mul hX]; simp }
  map_one' := by ext1; simp
  map_mul' s t := by ext1; simp [tau_mul hX]

theorem tauHom_apply (X : Matrix (Fin N) (Fin N) K) (hX : X * X = X) (t : Kˣ) :
    ((tauHom X hX t : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = 1 + ((t : K) - 1) • X := rfl

/-- A rank-one matrix `e_i wᵀ` lies in `𝔟 ∩ Ad(w)𝔟` if every `b` with `w_b ≠ 0` satisfies `¬ b < i`
and `¬ σ⁻¹ b < σ⁻¹ i`. -/
theorem bw_vecMulVec_single (σ : Equiv.Perm (Fin N)) (i : Fin N) (w : Fin N → K)
    (hw : ∀ b, w b ≠ 0 → ¬ b < i ∧ ¬ σ.symm b < σ.symm i) :
    bw σ (vecMulVec (Pi.single i 1) w) := by
  constructor
  · intro a b hab
    simp only [vecMulVec_apply, Pi.single_apply]
    split_ifs with ha
    · subst ha; by_contra hne; exact (hw b (by simpa using hne)).1 hab
    · simp
  · intro a b hab
    simp only [vecMulVec_apply, Pi.single_apply]
    split_ifs with ha
    · subst ha; by_contra hne; exact (hw b (by simpa using hne)).2 hab
    · simp

/-- **Lemma 6.5 of [IndFunct], stabilizer, boundary case.** If `β ≠ [N]`, or `𝔟 ∩ Ad(w)𝔟`
contains a root
vector `E_ij` (`i < j`, `σ⁻¹ i < σ⁻¹ j`), there is a rank-one idempotent `X ∈ 𝔟 ∩ Ad(w)𝔟` of trace
`1` with `X 𝟙_β = 0`, and `τ(t) = 1 + (t−1)X` is a cocharacter `K^× → GL_N(K)` with values in
`B ∩ wBw⁻¹`, fixing `𝟙_β`, with `det τ(t) = t`. -/
theorem exists_trace_one_cocharacter (σ : Equiv.Perm (Fin N)) (β : Finset (Fin N))
    (h : β ≠ Finset.univ ∨ ∃ i j, i < j ∧ σ.symm i < σ.symm j) :
    ∃ X : Matrix (Fin N) (Fin N) K, IsRankOneIdem X ∧ X.rank = 1 ∧ X.trace = 1 ∧ bw σ X ∧
      X *ᵥ ind β = 0 ∧ ∃ hX : X * X = X, ∀ t : Kˣ,
        ((tauHom X hX t : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = 1 + ((t : K) - 1) • X ∧
        bw σ (tauHom X hX t : Matrix (Fin N) (Fin N) K) ∧
        (tauHom X hX t : Matrix (Fin N) (Fin N) K) *ᵥ ind β = ind β ∧
        (tauHom X hX t : Matrix (Fin N) (Fin N) K).det = t := by
  have main : ∃ X : Matrix (Fin N) (Fin N) K, IsRankOneIdem X ∧ bw σ X ∧ X *ᵥ ind β = 0 := by
    by_cases hβ : β = Finset.univ
    · -- `β = [N]`: `X = E_ii − E_ij` for a root vector `E_ij ∈ 𝔟 ∩ Ad(w)𝔟`
      obtain ⟨i, j, hij, hσ⟩ := h.resolve_left (not_not.2 hβ)
      subst hβ
      have hne : i ≠ j := hij.ne
      refine ⟨vecMulVec (Pi.single i 1) (Pi.single i 1 - Pi.single j 1),
        ⟨_, _, rfl, by simp [hne.symm]⟩, ?_, ?_⟩
      · refine bw_vecMulVec_single σ i _ fun b hb => ?_
        by_cases hbi : b = i
        · subst hbi; exact ⟨lt_irrefl _, lt_irrefl _⟩
        · have : b = j := by
            by_contra hbj; exact hb (by simp [hbi, hbj])
          subst this; exact ⟨not_lt.2 hij.le, not_lt.2 hσ.le⟩
      · rw [vecMulVec_mulVec]
        have : (Pi.single i 1 - Pi.single j 1 : Fin N → K) ⬝ᵥ ind Finset.univ = 0 := by
          simp [ind, sub_dotProduct]
        rw [this]; simp
    · -- `β ≠ [N]`: `X = E_kk`, `k ∉ β`
      obtain ⟨k, hk⟩ : ∃ k, k ∉ β := by
        by_contra hc; push Not at hc; exact hβ (Finset.eq_univ_of_forall hc)
      refine ⟨vecMulVec (Pi.single k 1) (Pi.single k 1), ⟨_, _, rfl, by simp⟩, ?_, ?_⟩
      · refine bw_vecMulVec_single σ k _ fun b hb => ?_
        have : b = k := by by_contra hbk; exact hb (by simp [hbk])
        subst this; exact ⟨lt_irrefl _, lt_irrefl _⟩
      · rw [vecMulVec_mulVec]
        have : Pi.single k (1 : K) ⬝ᵥ ind β = 0 := by simp [ind, hk]
        rw [this]; simp
  obtain ⟨X, hR, hB, hk⟩ := main
  refine ⟨X, hR, hR.rank_eq_one, hR.trace_eq_one, hB, hk, hR.mul_self, fun t => ⟨rfl, ?_, ?_, ?_⟩⟩
  · rw [tauHom_apply]; exact bw_add (bw_one σ) (bw_smul _ hB)
  · rw [tauHom_apply, add_mulVec, one_mulVec, smul_mulVec, hk, smul_zero, add_zero]
  · rw [tauHom_apply, hR.det_tau]

/-- `𝔟 ∩ Ad(w)𝔟` contains no root vector `E_ij`, `i < j`, iff `w = w₀`
(the remaining case `w = w₀` of the proof of
Lemma 6.5 of [IndFunct]). -/
theorem no_root_iff_eq_revPerm (σ : Equiv.Perm (Fin N)) :
    (¬ ∃ i j, i < j ∧ σ.symm i < σ.symm j) ↔ σ = Fin.revPerm := by
  constructor
  · intro h
    push Not at h
    have hanti : StrictAnti σ.symm := fun i j hij =>
      lt_of_le_of_ne (h i j hij) fun he => hij.ne (σ.symm.injective he.symm)
    have hmono : StrictMono (Fin.rev ∘ σ.symm) := fun i j hij => Fin.rev_lt_rev.2 (hanti hij)
    have hid := hmono.eq_id
    have : σ.symm = Fin.revPerm := by
      ext1 i; have := congrFun hid i; simp only [Function.comp_apply, id] at this
      rw [Fin.revPerm_apply, ← Fin.rev_rev (σ.symm i), this]
    rw [← Equiv.symm_symm σ, this, Fin.revPerm_symm]
  · rintro rfl ⟨i, j, hij, h⟩
    simp only [Fin.revPerm_symm, Fin.revPerm_apply] at h
    exact absurd (Fin.rev_lt_rev.1 h) (not_lt.2 hij.le)

/-- In the case `w = w₀` the algebra `𝔟 ∩ Ad(w₀)𝔟` is the diagonal algebra `𝔱`. -/
theorem bw_revPerm_diag {X : Matrix (Fin N) (Fin N) K} (hX : bw Fin.revPerm X) {i j : Fin N}
    (hij : i ≠ j) : X i j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hX.2 (by simpa [Fin.revPerm_symm] using Fin.rev_lt_rev.2 h)
  · exact hX.1 h

/-- **Lemma 6.5 of [IndFunct], stabilizer, open case.** For `(w, β) = (w₀, [N])` the
stabilizer is trivial: an
element of `B ∩ w₀Bw₀⁻¹` fixing `𝟙` is `1`, and an element of `𝔟 ∩ Ad(w₀)𝔟` killing `𝟙` is `0`. -/
theorem open_stabilizer_trivial :
    (∀ g : Matrix (Fin N) (Fin N) K, bw Fin.revPerm g → g *ᵥ ind Finset.univ = ind Finset.univ →
      g = 1) ∧
    (∀ X : Matrix (Fin N) (Fin N) K, bw Fin.revPerm X → X *ᵥ ind Finset.univ = 0 → X = 0) := by
  have hdiag : ∀ g : Matrix (Fin N) (Fin N) K, bw Fin.revPerm g →
      ∀ i, (g *ᵥ ind Finset.univ) i = g i i := by
    intro g hg i
    simp only [mulVec, dotProduct, ind, Finset.mem_univ, ite_true, mul_one]
    rw [Finset.sum_eq_single i (fun j _ hji => bw_revPerm_diag hg (Ne.symm hji)) (by simp)]
  constructor
  · intro g hg hfix
    ext i j
    by_cases hij : i = j
    · subst hij; have := congrFun hfix i; rw [hdiag g hg] at this; simpa [ind] using this
    · rw [bw_revPerm_diag hg hij]; simp [one_apply, hij]
  · intro X hX hk
    ext i j
    by_cases hij : i = j
    · subst hij; have := congrFun hk i; rw [hdiag X hX] at this; simpa using this
    · rw [bw_revPerm_diag hX hij]; simp

/-- **Lemma 6.5 of [IndFunct], stabilizer, dichotomy.** Every normal form `(F_std, wF_std,
𝟙_β)` is either the
open one `(w₀, [N])`, or satisfies the hypothesis of `exists_trace_one_cocharacter`. -/
theorem open_or_boundary (σ : Equiv.Perm (Fin N)) (β : Finset (Fin N)) :
    (σ = Fin.revPerm ∧ β = Finset.univ) ∨
      (β ≠ Finset.univ ∨ ∃ i j, i < j ∧ σ.symm i < σ.symm j) := by
  by_cases hβ : β = Finset.univ
  · by_cases h : ∃ i j, i < j ∧ σ.symm i < σ.symm j
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨(no_root_iff_eq_revPerm σ).1 h, hβ⟩
  · exact Or.inr (Or.inl hβ)

/-- **Lemma 6.5 of [IndFunct], torus normalization.** Every `v ∈ K^N` is `t 𝟙_β` for
`β` the support
of `v` and `t` an invertible diagonal matrix (which lies in `B ∩ wBw⁻¹` by `bw_diagonal`). -/
theorem exists_diagonal_mulVec_ind [DecidableEq K] (v : Fin N → K) :
    ∃ d : Fin N → K, (∀ i, d i ≠ 0) ∧
      diagonal d *ᵥ ind (Finset.univ.filter fun i => v i ≠ 0) = v := by
  refine ⟨fun i => if v i = 0 then 1 else v i, fun i => by dsimp only; split_ifs with h <;> simp [h], ?_⟩
  ext i
  rw [mulVec_diagonal]
  by_cases h : v i = 0 <;> simp [ind, h]

/-- **Lemma 6.5 of [IndFunct], determinant.** With `K^N = K^n ⊕ K e_N`
(`Fin n ⊕ Unit`), an element
`g` preserving the hyperplane `K^n` and fixing `e_N` has `det g = det (g|_{K^n})`; so `ν = det_n`
corresponds to `det_N`. -/
theorem det_eq_det_hyperplane {n : ℕ} (g : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K)
    (hP : g.toBlocks₂₁ = 0) (hv : g *ᵥ Pi.single (Sum.inr ()) 1 = Pi.single (Sum.inr ()) 1) :
    g.det = g.toBlocks₁₁.det := by
  have h22 : g.toBlocks₂₂ = 1 := by
    ext a b
    have := congrFun hv (Sum.inr a)
    simp [mulVec_single] at this
    simpa [toBlocks₂₂, Subsingleton.elim a (), Subsingleton.elim b ()] using this
  rw [← fromBlocks_toBlocks g, hP, h22, det_fromBlocks_zero₂₁, det_one, mul_one]
  simp

end AutomorphicPeriods.InducedFunctionals.Route2
