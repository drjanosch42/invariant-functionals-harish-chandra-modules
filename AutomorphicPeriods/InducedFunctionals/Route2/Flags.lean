module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Complete flags of `K^N` and the standard flag `F_std`

Paper label: Lemma 6.5 of [IndFunct], proof, steps (1)–(2): the flag variety `Fl_N` and the
`GL_N`-action on it.

A complete flag of `K^N` is a monotone chain `F_0 ≤ … ≤ F_N` of subspaces with `dim F_i = i`
(`Flag`). `Flag.ofGL g` is the flag `F_i = ⟨g e_k : k < i⟩` of the columns of `g ∈ GL_N(K)`, and
`Flag.std = Flag.ofGL 1` the standard flag. `Flag.smul g F` is the translate of `F` by `g`. The
adapted-basis lemma (`Flag.exists_ofGL_eq`: every complete flag is `ofGL g`) identifies `Fl_N(K)` with
`GL_N(K)/B(K)`; `Flag.ofGL_eq_ofGL_iff` is `gB = hB ↔ h⁻¹g ∈ B`, `B` the upper triangular matrices
(`BlockTriangular id`). All over an arbitrary field `K`.
-/

@[expose] public section

open Matrix

namespace AutomorphicPeriods.InducedFunctionals.Route2

variable {K : Type*} [Field K] {N : ℕ}

/-- The extension by zero `K^i → K^N`. -/
def extZero (i : Fin (N + 1)) : (Fin i → K) →ₗ[K] (Fin N → K) where
  toFun x := fun j => if h : j.val < i.val then x ⟨j, h⟩ else 0
  map_add' x y := by ext j; by_cases h : j.val < i.val <;> simp [h]
  map_smul' c x := by ext j; by_cases h : j.val < i.val <;> simp [h]

theorem extZero_injective (i : Fin (N + 1)) : Function.Injective (extZero (K := K) i) := by
  intro x y hxy
  ext ⟨k, hk⟩
  have h := congrFun hxy ⟨k, lt_of_lt_of_le hk (Nat.le_of_lt_succ i.2)⟩
  simpa [extZero, hk] using h

/-- The standard flag: `⟨e_k : k < i⟩ = {x | x_j = 0 for j ≥ i}`. -/
def stdFlag (i : Fin (N + 1)) : Submodule K (Fin N → K) := LinearMap.range (extZero i)

theorem mem_stdFlag {i : Fin (N + 1)} {x : Fin N → K} :
    x ∈ stdFlag i ↔ ∀ j : Fin N, i.val ≤ j.val → x j = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ j hj
    simp [extZero, not_lt.2 hj]
  · intro h
    refine ⟨fun k => x ⟨k, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ i.2)⟩, ?_⟩
    ext j
    by_cases hj : j.val < i.val
    · simp [extZero, hj]
    · simp [extZero, hj, h j (not_lt.1 hj)]

theorem stdFlag_mono : Monotone (stdFlag (K := K) (N := N)) := by
  intro i j hij x hx
  rw [mem_stdFlag] at hx ⊢
  exact fun k hk => hx k (le_trans (Fin.le_def.1 hij) hk)

theorem finrank_stdFlag (i : Fin (N + 1)) : Module.finrank K (stdFlag (K := K) i) = i := by
  rw [stdFlag, LinearMap.finrank_range_of_inj (extZero_injective i)]
  simp

/-- A complete flag `F_0 ≤ … ≤ F_N` of `K^N`, `dim F_i = i` (a point of `Fl_N(K)`). -/
@[ext] structure Flag (K : Type*) [Field K] (N : ℕ) where
  F : Fin (N + 1) → Submodule K (Fin N → K)
  mono : Monotone F
  finrank_eq : ∀ i, Module.finrank K (F i) = i


theorem Flag.eq_bot (F : Flag K N) : F.F 0 = ⊥ :=
  Submodule.finrank_eq_zero.1 (by simpa using F.finrank_eq 0)

theorem Flag.exists_mem_succ_not_mem (F : Flag K N) (k : Fin N) :
    ∃ x, x ∈ F.F k.succ ∧ x ∉ F.F k.castSucc := by
  by_contra hcon
  push Not at hcon
  have hle : F.F k.succ ≤ F.F k.castSucc := fun x hx => hcon x hx
  have h1 := Submodule.finrank_mono hle
  have h2 := F.finrank_eq k.succ
  have h3 := F.finrank_eq k.castSucc
  simp only [Fin.val_succ, Fin.val_castSucc] at h2 h3
  omega

theorem Flag.succ_eq_sup (F : Flag K N) (k : Fin N) {x : Fin N → K} (h1 : x ∈ F.F k.succ)
    (h2 : x ∉ F.F k.castSucc) : F.F k.succ = Submodule.span K {x} ⊔ F.F k.castSucc := by
  have hle : Submodule.span K {x} ⊔ F.F k.castSucc ≤ F.F k.succ :=
    sup_le (Submodule.span_le.2 (by simpa using h1)) (F.mono (Fin.castSucc_le_succ k))
  have hlt : F.F k.castSucc < Submodule.span K {x} ⊔ F.F k.castSucc := by
    refine lt_of_le_of_ne le_sup_right fun h => h2 ?_
    rw [h]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  have h4 := Submodule.finrank_mono hle
  have h5 := F.finrank_eq k.succ
  have h6 := F.finrank_eq k.castSucc
  simp only [Fin.val_succ, Fin.val_castSucc] at h5 h6
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Translate of a subspace by `g ∈ GL_N(K)`. -/
def glMap (g : GL (Fin N) K) (S : Submodule K (Fin N → K)) : Submodule K (Fin N → K) :=
  S.map (Matrix.mulVecLin (g : Matrix (Fin N) (Fin N) K))

theorem mulVecLin_injective (g : GL (Fin N) K) :
    Function.Injective (Matrix.mulVecLin (g : Matrix (Fin N) (Fin N) K)) := by
  intro x y h
  have := congrArg (Matrix.mulVec (↑g⁻¹ : Matrix (Fin N) (Fin N) K)) h
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.coe_units_inv] using this

theorem finrank_glMap (g : GL (Fin N) K) (S : Submodule K (Fin N → K)) :
    Module.finrank K (glMap g S) = Module.finrank K S := by
  unfold glMap
  exact (Submodule.equivMapOfInjective _ (mulVecLin_injective g) S).finrank_eq.symm

theorem glMap_mul (g h : GL (Fin N) K) (S : Submodule K (Fin N → K)) :
    glMap (g * h) S = glMap g (glMap h S) := by
  unfold glMap
  rw [Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp]

theorem glMap_one (S : Submodule K (Fin N → K)) : glMap (1 : GL (Fin N) K) S = S := by
  unfold glMap
  simp

/-- The flag of the columns of `g`: `F_i = ⟨g e_k : k < i⟩`. -/
def Flag.ofGL (g : GL (Fin N) K) : Flag K N where
  F i := glMap g (stdFlag i)
  mono := fun _ _ h => Submodule.map_mono (stdFlag_mono h)
  finrank_eq i := by rw [finrank_glMap, finrank_stdFlag]

/-- The standard flag `F_std`. -/
def Flag.std : Flag K N := Flag.ofGL 1

/-- The action of `GL_N(K)` on `Fl_N(K)`. -/
def Flag.smul (g : GL (Fin N) K) (F : Flag K N) : Flag K N where
  F i := glMap g (F.F i)
  mono := fun _ _ h => Submodule.map_mono (F.mono h)
  finrank_eq i := by rw [finrank_glMap, F.finrank_eq]

theorem Flag.smul_smul (g h : GL (Fin N) K) (F : Flag K N) :
    (F.smul h).smul g = F.smul (g * h) := by
  ext1; funext i; simp [Flag.smul, glMap_mul]

theorem Flag.smul_one (F : Flag K N) : F.smul 1 = F := by
  ext1; funext i; simp [Flag.smul, glMap_one]

theorem Flag.smul_ofGL (g h : GL (Fin N) K) : (Flag.ofGL h).smul g = Flag.ofGL (g * h) := by
  ext1; funext i; simp [Flag.smul, Flag.ofGL, glMap_mul]

/-- `u` fixes the standard flag iff `u` is upper triangular. -/
theorem glMap_std_iff (u : GL (Fin N) K) :
    (∀ i, glMap u (stdFlag i) = stdFlag i) ↔ (u : Matrix (Fin N) (Fin N) K).BlockTriangular id := by
  constructor
  · intro h r j hrj
    have hj : (Pi.single j (1 : K) : Fin N → K) ∈ stdFlag (K := K) ⟨j.val + 1, by omega⟩ := by
      rw [mem_stdFlag]
      intro c hc
      have : c ≠ j := fun e => by subst e; simp at hc
      simp [this]
    have hm : (u : Matrix (Fin N) (Fin N) K) *ᵥ Pi.single j 1 ∈
        stdFlag (K := K) ⟨j.val + 1, by omega⟩ := by
      rw [← h ⟨j.val + 1, by omega⟩]; exact ⟨_, hj, rfl⟩
    rw [mem_stdFlag] at hm
    have := hm r (by simpa using hrj)
    simpa [Matrix.mulVec_single_one] using this
  · intro h i
    have hle : glMap u (stdFlag i) ≤ stdFlag i := by
      rintro _ ⟨x, hx, rfl⟩
      replace hx : x ∈ stdFlag i := hx
      rw [mem_stdFlag] at hx ⊢
      intro r hr
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c.val < i.val
      · rw [h (show c < r from Fin.lt_def.2 (lt_of_lt_of_le hc hr))]; simp
      · rw [hx c (not_lt.1 hc)]; simp
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_glMap])

theorem Flag.ofGL_eq_ofGL_iff (a b : GL (Fin N) K) :
    Flag.ofGL a = Flag.ofGL b ↔ ((a⁻¹ * b : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).BlockTriangular id := by
  rw [← glMap_std_iff]
  have key : ∀ i, glMap (a⁻¹ * b) (stdFlag i) = stdFlag i ↔ glMap b (stdFlag i) = glMap a (stdFlag i) := by
    intro i
    rw [glMap_mul]
    constructor
    · intro h
      have := congrArg (glMap a) h
      rwa [← glMap_mul, mul_inv_cancel, glMap_one] at this
    · intro h; rw [h, ← glMap_mul, inv_mul_cancel, glMap_one]
  simp only [key]
  constructor
  · intro h i; exact (congrArg (fun F : Flag K N => F.F i) h).symm
  · intro h; ext1; funext i; exact (h i).symm

theorem stdFlag_eq_span (i : Fin (N + 1)) :
    stdFlag (K := K) i = Submodule.span K ((fun k : Fin N => (Pi.single k 1 : Fin N → K)) ''
      {k | k.val < i.val}) := by
  apply le_antisymm
  · intro x hx
    rw [mem_stdFlag] at hx
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k.val < i.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, by ext j; simp [Pi.single_apply, eq_comm]⟩)
    · rw [hx k (not_lt.1 hk)]; simp
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, mem_stdFlag]
    intro j hj
    have : j ≠ k := fun e => by subst e; exact absurd hk (not_lt.2 hj)
    simp [this]

/-- Adapted basis: every complete flag of `K^N` is the flag of the columns of some `g ∈ GL_N(K)`. -/
theorem Flag.exists_ofGL_eq (F : Flag K N) : ∃ g : GL (Fin N) K, Flag.ofGL g = F := by
  classical
  have hex := F.exists_mem_succ_not_mem
  choose u hu1 hu2 using hex
  have hspan : ∀ i : Fin (N + 1), Submodule.span K (u '' {k | k.val < i.val}) = F.F i := by
    intro i
    induction i using Fin.induction with
    | zero =>
      simp [F.eq_bot]
    | succ i ih =>
      have hset : {k : Fin N | k.val < (i.succ).val} = insert i {k : Fin N | k.val < (i.castSucc).val} := by
        ext k; simp only [Fin.val_succ, Fin.val_castSucc, Set.mem_ofPred_eq, Set.mem_insert_iff,
          Fin.ext_iff]; omega
      rw [hset, Set.image_insert_eq, Submodule.span_insert, ih]
      exact (F.succ_eq_sup i (hu1 i) (hu2 i)).symm
  have htop : Submodule.span K (Set.range u) = ⊤ := by
    have h := hspan (Fin.last N)
    have hF : F.F (Fin.last N) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simp [F.finrank_eq])
    rw [hF] at h
    rw [← h]; congr 1; ext x; simp [Fin.is_lt]
  set M : Matrix (Fin N) (Fin N) K := Matrix.of fun r k => u k r with hM
  have hcol : M.col = u := by funext k; ext r; simp [hM, Matrix.col]
  have hind : LinearIndependent K u :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq htop.symm) (by simp)
  have hunit : IsUnit M := by
    rw [← Matrix.linearIndependent_col_iff_isUnit, hcol]; exact hind
  let g : GL (Fin N) K := hunit.unit
  have hg : (g : Matrix (Fin N) (Fin N) K) = M := hunit.unit_spec
  refine ⟨g, ?_⟩
  ext1; funext i
  show glMap g (stdFlag i) = F.F i
  rw [← hspan i, stdFlag_eq_span]
  unfold glMap
  rw [Submodule.map_span, ← Set.image_comp]
  congr 1
  ext x; simp only [Set.mem_image, Function.comp]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, by simp [hg, hcol]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, by simp [hg, hcol]⟩

end AutomorphicPeriods.InducedFunctionals.Route2
