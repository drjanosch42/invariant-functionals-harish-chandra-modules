module

public import AutomorphicPeriods.InducedFunctionals.Route2.Flags

/-!
# A common adapted basis for two complete flags

Paper label: Lemma 6.5 of [IndFunct], proof: "The `GL_N`-orbits on
`Fl_N × Fl_N` are the Bruhat cells, with representatives `(F_std, wF_std)`."

`Flag.exists_common`: for complete flags `F, F'` of `K^N` over a field there are `g ∈ GL_N(K)` and a
permutation `σ` of `{0,…,N−1}` with `F = g F_std` and `F' = g (wF_std)`, `wF_std = ofGL P_σ`, `P_σ`
the permutation matrix with columns `e_{σ l}`. This is the content of the Bruhat decomposition used in
the lemma (relative position of two flags), proved by induction on the step `F'_j → F'_{j+1}`: one
column of an `F`-adapted basis is replaced by a vector of `F'_{j+1} ∖ F'_j` (an upper triangular
change of basis). No analytic input; arbitrary field.
-/

@[expose] public section

open Matrix

namespace AutomorphicPeriods.InducedFunctionals.Route2

variable {K : Type*} [Field K] {N : ℕ}

/-- The permutation matrix `P_σ` with columns `e_{σ l}`, as an element of `GL_N(K)`. -/
def permGL (σ : Equiv.Perm (Fin N)) : GL (Fin N) K where
  val := Matrix.of fun i l => if i = σ l then 1 else 0
  inv := Matrix.of fun i l => if i = σ.symm l then 1 else 0
  val_inv := by
    ext i l
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [Equiv.eq_symm_apply]
    · intro j _ hj
      have : i ≠ σ j := fun h => hj (by rw [h]; simp)
      simp [this]
    · simp
  inv_val := by
    ext i l
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro j _ hj
      have : i ≠ σ.symm j := fun h => hj (by rw [h]; simp)
      simp [this]
    · simp

theorem permGL_mulVec_single (σ : Equiv.Perm (Fin N)) (l : Fin N) :
    ((permGL σ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ Pi.single l 1 = Pi.single (σ l) 1 := by
  rw [Matrix.mulVec_single_one]
  ext i
  simp [permGL, Matrix.col, Pi.single_apply]

/-- The span of the coordinate vectors `e_c`, `c ∈ T`. -/
def coordSpan (T : Set (Fin N)) : Submodule K (Fin N → K) :=
  Submodule.span K ((fun c : Fin N => (Pi.single c 1 : Fin N → K)) '' T)

theorem mem_coordSpan_of_forall {T : Set (Fin N)} {y : Fin N → K}
    (h : ∀ r, r ∉ T → y r = 0) : y ∈ coordSpan (K := K) T := by
  classical
  rw [pi_eq_sum_univ y]
  refine Submodule.sum_mem _ fun r _ => ?_
  by_cases hr : r ∈ T
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, by ext j; simp [Pi.single_apply, eq_comm]⟩)
  · rw [h r hr]; simp

theorem glMap_coordSpan_fixed (u : GL (Fin N) K) {T : Set (Fin N)}
    (h : ∀ c ∈ T, (u : Matrix (Fin N) (Fin N) K) *ᵥ Pi.single c 1 = Pi.single c 1) :
    glMap u (coordSpan T) = coordSpan T := by
  unfold glMap coordSpan
  rw [Submodule.map_span, ← Set.image_comp]
  congr 1
  ext x
  simp only [Set.mem_image, Function.comp]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, by simpa [Matrix.mulVecLin_apply] using (h c hc).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, by simpa [Matrix.mulVecLin_apply] using h c hc⟩

/-- Inductive step of `Flag.exists_common`: replace one column of the `F`-adapted basis. -/
theorem Flag.common_step (F F' : Flag K N) (g : GL (Fin N) K) (s : Fin N → Fin N) (j : ℕ)
    (hj : j < N) (hF : Flag.ofGL g = F) (hinj : Set.InjOn s {l | l.val < j})
    (hF' : ∀ k : Fin (N + 1), k.val ≤ j →
      F'.F k = glMap g (coordSpan (s '' {l | l.val < k.val}))) :
    ∃ (g' : GL (Fin N) K) (s' : Fin N → Fin N), Flag.ofGL g' = F ∧
      Set.InjOn s' {l | l.val < j + 1} ∧ ∀ k : Fin (N + 1), k.val ≤ j + 1 →
        F'.F k = glMap g' (coordSpan (s' '' {l | l.val < k.val})) := by
  classical
  set kj : Fin N := ⟨j, hj⟩ with hkj
  set T : Set (Fin N) := s '' {l | l.val < j} with hT
  have hA : F'.F kj.castSucc = glMap g (coordSpan T) := hF' kj.castSucc (by simp [kj])
  obtain ⟨x, hx1, hx2⟩ := F'.exists_mem_succ_not_mem kj
  set y : Fin N → K := (↑g⁻¹ : Matrix (Fin N) (Fin N) K) *ᵥ x with hy
  have hgy : (g : Matrix (Fin N) (Fin N) K) *ᵥ y = x := by
    have h1 : (g : Matrix (Fin N) (Fin N) K) * ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = 1 := by
      rw [← Units.val_mul]; simp
    rw [hy, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  set y' : Fin N → K := fun r => if r ∈ T then 0 else y r with hy'
  have hdiff : y - y' ∈ coordSpan (K := K) T := by
    refine mem_coordSpan_of_forall fun r hr => ?_
    simp [hy', hr]
  have hy'ne : ∃ r, y' r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hx2
    have hyT : y ∈ coordSpan (K := K) T := by
      refine mem_coordSpan_of_forall fun r hr => ?_
      have := hcon r
      simpa [hy', hr] using this
    rw [hA, ← hgy]
    exact ⟨y, hyT, by simp⟩
  obtain ⟨m, hm1, hm2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun r => y' r ≠ 0) id (by obtain ⟨r, hr⟩ := hy'ne; exact ⟨r, by simpa using hr⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hm1 hm2
  have hmT : m ∉ T := fun h => hm1 (by simp [hy', h])
  -- the change of basis `M`: identity with column `m` replaced by `y'`
  set M : Matrix (Fin N) (Fin N) K := Matrix.updateCol 1 m y' with hM
  have hMapp : ∀ r c, M r c = if c = m then y' r else (1 : Matrix (Fin N) (Fin N) K) r c := by
    intro r c; by_cases h : c = m <;> simp [hM, h]
  have hMtri : M.BlockTriangular id := by
    intro r c hcr
    rw [hMapp]
    by_cases h : c = m
    · subst h
      simp only [ite_true]
      by_contra hne
      exact absurd (hm2 r hne) (not_le.2 hcr)
    · have hcr' : c < r := hcr
      simp [h, hcr'.ne']
  have hMdet : M.det = y' m := by
    rw [Matrix.det_of_isUpperTriangular hMtri, Finset.prod_eq_single m]
    · simp [hMapp]
    · intro c _ hc; simp [hMapp, hc]
    · simp
  have hMunit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, hMdet]; exact isUnit_iff_ne_zero.2 hm1
  set gM : GL (Fin N) K := hMunit.unit with hgM
  have hgMval : (gM : Matrix (Fin N) (Fin N) K) = M := hMunit.unit_spec
  have hgMfix : ∀ c, c ≠ m → (gM : Matrix (Fin N) (Fin N) K) *ᵥ Pi.single c 1 = Pi.single c 1 := by
    intro c hc
    rw [hgMval, Matrix.mulVec_single_one]
    ext r; simp [hMapp, hc, Matrix.col, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hgMm : (gM : Matrix (Fin N) (Fin N) K) *ᵥ Pi.single m 1 = y' := by
    rw [hgMval, Matrix.mulVec_single_one]; ext r; simp [hMapp, Matrix.col]
  -- the new data
  refine ⟨g * gM, Function.update s kj m, ?_, ?_, ?_⟩
  · rw [← hF, eq_comm, Flag.ofGL_eq_ofGL_iff]
    simpa [hgMval] using hMtri
  · intro l hl l' hl' hll'
    have hne : ∀ l : Fin N, l ≠ kj → l.val < j + 1 → l.val < j := by
      intro l hl hlt
      have : l.val ≠ j := fun h => hl (Fin.ext h)
      omega
    by_cases h1 : l = kj <;> by_cases h2 : l' = kj
    · rw [h1, h2]
    · exfalso
      rw [h1, Function.update_self, Function.update_of_ne h2] at hll'
      exact hmT (hll' ▸ ⟨l', hne l' h2 hl', rfl⟩)
    · exfalso
      rw [h2, Function.update_self, Function.update_of_ne h1] at hll'
      exact hmT (hll' ▸ ⟨l, hne l h1 hl, rfl⟩)
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hll'
      exact hinj (hne l h1 hl) (hne l' h2 hl') hll'
  · intro k hk
    have hupd : ∀ T' : Set (Fin N), T' ⊆ T →
        glMap (g * gM) (coordSpan T') = glMap g (coordSpan T') := by
      intro T' hT'
      rw [glMap_mul, glMap_coordSpan_fixed gM (fun c hc => hgMfix c fun h => hmT (h ▸ hT' hc))]
    rcases Nat.lt_or_ge k.val (j + 1) with hlt | hge
    · have hkj : k.val ≤ j := by omega
      have himg : (Function.update s kj m) '' {l | l.val < k.val} = s '' {l | l.val < k.val} := by
        apply Set.image_congr
        intro l hl
        have : l ≠ kj := fun h => by subst h; simp [kj] at hl; omega
        exact Function.update_of_ne this _ _
      rw [himg, hupd _ (Set.image_mono fun l hl => by simp at hl ⊢; omega), hF' k hkj]
    · have hkeq : k = kj.succ := Fin.ext (by simp [kj]; omega)
      subst hkeq
      have himg : (Function.update s kj m) '' {l | l.val < (kj.succ).val} = insert m T := by
        ext c
        simp only [Set.mem_image, Set.mem_insert_iff, hT, Set.mem_ofPred_eq, Fin.val_succ]
        constructor
        · rintro ⟨l, hl, rfl⟩
          by_cases h : l = kj
          · left; rw [h, Function.update_self]
          · right
            refine ⟨l, ?_, (Function.update_of_ne h _ _).symm ▸ rfl⟩
            have : l.val ≠ j := fun e => h (Fin.ext e)
            simp [kj] at hl; omega
        · rintro (rfl | ⟨l, hl, rfl⟩)
          · exact ⟨kj, by simp [kj], by simp⟩
          · have : l ≠ kj := fun e => by subst e; simp [kj] at hl
            exact ⟨l, by simp [kj] at hl ⊢; omega, Function.update_of_ne this _ _⟩
      have hcs : coordSpan (K := K) (insert m T) =
          Submodule.span K {(Pi.single m 1 : Fin N → K)} ⊔ coordSpan T := by
        unfold coordSpan; rw [Set.image_insert_eq, Submodule.span_insert]
      have hA' : glMap (g * gM) (coordSpan T) = F'.F kj.castSucc := by
        rw [hupd T subset_rfl, hA]
      have hw : (g : Matrix (Fin N) (Fin N) K) *ᵥ (y - y') ∈ F'.F kj.castSucc := by
        rw [hA]; exact ⟨y - y', hdiff, by simp⟩
      have hgy' : (g : Matrix (Fin N) (Fin N) K) *ᵥ y' = x - (g : Matrix (Fin N) (Fin N) K) *ᵥ (y - y') := by
        rw [Matrix.mulVec_sub, hgy]; abel
      have hmap : glMap (g * gM) (Submodule.span K {(Pi.single m 1 : Fin N → K)}) =
          Submodule.span K {(g : Matrix (Fin N) (Fin N) K) *ᵥ y'} := by
        unfold glMap
        rw [Submodule.map_span, Set.image_singleton]
        simp only [Units.val_mul, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hgMm]
      rw [himg, hcs, glMap, Submodule.map_sup, ← glMap, ← glMap, hmap, hA', F'.succ_eq_sup kj hx1 hx2]
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        have : x = (g : Matrix (Fin N) (Fin N) K) *ᵥ y' + (g : Matrix (Fin N) (Fin N) K) *ᵥ (y - y') := by
          rw [← Matrix.mulVec_add]; simp [hgy]
        rw [this, Submodule.span_singleton_le_iff_mem]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_right hw)
      · refine sup_le ?_ le_sup_right
        rw [hgy', Submodule.span_singleton_le_iff_mem]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_right hw)

theorem glMap_permGL_stdFlag (σ : Equiv.Perm (Fin N)) (k : Fin (N + 1)) :
    glMap (permGL σ : GL (Fin N) K) (stdFlag k) = coordSpan (K := K) (σ '' {l | l.val < k.val}) := by
  rw [stdFlag_eq_span]
  unfold glMap coordSpan
  rw [Submodule.map_span, ← Set.image_comp, ← Set.image_comp]
  congr 1
  apply Set.image_congr
  intro l _
  simpa [Matrix.mulVecLin_apply] using permGL_mulVec_single (K := K) σ l

/-- **Common adapted basis** (relative position of two complete flags; the Bruhat decomposition of
`GL_N(K)` in the form used in Lemma 6.5 of [IndFunct]): for complete flags `F, F'` of `K^N`
there are `g ∈ GL_N(K)` and `σ ∈ S_N` with `F = g F_std` and `F' = g (wF_std)`, `wF_std = ofGL P_σ`.
-/
theorem Flag.exists_common (F F' : Flag K N) :
    ∃ (g : GL (Fin N) K) (σ : Equiv.Perm (Fin N)),
      F = Flag.ofGL g ∧ F' = Flag.ofGL (g * permGL σ) := by
  have key : ∀ j, j ≤ N → ∃ (g : GL (Fin N) K) (s : Fin N → Fin N), Flag.ofGL g = F ∧
      Set.InjOn s {l | l.val < j} ∧ ∀ k : Fin (N + 1), k.val ≤ j →
        F'.F k = glMap g (coordSpan (s '' {l | l.val < k.val})) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨g, hg⟩ := F.exists_ofGL_eq
      refine ⟨g, id, hg, fun l hl => by simp at hl, fun k hk => ?_⟩
      have hk0 : k = 0 := Fin.ext (by simpa using hk)
      subst hk0
      simp [F'.eq_bot, coordSpan, glMap]
    | succ j ih =>
      intro hj
      obtain ⟨g, s, h1, h2, h3⟩ := ih (by omega)
      exact Flag.common_step F F' g s j (by omega) h1 h2 h3 |>.imp fun g' h => h
  obtain ⟨g, s, h1, h2, h3⟩ := key N le_rfl
  have hinj : Function.Injective (fun l : Fin N => s l) := fun l l' h => h2 l.2 l'.2 h
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨g, σ, h1.symm, ?_⟩
  ext1; funext k
  rw [h3 k (Nat.le_of_lt_succ k.2)]
  show _ = glMap (g * permGL σ) (stdFlag k)
  rw [glMap_mul, glMap_permGL_stdFlag]
  rfl

end AutomorphicPeriods.InducedFunctionals.Route2
