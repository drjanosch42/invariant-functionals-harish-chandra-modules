module

public import AutomorphicPeriods.HCMultiplicityOne.RS.OrbitB1Unique

/-!
# Lemma 8.4 of [MultOne]: peeling `f₁`

Source: Lemma 8.4 of [MultOne] and its proof,
used in the proof of Theorem 8.6 of [MultOne].

Lemma 8.4 of [MultOne] is applied in global coordinates, for the datum `V` of size `n = m + 2`
and the line
`ℂ f₁ = V₁` (case-(A) notation with `a = 0`: `IA = IA m 1`, `RA = RA m 1`, `liftA 0 true`), to flags
whose first line `ℓ = IA ℓ'` lies in `⟨f_{±1}⟩^⟂` and has `e₀`-coordinate `1` (the first lines
`α f₀ + e₀` of (B1) and `w_j`, `j ≥ 2`, of (B2)):
* `peel_exists`: an element of `B_L` maps the flag `ℓ ⊂ E₂ ⊂ ⋯` to `ℓ :: ins_{s,ε}(E')`, i.e. to the
  list `ℓ :: (L'.map IA).insertIdx t f_{ε1}` (`t = s − 1`, the position in the tail of the global flag), with
  `ℓ' :: L'` an isotropic flag of the datum of size `m`. The two cases `ε = ±` of the proof of
  Lemma 8.4 of [MultOne] are realized by Siegel transformations `siegel f₁ v` (`g_v` of the TeX
  up to sign);
  for `ε = +` the vector `v` is found by `exists_pairing` (prescribed pairings), for `ε = −` it is
  the `U₀`-component `u₀` of the vector `w` with `(w, f₁) = 1`. Unlike the TeX, the
  group acting on `Q(U₀)` is not needed here: the induction is carried by the callers.
* `peel_unique`: the invariants `(s, ε)` and `E'` up to `ḡ = RA g IA ∈ B_{L'}`.
* `flagMap_liftA`: `liftA g'` maps `ins_{s,ε}(E')` to `ins_{s,ε}(g'E')`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-! ### Flags given by lists -/

lemma spanTake_of_ge {n : ℕ} (L : List (Vec n)) {k : ℕ} (hk : L.length ≤ k) :
    spanTake L k = spanTake L L.length := by
  rw [spanTake, spanTake, List.take_of_length_le hk, List.take_of_length_le le_rfl]

lemma spanTake_succ {n : ℕ} (L : List (Vec n)) (k : ℕ) (hk : k < L.length) :
    spanTake L (k + 1) = spanTake L k ⊔ Submodule.span ℂ {L[k]} := by
  rw [spanTake, spanTake, ← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, List.take_add_one,
    List.getElem?_eq_getElem hk, List.mem_append, Option.toList_some, List.mem_singleton]

lemma spanTake_mono {n : ℕ} (L : List (Vec n)) {k k' : ℕ} (h : k ≤ k') :
    spanTake L k ≤ spanTake L k' := by
  refine Submodule.span_mono fun v hv => ?_
  have e : (L.take k').take k = L.take k := by rw [List.take_take, Nat.min_eq_left h]
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [← e] at hv
  exact List.mem_of_mem_take hv

lemma getElem_mem_spanTake {n : ℕ} (L : List (Vec n)) (i : ℕ) (hi : i < L.length) {k : ℕ}
    (hk : i < k) : L[i] ∈ spanTake L k :=
  Submodule.subset_span (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)

/-- A triangular change of the vectors with nonzero diagonal does not change the flag. -/
lemma spanTake_tri {n : ℕ} {L T : List (Vec n)} (hlen : T.length = L.length)
    (h : ∀ i (hi : i < L.length), ∃ c : ℂ, c ≠ 0 ∧
      T[i]'(by rw [hlen]; exact hi) - c • L[i] ∈ spanTake L i) (k : ℕ) :
    spanTake T k = spanTake L k := by
  induction k with
  | zero => simp [spanTake]
  | succ k ih =>
    by_cases hk : k < L.length
    · have hkT : k < T.length := by omega
      rw [spanTake_succ T k hkT, spanTake_succ L k hk, ih]
      obtain ⟨c, hc, hm⟩ := h k hk
      apply le_antisymm
      · refine sup_le le_sup_left ?_
        rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
        have e : T[k] = (T[k] - c • L[k]) + c • L[k] := by abel
        rw [e]
        exact add_mem (Submodule.mem_sup_left hm)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      · refine sup_le le_sup_left ?_
        rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
        have e : L[k] = c⁻¹ • (T[k] - (T[k] - c • L[k])) := by
          rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [e]
        exact Submodule.smul_mem _ _ (sub_mem
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) (Submodule.mem_sup_left hm))
    · rw [spanTake_of_ge T (show T.length ≤ k + 1 by omega),
        spanTake_of_ge L (show L.length ≤ k + 1 by omega),
        ← spanTake_of_ge T (show T.length ≤ k by omega),
        ← spanTake_of_ge L (show L.length ≤ k by omega), ih]

/-- `FlagMap g L T` from a triangular comparison of `T` with `g L`. -/
lemma flagMap_of_tri {n : ℕ} (g : Mat n) {L T : List (Vec n)} (hlen : T.length = L.length)
    (h : ∀ i (hi : i < L.length), ∃ c : ℂ, c ≠ 0 ∧
      T[i]'(by rw [hlen]; exact hi) - c • (g *ᵥ L[i]) ∈ spanTake (L.map (g *ᵥ ·)) i) :
    FlagMap g L T := by
  intro k
  rw [spanTake_map]
  refine (spanTake_tri (L := L.map (g *ᵥ ·)) (T := T) (by simpa using hlen) (fun i hi => ?_) k).symm
  have hi' : i < L.length := by simpa using hi
  obtain ⟨c, hc, hm⟩ := h i hi'
  exact ⟨c, hc, by simpa using hm⟩

/-- An isotropic subspace of `V` has dimension at most `d = ⌊(n+1)/2⌋`. -/
lemma iso_length_le {n : ℕ} {L : List (Vec n)} (hL : LIL L)
    (hiso : ∀ u ∈ L, ∀ v ∈ L, form n u v = 0) : L.length ≤ dd n := by
  set W := Submodule.span ℂ {v | v ∈ L}
  have hW : W = Submodule.span ℂ (Set.range L.get) := by rw [Set.range_list_get]
  have hd : Module.finrank ℂ W = L.length := by
    rw [hW, finrank_span_eq_card hL, Fintype.card_fin]
  have hle : W ≤ orth n W := fun u hu =>
    (mem_orth_span _ u).mpr fun w hw => isotropic_span hiso w (Submodule.subset_span hw) u hu
  have h1 := Submodule.finrank_mono hle
  rw [orth_eq_orthogonal, LinearMap.BilinForm.finrank_orthogonal (formB_nondegenerate n), hd] at h1
  simp only [Module.finrank_fin_fun] at h1
  simp only [dd]
  omega

/-! ### Insertion into a list -/

lemma take_insertIdx_of_le {α : Type*} (X : List α) (f : α) {t k : ℕ} (h : k ≤ t) :
    (X.insertIdx t f).take k = X.take k := by
  induction X generalizing t k with
  | nil =>
    cases t with
    | zero => simp at h; subst h; simp
    | succ t => simp
  | cons x X ih =>
    cases t with
    | zero => simp at h; subst h; simp
    | succ t =>
      cases k with
      | zero => simp
      | succ k => simp [List.insertIdx_succ_cons, ih (show k ≤ t by omega)]

lemma take_insertIdx_of_gt {α : Type*} (X : List α) (f : α) {t k : ℕ} (h : t ≤ k)
    (ht : t ≤ X.length) : (X.insertIdx t f).take (k + 1) = (X.take k).insertIdx t f := by
  induction X generalizing t k with
  | nil => simp at ht; subst ht; simp
  | cons x X ih =>
    cases t with
    | zero => simp
    | succ t =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [List.insertIdx_succ_cons, List.take_succ_cons]
        rw [ih (show t ≤ k by omega) (by simp at ht; omega)]

lemma span_insertIdx {n : ℕ} (X : List (Vec n)) (f : Vec n) {t : ℕ} (ht : t ≤ X.length) :
    Submodule.span ℂ {v | v ∈ X.insertIdx t f} = Submodule.span ℂ {v | v ∈ X} ⊔ Submodule.span ℂ {f} := by
  rw [← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    (List.perm_insertIdx f X ht).mem_iff, List.mem_cons]
  tauto

/-- The flag of `x :: X.insertIdx t f`. -/
lemma spanTake_ins {n : ℕ} (x f : Vec n) (X : List (Vec n)) {t : ℕ} (ht : t ≤ X.length) (k : ℕ) :
    spanTake (x :: X.insertIdx t f) k =
      if k ≤ t + 1 then spanTake (x :: X) k else spanTake (x :: X) (k - 1) ⊔ Submodule.span ℂ {f} := by
  split_ifs with hk
  · cases k with
    | zero => simp [spanTake]
    | succ k =>
      rw [spanTake, spanTake, List.take_succ_cons, List.take_succ_cons,
        take_insertIdx_of_le X f (show k ≤ t by omega)]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show j + 2 - 1 = j + 1 by omega, spanTake_cons_succ, spanTake_cons_succ, sup_assoc]
    congr 1
    rw [spanTake, take_insertIdx_of_gt X f (show t ≤ j by omega) ht, span_insertIdx _ _ (by
      rw [List.length_take]; omega)]
    rfl


/-! ### The coordinates of `f_{±1}` in the datum of size `m + 2` -/

lemma form_neg_left (n : ℕ) (u v : Vec n) : form n (-u) v = -form n u v := by
  rw [← neg_one_smul ℂ u, form_smul_left]; ring

lemma form_neg_right (n : ℕ) (u v : Vec n) : form n u (-v) = -form n u v := by
  rw [← neg_one_smul ℂ v, form_smul_right]; ring

section Peel

variable {m : ℕ}

/-- The coordinate `1` of `f₁`. -/
def i1 (m : ℕ) : Fin (m + 2 + 1) := ⟨1, by omega⟩

/-- The coordinate `m + 2` of `f₋₁`. -/
def iN (m : ℕ) : Fin (m + 2 + 1) := ⟨m + 2, by omega⟩

@[simp] lemma i1_val : ((i1 m : Fin (m + 2 + 1)) : ℕ) = 1 := rfl
@[simp] lemma iN_val : ((iN m : Fin (m + 2 + 1)) : ℕ) = m + 2 := rfl

lemma c0A_zero : c0A (m := m) (0 : Fin (m / 2 + 1)) true = i1 m := by
  ext; simp [c0A, i1, fidx]

lemma sig_i1 : sig (m + 2) (i1 m) = iN m := by ext; simp [sig, i1, iN]

lemma sig_iN : sig (m + 2) (iN m) = i1 m := by ext; simp [sig, i1, iN]

lemma zero_succ_val : ((0 : Fin (m / 2 + 1)) : ℕ) + 1 = 1 := by simp

lemma iN_ne_i1 : iN m ≠ i1 m := by intro e; have := congrArg Fin.val e; simp at this

lemma i1_ne_iN : i1 m ≠ iN m := fun e => iN_ne_i1 e.symm

lemma i1_ne_zero : i1 m ≠ 0 := by intro e; have := congrArg Fin.val e; simp at this

lemma iN_ne_zero : iN m ≠ 0 := by intro e; have := congrArg Fin.val e; simp at this

lemma f1_eq : fvec (m + 2) 1 true = coord (m + 2) 1 := rfl

lemma fm_eq : fvec (m + 2) 1 false = coord (m + 2) (m + 2) := by simp [fvec]

lemma f1_apply (x : Fin (m + 2 + 1)) : fvec (m + 2) 1 true x = if x = i1 m then 1 else 0 := by
  simp [f1_eq, coord_apply, Fin.ext_iff]

lemma fm_apply (x : Fin (m + 2 + 1)) : fvec (m + 2) 1 false x = if x = iN m then 1 else 0 := by
  simp [fm_eq, coord_apply, Fin.ext_iff]

lemma f1_ne_zero : fvec (m + 2) 1 true ≠ 0 := by
  intro h; have := congrFun h (i1 m); simp [f1_apply] at this

lemma fm_ne_zero : fvec (m + 2) 1 false ≠ 0 := by
  intro h; have := congrFun h (iN m); simp [fm_apply] at this

lemma form_f1 (v : Vec (m + 2)) : form (m + 2) (fvec (m + 2) 1 true) v = v (iN m) := by
  rw [f1_eq, form_coord _ _ (by omega)]
  exact congrArg v sig_i1

lemma form_fm (v : Vec (m + 2)) : form (m + 2) (fvec (m + 2) 1 false) v = v (i1 m) := by
  rw [fm_eq, form_coord _ _ (by omega)]
  exact congrArg v sig_iN

lemma IA_i1 (u : Vec m) : (IA m 1 *ᵥ u) (i1 m) = 0 := by
  rw [IA_mulVec]; exact embedA_fidx m 1 le_rfl (by omega) u _ (Or.inl rfl)

lemma IA_iN (u : Vec m) : (IA m 1 *ᵥ u) (iN m) = 0 := by
  rw [IA_mulVec]; exact embedA_fidx m 1 le_rfl (by omega) u _ (Or.inr (by simp))

lemma IA_zero (u : Vec m) : (IA m 1 *ᵥ u) 0 = u 0 := by
  rw [IA_mulVec]
  have := embedA_skip m 1 u 0
  simpa [skipA] using this

lemma RA_zero (v : Vec (m + 2)) : (RA m 1 *ᵥ v) 0 = v 0 := by
  rw [RA_mulVec]; rfl

lemma RA_IA_v (u : Vec m) : RA m 1 *ᵥ (IA m 1 *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, RA_IA m 1, Matrix.one_mulVec]

lemma RA_f1 : RA m 1 *ᵥ fvec (m + 2) 1 true = 0 := by
  have h := (RA_coord_c0A (m := m) 0 true).1
  rw [c0A_zero, zero_succ_val] at h
  exact h

lemma RA_fm : RA m 1 *ᵥ fvec (m + 2) 1 false = 0 := by
  have h := (RA_coord_c0A (m := m) 0 true).2
  rw [c0A_zero, sig_i1, zero_succ_val] at h
  rw [fm_eq]; exact h

lemma IA_e0' : IA m 1 *ᵥ e0 m = e0 (m + 2) := by
  have h := IA_e0 (m := m) 0
  rw [zero_succ_val] at h
  exact h

/-- `v = IA (RA v) + v₁ f₁ + v_{m+2} f₋₁`. -/
lemma decomp1 (v : Vec (m + 2)) :
    v = IA m 1 *ᵥ (RA m 1 *ᵥ v) + v (i1 m) • fvec (m + 2) 1 true + v (iN m) • fvec (m + 2) 1 false := by
  have h := decompA (m := m) 0 true v
  rw [c0A_zero, sig_i1, zero_succ_val] at h
  rw [f1_eq, fm_eq]
  exact h

lemma form_decomp1 (u v : Vec (m + 2)) :
    form (m + 2) u v = form m (RA m 1 *ᵥ u) (RA m 1 *ᵥ v) + u (i1 m) * v (iN m) + u (iN m) * v (i1 m) := by
  have h := form_decompA (m := m) 0 true u v
  rw [c0A_zero, sig_i1, zero_succ_val] at h
  exact h

lemma form_IA (u v : Vec m) : form (m + 2) (IA m 1 *ᵥ u) (IA m 1 *ᵥ v) = form m u v := by
  rw [IA_mulVec, IA_mulVec]; exact form_embedA m 1 (by omega) u v

lemma IA_RA_of {v : Vec (m + 2)} (h1 : v (i1 m) = 0) (hN : v (iN m) = 0) :
    IA m 1 *ᵥ (RA m 1 *ᵥ v) = v := by
  conv_rhs => rw [decomp1 v]
  rw [h1, hN, zero_smul, zero_smul, add_zero, add_zero]

/-! #### Elements of `B_L` and `f₁` -/

lemma coord_single (n i : ℕ) (hi : i < n + 1) : coord n i = Pi.single ⟨i, hi⟩ 1 := by
  funext x
  simp only [coord_apply, Pi.single_apply, Fin.ext_iff]

lemma BL_f1 {g : Mat (m + 2)} (hg : g ∈ BL (m + 2)) :
    g *ᵥ fvec (m + 2) 1 true = g (i1 m) (i1 m) • fvec (m + 2) 1 true := by
  rw [f1_eq, coord_single _ _ (by omega), Matrix.mulVec_single_one]
  funext x
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  split_ifs with h
  · subst h; rfl
  · by_cases h0 : (x : ℕ) = 0
    · obtain rfl : x = 0 := Fin.ext h0
      exact hg.2.2.2.1 _ (by simp)
    · exact hg.2.2.2.2 _ _ (by
        rw [Fin.lt_def]; simp only
        have : (x : ℕ) ≠ 1 := fun e => h (Fin.ext e)
        omega)

lemma BL_N {g : Mat (m + 2)} (hg : g ∈ BL (m + 2)) (v : Vec (m + 2)) :
    (g *ᵥ v) (iN m) = g (iN m) (iN m) * v (iN m) :=
  (BL_mulVec_top hg v (iN m) (fun y hy => absurd hy (by
    rw [Fin.lt_def]; have := y.isLt; simp only [iN_val]; omega))).2

lemma BL_N_iff {g : Mat (m + 2)} (hg : g ∈ BL (m + 2)) (v : Vec (m + 2)) :
    (g *ᵥ v) (iN m) = 0 ↔ v (iN m) = 0 := by
  rw [BL_N hg, mul_eq_zero, or_iff_right (BL_diag_ne_zero hg _)]

/-- `ḡ = RA g IA ∈ B_{L'}` for every `g ∈ B_L` (`g` stabilizes `ℂ f₁ = V₁`);
Lemma 8.5 of [MultOne] (A) with
`k = 1`, the argument of `stepA_unique`. Not mapped: one inclusion of case (A) for `k = 1`, a step of the
proof of Theorem 8.6 of [MultOne]; the row of the lemma is `omitted`. -/
lemma RgI_mem_BL {g : Mat (m + 2)} (hg : g ∈ BL (m + 2)) : RA m 1 * g * IA m 1 ∈ BL m := by
  have hk : 1 ≤ 1 := le_rfl
  have hk' : 2 * 1 ≤ m + 2 := by omega
  have horth : adj (m + 2) g * g = 1 := (orth_iff _ g).mp hg.2.1
  have hperp : ∀ u : Vec m, (g *ᵥ (IA m 1 *ᵥ u)) (iN m) = 0 := fun u =>
    (BL_N_iff hg _).mpr (IA_iN u)
  set g' : Mat m := RA m 1 * g * IA m 1
  have hg'apply : ∀ q q' : Fin (m + 1), g' q q' = g ⟨skipA m 1 q, skipA_lt m _ q q.isLt⟩
      ⟨skipA m 1 q', skipA_lt m _ q' q'.isLt⟩ := fun q q' => RYI_apply m _ g q q'
  have hlow : ∀ q q' : Fin (m + 1), q' < q → g' q q' = 0 := by
    intro q q' h
    rw [hg'apply]
    exact hg.2.2.2.2 _ _ (by rw [Fin.lt_def]; exact skipA_mono m _ _ _ h)
  refine ⟨?_, ?_, ?_, ?_, hlow⟩
  · rw [Matrix.det_of_isUpperTriangular (fun x y h => hlow x y h)]
    have h := hg.1
    have hp := prod_skipA (m := m) 0 true (fun x => g x x)
    rw [c0A_zero, sig_i1, zero_succ_val] at hp
    rw [Matrix.det_of_isUpperTriangular (BL_upper hg), hp, mul_comm (g _ _),
      show g (iN m) (iN m) * g (i1 m) (i1 m) = 1 from by rw [← sig_i1]; exact BL_diag_mul hg _,
      one_mul] at h
    simp_rw [hg'apply]
    exact h
  · rw [orth_iff]
    refine adj_mul_of_form fun u v => ?_
    have h := form_decomp1 (g *ᵥ (IA m 1 *ᵥ u)) (g *ᵥ (IA m 1 *ᵥ v))
    rw [hperp u, hperp v, mul_zero, zero_mul, add_zero, add_zero, form_orth horth, form_IA] at h
    simp only [g', ← Matrix.mulVec_mulVec]
    exact h.symm
  · simp only [g', ← Matrix.mulVec_mulVec]
    rw [IA_e0', hg.2.2.1]
    have h := RA_e0 (m := m) 0
    rw [zero_succ_val] at h
    exact h
  · intro y hy
    rw [hg'apply]
    have h0 : skipA m 1 ((0 : Fin (m + 1)) : ℕ) = 0 := by simp [skipA]
    have : (⟨skipA m 1 ((0 : Fin (m + 1)) : ℕ), skipA_lt m _ _ (0 : Fin (m + 1)).isLt⟩ :
        Fin (m + 2 + 1)) = 0 := Fin.ext h0
    rw [this]
    exact hg.2.2.2.1 _ (fun e => hy ((skipA_zero_iff m _ y).mp e))

/-- `RA (g y) = ḡ (RA y)` for `y ⟂ f₁`. -/
lemma RA_g_of_perp {g : Mat (m + 2)} (hg : g ∈ BL (m + 2)) {y : Vec (m + 2)} (hy : y (iN m) = 0) :
    RA m 1 *ᵥ (g *ᵥ y) = (RA m 1 * g * IA m 1) *ᵥ (RA m 1 *ᵥ y) := by
  conv_lhs => rw [decomp1 y]
  rw [hy, zero_smul, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul, BL_f1 hg, smul_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, RA_f1, smul_zero, add_zero, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-! #### Prescribed pairings -/

/-- A linear form on a subspace `W` on which the restriction to the coordinates `2, …, m+1` is
injective is the pairing with a vector supported there; used for `y ↦ y₁`. -/
lemma exists_pairing (W : Submodule ℂ (Vec (m + 2)))
    (hW : ∀ y ∈ W, (∀ x : Fin (m + 2 + 1), 2 ≤ (x : ℕ) → (x : ℕ) ≤ m + 1 → y x = 0) → y = 0) :
    ∃ v : Vec (m + 2), Supp v 2 (m + 1) ∧ ∀ y ∈ W, form (m + 2) v y = y (i1 m) := by
  classical
  let d : Fin (m + 2 + 1) → ℂ := fun x => if 2 ≤ (x : ℕ) ∧ (x : ℕ) ≤ m + 1 then 1 else 0
  let P : Vec (m + 2) →ₗ[ℂ] Vec (m + 2) := Matrix.toLin' (Matrix.diagonal d)
  have hP : ∀ y x, P y x = d x * y x := by
    intro y x; simp [P, Matrix.mulVec_diagonal]
  let T : W →ₗ[ℂ] Vec (m + 2) := P ∘ₗ W.subtype
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    apply Subtype.ext
    apply hW y y.2
    intro x h2 h3
    have := congrFun hy x
    simp only [T, LinearMap.comp_apply, Submodule.subtype_apply, hP, Pi.zero_apply, d] at this
    rwa [ite_eq_left ⟨h2, h3⟩, one_mul] at this
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective T hT
  let μ : Vec (m + 2) →ₗ[ℂ] ℂ := (LinearMap.proj (i1 m)) ∘ₗ W.subtype ∘ₗ S
  have hμ : ∀ y ∈ W, μ (P y) = y (i1 m) := by
    intro y hy
    have h1 := congrArg (fun φ => φ ⟨y, hy⟩) hS
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have h2 : P y = T ⟨y, hy⟩ := rfl
    simp only [μ, LinearMap.comp_apply, h2, h1]
    rfl
  let δ : Fin (m + 2 + 1) → Vec (m + 2) := fun z j => if z = j then 1 else 0
  refine ⟨fun x => d (sig (m + 2) x) * μ (δ (sig (m + 2) x)), ?_, ?_⟩
  · intro x hx
    simp only [d] at hx
    split_ifs at hx with h
    · have h1 := h.1; have h2 := h.2
      rw [sig_val'] at h1 h2
      have := x.isLt
      split_ifs at h1 h2 with h0 <;> omega
    · exact absurd (zero_mul _) hx
  · intro y hy
    rw [form_eq, ← hμ y hy, LinearMap.pi_apply_eq_sum_univ μ (P y)]
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (sig_sig (m + 2)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : (Function.Involutive.toPerm _ (sig_sig (m + 2))) x = sig (m + 2) x := rfl
    rw [e, sig_sig, hP, smul_eq_mul]
    simp only [δ]
    ring

/-! ### Lemma 8.4 of [MultOne], existence -/

/-- The quotient flag `ℓ' :: L'` of a peeled flag is an isotropic flag of the datum of size `m`. -/
lemma isoList_peeled (ℓ' : Vec m) (L' : List (Vec m)) (t : ℕ) (ε : Bool) (ht : t ≤ L'.length)
    (h : IsoList (m + 2) ((IA m 1 *ᵥ ℓ') :: (L'.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε))) :
    IsoList m (ℓ' :: L') := by
  have hperm : ((IA m 1 *ᵥ ℓ') :: (L'.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε)).Perm
      (fvec (m + 2) 1 ε :: (ℓ' :: L').map (IA m 1 *ᵥ ·)) := by
    have := List.perm_insertIdx (fvec (m + 2) 1 ε) (L'.map (IA m 1 *ᵥ ·)) (by simpa using ht)
    exact (this.cons _).trans (List.Perm.swap _ _ _)
  have hLI : LIL ((ℓ' :: L').map (IA m 1 *ᵥ ·)) :=
    ((LIL_cons_iff _ _).mp (LIL_perm hperm.symm h.2.1)).1
  have hmem : ∀ u ∈ ℓ' :: L', IA m 1 *ᵥ u ∈
      ((IA m 1 *ᵥ ℓ') :: (L'.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε)) := by
    intro u hu
    rw [hperm.mem_iff]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem hu)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h.1
    rw [List.length_cons, List.length_insertIdx_of_le_length (by simpa using ht), List.length_map] at h1
    simp only [List.length_cons, dd] at h1 ⊢
    omega
  · have e : ((ℓ' :: L').map (IA m 1 *ᵥ ·)).map (Matrix.toLin' (RA m 1)) = ℓ' :: L' := by
      simp only [List.map_map]
      conv_rhs => rw [← List.map_id (ℓ' :: L')]
      refine List.map_congr_left fun u _ => ?_
      simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, RA_IA m 1]
    rw [← e]
    refine LIL_map_disjoint _ ?_ hLI
    rw [Submodule.disjoint_def]
    intro x hx hker
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hker
    have h1 := coord_zero_of_span _ (i1 m) (fun v hv => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv; exact IA_i1 u) x hx
    have hN := coord_zero_of_span _ (iN m) (fun v hv => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv; exact IA_iN u) x hx
    rw [← IA_RA_of h1 hN, hker, Matrix.mulVec_zero]
  · intro u hu v hv
    rw [← form_IA]
    exact h.2.2 _ (hmem u hu) _ (hmem v hv)

/-- The comparison of `g (ℓ :: rest)` with the peeled list (both cases of the proof). -/
lemma peel_assemble (g : Mat (m + 2)) (ℓ f : Vec (m + 2)) (rest : List (Vec (m + 2))) (t : ℕ)
    (ht : t < rest.length) (hgℓ : g *ᵥ ℓ = ℓ)
    (hpre : ∀ j (_hj : j < t), IA m 1 *ᵥ (RA m 1 *ᵥ (g *ᵥ rest[j])) = g *ᵥ rest[j])
    (hpiv : ∃ c : ℂ, c ≠ 0 ∧
      f - c • (g *ᵥ rest[t]) ∈ spanTake ((ℓ :: rest).map (g *ᵥ ·)) (t + 1))
    (hpost : ∀ j (_hj : t < j) (hj' : j < rest.length),
      IA m 1 *ᵥ (RA m 1 *ᵥ (g *ᵥ rest[j])) - g *ᵥ rest[j] ∈
        spanTake ((ℓ :: rest).map (g *ᵥ ·)) (j + 1)) :
    FlagMap g (ℓ :: rest)
      (ℓ :: (((rest.eraseIdx t).map (fun y => RA m 1 *ᵥ (g *ᵥ y))).map (IA m 1 *ᵥ ·)).insertIdx t f) := by
  have hlenE : (rest.eraseIdx t).length = rest.length - 1 := List.length_eraseIdx_of_lt ht
  refine flagMap_of_tri g ?_ ?_
  · rw [List.length_cons, List.length_cons, List.length_insertIdx_of_le_length (by simp [hlenE]; omega)]
    simp [hlenE]; omega
  · intro i hi
    cases i with
    | zero => exact ⟨1, one_ne_zero, by simp [hgℓ]⟩
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simp only [List.getElem_cons_succ]
      rw [List.getElem_insertIdx]
      split_ifs with h1 h2
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [List.getElem_map, List.getElem_map, List.getElem_eraseIdx_of_lt _ h1, hpre j h1, one_smul,
          sub_self]
        exact Submodule.zero_mem _
      · subst h2
        exact hpiv
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [List.getElem_map, List.getElem_map, List.getElem_eraseIdx_of_ge _ (by omega), one_smul]
        have e : j - 1 + 1 = j := by omega
        simp only [e]
        exact hpost j (by omega) hj

/-- Lemma 8.4 of [MultOne] (existence part, in the coordinates of `V`). Not mapped: an instance of the
lemma (for `U = V`, composed with case (A) of Lemma rsstabilizer), a step of the proof of
Theorem 8.6 of [MultOne]; the general lemma is not formalized, and its row is `omitted`.
Uniqueness: `peel_unique`. -/
theorem peel_exists (ℓ' : Vec m) (hℓ0 : ℓ' 0 = 1) (rest : List (Vec (m + 2)))
    (hL : IsoList (m + 2) ((IA m 1 *ᵥ ℓ') :: rest)) :
    ∃ g ∈ BL (m + 2), ∃ (t : ℕ) (ε : Bool) (L' : List (Vec m)), t ≤ L'.length ∧
      IsoList m (ℓ' :: L') ∧
      FlagMap g ((IA m 1 *ᵥ ℓ') :: rest)
        ((IA m 1 *ᵥ ℓ') :: (L'.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε)) := by
  classical
  set ℓ := IA m 1 *ᵥ ℓ' with hℓdef
  have hℓ1 : ℓ (i1 m) = 0 := IA_i1 ℓ'
  have hℓN : ℓ (iN m) = 0 := IA_iN ℓ'
  have hℓ00 : ℓ 0 = 1 := by rw [hℓdef, IA_zero, hℓ0]
  set S := Submodule.span ℂ {v | v ∈ ℓ :: rest}
  have hSiso : ∀ a ∈ S, ∀ b ∈ S, form (m + 2) a b = 0 := isotropic_span hL.2.2
  have hTS : ∀ k, spanTake (ℓ :: rest) k ≤ S := spanTake_le _
  have hlen : (ℓ :: rest).length = dd (m + 2) := hL.1
  have hℓT : ∀ k, 1 ≤ k → ℓ ∈ spanTake (ℓ :: rest) k := fun k hk =>
    getElem_mem_spanTake (ℓ :: rest) 0 (by simp) hk
  have hgT : ∀ (g : Mat (m + 2)) (k : ℕ) (y : Vec (m + 2)), y ∈ spanTake (ℓ :: rest) k →
      g *ᵥ y ∈ spanTake ((ℓ :: rest).map (g *ᵥ ·)) k := by
    intro g k y hy
    rw [← spanTake_map]
    exact ⟨y, hy, by simp [Matrix.toLin'_apply]⟩
  have hrestT : ∀ j (hj : j < rest.length) k, j + 1 < k → rest[j] ∈ spanTake (ℓ :: rest) k := by
    intro j hj k hk
    have := getElem_mem_spanTake (ℓ :: rest) (j + 1) (by simp; omega) hk
    simpa using this
  -- the final step
  have finish : ∀ (g : Mat (m + 2)), g ∈ BL (m + 2) → ∀ (t : ℕ) (ε : Bool), t < rest.length →
      FlagMap g (ℓ :: rest) (ℓ :: (((rest.eraseIdx t).map (fun y => RA m 1 *ᵥ (g *ᵥ y))).map
        (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε)) →
      ∃ g ∈ BL (m + 2), ∃ (t : ℕ) (ε : Bool) (L' : List (Vec m)), t ≤ L'.length ∧
        IsoList m (ℓ' :: L') ∧
        FlagMap g (ℓ :: rest) (ℓ :: (L'.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε)) := by
    intro g hg t ε ht hfm
    have hlenL' : ((rest.eraseIdx t).map (fun y => RA m 1 *ᵥ (g *ᵥ y))).length = rest.length - 1 := by
      simp [List.length_eraseIdx_of_lt ht]
    refine ⟨g, hg, t, ε, (rest.eraseIdx t).map (fun y => RA m 1 *ᵥ (g *ᵥ y)), by rw [hlenL']; omega,
      ?_, hfm⟩
    refine isoList_peeled ℓ' _ t ε (by rw [hlenL']; omega) (isoList_of_flagMap hg hL ?_ hfm)
    rw [List.length_cons, List.length_insertIdx_of_le_length
        (by simp only [List.length_map, List.length_eraseIdx_of_lt ht]; omega),
      List.length_map, hlenL', ← hlen, List.length_cons]
    omega
  have hff : form (m + 2) (fvec (m + 2) 1 true) (fvec (m + 2) 1 true) = 0 := by
    rw [form_f1, f1_apply, ite_eq_right iN_ne_i1]
  by_cases hf1 : fvec (m + 2) 1 true ∈ S
  · -- `ε = +`: `f₁ ∈ E_d`
    have hSN : ∀ x ∈ S, x (iN m) = 0 := fun x hx => by
      have := hSiso _ hf1 x hx; rwa [form_f1] at this
    have hex : ∃ k, fvec (m + 2) 1 true ∈ spanTake (ℓ :: rest) k :=
      ⟨(ℓ :: rest).length, by rw [spanTake, List.take_of_length_le le_rfl]; exact hf1⟩
    have hs := Nat.find_spec hex
    have hsmin : ∀ k < Nat.find hex, fvec (m + 2) 1 true ∉ spanTake (ℓ :: rest) k :=
      fun k hk => Nat.find_min hex hk
    have hs0 : Nat.find hex ≠ 0 := by
      intro h; rw [h] at hs; simp [spanTake] at hs; exact f1_ne_zero hs
    have hs1 : Nat.find hex ≠ 1 := by
      intro h
      rw [h] at hs
      simp only [spanTake, List.take_succ_cons, List.take_zero] at hs
      have : fvec (m + 2) 1 true ∈ Submodule.span ℂ {ℓ} := by
        convert hs using 2; ext v; simp
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
      have h0 := congrFun hc 0
      rw [Pi.smul_apply, hℓ00, smul_eq_mul, mul_one, f1_apply, ite_eq_right (by
        intro e; have := congrArg Fin.val e; simp at this)] at h0
      rw [h0, zero_smul] at hc
      exact f1_ne_zero hc.symm
    have hsD : Nat.find hex ≤ (ℓ :: rest).length :=
      Nat.find_min' hex (by rw [spanTake, List.take_of_length_le le_rfl]; exact hf1)
    set t := Nat.find hex - 2 with ht_def
    have hst : Nat.find hex = t + 2 := by omega
    have ht : t < rest.length := by
      have : (ℓ :: rest).length = rest.length + 1 := rfl
      omega
    -- `f₁ = w + c • rest[t]`
    have hsT : fvec (m + 2) 1 true ∈ spanTake (ℓ :: rest) (t + 2) := by rw [← hst]; exact hs
    have hsplit := spanTake_succ (ℓ :: rest) (t + 1) (by simp; omega)
    rw [← hst] at hsplit
    rw [hsplit] at hs
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hs
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    simp only [List.getElem_cons_succ] at hwz
    have hc : c ≠ 0 := by
      rintro rfl
      apply hsmin (t + 1) (by omega)
      rw [← hwz, zero_smul, add_zero]
      exact hw
    -- the vector `v` with `(v, y) = y₁` on `E_{s-1}`
    obtain ⟨v, hvS, hvpair⟩ := exists_pairing (spanTake (ℓ :: rest) (t + 1)) (by
      intro y hy hmid
      have hyN : y (iN m) = 0 := hSN y (hTS _ hy)
      have hRy : RA m 1 *ᵥ y = y 0 • e0 m := by
        funext q
        rw [RA_mulVec, Pi.smul_apply, e0, coord_apply, smul_eq_mul]
        by_cases hq : (q : ℕ) = 0
        · have : q = 0 := Fin.ext hq
          subst this; simp [skipA]
        · rw [ite_eq_right hq, mul_zero]
          apply hmid
          · simp only [skipA, ite_eq_right hq]; split_ifs <;> omega
          · have := q.isLt; simp only [skipA, ite_eq_right hq]; split_ifs <;> omega
      have hyy := hSiso y (hTS _ hy) y (hTS _ hy)
      have he0 : form m (e0 m) (e0 m) = 1 := by
        rw [e0, form_coord _ _ (by omega), coord_apply]; simp [sig]
      rw [form_decomp1, hRy, hyN, mul_zero, zero_mul, add_zero, add_zero, form_smul_left,
        form_smul_right, he0, mul_one] at hyy
      have hy0 : y 0 = 0 := mul_self_eq_zero.mp hyy
      have hy1 : y = y (i1 m) • fvec (m + 2) 1 true := by
        conv_lhs => rw [decomp1 y]
        rw [hRy, hy0, zero_smul, Matrix.mulVec_zero, zero_add, hyN, zero_smul, add_zero]
      by_contra hne
      have h1 : y (i1 m) ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hy1; exact hne hy1
      apply hsmin (t + 1) (by omega)
      have : fvec (m + 2) 1 true = (y (i1 m))⁻¹ • y := by
        have e := congrArg (fun z => (y (i1 m))⁻¹ • z) hy1
        rw [e, smul_smul, inv_mul_cancel₀ h1, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hy)
    have hvN : v (iN m) = 0 := hvS.eq_zero _ (Or.inr (by simp))
    have hfv : form (m + 2) (fvec (m + 2) 1 true) v = 0 := by rw [form_f1, hvN]
    set g := siegel (m + 2) (fvec (m + 2) 1 true) v with hgdef
    have hg : g ∈ BL (m + 2) := siegel_mem_BL _ v 1 (m + 1) (supp_coord (m + 2) 1)
      (hvS.mono (by omega) le_rfl) (by omega) (by omega) hff hfv
    have hgx : ∀ x, x (iN m) = 0 → g *ᵥ x = x - form (m + 2) v x • fvec (m + 2) 1 true := by
      intro x hx
      rw [hgdef, siegel_mulVec, form_f1, hx, zero_smul, add_zero, mul_zero, zero_smul, sub_zero]
    have hgℓ : g *ᵥ ℓ = ℓ := by
      rw [hgx ℓ hℓN, hvpair ℓ (hℓT _ (by omega)), hℓ1, zero_smul, sub_zero]
    have hf1N : fvec (m + 2) 1 true (iN m) = 0 := by rw [f1_apply, ite_eq_right iN_ne_i1]
    have hgf : g *ᵥ fvec (m + 2) 1 true = fvec (m + 2) 1 true := by
      rw [hgx _ hf1N, form_comm, hfv, zero_smul, sub_zero]
    refine finish g hg t true ht (peel_assemble g ℓ _ rest t ht hgℓ ?_ ?_ ?_)
    · intro j hj
      have hy := hrestT j (by omega) (t + 1) (by omega)
      have hyN : rest[j] (iN m) = 0 := hSN _ (hTS _ hy)
      rw [hgx _ hyN, hvpair _ hy]
      apply IA_RA_of
      · simp [f1_apply]
      · simp [f1_apply, hyN, iN_ne_i1]
    · refine ⟨c, hc, ?_⟩
      have e : fvec (m + 2) 1 true - c • (g *ᵥ rest[t]) = g *ᵥ w := by
        conv_lhs => rw [← hgf, ← hwz]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        abel
      rw [e]
      exact hgT g _ w hw
    · intro j hj hj'
      have hy : rest[j] ∈ S := hTS _ (hrestT j hj' (j + 2) (by omega))
      have hyN : rest[j] (iN m) = 0 := hSN _ hy
      set z := g *ᵥ rest[j] with hzdef
      have hzN : z (iN m) = 0 := by rw [hzdef, hgx _ hyN]; simp [f1_apply, hyN, iN_ne_i1]
      have hz := decomp1 z
      rw [hzN, zero_smul, add_zero] at hz
      obtain ⟨c1, hc1⟩ : ∃ c1, z (i1 m) = c1 := ⟨_, rfl⟩
      rw [hc1] at hz
      have e : IA m 1 *ᵥ (RA m 1 *ᵥ z) - z = -(c1 • fvec (m + 2) 1 true) := by
        rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, ← hz, sub_self]
      rw [e]
      refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
      rw [← hgf]
      exact hgT g _ _ (spanTake_mono _ (show t + 2 ≤ j + 1 by omega) hsT)
  · -- `ε = −`: `f₁ ∉ E_d`
    have hexN : ∃ i, ∃ h : i < (ℓ :: rest).length, (ℓ :: rest)[i] (iN m) ≠ 0 := by
      by_contra hno
      push Not at hno
      have hall : ∀ x ∈ ℓ :: rest, x (iN m) = 0 := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        exact hno i hi
      have hLI : LIL (fvec (m + 2) 1 true :: ℓ :: rest) := (LIL_cons_iff _ _).mpr ⟨hL.2.1, hf1⟩
      have hiso : ∀ u ∈ fvec (m + 2) 1 true :: ℓ :: rest, ∀ w ∈ fvec (m + 2) 1 true :: ℓ :: rest,
          form (m + 2) u w = 0 := by
        intro u hu w hw
        rcases List.mem_cons.mp hu with rfl | hu <;> rcases List.mem_cons.mp hw with rfl | hw
        · exact hff
        · rw [form_f1]; exact hall w hw
        · rw [form_comm, form_f1]; exact hall u hu
        · exact hL.2.2 u hu w hw
      have := iso_length_le hLI hiso
      rw [List.length_cons, hlen] at this
      omega
    obtain ⟨i, hiL, hiN, himin⟩ : ∃ i, ∃ h : i < (ℓ :: rest).length, (ℓ :: rest)[i] (iN m) ≠ 0 ∧
        ∀ j < i, ∀ h : j < (ℓ :: rest).length, (ℓ :: rest)[j] (iN m) = 0 :=
      ⟨Nat.find hexN, (Nat.find_spec hexN).1, (Nat.find_spec hexN).2, fun j hj h => by
        have := Nat.find_min hexN hj
        push Not at this
        exact this h⟩
    obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := by
      cases i with
      | zero => exact absurd hℓN (by simpa using hiN)
      | succ t => exact ⟨t, rfl⟩
    have ht : t < rest.length := by simpa using hiL
    set b := rest[t] with hbdef
    have hbN : b (iN m) ≠ 0 := by simpa using hiN
    have hpreN : ∀ y ∈ spanTake (ℓ :: rest) (t + 1), y (iN m) = 0 := by
      apply coord_zero_of_span
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_take]
      exact himin j (by simp at hj; omega) _
    set bN := b (iN m) with hbNdef
    have hbS : b ∈ S := Submodule.subset_span (by simp [b])
    have hℓS : ℓ ∈ S := Submodule.subset_span (by simp)
    set w := bN⁻¹ • (b - b 0 • ℓ) with hwdef
    have hwS : w ∈ S := S.smul_mem _ (S.sub_mem hbS (S.smul_mem _ hℓS))
    have hwN : w (iN m) = 1 := by
      simp only [hwdef, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hℓN, mul_zero, sub_zero]
      exact inv_mul_cancel₀ hbN
    have hw0 : w 0 = 0 := by
      simp only [hwdef, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hℓ00, mul_one, sub_self, mul_zero]
    have hbw : b = bN • w + b 0 • ℓ := by
      rw [hwdef, smul_smul, mul_inv_cancel₀ hbN, one_smul, sub_add_cancel]
    set u0 := IA m 1 *ᵥ (RA m 1 *ᵥ w) with hu0def
    have hu0_0 : u0 0 = 0 := by rw [hu0def, IA_zero, RA_zero, hw0]
    have hu0_1 : u0 (i1 m) = 0 := IA_i1 _
    have hu0_N : u0 (iN m) = 0 := IA_iN _
    have hwdec : w = u0 + w (i1 m) • fvec (m + 2) 1 true + fvec (m + 2) 1 false := by
      have h := decomp1 w
      rw [hwN, one_smul] at h
      exact h
    have hSupp : Supp (-u0) 1 (m + 1) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · by_contra h
        have : x = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst this; simp [hu0_0] at hx
      · by_contra h
        have : x = iN m := Fin.ext (by have := x.isLt; simp only [iN_val]; omega)
        subst this; simp [hu0_N] at hx
    have hfu : form (m + 2) (fvec (m + 2) 1 true) (-u0) = 0 := by
      rw [form_f1]; simp [hu0_N]
    set g := siegel (m + 2) (fvec (m + 2) 1 true) (-u0) with hgdef
    have hg : g ∈ BL (m + 2) := siegel_mem_BL _ _ 1 (m + 1) (supp_coord (m + 2) 1) hSupp
      (by omega) (by omega) hff hfu
    have hgx : ∀ x, x (iN m) = 0 → g *ᵥ x = x + form (m + 2) u0 x • fvec (m + 2) 1 true := by
      intro x hx
      rw [hgdef, siegel_mulVec, form_f1, hx, zero_smul, add_zero, mul_zero, zero_smul, sub_zero,
        form_neg_left, neg_smul, sub_neg_eq_add]
    have hu0ℓ : form (m + 2) u0 ℓ = 0 := by
      have h := hSiso w hwS ℓ hℓS
      rw [hwdec, form_add_left, form_add_left, form_smul_left, form_f1, hℓN, mul_zero, add_zero,
        form_fm, hℓ1, add_zero] at h
      exact h
    have hgℓ : g *ᵥ ℓ = ℓ := by rw [hgx ℓ hℓN, hu0ℓ, zero_smul, add_zero]
    have hRw : form m (RA m 1 *ᵥ w) (RA m 1 *ᵥ w) = form (m + 2) u0 u0 := by rw [hu0def, form_IA]
    have hww := hSiso w hwS w hwS
    rw [form_decomp1, hwN, hRw] at hww
    have hu0w : form (m + 2) u0 w = form (m + 2) u0 u0 := by
      conv_lhs => rw [hwdec]
      rw [form_add_right, form_add_right, form_smul_right, form_comm (m + 2) u0 (fvec _ 1 true),
        form_f1, hu0_N, mul_zero, add_zero, form_comm (m + 2) u0 (fvec _ 1 false), form_fm, hu0_1,
        add_zero]
    have hw1 : w (i1 m) = -(form (m + 2) u0 u0) / 2 := by linear_combination hww / 2
    have hgw : g *ᵥ w = fvec (m + 2) 1 false := by
      rw [hgdef, siegel_mulVec, form_f1, hwN, form_neg_left, form_neg_left, form_neg_right, neg_neg,
        hu0w]
      nth_rewrite 1 [hwdec]
      rw [hw1]
      module
    have hgb : g *ᵥ b = bN • fvec (m + 2) 1 false + b 0 • ℓ := by
      conv_lhs => rw [hbw]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul g bN w, Matrix.mulVec_smul g (b 0) ℓ, hgw, hgℓ]
    have hfm_gS : ∀ y ∈ S, (g *ᵥ y) (i1 m) = 0 := by
      intro y hy
      have h := hSiso w hwS y hy
      rw [← form_orth ((orth_iff _ g).mp hg.2.1), hgw, form_fm] at h
      exact h
    have hfmT : ∀ k, t + 1 < k → fvec (m + 2) 1 false ∈ spanTake ((ℓ :: rest).map (g *ᵥ ·)) k := by
      intro k hk
      have e : fvec (m + 2) 1 false = bN⁻¹ • (g *ᵥ b - b 0 • (g *ᵥ ℓ)) := by
        rw [hgb, hgℓ, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hbN, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (sub_mem (hgT g k b (hrestT t ht k hk))
        (Submodule.smul_mem _ _ (hgT g k ℓ (hℓT k (by omega)))))
    refine finish g hg t false ht (peel_assemble g ℓ _ rest t ht hgℓ ?_ ?_ ?_)
    · intro j hj
      have hy := hrestT j (by omega) (t + 1) (by omega)
      have hyN : rest[j] (iN m) = 0 := hpreN _ hy
      apply IA_RA_of
      · exact hfm_gS _ (hTS _ hy)
      · rw [hgx _ hyN]; simp [f1_apply, hyN, iN_ne_i1]
    · refine ⟨bN⁻¹, inv_ne_zero hbN, ?_⟩
      have e : fvec (m + 2) 1 false - bN⁻¹ • (g *ᵥ rest[t]) = -(bN⁻¹ * b 0) • ℓ := by
        rw [← hbdef, hgb, smul_add, smul_smul, inv_mul_cancel₀ hbN, one_smul, smul_smul]
        module
      rw [e]
      have h := hgT g (t + 1) ℓ (hℓT _ (by omega))
      rw [hgℓ] at h
      exact Submodule.smul_mem _ _ h
    · intro j hj hj'
      have hy : rest[j] ∈ S := hTS _ (hrestT j hj' (j + 2) (by omega))
      set z := g *ᵥ rest[j] with hzdef
      have hz1 : z (i1 m) = 0 := hfm_gS _ hy
      have hz := decomp1 z
      rw [hz1, zero_smul, add_zero] at hz
      obtain ⟨c1, hc1⟩ : ∃ c1, z (iN m) = c1 := ⟨_, rfl⟩
      rw [hc1] at hz
      have e : IA m 1 *ᵥ (RA m 1 *ᵥ z) - z = -(c1 • fvec (m + 2) 1 false) := by
        rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, ← hz, sub_self]
      rw [e]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hfmT _ (by omega)))

/-! ### Lemma 8.4 of [MultOne], uniqueness, and the lift -/

/-- The flag of a peeled list. -/
lemma spanTake_peeled (ℓ' : Vec m) (L : List (Vec m)) (t : ℕ) (ε : Bool) (ht : t ≤ L.length) (k : ℕ) :
    spanTake ((IA m 1 *ᵥ ℓ') :: (L.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε)) k =
      if k ≤ t + 1 then (spanTake (ℓ' :: L) k).map (Matrix.toLin' (IA m 1))
      else (spanTake (ℓ' :: L) (k - 1)).map (Matrix.toLin' (IA m 1)) ⊔
        Submodule.span ℂ {fvec (m + 2) 1 ε} := by
  rw [spanTake_ins _ _ _ (by simpa using ht), spanTake_mapR, spanTake_mapR, List.map_cons]

lemma map_IA_i1 {S : Submodule ℂ (Vec m)} {y : Vec (m + 2)} (hy : y ∈ S.map (Matrix.toLin' (IA m 1))) :
    y (i1 m) = 0 := by
  obtain ⟨u, -, rfl⟩ := hy; rw [Matrix.toLin'_apply]; exact IA_i1 u

lemma map_IA_iN {S : Submodule ℂ (Vec m)} {y : Vec (m + 2)} (hy : y ∈ S.map (Matrix.toLin' (IA m 1))) :
    y (iN m) = 0 := by
  obtain ⟨u, -, rfl⟩ := hy; rw [Matrix.toLin'_apply]; exact IA_iN u

lemma map_RA_IA (S : Submodule ℂ (Vec m)) :
    (S.map (Matrix.toLin' (IA m 1))).map (Matrix.toLin' (RA m 1)) = S := by
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, RA_IA m 1, Matrix.toLin'_one,
    Submodule.map_id]

lemma map_congr_of_eqOn {n n' : ℕ} (Y : Submodule ℂ (Vec n)) (φ ψ : Vec n →ₗ[ℂ] Vec n')
    (h : ∀ y ∈ Y, φ y = ψ y) : Y.map φ = Y.map ψ := by
  ext z
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, (h y hy).symm⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, h y hy⟩

/-- `f₁ ∈ W_k` iff `ε = +` and `k ≥ t + 2`. -/
lemma f1_mem_peeled (ℓ' : Vec m) (L : List (Vec m)) (t : ℕ) (ε : Bool) (ht : t ≤ L.length) (k : ℕ) :
    fvec (m + 2) 1 true ∈
        spanTake ((IA m 1 *ᵥ ℓ') :: (L.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε)) k ↔
      ε = true ∧ t + 2 ≤ k := by
  rw [spanTake_peeled _ _ _ _ ht]
  have hf11 : fvec (m + 2) 1 true (i1 m) = 1 := by rw [f1_apply, ite_eq_left rfl]
  split_ifs with hk
  · refine ⟨fun h => absurd (map_IA_i1 h) (by rw [hf11]; exact one_ne_zero), fun h => by omega⟩
  · constructor
    · intro h
      refine ⟨?_, by omega⟩
      by_contra hε
      rw [Bool.not_eq_true] at hε
      subst hε
      obtain ⟨a, ha, z, hz, haz⟩ := Submodule.mem_sup.mp h
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have := congrFun haz (i1 m)
      rw [Pi.add_apply, map_IA_i1 ha, Pi.smul_apply, fm_apply, ite_eq_right i1_ne_iN, smul_zero, zero_add,
        hf11] at this
      exact zero_ne_one this
    · rintro ⟨rfl, -⟩
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- For `ε = −`: `W_k ⊆ f₁^⟂` iff `k ≤ t + 1`; for `ε = +` always. -/
lemma perp_peeled (ℓ' : Vec m) (L : List (Vec m)) (t : ℕ) (ε : Bool) (ht : t ≤ L.length) (k : ℕ) :
    (∀ y ∈ spanTake ((IA m 1 *ᵥ ℓ') :: (L.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε)) k,
      y (iN m) = 0) ↔ (ε = true ∨ k ≤ t + 1) := by
  rw [spanTake_peeled _ _ _ _ ht]
  split_ifs with hk
  · exact ⟨fun _ => Or.inr hk, fun _ y hy => map_IA_iN hy⟩
  · constructor
    · intro h
      left
      by_contra hε
      rw [Bool.not_eq_true] at hε
      subst hε
      have := h _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      rw [fm_apply, ite_eq_left rfl] at this
      exact one_ne_zero this
    · rintro (rfl | h) y hy
      · obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [Pi.add_apply, map_IA_iN ha, Pi.smul_apply, f1_apply, ite_eq_right iN_ne_i1, smul_zero, add_zero]
      · omega

/-- Lemma 8.4 of [MultOne] (uniqueness part, in the coordinates of `V`): the invariants `(s, ε)` and the
quotient flag up to `ḡ = RA g IA ∈ B_{L'}`. Not mapped: see `peel_exists`. -/
theorem peel_unique (ℓ' : Vec m) (L1 L2 : List (Vec m)) (t1 t2 : ℕ) (ε1 ε2 : Bool)
    (ht1 : t1 ≤ L1.length) (ht2 : t2 ≤ L2.length) {g : Mat (m + 2)} (hg : g ∈ BL (m + 2))
    (h : FlagMap g ((IA m 1 *ᵥ ℓ') :: (L1.map (IA m 1 *ᵥ ·)).insertIdx t1 (fvec (m + 2) 1 ε1))
      ((IA m 1 *ᵥ ℓ') :: (L2.map (IA m 1 *ᵥ ·)).insertIdx t2 (fvec (m + 2) 1 ε2))) :
    t1 = t2 ∧ ε1 = ε2 ∧ FlagMap (RA m 1 * g * IA m 1) (ℓ' :: L1) (ℓ' :: L2) := by
  set T1 := (IA m 1 *ᵥ ℓ') :: (L1.map (IA m 1 *ᵥ ·)).insertIdx t1 (fvec (m + 2) 1 ε1)
  set T2 := (IA m 1 *ᵥ ℓ') :: (L2.map (IA m 1 *ᵥ ·)).insertIdx t2 (fvec (m + 2) 1 ε2)
  have hl := BL_diag_ne_zero hg (i1 m)
  have hgf := BL_f1 hg
  have hinj := BL_injective hg
  -- invariance of `f₁ ∈ W_k`
  have hA : ∀ k, fvec (m + 2) 1 true ∈ spanTake T1 k ↔ fvec (m + 2) 1 true ∈ spanTake T2 k := by
    intro k
    rw [← h k]
    constructor
    · intro hf
      have : g *ᵥ fvec (m + 2) 1 true ∈ (spanTake T1 k).map (Matrix.toLin' g) :=
        ⟨_, hf, by rw [Matrix.toLin'_apply]⟩
      rw [hgf] at this
      have := Submodule.smul_mem _ (g (i1 m) (i1 m))⁻¹ this
      rwa [smul_smul, inv_mul_cancel₀ hl, one_smul] at this
    · rintro ⟨y, hy, hgy⟩
      rw [Matrix.toLin'_apply] at hgy
      have e : y = (g (i1 m) (i1 m))⁻¹ • fvec (m + 2) 1 true := by
        apply hinj
        simp only [Matrix.toLin'_apply]
        rw [hgy, Matrix.mulVec_smul, hgf, smul_smul, inv_mul_cancel₀ hl, one_smul]
      have := Submodule.smul_mem _ (g (i1 m) (i1 m)) hy
      rwa [e, smul_smul, mul_inv_cancel₀ hl, one_smul] at this
  -- invariance of `W_k ⊆ f₁^⟂`
  have hB : ∀ k, (∀ y ∈ spanTake T1 k, y (iN m) = 0) ↔ (∀ y ∈ spanTake T2 k, y (iN m) = 0) := by
    intro k
    rw [← h k]
    constructor
    · rintro hy _ ⟨y, hy', rfl⟩
      rw [Matrix.toLin'_apply, BL_N_iff hg]; exact hy y hy'
    · intro hz y hy
      have := hz (g *ᵥ y) ⟨y, hy, by rw [Matrix.toLin'_apply]⟩
      rwa [BL_N_iff hg] at this
  have hε : ε1 = ε2 := by
    cases ε1 <;> cases ε2
    · rfl
    · exfalso
      have := (hA (t2 + 2)).mpr ((f1_mem_peeled ℓ' L2 t2 true ht2 _).mpr ⟨rfl, le_rfl⟩)
      exact absurd ((f1_mem_peeled ℓ' L1 t1 false ht1 _).mp this).1 (by simp)
    · exfalso
      have := (hA (t1 + 2)).mp ((f1_mem_peeled ℓ' L1 t1 true ht1 _).mpr ⟨rfl, le_rfl⟩)
      exact absurd ((f1_mem_peeled ℓ' L2 t2 false ht2 _).mp this).1 (by simp)
    · rfl
  subst hε
  have ht : t1 = t2 := by
    cases ε1
    · have key : ∀ k, k ≤ t1 + 1 ↔ k ≤ t2 + 1 := by
        intro k
        have := hB k
        rw [perp_peeled ℓ' L1 t1 false ht1, perp_peeled ℓ' L2 t2 false ht2] at this
        simpa using this
      have h1 := (key (t1 + 1)).mp le_rfl
      have h2 := (key (t2 + 1)).mpr le_rfl
      omega
    · have key : ∀ k, t1 + 2 ≤ k ↔ t2 + 2 ≤ k := by
        intro k
        have := hA k
        rw [f1_mem_peeled ℓ' L1 t1 true ht1, f1_mem_peeled ℓ' L2 t2 true ht2] at this
        simpa using this
      have h1 := (key (t1 + 2)).mp le_rfl
      have h2 := (key (t2 + 2)).mpr le_rfl
      omega
  subst ht
  refine ⟨rfl, rfl, fun k => ?_⟩
  -- the comparison spaces `Y_k = W_{k'} ∩ f₁^⟂`
  set K : Submodule ℂ (Vec (m + 2)) := LinearMap.ker (LinearMap.proj (iN m) : Vec (m + 2) →ₗ[ℂ] ℂ)
  have hmemK : ∀ y, y ∈ K ↔ y (iN m) = 0 := fun y => Iff.rfl
  set k' := if k ≤ t1 + 1 then k else k + 1
  have hY : ∀ (L : List (Vec m)) (hL : t1 ≤ L.length),
      (spanTake ((IA m 1 *ᵥ ℓ') :: (L.map (IA m 1 *ᵥ ·)).insertIdx t1 (fvec (m + 2) 1 ε1)) k' ⊓ K).map
        (Matrix.toLin' (RA m 1)) = spanTake (ℓ' :: L) k := by
    intro L hL
    set A := (spanTake (ℓ' :: L) k).map (Matrix.toLin' (IA m 1))
    have hAK : A ≤ K := fun y hy => map_IA_iN hy
    have hW : spanTake ((IA m 1 *ᵥ ℓ') :: (L.map (IA m 1 *ᵥ ·)).insertIdx t1 (fvec (m + 2) 1 ε1)) k' =
        if k ≤ t1 + 1 then A else A ⊔ Submodule.span ℂ {fvec (m + 2) 1 ε1} := by
      rw [spanTake_peeled _ _ _ _ hL]
      by_cases hk : k ≤ t1 + 1
      · rw [ite_eq_left hk, show k' = k from ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, show k' = k + 1 from ite_eq_right hk, ite_eq_right (by omega), Nat.add_sub_cancel]
    have hle1 : A ≤ spanTake ((IA m 1 *ᵥ ℓ') :: (L.map (IA m 1 *ᵥ ·)).insertIdx t1 (fvec (m + 2) 1 ε1)) k' ⊓ K := by
      refine le_inf ?_ hAK
      rw [hW]
      split_ifs
      · exact le_rfl
      · exact le_sup_left
    have hle2 : spanTake ((IA m 1 *ᵥ ℓ') :: (L.map (IA m 1 *ᵥ ·)).insertIdx t1 (fvec (m + 2) 1 ε1)) k' ⊓ K ≤
        A ⊔ Submodule.span ℂ {fvec (m + 2) 1 ε1} := by
      refine le_trans inf_le_left ?_
      rw [hW]
      split_ifs
      · exact le_sup_left
      · exact le_rfl
    have hRf : (Submodule.span ℂ {fvec (m + 2) 1 ε1}).map (Matrix.toLin' (RA m 1)) = ⊥ := by
      rw [map_span_single]
      cases ε1
      · rw [RA_fm, Submodule.span_zero_singleton]
      · rw [RA_f1, Submodule.span_zero_singleton]
    apply le_antisymm
    · have := Submodule.map_mono (f := Matrix.toLin' (RA m 1)) hle2
      rwa [Submodule.map_sup, hRf, sup_bot_eq, map_RA_IA] at this
    · have := Submodule.map_mono (f := Matrix.toLin' (RA m 1)) hle1
      rwa [map_RA_IA] at this
  have hgY : (spanTake T1 k' ⊓ K).map (Matrix.toLin' g) = spanTake T2 k' ⊓ K := by
    apply le_antisymm
    · rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨by rw [← h k']; exact ⟨y, hy1, rfl⟩, ?_⟩
      show (Matrix.toLin' g y) (iN m) = 0
      rw [Matrix.toLin'_apply, BL_N_iff hg]; exact hy2
    · rintro z ⟨hz1, hz2⟩
      rw [← h k'] at hz1
      obtain ⟨y, hy, rfl⟩ := hz1
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      have hz2' : (Matrix.toLin' g y) (iN m) = 0 := hz2
      rw [Matrix.toLin'_apply, BL_N_iff hg] at hz2'
      exact hz2'
  rw [← hY L1 ht1, ← hY L2 ht2, ← hgY, ← Submodule.map_comp, ← Submodule.map_comp]
  refine map_congr_of_eqOn _ _ _ fun y hy => ?_
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply]
  exact (RA_g_of_perp hg hy.2).symm

lemma liftA0_IA (g' : Mat m) (u : Vec m) :
    liftA (m := m) 0 true g' *ᵥ (IA m 1 *ᵥ u) = IA m 1 *ᵥ (g' *ᵥ u) := by
  have h := liftA_mulVec (m := m) 0 true g' (IA m 1 *ᵥ u)
  rw [c0A_zero, sig_i1, zero_succ_val, RA_IA_v, IA_i1, IA_iN, zero_smul, zero_smul, add_zero,
    add_zero] at h
  exact h

lemma liftA0_f (g' : Mat m) (ε : Bool) :
    liftA (m := m) 0 true g' *ᵥ fvec (m + 2) 1 ε = fvec (m + 2) 1 ε := by
  have h := liftA_mulVec (m := m) 0 true g' (fvec (m + 2) 1 ε)
  rw [c0A_zero, sig_i1, zero_succ_val] at h
  rw [h]
  cases ε
  · rw [RA_fm, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, fm_apply, fm_apply, ite_eq_right i1_ne_iN,
      ite_eq_left rfl, zero_smul, zero_add, one_smul, fm_eq]
    rfl
  · rw [RA_f1, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, f1_apply, f1_apply, ite_eq_left rfl,
      ite_eq_right iN_ne_i1, zero_smul, add_zero, one_smul, f1_eq]
    rfl

lemma liftA0_mul_IA (g' : Mat m) : liftA (m := m) 0 true g' * IA m 1 = IA m 1 * g' :=
  mat_ext_mulVec _ _ fun v => by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, liftA0_IA]

/-- `liftA g'` maps `ins_{s,ε}(E')` to `ins_{s,ε}(g' E')`. -/
lemma flagMap_liftA (g' : Mat m) (ℓ' : Vec m) (L1 L2 : List (Vec m)) (t : ℕ) (ε : Bool)
    (ht1 : t ≤ L1.length) (ht2 : t ≤ L2.length) (h : FlagMap g' (ℓ' :: L1) (ℓ' :: L2)) :
    FlagMap (liftA (m := m) 0 true g')
      ((IA m 1 *ᵥ ℓ') :: (L1.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε))
      ((IA m 1 *ᵥ ℓ') :: (L2.map (IA m 1 *ᵥ ·)).insertIdx t (fvec (m + 2) 1 ε)) := by
  have hc : ∀ S : Submodule ℂ (Vec m), (S.map (Matrix.toLin' (IA m 1))).map
      (Matrix.toLin' (liftA (m := m) 0 true g')) = (S.map (Matrix.toLin' g')).map (Matrix.toLin' (IA m 1)) := by
    intro S
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
      liftA0_mul_IA]
  intro k
  rw [spanTake_peeled _ _ _ _ ht1, spanTake_peeled _ _ _ _ ht2]
  split_ifs
  · rw [hc, h k]
  · rw [Submodule.map_sup, hc, h, map_span_single, liftA0_f]

end Peel

end AutomorphicPeriods.HCMultiplicityOne.RS
