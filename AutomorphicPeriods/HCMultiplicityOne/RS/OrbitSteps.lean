module

public import AutomorphicPeriods.HCMultiplicityOne.RS.OrbitShift
public import AutomorphicPeriods.HCMultiplicityOne.RS.LPCaseB2

/-!
# Theorem 8.6 of [MultOne]: the case-(B) steps

Source: Lemma 8.5 of [MultOne] (B1),
(B2) and the proof of Theorem 8.6 of [MultOne].

* (B2), `j_tex = 1` (Lean `j = 0`): the quotient `W₁^⟂/W₁ ≅ V_mid` (`IB`, `RB` of `LPCaseB2.lean`); the
  lift of `g_mid ∈ B_mid` is `liftA 0 true g_mid` (it fixes `w₁` and maps `IB u` to `IB (g_mid u)`),
  and `ḡ = RB g IB = RA g IA ∈ B_mid` (`RBgIB_eq`).
* (B2), `j_tex ≥ 2`: the representative of size `n = m + 2` is `ins_{s₁,ε₁}` applied to the
  representative of the datum of size `m` with `j_tex − 1`, embedded by `IA m 1`
  (`flagVecs_B2_succ`); Lemma 8.4 of [MultOne] (`peel_exists`, `peel_unique`,
  `RS/OrbitShift.lean`) peels `f₁`,
  and induction on `j` (`H^{(a)} = (T_a × H^{(a+1)}) ⋉ U_{P_1^{(a)}}`).
* (B1): Lemma 8.4 of [MultOne] applied `r` times, by induction on `r` over the odd sizes
  `2t + 1` (`b1_exists`, from `n = 1`), with the signed permutation recorded as a list.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-! ### The embedding `IA m 1` on the vectors of the representatives -/

lemma IA_coord (m q : ℕ) (hq : q < m + 1) : IA m 1 *ᵥ coord m q = coord (m + 2) (skipA m 1 q) := by
  rw [IA_mulVec, coord_single m q hq]
  funext x
  simp only [embedA, Pi.single_apply, coord_apply]
  rw [Finset.sum_eq_single ⟨q, hq⟩]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma skipA_one (m q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ m) : skipA m 1 q = q + 1 := by
  unfold skipA; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

lemma IA_fvec (m k : ℕ) (b : Bool) (hk : 1 ≤ k) (hk' : 2 * k ≤ m) :
    IA m 1 *ᵥ fvec m k b = fvec (m + 2) (k + 1) b := by
  rw [fvec_eq, IA_coord _ _ (by unfold fidx; split_ifs <;> omega), fvec_eq]
  congr 1
  cases b
  · simp only [fidx, Bool.false_eq_true, ite_false]
    rw [skipA_one _ _ (by omega) (by omega)]; omega
  · simp only [fidx, ite_true]
    rw [skipA_one _ _ (by omega) (by omega)]

lemma IA_wvec (m J : ℕ) (hJ : 1 ≤ J) (hJ' : 2 * J ≤ m) :
    IA m 1 *ᵥ wvec m J = wvec (m + 2) (J + 1) := by
  simp only [wvec, Matrix.mulVec_add, Matrix.mulVec_smul, IA_fvec m J _ hJ hJ', IA_e0']

lemma IA_b1 (m : ℕ) (hm : 1 ≤ m) (α : Bool) :
    IA m 1 *ᵥ (sgnI α • f0 m + e0 m) = sgnI α • f0 (m + 2) + e0 (m + 2) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, IA_e0', f0, IA_coord _ _ (by simp only [rk]; omega),
    skipA_one _ _ (by omega) (by simp only [rk]; omega), f0]
  congr 3
  simp only [rk]; omega

lemma IA_cB (mm J q : ℕ) (hJ : 1 ≤ J) (hq : q < mm + 1) :
    IA (mm + 2 * J) 1 *ᵥ cB mm J q = cB mm (J + 1) q := by
  unfold cB
  split_ifs with h
  · rw [Matrix.mulVec_sub, IA_coord _ _ (by omega), IA_coord _ _ (by omega),
      skipA_one _ _ hJ (by omega)]
    simp only [skipA, ite_true]
    rfl
  · rw [IA_coord _ _ (by omega), skipA_one _ _ (by omega) (by omega)]
    congr 1; omega

lemma IA_embedB2 (mm J : ℕ) (hJ : 1 ≤ J) (y : Vec mm) :
    IA (mm + 2 * J) 1 *ᵥ embedB2 mm J y = embedB2 mm (J + 1) y := by
  rw [embedB2_expand, embedB2_expand, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mulVec_smul, IA_cB mm J q hJ q.isLt]

/-! ### The representatives of case (B2) -/

/-- The flag of `B2 j ins hins pmid` after its first vector `w_{j+1}`. -/
noncomputable def tailB2 (mm j : ℕ) (ins : Fin j → ℕ × Bool) (pmid : Rep mm) :
    List (Vec (mm + 2 * (j + 1))) :=
  (List.finRange j).foldr
    (fun a L => L.insertIdx ((ins a).1 - 1) (fvec (mm + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2))
    ((flagVecs pmid).map (embedB2 mm (j + 1)))

lemma flagVecs_B2 {mm j : ℕ} (ins : Fin j → ℕ × Bool)
    (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (mm + 1) / 2) (pmid : Rep mm) :
    flagVecs (Rep.B2 j ins hins pmid) = wvec (mm + 2 * (j + 1)) (j + 1) :: tailB2 mm j ins pmid := rfl

lemma tailB2_length {mm j : ℕ} (ins : Fin j → ℕ × Bool)
    (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (mm + 1) / 2) (pmid : Rep mm) :
    (tailB2 mm j ins pmid).length = dd (mm + 2 * (j + 1)) - 1 := by
  have h := flagVecs_length (Rep.B2 j ins hins pmid)
  rw [flagVecs_B2, List.length_cons] at h
  omega

lemma hins_succ {mm j : ℕ} {ins : Fin (j + 1) → ℕ × Bool}
    (hins : ∀ a : Fin (j + 1), 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j + 1 - (a : ℕ) + (mm + 1) / 2) :
    ∀ a : Fin j, 1 ≤ (ins a.succ).1 ∧ (ins a.succ).1 ≤ j - (a : ℕ) + (mm + 1) / 2 := by
  intro a
  have := hins a.succ
  simp only [Fin.val_succ] at this
  omega

lemma foldr_IA {mm j : ℕ} (ins : Fin (j + 1) → ℕ × Bool) (pmid : Rep mm) (l : List (Fin j)) :
    l.foldr (fun (a : Fin j) L => L.insertIdx ((ins a.succ).1 - 1)
        (fvec (mm + 2 * (j + 1 + 1)) ((a.succ : ℕ) + 1) (ins a.succ).2))
      ((flagVecs pmid).map (embedB2 mm (j + 1 + 1))) =
    (l.foldr (fun (a : Fin j) L => L.insertIdx ((ins a.succ).1 - 1)
        (fvec (mm + 2 * (j + 1)) ((a : ℕ) + 1) (ins a.succ).2))
      ((flagVecs pmid).map (embedB2 mm (j + 1)))).map (IA (mm + 2 * (j + 1)) 1 *ᵥ ·) := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, List.map_map]
    symm
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply]
    exact IA_embedB2 mm (j + 1) (by omega) y
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [ih, List.map_insertIdx, IA_fvec _ _ _ (by omega) (by have := a.isLt; omega), Fin.val_succ]
    rfl

/-- The (B2) representative with `j_tex ≥ 2` is the insertion of `f_{ε₁}` at step `s₁` into the
image of the representative with `j_tex − 1`. -/
lemma flagVecs_B2_succ {mm j : ℕ} (ins : Fin (j + 1) → ℕ × Bool)
    (hins : ∀ a : Fin (j + 1), 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j + 1 - (a : ℕ) + (mm + 1) / 2)
    (pmid : Rep mm) :
    flagVecs (Rep.B2 (j + 1) ins hins pmid) =
      (IA (mm + 2 * (j + 1)) 1 *ᵥ wvec (mm + 2 * (j + 1)) (j + 1)) ::
        ((tailB2 mm j (fun a => ins a.succ) pmid).map (IA (mm + 2 * (j + 1)) 1 *ᵥ ·)).insertIdx
          ((ins 0).1 - 1) (fvec (mm + 2 * (j + 1) + 2) 1 (ins 0).2) := by
  rw [flagVecs_B2, IA_wvec _ _ (by omega) (by omega)]
  congr 1
  rw [tailB2, List.finRange_succ, List.foldr_cons, List.foldr_map]
  congr 1
  exact foldr_IA ins pmid (List.finRange j)

/-! ### Case (B2), `j_tex = 1`: the datum `V_mid` (Lemma 8.5 of [MultOne] (B2) with
`V_top = 0`) -/

section B2zero

variable {mm : ℕ}

lemma IB_eq (u : Vec mm) : IB mm 0 *ᵥ u = IA mm 1 *ᵥ u - u 0 • fvec (mm + 2) 1 true := by
  funext x
  rw [IB_mulVec, Pi.sub_apply, Pi.smul_apply, f1_apply, smul_eq_mul]
  have hx := x.isLt
  by_cases h0 : (x : ℕ) = 0
  · obtain rfl : x = 0 := Fin.ext h0
    rw [embedB2_zero _ _ le_rfl _ _ rfl, IA_zero, ite_eq_right (fun e => i1_ne_zero e.symm)]
    ring
  by_cases h1 : (x : ℕ) = 1
  · obtain rfl : x = i1 mm := Fin.ext h1
    rw [embedB2_jj _ _ le_rfl _ _ rfl, IA_i1, ite_eq_left rfl]
    ring
  by_cases hN : (x : ℕ) = mm + 2
  · obtain rfl : x = iN mm := Fin.ext hN
    rw [embedB2_out _ _ _ _ (by simp) (by simp only [iN_val]; omega), IA_iN, ite_eq_right iN_ne_i1]
    ring
  · rw [embedB2_shift _ _ le_rfl _ _ ⟨(x : ℕ) - 1, by omega⟩ (by simp only; omega)
      (by simp only; omega), ite_eq_right (fun e => h1 (by rw [e]; rfl)), IA_mulVec]
    have := embedA_skip mm 1 u ⟨(x : ℕ) - 1, by omega⟩
    rw [show (⟨skipA mm 1 ((x : ℕ) - 1), skipA_lt mm 1 _ (by omega)⟩ : Fin (mm + 2 + 1)) = x from
      Fin.ext (by simp only; rw [skipA_one _ _ (by omega) (by omega)]; omega)] at this
    rw [this]
    ring

lemma decompW (v : Vec (mm + 2)) (hv : form (mm + 2) (wvec (mm + 2) 1) v = 0) :
    v = IB mm 0 *ᵥ (RB mm 0 *ᵥ v) + v (iN mm) • wvec (mm + 2) 1 := by
  have h := decompB (m := mm) (j := 0) v (fun x hx => by
    have := x.isLt; unfold TopB at hx; omega)
  have h' : v = IB mm 0 *ᵥ (RB mm 0 *ᵥ v) + v (iN mm) • wvec (mm + 2) 1 +
      (v (i1 mm) + v 0 - (1 / 2 : ℂ) * v (iN mm)) • fvec (mm + 2) 1 true := h
  have hw : form (mm + 2) (wvec (mm + 2) 1) v = (-(1 / 2 : ℂ)) * v (iN mm) + v 0 + v (i1 mm) :=
    form_w_right (m := mm) (j := 0) v
  have e : v (i1 mm) + v 0 - (1 / 2 : ℂ) * v (iN mm) = 0 := by
    rw [hv] at hw; linear_combination -hw
  rw [e, zero_smul, add_zero] at h'
  exact h'

lemma form_w_w : form (mm + 2) (wvec (mm + 2) 1) (wvec (mm + 2) 1) = 0 :=
  form_wvec_wvec mm 1 le_rfl

lemma RB_IB_v (u : Vec mm) : RB mm 0 *ᵥ (IB mm 0 *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, RB_IB, Matrix.one_mulVec]

lemma RB_w : RB mm 0 *ᵥ wvec (mm + 2) 1 = 0 := by
  have h := decompW (wvec (mm + 2) 1) form_w_w
  have hN : wvec (mm + 2) 1 (iN mm) = 1 := by
    simp [wvec, fvec, e0, coord, iN]
  rw [hN, one_smul] at h
  have h2 : IB mm 0 *ᵥ (RB mm 0 *ᵥ wvec (mm + 2) 1) = 0 := by
    have := congrArg (· - wvec (mm + 2) 1) h
    simp only [sub_self, add_sub_cancel_right] at this
    exact this.symm
  have := congrArg (RB mm 0 *ᵥ ·) h2
  rw [RB_IB_v, Matrix.mulVec_zero] at this
  exact this

lemma form_IB (u v : Vec mm) : form (mm + 2) (IB mm 0 *ᵥ u) (IB mm 0 *ᵥ v) = form mm u v := by
  have := hadjB mm 0 u (IB mm 0 *ᵥ v)
  rw [RB_IB_v] at this
  exact this

lemma form_w_IB (u : Vec mm) : form (mm + 2) (wvec (mm + 2) 1) (IB mm 0 *ᵥ u) = 0 := by
  rw [IB_mulVec]; exact form_wvec_embedB2 mm 1 le_rfl u

lemma liftA0_IB {g' : Mat mm} (hg' : g' ∈ BL mm) (u : Vec mm) :
    liftA (m := mm) 0 true g' *ᵥ (IB mm 0 *ᵥ u) = IB mm 0 *ᵥ (g' *ᵥ u) := by
  rw [IB_eq, IB_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, liftA0_IA, liftA0_f, BL_mulVec_zero hg']

lemma liftA0_mul_IB {g' : Mat mm} (hg' : g' ∈ BL mm) :
    liftA (m := mm) 0 true g' * IB mm 0 = IB mm 0 * g' :=
  mat_ext_mulVec _ _ fun v => by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, liftA0_IB hg']

lemma liftA0_w {g' : Mat mm} (hg' : g' ∈ BL mm) :
    liftA (m := mm) 0 true g' *ᵥ wvec (mm + 2) 1 = wvec (mm + 2) 1 := by
  have he := (liftA_mem_BL (m := mm) 0 true hg').2.2.1
  simp only [wvec, Matrix.mulVec_add, Matrix.mulVec_smul, liftA0_f]
  rw [he]

lemma RB_eq_RA (y : Vec (mm + 2)) : RB mm 0 *ᵥ y = RA mm 1 *ᵥ y - y (iN mm) • e0 mm := by
  funext q
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e0, coord_apply]
  by_cases hq : (q : ℕ) = 0
  · obtain rfl : q = 0 := Fin.ext hq
    rw [RB_mulVec_zero, RA_zero]
    simp only [Fin.val_zero, ite_true, mul_one]
    rfl
  · rw [RB_mulVec_pos _ _ _ _ hq, RA_mulVec, ite_eq_right hq, mul_zero, sub_zero]
    congr 1
    ext
    simp only
    rw [skipA_one _ _ (by omega) (by have := q.isLt; omega)]
    omega

/-- `ḡ = RB g IB` is `RA g IA` (in particular it lies in `B_mid`). -/
lemma RBgIB_eq {g : Mat (mm + 2)} (hg : g ∈ BL (mm + 2)) :
    RB mm 0 * g * IB mm 0 = RA mm 1 * g * IA mm 1 := by
  refine mat_ext_mulVec _ _ fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    RB_eq_RA]
  have hN : (g *ᵥ (IB mm 0 *ᵥ v)) (iN mm) = 0 := by
    rw [BL_N_iff hg, IB_eq, Pi.sub_apply, IA_iN, Pi.smul_apply, f1_apply, ite_eq_right iN_ne_i1]; simp
  rw [hN, zero_smul, sub_zero, IB_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, BL_f1 hg,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, RA_f1, smul_zero, smul_zero, sub_zero]

/-- Case (B2) with `j_tex = 1`, existence (with `V_top = 0`). -/
theorem b2zero_exists (IH : ExistsRep mm) (rest : List (Vec (mm + 2)))
    (hL : IsoList (mm + 2) (wvec (mm + 2) 1 :: rest)) :
    ∃ pmid : Rep mm, ∃ g ∈ BL (mm + 2),
      FlagMap g (wvec (mm + 2) 1 :: rest) (wvec (mm + 2) 1 :: (flagVecs pmid).map (IB mm 0 *ᵥ ·)) := by
  set w := wvec (mm + 2) 1 with hwdef
  have hLI := (LIL_cons_iff _ _).mp hL.2.1
  have hsub : Submodule.span ℂ {v | v ∈ rest} ≤ Submodule.span ℂ {v | v ∈ w :: rest} :=
    Submodule.span_mono fun x hx => List.mem_cons_of_mem _ hx
  have hperp : ∀ v ∈ Submodule.span ℂ {v | v ∈ rest}, form (mm + 2) w v = 0 := fun v hv =>
    isotropic_span hL.2.2 _ (Submodule.subset_span (by simp)) v (hsub hv)
  have hdec : ∀ v ∈ Submodule.span ℂ {v | v ∈ rest}, v = IB mm 0 *ᵥ (RB mm 0 *ᵥ v) + v (iN mm) • w :=
    fun v hv => decompW v (hperp v hv)
  have hmem : ∀ v ∈ rest, v ∈ Submodule.span ℂ {v | v ∈ rest} := fun v hv => Submodule.subset_span hv
  have hE' : IsoList mm (rest.map (RB mm 0 *ᵥ ·)) := by
    refine ⟨?_, ?_, ?_⟩
    · have := hL.1
      simp only [List.length_cons, dd] at this
      simp only [List.length_map, dd]
      omega
    · have e : rest.map (RB mm 0 *ᵥ ·) = rest.map (Matrix.toLin' (RB mm 0)) := by
        simp [Matrix.toLin'_apply]
      rw [e]
      refine LIL_map_disjoint _ ?_ hLI.1
      rw [Submodule.disjoint_def]
      intro x hx hker
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hker
      have hd := hdec x hx
      rw [hker, Matrix.mulVec_zero, zero_add] at hd
      by_cases hc : x (iN mm) = 0
      · rw [hd, hc, zero_smul]
      · exfalso
        apply hLI.2
        have : w = (x (iN mm))⁻¹ • x := by
          rw [eq_inv_smul_iff₀ hc]; exact hd.symm
        rw [this]
        exact Submodule.smul_mem _ _ hx
    · intro u' hu' v' hv'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      rw [← form_IB]
      have h1 := hdec u (hmem u hu)
      have h2 := hdec v (hmem v hv)
      have e1 : IB mm 0 *ᵥ (RB mm 0 *ᵥ u) = u - u (iN mm) • w := eq_sub_of_add_eq h1.symm
      have e2 : IB mm 0 *ᵥ (RB mm 0 *ᵥ v) = v - v (iN mm) • w := eq_sub_of_add_eq h2.symm
      rw [e1, e2, form_sub_left, form_sub_right, form_sub_right, form_smul_left, form_smul_right,
        form_smul_left, form_smul_right, form_w_w, hL.2.2 u (List.mem_cons_of_mem _ hu) v
          (List.mem_cons_of_mem _ hv), hperp v (hmem v hv), form_comm (mm + 2) u w,
        hperp u (hmem u hu)]
      ring
  obtain ⟨pmid, g', hg', hfm'⟩ := IH _ hE'
  refine ⟨pmid, liftA (m := mm) 0 true g', liftA_mem_BL _ _ hg', ?_⟩
  have hT : ∀ k, spanTake (w :: (rest.map (RB mm 0 *ᵥ ·)).map (IB mm 0 *ᵥ ·)) k = spanTake (w :: rest) k := by
    refine spanTake_tri (by simp) fun i hi => ?_
    cases i with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      refine ⟨1, one_ne_zero, ?_⟩
      simp only [List.getElem_cons_succ, List.getElem_map, one_smul]
      have h1 := hdec _ (hmem _ (List.getElem_mem hj))
      have e : IB mm 0 *ᵥ (RB mm 0 *ᵥ rest[j]) - rest[j] = -(rest[j] (iN mm) • w) := by
        rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, ← h1, sub_self]
      rw [e]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _
        (getElem_mem_spanTake (w :: rest) 0 (by simp) (by omega)))
  intro k
  rw [← hT k]
  cases k with
  | zero => simp [spanTake]
  | succ k =>
    rw [spanTake_cons_succ, spanTake_cons_succ, Submodule.map_sup, map_span_single, liftA0_w hg',
      ← spanTake_mapR (IB mm 0) (rest.map (RB mm 0 *ᵥ ·)) k, ← spanTake_mapR (IB mm 0) (flagVecs pmid) k,
      ← Submodule.map_comp, ← Matrix.toLin'_mul,
      liftA0_mul_IB hg', Matrix.toLin'_mul, Submodule.map_comp, hfm' k]

/-- Case (B2) with `j_tex = 1`, uniqueness: `ḡ = RB g IB` maps `p_mid` to `q_mid`. -/
theorem b2zero_unique {g : Mat (mm + 2)} (hg : g ∈ BL (mm + 2)) (P Q : List (Vec mm))
    (hfm : FlagMap g (wvec (mm + 2) 1 :: P.map (IB mm 0 *ᵥ ·)) (wvec (mm + 2) 1 :: Q.map (IB mm 0 *ᵥ ·))) :
    FlagMap (RA mm 1 * g * IA mm 1) P Q := by
  obtain ⟨c, hc⟩ := flagMap_head hfm
  intro k
  have h := congrArg (Submodule.map (Matrix.toLin' (RB mm 0))) (hfm (k + 1))
  rw [spanTake_cons_succ, spanTake_cons_succ, Submodule.map_sup, Submodule.map_sup,
    Submodule.map_sup, map_span_single, map_span_single, hc, map_span_single,
    Matrix.mulVec_smul, RB_w, smul_zero, Submodule.span_zero_singleton,
    bot_sup_eq, bot_sup_eq, ← spanTake_mapR, ← spanTake_mapR, ← Submodule.map_comp,
    ← Submodule.map_comp, ← Submodule.map_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
    ← Matrix.toLin'_mul, RB_IB, Matrix.toLin'_one, Submodule.map_id, RBgIB_eq hg] at h
  exact h

end B2zero

/-! ### Case (B2): the steps -/

lemma map_embedB2_one {mm : ℕ} (P : Rep mm) :
    (flagVecs P).map (embedB2 mm (0 + 1)) = (flagVecs P).map (IB mm 0 *ᵥ ·) := by
  simp [IB_mulVec]

/-- Case (B2), existence: Lemma 8.5 of [MultOne] (B2) and
Lemma 8.4 of [MultOne] applied `j−1` times, by induction on `j`. -/
theorem stepB2Exists : StepB2Exists := by
  intro mm j IH
  induction j with
  | zero =>
    intro rest hL
    obtain ⟨pmid, g, hg, hfm⟩ := b2zero_exists IH rest hL
    refine ⟨Fin.elim0, fun a => a.elim0, pmid, g, hg, ?_⟩
    rw [flagVecs_B2, tailB2]
    simp only [List.finRange_zero, List.foldr_nil]
    rw [map_embedB2_one]
    exact hfm
  | succ j ihj =>
    intro rest hL
    have hw := IA_wvec (mm + 2 * (j + 1)) (j + 1) (by omega) (by omega)
    have hL' : IsoList (mm + 2 * (j + 1) + 2)
        ((IA (mm + 2 * (j + 1)) 1 *ᵥ wvec (mm + 2 * (j + 1)) (j + 1)) :: rest) := by
      rw [hw]; exact hL
    obtain ⟨g, hg, t, ε, L', htL, hiso', hfm⟩ :=
      peel_exists (wvec (mm + 2 * (j + 1)) (j + 1)) (wvec_zero _ _ (by omega) (by omega)) rest hL'
    obtain ⟨ins', hins', pmid, g', hg', hfm'⟩ := ihj L' hiso'
    rw [flagVecs_B2] at hfm'
    have hlen' := tailB2_length ins' hins' pmid
    have hLlen : L'.length + 1 = dd (mm + 2 * (j + 1)) := by
      have := hiso'.1; simpa using this
    refine ⟨Fin.cons (t + 1, ε) ins', ?_, pmid, liftA (m := mm + 2 * (j + 1)) 0 true g' * g,
      mul_mem_BL (liftA_mem_BL _ _ hg') hg, ?_⟩
    · intro a
      refine Fin.cases ?_ (fun a => ?_) a
      · simp only [Fin.cons_zero, Fin.val_zero]
        simp only [dd] at hLlen
        omega
      · simp only [Fin.cons_succ, Fin.val_succ]
        have := hins' a
        omega
    · rw [flagVecs_B2_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.add_sub_cancel]
      show FlagMap _ (wvec (mm + 2 * (j + 1) + 2) (j + 1 + 1) :: rest) _
      rw [← hw]
      have hlen'' : (tailB2 mm j (fun a => ins' a) pmid).length = dd (mm + 2 * (j + 1)) - 1 := hlen'
      exact hfm.trans (flagMap_liftA g' _ L' _ t ε htL (by omega) hfm')

/-- Case (B2), uniqueness, by induction on `j`: Lemma 8.4 of [MultOne] (`peel_unique`) recovers
`(s₁, ε₁)` and the flag in `U^{(2)}` up to `ḡ ∈ B_L` of the smaller datum. -/
theorem stepB2Unique : StepB2Unique := by
  intro mm j IH
  induction j with
  | zero =>
    intro ins ins' hins hins' pmid qmid g hg hfm
    refine ⟨funext fun a => a.elim0, ?_⟩
    rw [flagVecs_B2, flagVecs_B2, tailB2, tailB2] at hfm
    simp only [List.finRange_zero, List.foldr_nil] at hfm
    rw [map_embedB2_one, map_embedB2_one] at hfm
    exact IH pmid qmid _ (RgI_mem_BL hg) (b2zero_unique hg _ _ hfm)
  | succ j ihj =>
    intro ins ins' hins hins' pmid qmid g hg hfm
    rw [flagVecs_B2_succ, flagVecs_B2_succ] at hfm
    have hl1 := tailB2_length (fun a => ins a.succ) (hins_succ hins) pmid
    have hl2 := tailB2_length (fun a => ins' a.succ) (hins_succ hins') qmid
    have h01 := hins 0
    have h02 := hins' 0
    simp only [Fin.val_zero] at h01 h02
    obtain ⟨ht, hε, hfm'⟩ := peel_unique _ _ _ _ _ _ _
      (by rw [hl1]; simp only [dd]; omega)
      (by rw [hl2]; simp only [dd]; omega) hg hfm
    obtain ⟨h1, rfl⟩ := ihj (fun a => ins a.succ) (fun a => ins' a.succ) (hins_succ hins)
      (hins_succ hins') pmid qmid _ (RgI_mem_BL hg) hfm'
    refine ⟨funext fun a => Fin.cases ?_ (fun a => congrFun h1 a) a, rfl⟩
    exact Prod.ext (by omega) hε

/-! ### Case (B1) -/

/-- Case (B1) for the odd sizes `2t + 1`: Lemma 8.4 of [MultOne] applied `t` times; the signed
permutation `(σ, ε)` is recorded as the list `c` of pairs `(a_k, ε_k)`. -/
theorem b1_exists (t : ℕ) : ∀ (α : Bool) (rest : List (Vec (2 * t + 1))),
    IsoList (2 * t + 1) ((sgnI α • f0 (2 * t + 1) + e0 (2 * t + 1)) :: rest) →
    ∃ c : List (ℕ × Bool), (c.map Prod.fst).Perm (List.range' 1 t) ∧
      ∃ g ∈ BL (2 * t + 1), FlagMap g ((sgnI α • f0 (2 * t + 1) + e0 (2 * t + 1)) :: rest)
        ((sgnI α • f0 (2 * t + 1) + e0 (2 * t + 1)) :: c.map (fun p => fvec (2 * t + 1) p.1 p.2)) := by
  induction t with
  | zero =>
    intro α rest hL
    have : rest = [] := by
      have := hL.1
      simp only [List.length_cons, dd] at this
      exact List.length_eq_zero_iff.mp (by omega)
    subst this
    exact ⟨[], by simp, 1, one_mem_BL _, FlagMap.one _⟩
  | succ t ih =>
    intro α rest hL
    have hb := IA_b1 (2 * t + 1) (by omega) α
    have hL' : IsoList (2 * t + 1 + 2)
        ((IA (2 * t + 1) 1 *ᵥ (sgnI α • f0 (2 * t + 1) + e0 (2 * t + 1))) :: rest) := by
      rw [hb]; exact hL
    obtain ⟨g, hg, t0, ε, L', htL, hiso', hfm⟩ :=
      peel_exists (m := 2 * t + 1) (sgnI α • f0 (2 * t + 1) + e0 (2 * t + 1)) (b1vec_zero _ α) rest hL'
    obtain ⟨c', hc', g', hg', hfm'⟩ := ih α L' hiso'
    have hc'len : c'.length = t := by simpa using hc'.length_eq
    have hLlen : L'.length = t := by
      have := hiso'.1; simp only [List.length_cons, dd] at this; omega
    have hmem : ∀ p ∈ c', 1 ≤ p.1 ∧ p.1 < 1 + t := by
      intro p hp
      have := hc'.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hp)
      rw [List.mem_range'_1] at this
      exact this
    refine ⟨(c'.map (fun p => (p.1 + 1, p.2))).insertIdx t0 (1, ε), ?_,
      liftA (m := 2 * t + 1) 0 true g' * g, mul_mem_BL (liftA_mem_BL _ _ hg') hg, ?_⟩
    · rw [List.map_insertIdx, List.map_map]
      refine (List.perm_insertIdx _ _ (by simp; omega)).trans ?_
      rw [List.range'_succ]
      refine List.Perm.cons _ ?_
      have e1 : c'.map (Prod.fst ∘ fun p : ℕ × Bool => (p.1 + 1, p.2)) = (c'.map Prod.fst).map (· + 1) := by
        simp [List.map_map, Function.comp_def]
      have e2 : (List.range' 1 t).map (· + 1) = List.range' (1 + 1) t := by
        rw [← List.map_add_range' (a := 1) 1 t 1]
        congr 1
        funext x; omega
      rw [e1, ← e2]
      exact hc'.map _
    · have e : (sgnI α • f0 (2 * (t + 1) + 1) + e0 (2 * (t + 1) + 1)) ::
            ((c'.map (fun p => (p.1 + 1, p.2))).insertIdx t0 (1, ε)).map
              (fun p => fvec (2 * (t + 1) + 1) p.1 p.2) =
          (IA (2 * t + 1) 1 *ᵥ (sgnI α • f0 (2 * t + 1) + e0 (2 * t + 1))) ::
            ((c'.map (fun p => fvec (2 * t + 1) p.1 p.2)).map (IA (2 * t + 1) 1 *ᵥ ·)).insertIdx t0
              (fvec (2 * t + 1 + 2) 1 ε) := by
        rw [hb, List.map_insertIdx, List.map_map, List.map_map]
        congr 2
        refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply]
        have := hmem p hp
        rw [IA_fvec _ _ _ (by omega) (by omega)]
        rfl
      rw [e]
      show FlagMap _ ((sgnI α • f0 (2 * t + 1 + 2) + e0 (2 * t + 1 + 2)) :: rest) _
      rw [← hb]
      exact hfm.trans (flagMap_liftA g' _ L' _ t0 ε htL (by simp; omega) hfm')

/-- Case (B1), existence: Lemma 8.5 of [MultOne] (B1) and
Lemma 8.4 of [MultOne] applied `r` times. -/
theorem stepB1Exists : StepB1Exists := by
  intro s α rest hL
  obtain ⟨cl, hc, g, hg, hfm⟩ := b1_exists (s + 1) α rest hL
  have hlen : cl.length = s + 1 := by simpa using hc.length_eq
  have hnd : (cl.map Prod.fst).Nodup := hc.nodup_iff.mpr List.nodup_range'
  have hmem : ∀ k : Fin (s + 1), 1 ≤ (cl[k.val]'(by omega)).1 ∧ (cl[k.val]'(by omega)).1 ≤ s + 1 := by
    intro k
    have := hc.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) (cl.getElem_mem (by omega : k.val < cl.length)))
    rw [List.mem_range'_1] at this
    omega
  let σf : Fin (s + 1) → Fin (s + 1) := fun k =>
    ⟨(cl[k.val]'(by omega)).1 - 1, by have := hmem k; omega⟩
  have hinj : Function.Injective σf := by
    intro k k' h
    simp only [σf, Fin.mk.injEq] at h
    have h1 := hmem k
    have h2 := hmem k'
    have e : (cl.map Prod.fst)[k.val]'(by simp; omega) = (cl.map Prod.fst)[k'.val]'(by simp; omega) := by
      simp only [List.getElem_map]; omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e)
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, fun k => (cl[k.val]'(by omega)).2, g, hg, ?_⟩
  have e : List.ofFn (fun k : Fin (s + 1) => fvec (2 * s + 3) ((σ k : ℕ) + 1) (cl[k.val]'(by omega)).2) =
      cl.map (fun p => fvec (2 * s + 3) p.1 p.2) := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map]
    have := hmem ⟨i, by simpa using h1⟩
    congr 2
    simp only [σ, Equiv.ofBijective_apply, σf, Fin.val_mk] at this ⊢
    omega
  show FlagMap g _ ((sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3)) :: List.ofFn _)
  rw [e]
  exact hfm

/-! ### Theorem 8.6 of [MultOne] (classification) -/

/-- **Theorem 8.6 of [MultOne]**, classification part: every `B_L`-orbit on
`Q(V)` contains exactly one of the flags `p`. A flag in `Q(V)` is given by linearly independent,
pairwise orthogonal isotropic vectors `E₁, …, E_d`; `g ∈ B_L` maps it to the flag of `p` if it maps
`⟨E₁,…,E_k⟩` onto `W_k(p)` for every `k ≤ d`. Counterparts: `torus_coordinate` ((i)),
`TCcoords_eq_empty_iff` ((iii), combinatorial part); the finiteness, (ii) and the geometric part of (iii)
are not formalized (omitted part, D-HCMultiplicityOne-47). Trust: a. -/
theorem rsorbits {n : ℕ} (E : Fin (dd n) → Vec n) (hE : LinearIndependent ℂ E)
    (hiso : ∀ i j, form n (E i) (E j) = 0) :
    ∃! p : Rep n, ∃ g ∈ BL n, ∀ k ≤ dd n,
      (Submodule.span ℂ (E '' {i | (i : ℕ) < k})).map (Matrix.toLin' g) = fullFlag p k :=
  rsorbits_of_steps stepA_exists stepA_unique stepB1Exists stepB1_unique stepB2Exists stepB2Unique E hE hiso

end AutomorphicPeriods.HCMultiplicityOne.RS
