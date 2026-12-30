module

public import AutomorphicPeriods.HCMultiplicityOne.RS.OrbitCaseA

/-!
# Theorem 8.6 of [MultOne]: the case-(A) steps

Source: Lemma 8.5 of [MultOne] (A) and its proof; proof of Theorem 8.6 of [MultOne]
("The flags with first line `W₁` correspond, by taking the quotient, to `Q(W₁^⟂/W₁)` …; in case (A)
these are the `B_{L'}`-orbits on `Q(V')`").
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

lemma spanTake_mapR {n n' : ℕ} (A : Matrix (Fin (n' + 1)) (Fin (n + 1)) ℂ) (L : List (Vec n)) (k : ℕ) :
    (spanTake L k).map (Matrix.toLin' A) = spanTake (L.map (A *ᵥ ·)) k := by
  rw [spanTake, spanTake, Submodule.map_span, ← List.map_take]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Matrix.toLin'_apply, List.mem_map]

lemma map_span_single {n n' : ℕ} (A : Matrix (Fin (n' + 1)) (Fin (n + 1)) ℂ) (x : Vec n) :
    (Submodule.span ℂ {x}).map (Matrix.toLin' A) = Submodule.span ℂ {A *ᵥ x} := by
  rw [Submodule.map_span, Set.image_singleton, Matrix.toLin'_apply]

section CaseAStep

variable {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool)

lemma RA_e0 : RA m ((a : ℕ) + 1) *ᵥ e0 (m + 2) = e0 m := by
  have hk := hkA a
  funext q
  rw [RA_mulVec]
  by_cases hq : (q : ℕ) = 0
  · have h' : skipA m ((a : ℕ) + 1) q = 0 := (skipA_zero_iff m _ q).mpr hq
    simp only [e0, coord_apply]
    rw [ite_eq_left h', ite_eq_left hq]
  · have h' : skipA m ((a : ℕ) + 1) q ≠ 0 := fun e => hq ((skipA_zero_iff m _ q).mp e)
    simp only [e0, coord_apply]
    rw [ite_eq_right h', ite_eq_right hq]

lemma IA_e0 : IA m ((a : ℕ) + 1) *ᵥ e0 m = e0 (m + 2) := by
  have hR := RA_e0 a
  have hd := decompA a true (e0 (m + 2))
  have h0 := c0A_ne_zero a true
  have hs0 : ((sig (m + 2) (c0A a true) : Fin (m + 2 + 1)) : ℕ) ≠ 0 := sig_ne_zero _ _ h0
  rw [hR, show e0 (m + 2) (c0A a true) = 0 from by rw [e0, coord_apply, ite_eq_right h0],
    show e0 (m + 2) (sig (m + 2) (c0A a true)) = 0 from by rw [e0, coord_apply, ite_eq_right hs0],
    zero_smul, zero_smul, add_zero, add_zero] at hd
  exact hd.symm

lemma liftA_c0A (g' : Mat m) : liftA a pos g' *ᵥ coord (m + 2) (c0A a pos) = coord (m + 2) (c0A a pos) := by
  have hne := sig_c0A_ne a pos
  rw [liftA_mulVec, (RA_coord_c0A a pos).1, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add]
  rw [coord_apply, coord_apply, ite_eq_left rfl, ite_eq_right (fun e => hne (Fin.ext e)), one_smul, zero_smul,
    add_zero]

/-- Case (A), existence. -/
theorem stepA_exists : StepAExists := by
  intro m a pos IH rest hL
  have hk := hkA a; have hk' := hkA' a
  rw [fvec_c0A] at hL ⊢
  have hLI := (LIL_cons_iff _ _).mp hL.2.1
  have hsub : Submodule.span ℂ {v | v ∈ rest} ≤ Submodule.span ℂ {v | v ∈ coord (m + 2) (c0A a pos) :: rest} :=
    Submodule.span_mono fun x hx => List.mem_cons_of_mem _ hx
  have horth : ∀ v ∈ Submodule.span ℂ {v | v ∈ rest}, v (sig (m + 2) (c0A a pos)) = 0 := by
    intro v hv
    rw [← form_c0A a pos v]
    exact isotropic_span hL.2.2 _ (Submodule.subset_span (List.mem_cons_self ..)) v (hsub hv)
  have hmem : ∀ v ∈ rest, v ∈ Submodule.span ℂ {v | v ∈ rest} := fun v hv => Submodule.subset_span hv
  -- the projected flag
  have hE' : IsoList m (rest.map (RA m ((a : ℕ) + 1) *ᵥ ·)) := by
    refine ⟨?_, ?_, ?_⟩
    · have := hL.1
      simp only [List.length_cons, dd] at this
      simp only [List.length_map, dd]
      omega
    · have e : rest.map (RA m ((a : ℕ) + 1) *ᵥ ·) = rest.map (Matrix.toLin' (RA m ((a : ℕ) + 1))) := by
        simp [Matrix.toLin'_apply]
      rw [e]
      refine LIL_map_disjoint _ ?_ hLI.1
      rw [Submodule.disjoint_def]
      intro x hx hker
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hker
      have hd := decompA a pos x
      rw [hker, Matrix.mulVec_zero, horth x hx, zero_smul, add_zero, zero_add] at hd
      generalize x (c0A a pos) = s at hd
      by_cases hc : s = 0
      · rw [hd, hc, zero_smul]
      · exfalso
        apply hLI.2
        have : coord (m + 2) (c0A a pos) = s⁻¹ • x := by
          rw [hd, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ hx
    · intro u' hu' v' hv'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      have h := form_decompA a pos u v
      rw [hL.2.2 u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv), horth u (hmem u hu),
        horth v (hmem v hv), mul_zero, zero_mul, add_zero, add_zero] at h
      exact h.symm
  obtain ⟨p', g', hg', hfm'⟩ := IH _ hE'
  refine ⟨p', liftA a pos g', liftA_mem_BL a pos hg', ?_⟩
  rw [flagVecs_A, fvec_c0A]
  intro k
  cases k with
  | zero => simp [spanTake]
  | succ k =>
    rw [spanTake_cons_succ, spanTake_cons_succ, Submodule.map_sup, map_span_single, liftA_c0A]
    rw [sup_map_congr _ _ _ (Matrix.toLin' (IA m ((a : ℕ) + 1) * g' * RA m ((a : ℕ) + 1))) ?_]
    · rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Submodule.map_comp, Submodule.map_comp,
        spanTake_mapR, hfm' k, spanTake_mapR]
    · intro v hv
      have hv' := horth v (spanTake_le rest k hv)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, liftA_mulVec, hv', zero_smul, add_zero,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Case (A), uniqueness. -/
theorem stepA_unique : StepAUnique := by
  intro m a pos p' q' g hg hfm
  have hk := hkA a; have hk' := hkA' a
  rw [flagVecs_A, flagVecs_A, fvec_c0A] at hfm
  obtain ⟨l, hl⟩ := flagMap_head hfm
  have hc0 : coord (m + 2) (c0A a pos) ≠ 0 := by
    intro h; have := congrFun h (c0A a pos); simp [coord_apply] at this
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hl
    exact hc0 (BL_injective hg (by rw [Matrix.toLin'_apply, hl, map_zero]))
  have horth : adj (m + 2) g * g = 1 := (orth_iff _ g).mp hg.2.1
  -- `g` preserves `f^⟂`
  have hperp : ∀ u : Vec m, (g *ᵥ (IA m ((a : ℕ) + 1) *ᵥ u)) (sig (m + 2) (c0A a pos)) = 0 := by
    intro u
    rw [← form_c0A a pos (g *ᵥ (IA m ((a : ℕ) + 1) *ᵥ u))]
    have h1 := form_orth horth (coord (m + 2) (c0A a pos)) (IA m ((a : ℕ) + 1) *ᵥ u)
    rw [hl, form_smul_left, form_comm (m + 2) (coord (m + 2) (c0A a pos)) (IA m ((a : ℕ) + 1) *ᵥ u),
      (form_IA_c0A a pos u).1] at h1
    exact (mul_eq_zero.mp h1).resolve_left hl0
  set g' : Mat m := RA m ((a : ℕ) + 1) * g * IA m ((a : ℕ) + 1)
  have hg'apply : ∀ q q' : Fin (m + 1), g' q q' = g ⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩
      ⟨skipA m ((a : ℕ) + 1) q', skipA_lt m _ q' q'.isLt⟩ := fun q q' => RYI_apply m _ g q q'
  have hlow : ∀ q q' : Fin (m + 1), q' < q → g' q q' = 0 := by
    intro q q' h
    rw [hg'apply]
    exact hg.2.2.2.2 _ _ (by rw [Fin.lt_def]; exact skipA_mono m _ _ _ h)
  refine ⟨g', ⟨?_, ?_, ?_, ?_, hlow⟩, ?_⟩
  · rw [Matrix.det_of_isUpperTriangular (fun x y h => hlow x y h)]
    have h := hg.1
    rw [Matrix.det_of_isUpperTriangular (BL_upper hg), prod_skipA a pos, mul_comm (g _ _),
      BL_diag_mul hg, one_mul] at h
    simp_rw [hg'apply]
    exact h
  · rw [orth_iff]
    refine adj_mul_of_form fun u v => ?_
    have h := form_decompA a pos (g *ᵥ (IA m ((a : ℕ) + 1) *ᵥ u)) (g *ᵥ (IA m ((a : ℕ) + 1) *ᵥ v))
    rw [hperp u, hperp v, mul_zero, zero_mul, add_zero, add_zero, form_orth horth, IA_mulVec,
      IA_mulVec, form_embedA m _ hk'] at h
    simp only [g', ← Matrix.mulVec_mulVec]
    rw [← IA_mulVec, ← IA_mulVec] at h
    exact h.symm
  · simp only [g', ← Matrix.mulVec_mulVec]
    rw [IA_e0 a, hg.2.2.1, RA_e0 a]
  · intro y hy
    rw [hg'apply, e0A]
    exact hg.2.2.2.1 _ (fun e => hy ((skipA_zero_iff m _ y).mp e))
  · intro k
    have h := congrArg (Submodule.map (Matrix.toLin' (RA m ((a : ℕ) + 1)))) (hfm (k + 1))
    rw [spanTake_cons_succ, spanTake_cons_succ, Submodule.map_sup, Submodule.map_sup,
      Submodule.map_sup, map_span_single, map_span_single, hl, map_span_single,
      Matrix.mulVec_smul, (RA_coord_c0A a pos).1, smul_zero, Submodule.span_zero_singleton,
      bot_sup_eq, bot_sup_eq, ← spanTake_mapR, ← spanTake_mapR, ← Submodule.map_comp,
      ← Submodule.map_comp, ← Submodule.map_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, RA_IA m _, Matrix.toLin'_one, Submodule.map_id] at h
    exact h

end CaseAStep

end AutomorphicPeriods.HCMultiplicityOne.RS
