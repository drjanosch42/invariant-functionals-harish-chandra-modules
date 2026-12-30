module

public import Mathlib

/-!
# Torus orbits and symmetric matrices: `torus_orbit_iff_support`, `torus_orbit_supports`,
`card_involutions_S4`, `symmetric_congruence_classes`, `congruent_perm_involutive`

Paper label: the torus-orbit core (`torus_orbit_iff_support`) is the torus step of the proof of
Lemma 6.5 of [IndFunct] (partial: the orbit bound there is not formalized here) and is used
for Theorem 8.6 of [MultOne]; the involution and congruence lemmas (without counterpart in [MultOne],
[IndFunct]) are used in neither.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.Orbits

open Matrix

/-- Core of the orbit count for Theorem 8.6 of [MultOne]: the diagonal torus `(ℂˣ)ⁿ` acting
coordinatewise on `ℂⁿ` (through `n` linearly independent characters) has as orbits the `2ⁿ`
sets of vectors with given support. -/
theorem torus_orbit_iff_support {n : ℕ} (x y : Fin n → ℂ) :
    (∃ t : Fin n → ℂˣ, ∀ i, y i = (t i : ℂ) * x i) ↔ ∀ i, (x i = 0 ↔ y i = 0) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h
    intro i
    rw [ht i]
    constructor
    · intro hx
      rw [hx, mul_zero]
    · intro hy
      exact (mul_eq_zero.mp hy).resolve_left (Units.ne_zero _)
  · intro hs
    have key : ∀ i, ∃ u : ℂˣ, y i = (u : ℂ) * x i := by
      intro i
      by_cases h : x i = 0
      · refine ⟨1, ?_⟩
        simp [h, (hs i).mp h]
      · refine ⟨Units.mk0 (y i / x i) (div_ne_zero (mt ((hs i).mpr) h) h), ?_⟩
        show y i = (y i / x i) * x i
        field_simp [h]
    choose t ht using key
    exact ⟨t, ht⟩

/-- The supports realize all `2ⁿ` subsets, so there are exactly `2ⁿ` orbits. -/
theorem torus_orbit_supports (n : ℕ) :
    Function.Surjective (fun x : Fin n → ℂ => (Finset.univ.filter fun i => x i ≠ 0)) ∧
      Fintype.card (Finset (Fin n)) = 2 ^ n := by
  constructor
  · intro s
    refine ⟨fun i => if i ∈ s then 1 else 0, ?_⟩
    ext i; simp
  · simp

/-- `S₄` has ten involutions (the identity, six
transpositions, three double transpositions). -/
theorem card_involutions_S4 :
    (Finset.univ.filter fun w : Equiv.Perm (Fin 4) => w * w = 1).card = 10 := by
  decide

/-- The elimination step of `symmetric_congruence_classes`: adapted `B`-"permutation bases" for a
nondegenerate symmetric form on vectors `u s` in the standard flag. -/
lemma adapted_basis {m : ℕ} (B : LinearMap.BilinForm ℂ (Fin m → ℂ)) (hB : ∀ x y, B x y = B y x)
    (F : Fin m → Submodule ℂ (Fin m → ℂ)) (hF : Monotone F) :
    ∀ (S : Finset (Fin m)) (u : Fin m → (Fin m → ℂ)), (∀ s ∈ S, u s ∈ F s) →
      (∀ c : Fin m → ℂ, (∀ t ∈ S, B (∑ s ∈ S, c s • u s) (u t) = 0) → ∀ s ∈ S, c s = 0) →
      ∃ (v : Fin m → (Fin m → ℂ)) (w : Fin m → Fin m),
        (∀ s ∈ S, v s ∈ F s ∧ v s ∈ Submodule.span ℂ (u '' S) ∧ w s ∈ S ∧ w (w s) = s) ∧
        ∀ s ∈ S, ∀ t ∈ S, B (v s) (v t) = if w s = t then 1 else 0 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro u hu hnd
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨u, id, by simp, by simp⟩
    set i := S.min' hne with hi
    have hiS : i ∈ S := S.min'_mem hne
    -- some `u t` pairs non-trivially with `u i`
    have hex : (S.filter fun t => B (u i) (u t) ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have := hnd (Pi.single i 1) (fun t ht => by
        have e : ∑ s ∈ S, (Pi.single i 1 : Fin m → ℂ) s • u s = u i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro s _ hs; simp [hs]
          · exact fun h => absurd hiS h
        rw [e]
        exact not_not.mp (h ht)) i hiS
      simp at this
    set p := (S.filter fun t => B (u i) (u t) ≠ 0).min' hex with hp
    have hpm := (S.filter fun t => B (u i) (u t) ≠ 0).min'_mem hex
    rw [← hp, Finset.mem_filter] at hpm
    obtain ⟨hpS, hα⟩ := hpm
    have hpmin : ∀ t ∈ S, B (u i) (u t) ≠ 0 → p ≤ t := fun t ht h =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ht, h⟩)
    have hile : ∀ t ∈ S, i ≤ t := fun t ht => S.min'_le t ht
    -- the vectors `v0`, `vp` and the correction `u'`
    obtain ⟨v0, vp, u', hv0, hvp, hv0s, hvps, h00, h0p, hpp, huF, hu'0, hu'p, hu', hbase, hrev⟩ :
        ∃ (v0 vp : Fin m → ℂ) (u' : Fin m → (Fin m → ℂ)),
          v0 ∈ F i ∧ vp ∈ F p ∧ v0 ∈ Submodule.span ℂ (u '' S) ∧
          vp ∈ Submodule.span ℂ (u '' S) ∧
          B v0 v0 = (if p = i then 1 else 0) ∧ B v0 vp = 1 ∧ B vp vp = (if p = i then 1 else 0) ∧
          (∀ s ∈ (S.erase i).erase p, u' s ∈ F s) ∧
          (∀ s ∈ (S.erase i).erase p, B (u' s) v0 = 0) ∧
          (∀ s ∈ (S.erase i).erase p, B (u' s) vp = 0) ∧
          (∀ s ∈ (S.erase i).erase p, ∃ a b : ℂ, u' s = u s - a • v0 - b • vp) ∧
          (∃ a b c : ℂ, u i = a • v0 ∧ u p = b • v0 + c • vp) ∧
          (∃ d e f g : ℂ, v0 = d • u i + e • u p ∧ vp = f • u i + g • u p) := by
      have mem : ∀ t ∈ S, u t ∈ Submodule.span ℂ (u '' S) := fun t ht =>
        Submodule.subset_span ⟨t, ht, rfl⟩
      have hsub : ∀ s ∈ (S.erase i).erase p, s ∈ S ∧ s ≠ i ∧ s ≠ p := fun s hs => by
        simp only [Finset.mem_erase] at hs
        exact ⟨hs.2.2, hs.2.1, hs.1⟩
      by_cases hpi : p = i
      · -- anisotropic case
        obtain ⟨r, hr⟩ : ∃ r : ℂ, r * r = (B (u i) (u i))⁻¹ := by
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((B (u i) (u i))⁻¹) two_pos
          exact ⟨r, by rw [← pow_two]; exact hr⟩
        rw [hpi] at hα
        have hr0 : r ≠ 0 := fun h => by
          rw [h, mul_zero] at hr
          exact hα (inv_eq_zero.mp hr.symm)
        set v0 := r • u i with hv0
        have h1 : B v0 v0 = 1 := by
          simp only [hv0, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, hr]
          exact inv_mul_cancel₀ hα
        have hF0 : v0 ∈ F i := Submodule.smul_mem _ _ (hu i hiS)
        have hS0 : v0 ∈ Submodule.span ℂ (u '' S) := Submodule.smul_mem _ _ (mem i hiS)
        refine ⟨v0, v0, fun s => u s - B (u s) v0 • v0, hF0, hpi ▸ hF0, hS0, hS0,
          by rw [ite_eq_left hpi, h1], h1, by rw [ite_eq_left hpi, h1], ?_, ?_, ?_, ?_, ?_,
          ⟨r, 0, r, 0, by simp [hv0], by simp [hv0]⟩⟩
        · intro s hs
          exact Submodule.sub_mem _ (hu s (hsub s hs).1)
            (Submodule.smul_mem _ _ (hF (hile s (hsub s hs).1) hF0))
        · intro s _
          simp [h1]
        · intro s _
          simp [h1]
        · intro s _
          exact ⟨B (u s) v0, 0, by simp⟩
        · refine ⟨r⁻¹, r⁻¹, 0, ?_, ?_⟩
          · rw [hv0, inv_smul_smul₀ hr0]
          · rw [hpi, hv0, inv_smul_smul₀ hr0, zero_smul, add_zero]
      · -- isotropic case
        have hii : B (u i) (u i) = 0 := by
          by_contra h
          exact hpi (le_antisymm (hpmin i hiS h) (hile p hpS))
        set α := B (u i) (u p) with hαd
        obtain ⟨q, hq⟩ : ∃ q, q = α⁻¹ • u p := ⟨_, rfl⟩
        obtain ⟨vp, hvp⟩ : ∃ vp, vp = q - (B q q / 2) • u i := ⟨_, rfl⟩
        have hiq : B (u i) q = 1 := by
          simp only [hq, map_smul, smul_eq_mul, ← hαd]
          exact inv_mul_cancel₀ hα
        have hqi : B q (u i) = 1 := by rw [hB, hiq]
        have h0p : B (u i) vp = 1 := by
          simp only [hvp, map_sub, map_smul, smul_eq_mul, hii, hiq, mul_zero, sub_zero]
        have hp0 : B vp (u i) = 1 := by rw [hB, h0p]
        have hpp : B vp vp = 0 := by
          have e : B vp q = B q q - B q q / 2 := by
            have e1 : B q vp = B q q - (B q q / 2) * B q (u i) := by
              rw [hvp, map_sub, map_smul, smul_eq_mul]
            rw [hB vp q, e1, hqi, mul_one]
          have e2 : B vp vp = B vp q - (B q q / 2) * B vp (u i) := by
            conv_lhs => arg 2; rw [hvp]
            rw [map_sub, map_smul, smul_eq_mul]
          rw [e2, e, hp0]; ring
        have hF0 : u i ∈ F i := hu i hiS
        have hqF : q ∈ F p := by rw [hq]; exact Submodule.smul_mem _ _ (hu p hpS)
        have hFp : vp ∈ F p := by
          rw [hvp]
          exact Submodule.sub_mem _ hqF (Submodule.smul_mem _ _ (hF (hile p hpS) hF0))
        have hS0 : u i ∈ Submodule.span ℂ (u '' S) := mem i hiS
        have hqS : q ∈ Submodule.span ℂ (u '' S) := by
          rw [hq]; exact Submodule.smul_mem _ _ (mem p hpS)
        have hSp : vp ∈ Submodule.span ℂ (u '' S) := by
          rw [hvp]; exact Submodule.sub_mem _ hqS (Submodule.smul_mem _ _ hS0)
        refine ⟨u i, vp, fun s => u s - B (u s) vp • u i - B (u s) (u i) • vp, hF0, hFp, hS0, hSp,
          by rw [ite_eq_right hpi, hii], h0p, by rw [ite_eq_right hpi, hpp], ?_, ?_, ?_, ?_, ?_,
          ⟨1, 0, -(B q q / 2), α⁻¹, by simp, by rw [hvp, hq, neg_smul]; abel⟩⟩
        · intro s hs
          have hsS := (hsub s hs).1
          refine Submodule.sub_mem _ (Submodule.sub_mem _ (hu s hsS)
            (Submodule.smul_mem _ _ (hF (hile s hsS) hF0))) ?_
          by_cases h : B (u s) (u i) = 0
          · rw [h, zero_smul]; exact zero_mem _
          · exact Submodule.smul_mem _ _ (hF (hpmin s hsS (by rwa [hB])) hFp)
        · intro s _
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            hii, hp0]
          ring
        · intro s _
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            h0p, hpp]
          ring
        · intro s _
          exact ⟨B (u s) vp, B (u s) (u i), rfl⟩
        · refine ⟨1, α * (B q q / 2), α, (one_smul _ _).symm, ?_⟩
          have hup : α • q = u p := by rw [hq, smul_inv_smul₀ hα]
          have e : α • vp = u p - (α * (B q q / 2)) • u i := by
            rw [hvp, smul_sub, smul_smul, hup]
          rw [e]
          abel
    set S' := (S.erase i).erase p with hS'
    have hsub : ∀ s ∈ S', s ∈ S ∧ s ≠ i ∧ s ≠ p := fun s hs => by
      simp only [hS', Finset.mem_erase] at hs
      exact ⟨hs.2.2, hs.2.1, hs.1⟩
    have hss : S' ⊂ S := by
      refine (Finset.ssubset_iff_of_subset fun s hs => (hsub s hs).1).mpr ⟨i, hiS, fun h => ?_⟩
      exact (hsub i h).2.1 rfl
    have orth : ∀ z : Fin m → ℂ, (∀ s ∈ S', B (u' s) z = 0) →
        ∀ x ∈ Submodule.span ℂ (u' '' S'), B x z = 0 := by
      intro z hz x hx
      have : Submodule.span ℂ (u' '' S') ≤ LinearMap.ker (B.flip z) := by
        rw [Submodule.span_le]
        rintro _ ⟨s, hs, rfl⟩
        exact hz s hs
      exact this hx
    have nd' : ∀ c : Fin m → ℂ, (∀ t ∈ S', B (∑ s ∈ S', c s • u' s) (u' t) = 0) →
        ∀ s ∈ S', c s = 0 := by
      intro c hc
      set x := ∑ s ∈ S', c s • u' s with hx
      have hxs : x ∈ Submodule.span ℂ (u' '' S') :=
        Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
      have x0 := orth v0 hu'0 x hxs
      have xp := orth vp hu'p x hxs
      have xu : ∀ t ∈ S, B x (u t) = 0 := by
        intro t ht
        by_cases hti : t = i
        · obtain ⟨a, b, c', e1, _⟩ := hbase
          rw [hti, e1, map_smul, x0, smul_zero]
        by_cases htp : t = p
        · obtain ⟨a, b, c', _, e2⟩ := hbase
          rw [htp, e2, map_add, map_smul, map_smul, x0, xp, smul_zero, smul_zero, add_zero]
        have ht' : t ∈ S' := by
          simp only [hS', Finset.mem_erase]; exact ⟨htp, hti, ht⟩
        obtain ⟨a, b, e⟩ := hu' t ht'
        have : u t = u' t + a • v0 + b • vp := by rw [e]; abel
        rw [this, map_add, map_add, map_smul, map_smul, x0, xp, hc t ht']
        simp
      obtain ⟨d, e, f, g, e0, ep⟩ := hrev
      have : ∀ s, ∃ a b : ℂ, s ∈ S' → u' s = u s - a • v0 - b • vp := fun s => by
        by_cases h : s ∈ S'
        · obtain ⟨a, b, h'⟩ := hu' s h
          exact ⟨a, b, fun _ => h'⟩
        · exact ⟨0, 0, fun h' => absurd h' h⟩
      choose a b hab using this
      set A0 := ∑ s ∈ S', c s * a s with hA0
      set B0 := ∑ s ∈ S', c s * b s with hB0
      have xe : x = ∑ s ∈ S', c s • u s - A0 • v0 - B0 • vp := by
        rw [hx, hA0, hB0, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hab s hs, smul_sub, smul_sub, mul_smul, mul_smul]
      set l := -(A0 * d) - B0 * f with hl
      set mu := -(A0 * e) - B0 * g with hmu
      set c' : Fin m → ℂ := fun s => (if s ∈ S' then c s else 0)
        + (Pi.single i l : Fin m → ℂ) s + (Pi.single p mu : Fin m → ℂ) s with hc'
      have single : ∀ (j : Fin m) (z : ℂ), j ∈ S →
          ∑ s ∈ S, (Pi.single j z : Fin m → ℂ) s • u s = z • u j := by
        intro j z hj
        rw [Finset.sum_eq_single j]
        · simp
        · intro s _ hs; simp [hs]
        · exact fun h => absurd hj h
      have sumc : ∑ s ∈ S, c' s • u s = x := by
        simp only [hc', add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
        rw [single i l hiS, single p mu hpS, Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr hss.subset, xe, e0, ep, hl, hmu]
        module
      intro s hs
      have := hnd c' (fun t ht => by rw [sumc]; exact xu t ht) s (hsub s hs).1
      simpa [hc', hs, (hsub s hs).2.1, (hsub s hs).2.2] using this
    obtain ⟨v', w', hv', hG⟩ := ih S' hss u' huF nd'
    set v : Fin m → (Fin m → ℂ) := fun s => if s = i then v0 else if s = p then vp else v' s with hv
    set w : Fin m → Fin m := fun s => if s = i then p else if s = p then i else w' s with hw
    have wi : w i = p := by simp [hw]
    have wp : w p = i := by
      by_cases h : p = i
      · simp [hw, h]
      · simp [hw, h]
    have vi : v i = v0 := by simp [hv]
    have vp' : p ≠ i → v p = vp := fun h => by simp [hv, h]
    have rest : ∀ s ∈ S, s ≠ i → s ≠ p → s ∈ S' := fun s hs h1 h2 => by
      simp only [hS', Finset.mem_erase]; exact ⟨h2, h1, hs⟩
    have vs : ∀ s ∈ S', v s = v' s := fun s hs => by
      simp [hv, (hsub s hs).2.1, (hsub s hs).2.2]
    have ws : ∀ s ∈ S', w s = w' s := fun s hs => by
      simp [hw, (hsub s hs).2.1, (hsub s hs).2.2]
    have spanle : Submodule.span ℂ (u' '' S') ≤ Submodule.span ℂ (u '' S) := by
      rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨a, b, e⟩ := hu' s hs
      rw [e]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.subset_span ⟨s, (hsub s hs).1, rfl⟩)
        (Submodule.smul_mem _ _ hv0s)) (Submodule.smul_mem _ _ hvps)
    refine ⟨v, w, fun s hs => ?_, fun s hs t ht => ?_⟩
    · by_cases h1 : s = i
      · subst h1
        rw [vi, wi]
        exact ⟨hv0, hv0s, hpS, wp⟩
      by_cases h2 : s = p
      · have hpi : p ≠ i := fun h => h1 (h2.trans h)
        rw [h2, vp' hpi, wp, wi]
        exact ⟨hvp, hvps, hiS, rfl⟩
      have hs' := rest s hs h1 h2
      obtain ⟨a1, a2, a3, a4⟩ := hv' s hs'
      rw [vs s hs', ws s hs', ws _ a3]
      exact ⟨a1, spanle a2, (hsub _ a3).1, a4⟩
    · have z0 : ∀ s ∈ S', B (v' s) v0 = 0 ∧ B v0 (v' s) = 0 := fun s hs => by
        have := orth v0 hu'0 _ (hv' s hs).2.1
        exact ⟨this, by rw [hB]; exact this⟩
      have zp : ∀ s ∈ S', B (v' s) vp = 0 ∧ B vp (v' s) = 0 := fun s hs => by
        have := orth vp hu'p _ (hv' s hs).2.1
        exact ⟨this, by rw [hB]; exact this⟩
      have cases3 : ∀ s ∈ S, s = i ∨ (s = p ∧ p ≠ i) ∨ s ∈ S' := fun s hs => by
        by_cases h1 : s = i
        · exact Or.inl h1
        by_cases h2 : s = p
        · exact Or.inr (Or.inl ⟨h2, fun h => h1 (h2.trans h)⟩)
        exact Or.inr (Or.inr (rest s hs h1 h2))
      rcases cases3 s hs with hs1 | ⟨hs1, hpi⟩ | hs1 <;>
        rcases cases3 t ht with ht1 | ⟨ht1, hpi'⟩ | ht1
      · rw [hs1, ht1, vi, wi, h00]
      · rw [hs1, ht1, vi, vp' hpi', wi, h0p, ite_eq_left rfl]
      · rw [hs1, vi, wi, vs t ht1, (z0 t ht1).2, ite_eq_right (hsub t ht1).2.2.symm]
      · rw [hs1, ht1, vp' hpi, vi, wp, hB, h0p, ite_eq_left rfl]
      · rw [hs1, ht1, vp' hpi, wp, hpp, ite_eq_right hpi, ite_eq_right (Ne.symm hpi)]
      · rw [hs1, vp' hpi, wp, vs t ht1, (zp t ht1).2, ite_eq_right (hsub t ht1).2.1.symm]
      · rw [ht1, vi, vs s hs1, ws s hs1, (z0 s hs1).1,
          ite_eq_right (hsub _ (hv' s hs1).2.2.1).2.1]
      · rw [ht1, vp' hpi', vs s hs1, ws s hs1, (zp s hs1).1,
          ite_eq_right (hsub _ (hv' s hs1).2.2.1).2.2]
      · rw [vs s hs1, vs t ht1, ws s hs1]
        exact hG s hs1 t ht1

lemma permMatrix_entry {m : ℕ} (w : Equiv.Perm (Fin m)) (i j : Fin m) :
    w.permMatrix ℂ i j = if w i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Uniqueness: Bruhat-type argument. -/
lemma perm_unique {m : ℕ} (w w' : Equiv.Perm (Fin m)) (c : Matrix (Fin m) (Fin m) ℂ)
    (hc : c.BlockTriangular id) (hdet : IsUnit c.det)
    (h : cᵀ * w.permMatrix ℂ * c = w'.permMatrix ℂ) : w = w' := by
  have : Invertible c := Matrix.invertibleOfIsUnitDet c hdet
  have hinv : (c⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hc
  have h' : cᵀ * w.permMatrix ℂ = w'.permMatrix ℂ * c⁻¹ := by
    rw [← h, Matrix.mul_assoc _ c, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have diag : ∀ i, (c⁻¹) i i ≠ 0 := by
    intro i hi
    have hd : (c⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det _ hdet).ne_zero
    rw [Matrix.det_of_isUpperTriangular hinv] at hd
    exact hd (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have le : ∀ i, w.symm (w' i) ≤ i := by
    intro i
    have e := congrFun (congrFun h' i) (w' i)
    have l : (cᵀ * w.permMatrix ℂ) i (w' i) = c (w.symm (w' i)) i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (w.symm (w' i))]
      · simp
      · intro b _ hb
        have : w b ≠ w' i := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · simp
    have r : (w'.permMatrix ℂ * c⁻¹) i (w' i) = (c⁻¹) (w' i) (w' i) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (w' i)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [l, r] at e
    by_contra hlt
    exact diag (w' i) (e ▸ hc (not_le.mp hlt))
  set σ : Equiv.Perm (Fin m) := w'.trans w.symm with hσ
  have hs : ∀ i, σ i = i := by
    have hsum : ∑ i, (σ i : ℕ) = ∑ i : Fin m, (i : ℕ) :=
      Equiv.sum_comp σ (fun i : Fin m => (i : ℕ))
    intro i
    have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun i => (σ i : ℕ))
      (g := fun i : Fin m => (i : ℕ)) (fun i _ => le i)).mp hsum i (Finset.mem_univ i)
    exact Fin.ext this
  refine Equiv.ext fun i => ?_
  have : w.symm (w' i) = i := hs i
  rw [← this, Equiv.apply_symm_apply, this]

/-- Matrix form: every invertible symmetric `m × m` matrix
over `ℂ` is congruent, `A ↦ bᵀ A b` with `b` invertible upper triangular, to exactly one
permutation matrix, and that permutation is an involution. -/
theorem symmetric_congruence_classes {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : Aᵀ = A) (hdet : IsUnit A.det) :
    ∃! w : Equiv.Perm (Fin m), ∃ b : Matrix (Fin m) (Fin m) ℂ,
      b.BlockTriangular id ∧ IsUnit b.det ∧ bᵀ * A * b = w.permMatrix ℂ := by
  set B := Matrix.toBilin' A with hBd
  have hBa : ∀ x y, B x y = x ⬝ᵥ (A *ᵥ y) := fun x y => Matrix.toBilin'_apply' A x y
  have hB : ∀ x y, B x y = B y x := by
    intro x y
    rw [hBa, hBa, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]
  set F : Fin m → Submodule ℂ (Fin m → ℂ) := fun j =>
    Submodule.span ℂ ((fun i => (Pi.single i 1 : Fin m → ℂ)) '' {i | i ≤ j}) with hFd
  have hF : Monotone F := fun a b hab =>
    Submodule.span_mono (Set.image_mono fun i (hi : i ≤ a) => le_trans hi hab)
  have sum1 : ∀ c : Fin m → ℂ, ∑ s, c s • (Pi.single s 1 : Fin m → ℂ) = c := fun c =>
    (pi_eq_sum_univ' c).symm
  obtain ⟨v, w, h1, h2⟩ := adapted_basis B hB F hF Finset.univ
    (fun s => Pi.single s 1)
    (fun s _ => Submodule.subset_span ⟨s, le_refl s, rfl⟩)
    (fun c hc s _ => by
      have : c ᵥ* A = 0 := by
        funext t
        have := hc t (Finset.mem_univ t)
        rw [sum1, hBa, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
        exact this
      have h0 := Matrix.eq_zero_of_vecMul_eq_zero hdet.ne_zero this
      rw [h0]; rfl)
  have inv : Function.Involutive w := fun s => (h1 s (Finset.mem_univ s)).2.2.2
  set σ : Equiv.Perm (Fin m) := Function.Involutive.toPerm w inv with hσ
  set b : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => v j i with hb
  have htri : b.BlockTriangular id := by
    intro i j hij
    have hj := (h1 j (Finset.mem_univ j)).1
    have : F j ≤ LinearMap.ker (LinearMap.proj i : (Fin m → ℂ) →ₗ[ℂ] ℂ) := by
      rw [hFd, Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      have : i ≠ k := fun h => by
        subst h
        exact absurd (show i ≤ j from hk) (not_le.mpr hij)
      simp [this]
    exact this hj
  have hmat : bᵀ * A * b = σ.permMatrix ℂ := by
    ext s t
    have e : (bᵀ * A * b) s t = B (v s) (v t) := by
      rw [hBa, Matrix.mul_assoc]
      rfl
    rw [e, permMatrix_entry, h2 s (Finset.mem_univ s) t (Finset.mem_univ t)]
    rfl
  have hbdet : IsUnit b.det := by
    have h := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permutation] at h
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul, zero_mul] at h
    have : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact this h.symm
  refine ⟨σ, ⟨b, htri, hbdet, hmat⟩, ?_⟩
  rintro w' ⟨b', htri', hbdet', hmat'⟩
  have : Invertible b := Matrix.invertibleOfIsUnitDet b hbdet
  have hinv : (b⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular htri
  refine (perm_unique σ w' (b⁻¹ * b') (hinv.mul htri') ?_ ?_).symm
  · rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hbdet).mul hbdet'
  · have e : b * (b⁻¹ * b') = b' := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hbdet, Matrix.one_mul]
    calc (b⁻¹ * b')ᵀ * σ.permMatrix ℂ * (b⁻¹ * b')
        = (b * (b⁻¹ * b'))ᵀ * A * (b * (b⁻¹ * b')) := by
          rw [← hmat, Matrix.transpose_mul b]
          simp only [Matrix.mul_assoc]
      _ = w'.permMatrix ℂ := by rw [e, hmat']

-- binder kept: printed hypothesis
set_option linter.unusedVariables false in
/-- The permutation of `symmetric_congruence_classes` is an involution. -/
theorem congruent_perm_involutive {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : Aᵀ = A)
    (w : Equiv.Perm (Fin m)) (b : Matrix (Fin m) (Fin m) ℂ) (hb : IsUnit b.det)
    (h : bᵀ * A * b = w.permMatrix ℂ) : w * w = 1 := by
  have hP : (w.permMatrix ℂ)ᵀ = w.permMatrix ℂ := by
    calc
      (w.permMatrix ℂ)ᵀ = (bᵀ * A * b)ᵀ := by rw [h]
      _ = bᵀ * Aᵀ * b := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = bᵀ * A * b := by rw [hA]
      _ = w.permMatrix ℂ := by rw [h]
  have hsymm : ∀ i j, (w.permMatrix ℂ) i j = (w.permMatrix ℂ) j i := by
    intro i j
    have hij := congrFun (congrFun hP i) j
    rw [Matrix.transpose_apply] at hij
    exact hij.symm
  have key : ∀ i, w (w i) = i := by
    intro i
    have h2 := hsymm i (w i)
    simp at h2
    exact h2
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact key i

end AutomorphicPeriods.HCMultiplicityOne.Orbits
