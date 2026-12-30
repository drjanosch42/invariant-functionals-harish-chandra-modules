module

public import AutomorphicPeriods.HCMultiplicityOne.OGGP.Induction

/-!
# Lemma 8.75 of [MultOne]: `E_top(p) ∩ V_r = ⟨f_a : a ∈ 𝒫(p)⟩`

Paper label: Lemma 8.75 of [MultOne].

Lemma 8.75 of [MultOne] and its proof (cases (A), (B1), (B2), `m ≤ 1`), on the coordinate
model of `RS/Datum.lean`: `Etop_inf_Vr`. The core is the support statement
`Etop_Vr_support`: a vector of `E_top(p) ∩ V_r` has non-zero coordinates only at the `f_{a+1}`,
`a ∈ Pset p`; the converse inclusion is `fvec_mem_Etop`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.OGGP

open AutomorphicPeriods.HCMultiplicityOne.RS Matrix

/-! ### Spans of the flag lists -/

lemma mem_span_cons {n : ℕ} (x : Vec n) (L : List (Vec n)) (ξ : Vec n) :
    ξ ∈ Submodule.span ℂ {v | v ∈ x :: L} ↔
      ∃ c : ℂ, ∃ η ∈ Submodule.span ℂ {v | v ∈ L}, ξ = c • x + η := by
  have : {v | v ∈ x :: L} = insert x {v | v ∈ L} := by ext; simp
  rw [this, Submodule.mem_span_insert]

lemma mem_span_map {n n' : ℕ} (f : Vec n →ₗ[ℂ] Vec n') (L : List (Vec n)) (ξ : Vec n') :
    ξ ∈ Submodule.span ℂ {v | v ∈ L.map f} ↔
      ∃ η ∈ Submodule.span ℂ {v | v ∈ L}, ξ = f η := by
  have : {v | v ∈ L.map f} = f '' {v | v ∈ L} := by ext; simp
  rw [this, Submodule.span_image, Submodule.mem_map]
  exact ⟨fun ⟨η, h, e⟩ => ⟨η, h, e.symm⟩, fun ⟨η, h, e⟩ => ⟨η, h, e.symm⟩⟩

lemma span_ofFn {n k : ℕ} (g : Fin k → Vec n) :
    {v | v ∈ List.ofFn g} = Set.range g := by
  ext v; simp [List.mem_ofFn]

lemma span_map_finRange {n k : ℕ} (g : Fin k → Vec n) :
    {v | v ∈ (List.finRange k).map g} = Set.range g := by
  ext v; simp

/-! ### Supports -/

lemma coord_apply (n i : ℕ) (x : Fin (n + 1)) : coord n i x = if (x : ℕ) = i then 1 else 0 := rfl

lemma sum_coord_ne {n : ℕ} {ι : Type*} [Fintype ι] (d : ι → ℂ) (idx : ι → ℕ) (x : Fin (n + 1))
    (h : (∑ i, d i • coord n (idx i)) x ≠ 0) : ∃ i, d i ≠ 0 ∧ (x : ℕ) = idx i := by
  rw [Finset.sum_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨i, fun e => hi (by simp [e]), ?_⟩
  by_contra hx
  exact hi (by simp [coord_apply, hx])

lemma sum_coord_eq_zero {n : ℕ} {ι : Type*} [Fintype ι] (d : ι → ℂ) (idx : ι → ℕ)
    (x : Fin (n + 1)) (h : ∀ i, (x : ℕ) ≠ idx i) : (∑ i, d i • coord n (idx i)) x = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [coord_apply, h i]

lemma embedA_ne {m k : ℕ} (η : Vec m) (x : Fin (m + 3)) (h : embedA m k η x ≠ 0) :
    ∃ q : Fin (m + 1), (x : ℕ) = skipA m k q ∧ η q ≠ 0 := by
  unfold embedA at h
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hx : (x : ℕ) = skipA m k q
  · exact ⟨q, hx, by simpa [hx] using hq⟩
  · exact absurd (by simp [hx]) hq

lemma embedB2_ne {m jj : ℕ} (hj : 1 ≤ jj) (η : Vec m) (x : Fin (m + 2 * jj + 1))
    (h : embedB2 m jj η x ≠ 0) :
    ((x : ℕ) = 0 ∨ (x : ℕ) = jj) ∧ η 0 ≠ 0 ∨
      ∃ q : Fin (m + 1), (q : ℕ) ≠ 0 ∧ (x : ℕ) = jj + q ∧ η q ≠ 0 := by
  by_cases h0 : (x : ℕ) = 0
  · rw [embedB2_zero m jj hj η x h0] at h; exact Or.inl ⟨Or.inl h0, h⟩
  by_cases h1 : (x : ℕ) = jj
  · rw [embedB2_jj m jj hj η x h1] at h; exact Or.inl ⟨Or.inr h1, fun e => h (by simp [e])⟩
  by_cases h2 : jj < (x : ℕ) ∧ (x : ℕ) ≤ jj + m
  · have hq : (x : ℕ) - jj < m + 1 := by omega
    have e := embedB2_shift m jj hj η x ⟨(x : ℕ) - jj, hq⟩ (by simp only; omega) (by simp only; omega)
    rw [e] at h
    exact Or.inr ⟨⟨(x : ℕ) - jj, hq⟩, by simp only; omega, by simp only; omega, h⟩
  · exact absurd (embedB2_out m jj η x h0 (by omega)) h

lemma wvec_neg (N jj : ℕ) (x : Fin (N + 1)) (h1 : 1 ≤ jj) (h2 : 2 * jj ≤ N)
    (hx : (x : ℕ) = N + 1 - jj) : wvec N jj x = 1 := by
  simp only [wvec, fvec, e0, coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_true,
    Bool.false_eq_true, ite_false, hx, show ¬ (N + 1 - jj = jj) by omega,
    show ¬ (N + 1 - jj = 0) by omega]
  simp

lemma wvec_mid (N jj : ℕ) (x : Fin (N + 1)) (h1 : (x : ℕ) ≠ jj) (h2 : (x : ℕ) ≠ 0)
    (h3 : (x : ℕ) ≠ N + 1 - jj) : wvec N jj x = 0 := by
  simp [wvec, fvec, e0, coord, h1, h2, h3]

lemma Vr_zero {n : ℕ} {ξ : Vec n} (h : ξ ∈ Vr n) : ξ 0 = 0 := by
  by_contra h0
  have := h 0 h0
  simp at this

/-! ### The support statement -/

/-- The core of Lemma 8.75 of [MultOne]: the non-zero coordinates of `ξ ∈ E_top(p) ∩ V_r` are
among those of
the `f_{a+1}`, `a ∈ 𝒫(p)`. -/
theorem Etop_Vr_support : ∀ {n : ℕ} (p : Rep n) (ξ : Vec n), ξ ∈ Etop p → ξ ∈ Vr n →
    ∀ x : Fin (n + 1), ξ x ≠ 0 → ∃ a ∈ Pset p, (x : ℕ) = (a : ℕ) + 1
  | _, .pt, ξ, _, hV, x, hx => by
    have := hV x hx; simp only [rk] at this; omega
  | _, .line _, ξ, _, hV, x, hx => by
    have := hV x hx; simp only [rk] at this; omega
  | _, @Rep.A m a pos p', ξ, hE, hV, x, hx => by
    have hk : 1 ≤ (a : ℕ) + 1 := by omega
    have hk' : 2 * ((a : ℕ) + 1) ≤ m + 2 := by have := a.isLt; omega
    have ha := a.isLt
    simp only [Etop, flagVecs] at hE
    obtain ⟨c, ζ, hζ, rfl⟩ := (mem_span_cons _ _ _).1 hE
    obtain ⟨η, hη, rfl⟩ := (mem_span_map (embedAL m ((a : ℕ) + 1)) _ _).1 hζ
    have hval : ∀ y : Fin (m + 2 + 1), (c • fvec (m + 2) ((a : ℕ) + 1) pos +
        embedAL m ((a : ℕ) + 1) η) y = c * (if (y : ℕ) = fidx (m + 2) ((a : ℕ) + 1) pos then 1 else 0)
          + embedA m ((a : ℕ) + 1) η y := fun y => rfl
    -- `η ∈ V_r` of the smaller datum
    have hηV : η ∈ Vr m := by
      intro q hq
      have hs := skipA_ne m _ q hk hk' q.isLt
      have e := embedA_skip m ((a : ℕ) + 1) η q
      have hne : (c • fvec (m + 2) ((a : ℕ) + 1) pos + embedAL m ((a : ℕ) + 1) η)
          ⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩ ≠ 0 := by
        rw [hval, e]
        have : ¬ (skipA m ((a : ℕ) + 1) q = fidx (m + 2) ((a : ℕ) + 1) pos) := by
          unfold fidx; split_ifs <;> omega
        simpa [this] using hq
      have := hV _ hne
      simp only [rk] at this ⊢
      unfold skipA at this; split_ifs at this <;> omega
    have ih := Etop_Vr_support p' η hη hηV
    by_cases hx0 : (x : ℕ) = fidx (m + 2) ((a : ℕ) + 1) pos
    · have hz : embedA m ((a : ℕ) + 1) η x = 0 :=
        embedA_fidx m _ hk hk' η x (by unfold fidx at hx0; split_ifs at hx0 <;> omega)
      cases pos
      · exfalso
        have := hV x hx
        simp only [fidx, Bool.false_eq_true, ite_false] at hx0
        simp only [rk] at this
        omega
      · refine ⟨aA m a, ?_, ?_⟩
        · simp [Pset]
        · simp only [fidx, ite_true] at hx0; simp [aA, hx0]
    · rw [hval, ite_eq_right hx0, mul_zero, zero_add] at hx
      obtain ⟨q, hq, hηq⟩ := embedA_ne η x hx
      obtain ⟨b, hb, hqb⟩ := ih q hηq
      refine ⟨sA m a b, ?_, ?_⟩
      · simp only [Pset]; exact Or.inr ⟨b, hb, rfl⟩
      · have hbl : (b : ℕ) < m / 2 := b.isLt
        rw [hq, hqb]; simp only [sA]; unfold skipA; split_ifs <;> omega
  | _, .B1 s α σ ε, ξ, hE, hV, x, hx => by
    simp only [Etop, flagVecs] at hE
    obtain ⟨c, ζ, hζ, rfl⟩ := (mem_span_cons _ _ _).1 hE
    rw [span_ofFn] at hζ
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hζ
    have hζ' : (∑ i, d i • fvec (2 * s + 3) ((σ i : ℕ) + 1) (ε i)) =
        ∑ i, d i • coord (2 * s + 3) (fidx (2 * s + 3) ((σ i : ℕ) + 1) (ε i)) := rfl
    have h0 := Vr_zero hV
    have hζ0 : (∑ i, d i • fvec (2 * s + 3) ((σ i : ℕ) + 1) (ε i)) 0 = 0 := by
      rw [hζ']
      refine sum_coord_eq_zero _ _ _ fun i => ?_
      have := (σ i).isLt
      unfold fidx; split_ifs <;> simp; omega
    have hc : c = 0 := by
      have e : (c • (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3)) +
          ∑ i, d i • fvec (2 * s + 3) ((σ i : ℕ) + 1) (ε i)) 0 = c := by
        rw [Pi.add_apply, hζ0]
        simp [f0, e0, coord, rk]
      rw [← e]; exact h0
    subst hc
    rw [zero_smul, zero_add] at hV hx
    rw [hζ'] at hx
    obtain ⟨i, _, hi⟩ := sum_coord_ne _ _ x hx
    have hb := hV x hx
    have hσ := (σ i).isLt
    simp only [rk] at hb
    cases hε : ε i
    · rw [hε] at hi; simp only [fidx, Bool.false_eq_true, ite_false] at hi; omega
    · rw [hε] at hi
      simp only [fidx, ite_true] at hi
      refine ⟨⟨σ i, by simp only [rk]; omega⟩, ⟨i, rfl, hε⟩, hi⟩
  | _, @Rep.B2 m j ins hins pmid, ξ, hE, hV, x, hx => by
    have hperm := flagVecs_B2_perm ins hins pmid (flagVecs_length pmid)
    have hset : {v | v ∈ flagVecs (Rep.B2 j ins hins pmid)} =
        {v | v ∈ wvec (m + 2 * (j + 1)) (j + 1) :: ((List.finRange j).map
          (fun a : Fin j => fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2) ++
            (flagVecs pmid).map (embedB2 m (j + 1)))} := by
      ext v; exact hperm.mem_iff
    simp only [Etop] at hE
    rw [hset] at hE
    obtain ⟨c, ζ, hζ, rfl⟩ := (mem_span_cons _ _ _).1 hE
    have hsu : {v | v ∈ (List.finRange j).map (fun a : Fin j => fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2) ++
        (flagVecs pmid).map (embedB2 m (j + 1))} =
        {v | v ∈ (List.finRange j).map (fun a : Fin j => fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2)} ∪
          {v | v ∈ (flagVecs pmid).map (embedB2L m (j + 1))} := by
      ext v; simp only [List.mem_append, Set.mem_union, Set.mem_ofPred_eq]; rfl
    rw [hsu, Submodule.span_union, Submodule.mem_sup] at hζ
    obtain ⟨ζ1, h1, ζ2, h2, rfl⟩ := hζ
    rw [span_map_finRange] at h1
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
    obtain ⟨η, hη, rfl⟩ := (mem_span_map (embedB2L m (j + 1)) _ _).1 h2
    have hj1 : 1 ≤ j + 1 := by omega
    have hζ' : (∑ i, d i • fvec (m + 2 * (j + 1)) ((i : ℕ) + 1) (ins i).2) =
        ∑ i, d i • coord (m + 2 * (j + 1)) (fidx (m + 2 * (j + 1)) ((i : ℕ) + 1) (ins i).2) := rfl
    have hval : ∀ y : Fin ((m + 2 * (j + 1)) + 1), (c • wvec (m + 2 * (j + 1)) (j + 1) +
        ((∑ i, d i • fvec (m + 2 * (j + 1)) ((i : ℕ) + 1) (ins i).2) + embedB2L m (j + 1) η)) y =
        c * wvec (m + 2 * (j + 1)) (j + 1) y + (∑ i, d i • coord (m + 2 * (j + 1)) (fidx (m + 2 * (j + 1)) ((i : ℕ) + 1) (ins i).2)) y
          + embedB2 m (j + 1) η y := by
      intro y; rw [hζ']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; rfl
    have hjN : j + 1 < (m + 2 * (j + 1)) + 1 - (j + 1) := by omega
    -- the `f_{-jj}`-coordinate gives `c = 0`
    have hc : c = 0 := by
      have hlt : m + (j + 1) + 1 < m + 2 * (j + 1) + 1 := by omega
      have hv := hval ⟨m + (j + 1) + 1, hlt⟩
      rw [wvec_neg _ (j + 1) _ (by omega) (by omega) (by simp only; omega),
        sum_coord_eq_zero _ _ _ (fun i => by have := i.isLt; unfold fidx; split_ifs <;> simp <;> omega),
        embedB2_out m (j + 1) η _ (by simp) (by simp only; omega), mul_one, add_zero, add_zero] at hv
      by_contra hc0
      have := hV _ (by rw [hv]; exact hc0)
      simp only [rk] at this; omega
    subst hc
    -- `η 0 = 0`
    have hη0 : η 0 = 0 := by
      have hv := hval 0
      rw [sum_coord_eq_zero _ _ _ (fun i => by unfold fidx; split_ifs <;> simp; omega),
        embedB2_zero m (j + 1) hj1 η _ rfl, Vr_zero hV] at hv
      simpa using hv.symm
    -- `η ∈ V_r` of the middle datum
    have hηV : η ∈ Vr m := by
      intro q hq
      by_cases hq0 : (q : ℕ) = 0
      · exact absurd (by rw [show q = 0 from Fin.ext hq0]; exact hη0) hq
      have hq' := q.isLt
      have hlt : j + 1 + q < (m + 2 * (j + 1)) + 1 := by omega
      have hv := hval ⟨j + 1 + q, hlt⟩
      rw [wvec_mid _ (j + 1) _ (by simp only; omega) (by simp only; omega) (by simp only; omega),
        sum_coord_eq_zero _ _ _ (fun i => by have := i.isLt; unfold fidx; split_ifs <;> simp <;> omega),
        embedB2_shift m (j + 1) hj1 η _ q hq0 rfl, mul_zero, zero_add] at hv
      have := hV _ (by rw [hv]; simpa using hq)
      simp only [rk] at this ⊢; omega
    have ih := Etop_Vr_support pmid η hη hηV
    have hxv := hval x
    rw [zero_mul, zero_add] at hxv
    rw [hxv] at hx
    by_cases hs : (∑ i, d i • coord (m + 2 * (j + 1)) (fidx (m + 2 * (j + 1)) ((i : ℕ) + 1) (ins i).2)) x = 0
    · rw [hs, zero_add] at hx
      rcases embedB2_ne hj1 η x hx with ⟨_, h0⟩ | ⟨q, hq0, hxq, hηq⟩
      · exact absurd hη0 h0
      · obtain ⟨b, hb, hqb⟩ := ih q hηq
        refine ⟨sB m j b, Or.inr ⟨b, hb, rfl⟩, ?_⟩
        simp only [sB]; omega
    · obtain ⟨i, _, hi⟩ := sum_coord_ne _ _ x hs
      have hxV := hV x (by
        have := hval x; rw [zero_mul, zero_add] at this
        rw [this]; intro e
        rcases (show embedB2 m (j + 1) η x = 0 ∨ embedB2 m (j + 1) η x ≠ 0 from em _) with h | h
        · exact hs (by rw [h, add_zero] at e; exact e)
        · rcases embedB2_ne hj1 η x h with ⟨hx0, _⟩ | ⟨q, _, hxq, _⟩
          · unfold fidx at hi; split_ifs at hi <;> omega
          · have := i.isLt; unfold fidx at hi; split_ifs at hi <;> omega)
      have hi' := i.isLt
      simp only [rk] at hxV
      cases hε : (ins i).2
      · rw [hε] at hi; simp only [fidx, Bool.false_eq_true, ite_false] at hi; omega
      · rw [hε] at hi
        simp only [fidx, ite_true] at hi
        refine ⟨⟨i, by simp only [rk]; omega⟩, Or.inl ⟨i.isLt, hε⟩, hi⟩

/-! ### The converse: the `f_{a+1}`, `a ∈ 𝒫(p)`, lie in `E_top(p)` -/

lemma embedA_coord (m k i : ℕ) (hi : i < m + 1) :
    embedA m k (coord m i) = coord (m + 2) (skipA m k i) := by
  funext x
  by_cases hx : (x : ℕ) = skipA m k i
  · have e : x = ⟨skipA m k i, skipA_lt m k i hi⟩ := Fin.ext hx
    rw [e, embedA_skip m k _ ⟨i, hi⟩]
    simp [coord]
  · rw [coord_apply, ite_eq_right hx]
    by_contra h
    obtain ⟨q, hq, hq'⟩ := embedA_ne _ x h
    have : (q : ℕ) = i := by by_contra hne; exact hq' (by simp [coord, hne])
    exact hx (by rw [hq, this])

lemma embedB2_coord (m jj i : ℕ) (hj : 1 ≤ jj) (hi1 : 1 ≤ i) (hi : i < m + 1) :
    embedB2 m jj (coord m i) = coord (m + 2 * jj) (jj + i) := by
  funext x
  by_cases hx : (x : ℕ) = jj + i
  · rw [embedB2_shift m jj hj _ x ⟨i, hi⟩ (by simp only; omega) hx]
    simp [coord, hx]
  · rw [coord_apply, ite_eq_right hx]
    by_contra h
    rcases embedB2_ne hj _ x h with ⟨_, h0⟩ | ⟨q, _, hxq, hq⟩
    · exact h0 (ite_eq_right (by simp; omega))
    · have : (q : ℕ) = i := by by_contra hne; exact hq (by simp [coord, hne])
      exact hx (by rw [hxq, this])

/-- Lemma 8.75 of [MultOne], converse inclusion: `f_{a+1} ∈ E_top(p)` for `a ∈ 𝒫(p)`. -/
theorem fvec_mem_Etop : ∀ {n : ℕ} (p : Rep n), ∀ a ∈ Pset p,
    fvec n ((a : ℕ) + 1) true ∈ Etop p
  | _, .pt => fun a ha => ha.elim
  | _, .line _ => fun a ha => ha.elim
  | _, @Rep.A m a pos p' => by
    have hk : 1 ≤ (a : ℕ) + 1 := by omega
    have hk' : 2 * ((a : ℕ) + 1) ≤ m + 2 := by have := a.isLt; omega
    intro c hc
    simp only [Pset] at hc
    simp only [Etop, flagVecs]
    rcases hc with hc | ⟨b, hb, rfl⟩
    · cases pos
      · simp at hc
      · simp only [ite_true, Set.mem_singleton_iff] at hc
        subst hc
        exact Submodule.subset_span (by simp [aA])
    · have ih := fvec_mem_Etop p' b hb
      refine (mem_span_cons _ _ _).2 ⟨0, fvec (m + 2) ((sA m a b : ℕ) + 1) true, ?_, by simp⟩
      refine (mem_span_map (embedAL m ((a : ℕ) + 1)) _ _).2 ⟨_, ih, ?_⟩
      have hb' : (b : ℕ) < m / 2 := b.isLt
      show fvec (m + 2) ((sA m a b : ℕ) + 1) true = embedA m ((a : ℕ) + 1) (fvec m ((b : ℕ) + 1) true)
      show coord (m + 2) ((sA m a b : ℕ) + 1) = embedA m ((a : ℕ) + 1) (coord m ((b : ℕ) + 1))
      rw [embedA_coord m _ _ (show (b : ℕ) + 1 < m + 1 by omega)]
      congr 1
      simp only [sA]; unfold skipA; split_ifs <;> omega
  | _, .B1 s α σ ε => by
    intro c hc
    obtain ⟨k, hk, hε⟩ := hc
    simp only [Etop, flagVecs]
    refine Submodule.subset_span ?_
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_ofFn]
    refine Or.inr ⟨k, ?_⟩
    rw [hε, hk]
  | _, @Rep.B2 m j ins hins pmid => by
    have hperm := flagVecs_B2_perm ins hins pmid (flagVecs_length pmid)
    have hset : {v | v ∈ flagVecs (Rep.B2 j ins hins pmid)} =
        {v | v ∈ wvec (m + 2 * (j + 1)) (j + 1) :: ((List.finRange j).map
          (fun a : Fin j => fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2) ++
            (flagVecs pmid).map (embedB2 m (j + 1)))} := by
      ext v; exact hperm.mem_iff
    intro c hc
    simp only [Pset] at hc
    simp only [Etop]
    rw [hset]
    rcases hc with ⟨hcj, hε⟩ | ⟨b, hb, rfl⟩
    · refine Submodule.subset_span ?_
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange,
        true_and]
      exact Or.inr (Or.inl ⟨⟨c, hcj⟩, by rw [hε]⟩)
    · have ih := fvec_mem_Etop pmid b hb
      have hb' : (b : ℕ) < m / 2 := b.isLt
      have e : fvec (m + 2 * (j + 1)) ((sB m j b : ℕ) + 1) true =
          embedB2L m (j + 1) (fvec m ((b : ℕ) + 1) true) := by
        show _ = embedB2 m (j + 1) _
        show coord _ ((sB m j b : ℕ) + 1) = embedB2 m (j + 1) (coord m ((b : ℕ) + 1))
        rw [embedB2_coord m _ _ (by omega) (show 1 ≤ (b : ℕ) + 1 by omega)
          (show (b : ℕ) + 1 < m + 1 by omega)]
        congr 1
      rw [e]
      refine Submodule.span_mono ?_ ((mem_span_map (embedB2L m (j + 1)) _ _).2 ⟨_, ih, rfl⟩)
      intro v hv
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append] at hv ⊢
      exact Or.inr (Or.inr hv)

/-- **Lemma 8.75 of [MultOne]**: `E_top(p) ∩ V_r = ⟨f_{a+1} : a ∈ 𝒫(p)⟩`, `𝒫(p)` given by
the recursion of the lemma (`Pset`). Trust: a. -/
theorem Etop_inf_Vr {n : ℕ} (p : Rep n) : Etop p ⊓ Vr n = Pspan p := by
  apply le_antisymm
  · intro ξ hξ
    obtain ⟨hE, hV⟩ := Submodule.mem_inf.1 hξ
    have hsupp := Etop_Vr_support p ξ hE hV
    rw [pi_eq_sum_univ ξ]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : ξ x = 0
    · rw [hx, zero_smul]; exact Submodule.zero_mem _
    obtain ⟨a, ha, hxa⟩ := hsupp x hx
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, ?_⟩)
    funext y
    simp only [fvec, coord, ite_true]
    by_cases hy : (y : ℕ) = (a : ℕ) + 1
    · rw [ite_eq_left hy, ite_eq_left (Fin.ext (by rw [hxa, hy]))]
    · rw [ite_eq_right hy, ite_eq_right (fun e => hy (by rw [← e, hxa]))]
  · rw [Pspan, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    refine Submodule.mem_inf.2 ⟨fvec_mem_Etop p a ha, fun x hx => ?_⟩
    have := a.isLt
    simp only [fvec, coord, ite_true] at hx
    split_ifs at hx with h
    · omega
    · exact absurd rfl hx

end AutomorphicPeriods.HCMultiplicityOne.OGGP
