module

public import AutomorphicPeriods.HCMultiplicityOne.RS.Datum
public import AutomorphicPeriods.HCMultiplicityOne.RS.Encoding
public import AutomorphicPeriods.HCMultiplicityOne.RS.Negative

/-!
# Proofs for the RS encoding: `torus_coordinate`, `TCcoords_eq_empty_iff`

Paper label: Theorem 8.6 of [MultOne] (i), (iii).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-- The character by which `t ∈ T_L` acts on the coordinate `x`. -/
noncomputable def chi (n : ℕ) (t : Fin (rk n) → ℂˣ) (x : Fin (n + 1)) : ℂˣ :=
  ∏ a, t a ^ wt n x a

lemma torusElt_mulVec (n : ℕ) (t : Fin (rk n) → ℂˣ) (v : Vec n) (x : Fin (n + 1)) :
    (torusElt n t *ᵥ v) x = (chi n t x : ℂ) * v x := by
  unfold torusElt chi
  rw [Matrix.mulVec_diagonal]

lemma chi_pos (n : ℕ) (t : Fin (rk n) → ℂˣ) (x : Fin (n + 1)) (c : Fin (rk n))
    (hx : (x : ℕ) = c + 1) : chi n t x = t c := by
  have hc : (c : ℕ) < n / 2 := c.isLt
  unfold chi
  rw [Finset.prod_eq_single c]
  · have : wt n x c = 1 := by unfold wt; rw [ite_eq_left hx]
    rw [this, zpow_one]
  · intro b _ hb
    have hb' : (b : ℕ) < n / 2 := b.isLt
    have h1 : (b : ℕ) ≠ c := fun h => hb (Fin.ext h)
    have : wt n x b = 0 := by unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this, zpow_zero]
  · simp

lemma chi_neg (n : ℕ) (t : Fin (rk n) → ℂˣ) (x : Fin (n + 1)) (c : Fin (rk n))
    (hx : (x : ℕ) = n - c) : chi n t x = (t c)⁻¹ := by
  have hc : (c : ℕ) < n / 2 := c.isLt
  unfold chi
  rw [Finset.prod_eq_single c]
  · have : wt n x c = -1 := by unfold wt; rw [ite_eq_right (by omega), ite_eq_left hx]
    rw [this, _root_.zpow_neg_one]
  · intro b _ hb
    have hb' : (b : ℕ) < n / 2 := b.isLt
    have h1 : (b : ℕ) ≠ c := fun h => hb (Fin.ext h)
    have : wt n x b = 0 := by unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this, zpow_zero]
  · simp

lemma chi_one (n : ℕ) (t : Fin (rk n) → ℂˣ) (x : Fin (n + 1))
    (hx : ∀ c : ℕ, c < n / 2 → (x : ℕ) ≠ c + 1 ∧ (x : ℕ) ≠ n - c) : chi n t x = 1 := by
  unfold chi
  refine Finset.prod_eq_one fun b _ => ?_
  have h := hx b b.isLt
  have : wt n x b = 0 := by unfold wt; rw [ite_eq_right h.1, ite_eq_right h.2]
  rw [this, zpow_zero]

lemma coord_cases (n : ℕ) (x : ℕ) :
    (∃ c < n / 2, x = c + 1) ∨ (∃ c < n / 2, x = n - c) ∨
      (∀ c : ℕ, c < n / 2 → x ≠ c + 1 ∧ x ≠ n - c) := by
  by_cases h1 : ∃ c < n / 2, x = c + 1
  · exact Or.inl h1
  by_cases h2 : ∃ c < n / 2, x = n - c
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr fun c hc => ⟨fun h => h1 ⟨c, hc, h⟩, fun h => h2 ⟨c, hc, h⟩⟩)

/-! #### Flag preservation on lists -/

/-- `M` preserves every initial span of the list `L`. -/
def Good {n : ℕ} (M : Mat n) (L : List (Vec n)) : Prop :=
  ∀ k, ∀ v ∈ L.take k, M *ᵥ v ∈ Submodule.span ℂ {x | x ∈ L.take k}

lemma take_insertIdx_le {α : Type*} (e : α) :
    ∀ (L : List α) (p k : ℕ), k ≤ p → (L.insertIdx p e).take k = L.take k := by
  intro L p k h
  induction L generalizing p k with
  | nil =>
    cases p with
    | zero => simp [Nat.le_zero.mp h]
    | succ p => simp
  | cons a L ih =>
    cases p with
    | zero => simp [Nat.le_zero.mp h]
    | succ p =>
      cases k with
      | zero => simp
      | succ k => simp [ih p k (by omega)]

lemma mem_take_insertIdx {α : Type*} (e v : α) :
    ∀ (L : List α) (p k : ℕ), p ≤ L.length → p ≤ k →
      (v ∈ (L.insertIdx p e).take (k + 1) ↔ v = e ∨ v ∈ L.take k) := by
  intro L p k hp hk
  induction L generalizing p k with
  | nil =>
    have : p = 0 := by simpa using hp
    subst this; simp
  | cons a L ih =>
    cases p with
    | zero => simp
    | succ p =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.mem_cons,
          ih p k (by simpa using hp) (by omega)]
        tauto

lemma good_insertIdx {n : ℕ} (M : Mat n) (L : List (Vec n)) (p : ℕ) (e : Vec n) (μ : ℂ)
    (he : M *ᵥ e = μ • e) (ℓ : Vec n →ₗ[ℂ] ℂ) (hℓe : ℓ e ≠ 0) (hℓL : ∀ v ∈ L, ℓ v = 0)
    (hℓM : ∀ v ∈ L, ℓ (M *ᵥ v) = 0) : Good M (L.insertIdx p e) ↔ Good M L := by
  by_cases hp : p ≤ L.length
  swap
  · rw [List.insertIdx_of_length_lt (by omega)]
  constructor
  · intro h k v hv
    rcases le_or_gt k p with hk | hk
    · have := h k v (by rwa [take_insertIdx_le _ _ _ _ hk])
      rwa [take_insertIdx_le _ _ _ _ hk] at this
    · have hm := h (k + 1) v ((mem_take_insertIdx e v L p k hp hk.le).mpr (Or.inr hv))
      have s : {x | x ∈ (L.insertIdx p e).take (k + 1)} = insert e {x | x ∈ L.take k} := by
        ext x
        exact mem_take_insertIdx e x L p k hp hk.le
      rw [s, Submodule.mem_span_insert] at hm
      obtain ⟨a, z, hz, eq⟩ := hm
      have hz0 : ℓ z = 0 := by
        have : Submodule.span ℂ {x | x ∈ L.take k} ≤ LinearMap.ker ℓ := by
          rw [Submodule.span_le]
          intro x hx
          exact hℓL x (List.mem_of_mem_take hx)
        exact this hz
      have ha : a = 0 := by
        have := congrArg ℓ eq
        rw [hℓM v (List.mem_of_mem_take hv), map_add, map_smul, hz0, add_zero, smul_eq_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_right hℓe
      rw [eq, ha, zero_smul, zero_add]
      exact hz
  · intro h k v hv
    rcases le_or_gt k p with hk | hk
    · rw [take_insertIdx_le _ _ _ _ hk] at hv ⊢
      exact h k v hv
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : p ≤ k' := by omega
      have s : {x | x ∈ (L.insertIdx p e).take (k' + 1)} = insert e {x | x ∈ L.take k'} := by
        ext x
        exact mem_take_insertIdx e x L p k' hp hk'
      rw [s]
      rcases (mem_take_insertIdx e v L p k' hp hk').mp hv with rfl | hv'
      · rw [he]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact Submodule.span_mono (Set.subset_insert _ _) (h k' v hv')

lemma good_map {m n : ℕ} (M : Mat n) (M' : Mat m) (E : Vec m →ₗ[ℂ] Vec n)
    (hE : Function.Injective E) (h : ∀ v, M *ᵥ E v = E (M' *ᵥ v)) (L : List (Vec m)) :
    Good M (L.map E) ↔ Good M' L := by
  have s : ∀ k, Submodule.span ℂ {x | x ∈ (L.map E).take k}
      = (Submodule.span ℂ {x | x ∈ L.take k}).map E := by
    intro k
    rw [Submodule.map_span, ← List.map_take]
    congr 1
    ext x
    exact List.mem_map
  constructor
  · intro g k v hv
    have := g k (E v) (by rw [← List.map_take]; exact List.mem_map_of_mem hv)
    rw [s, h] at this
    obtain ⟨y, hy, e⟩ := this
    rwa [← hE e]
  · intro g k v hv
    rw [← List.map_take] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [s, h]
    exact Submodule.mem_map_of_mem (g k w hw)

lemma good_foldr {n : ℕ} {ι : Type*} (M : Mat n) (pos : ι → ℕ) (e : ι → Vec n) (μ : ι → ℂ)
    (c : ι → Fin (n + 1)) (L : List (Vec n)) (he : ∀ a, M *ᵥ e a = μ a • e a)
    (hM : ∀ (v : Vec n) (x), v x = 0 → (M *ᵥ v) x = 0)
    (hc : ∀ a, e a (c a) ≠ 0) (hcc : ∀ a b, a ≠ b → e b (c a) = 0)
    (hL : ∀ a, ∀ y ∈ L, y (c a) = 0) :
    ∀ l : List ι, l.Nodup →
      (Good M (l.foldr (fun a L => L.insertIdx (pos a) (e a)) L) ↔ Good M L) := by
  have mem : ∀ (l : List ι) (v), v ∈ l.foldr (fun a L => L.insertIdx (pos a) (e a)) L →
      v ∈ L ∨ ∃ a ∈ l, v = e a := by
    intro l
    induction l with
    | nil => intro v hv; exact Or.inl hv
    | cons a l ih =>
      intro v hv
      rcases List.eq_or_mem_of_mem_insertIdx hv with h | h
      · exact Or.inr ⟨a, List.mem_cons_self, h⟩
      · rcases ih v h with h | ⟨b, hb, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hl
    rw [List.nodup_cons] at hl
    have van : ∀ v ∈ l.foldr (fun a L => L.insertIdx (pos a) (e a)) L, v (c a) = 0 := by
      intro v hv
      rcases mem l v hv with h | ⟨b, hb, rfl⟩
      · exact hL a v h
      · exact hcc a b (fun h => hl.1 (h ▸ hb))
    rw [List.foldr_cons, good_insertIdx M _ (pos a) (e a) (μ a) (he a) (LinearMap.proj (c a))
      (hc a) van (fun v hv => hM v _ (van v hv))]
    exact ih hl.2

/-! #### `Stabilizes` for torus elements -/

lemma chi_inv (n : ℕ) (t : Fin (rk n) → ℂˣ) (x : Fin (n + 1)) :
    chi n t⁻¹ x = (chi n t x)⁻¹ := by
  simp only [chi, Pi.inv_apply, _root_.inv_zpow, Finset.prod_inv_distrib]

lemma chi_sig (n : ℕ) (t : Fin (rk n) → ℂˣ) (x : Fin (n + 1)) :
    chi n t (sig n x) = (chi n t x)⁻¹ := by
  simp only [chi, wt_sig, _root_.zpow_neg, Finset.prod_inv_distrib]

lemma torus_inv_mulVec (n : ℕ) (t : Fin (rk n) → ℂˣ) (v : Vec n) :
    torusElt n t⁻¹ *ᵥ (torusElt n t *ᵥ v) = v := by
  funext x
  rw [torusElt_mulVec, torusElt_mulVec, chi_inv, ← mul_assoc, Units.inv_mul, one_mul]

lemma form_torus (n : ℕ) (t : Fin (rk n) → ℂˣ) (u v : Vec n) :
    form n (torusElt n t *ᵥ u) v = form n u (torusElt n t⁻¹ *ᵥ v) := by
  rw [form_eq, form_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [torusElt_mulVec, torusElt_mulVec, chi_inv, chi_sig, inv_inv]
  ring

lemma stabilizes_iff_good {n : ℕ} (p : Rep n) (t : Fin (rk n) → ℂˣ) :
    Stabilizes p (torusElt n t) ↔ Good (torusElt n t) (flagVecs p) := by
  have hlen := flagVecs_length p
  have hd : dd n ≤ n + 1 := by simp only [dd]; omega
  have low : ∀ k ≤ dd n, fullFlag p k = Submodule.span ℂ {x | x ∈ (flagVecs p).take k} := by
    intro k hk; unfold fullFlag; rw [ite_eq_left hk]
  constructor
  · intro h k v hv
    rcases le_or_gt k (dd n) with hk | hk
    · have := h k (le_trans hk hd) v (by rw [low k hk]; exact Submodule.subset_span hv)
      rwa [low k hk] at this
    · have e : (flagVecs p).take k = (flagVecs p).take (dd n) := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [e] at hv ⊢
      have := h (dd n) hd v (by rw [low _ le_rfl]; exact Submodule.subset_span hv)
      rwa [low _ le_rfl] at this
  · intro h k hk v hv
    have pres : ∀ j, ∀ w ∈ Submodule.span ℂ {x | x ∈ (flagVecs p).take j},
        torusElt n t *ᵥ w ∈ Submodule.span ℂ {x | x ∈ (flagVecs p).take j} := by
      intro j w hw
      have : Submodule.span ℂ {x | x ∈ (flagVecs p).take j} ≤
          (Submodule.span ℂ {x | x ∈ (flagVecs p).take j}).comap
            (Matrix.mulVecLin (torusElt n t)) := by
        rw [Submodule.span_le]
        intro x hx
        exact h j x hx
      exact this hw
    by_cases hk' : k ≤ dd n
    · rw [low k hk'] at hv ⊢
      exact pres k v hv
    · unfold fullFlag at hv ⊢
      rw [ite_eq_right hk'] at hv ⊢
      set W := Submodule.span ℂ {x | x ∈ (flagVecs p).take (n + 1 - k)} with hW
      -- `t⁻¹` preserves `W`
      let f : W →ₗ[ℂ] W := (Matrix.mulVecLin (torusElt n t)).restrict (pres _)
      have finj : Function.Injective f := by
        intro a b hab
        have := congrArg (fun w : W => torusElt n t⁻¹ *ᵥ (w : Vec n)) hab
        change torusElt n t⁻¹ *ᵥ (torusElt n t *ᵥ (a : Vec n))
          = torusElt n t⁻¹ *ᵥ (torusElt n t *ᵥ (b : Vec n)) at this
        rw [torus_inv_mulVec, torus_inv_mulVec] at this
        exact Subtype.ext this
      have fsurj := LinearMap.injective_iff_surjective.mp finj
      intro w hw
      obtain ⟨w', e⟩ := fsurj ⟨w, hw⟩
      have e' : torusElt n t *ᵥ (w' : Vec n) = w := congrArg Subtype.val e
      have hinv : torusElt n t⁻¹ *ᵥ w = w' := by rw [← e', torus_inv_mulVec]
      rw [form_comm, form_torus, hinv, form_comm]
      exact hv _ w'.2

/-! #### The two embeddings are equivariant -/

/-- The index map of the tori in case (A). -/
def sA (m : ℕ) (a : Fin (m / 2 + 1)) (b : Fin (rk m)) : Fin (rk (m + 2)) :=
  ⟨if (b : ℕ) < a then b else b + 1, by
    have h : (b : ℕ) < m / 2 := b.isLt
    simp only [rk]; split_ifs <;> omega⟩

/-- The index map of the tori in case (B2). -/
def sB (m j : ℕ) (b : Fin (rk m)) : Fin (rk (m + 2 * (j + 1))) :=
  ⟨j + 1 + b, by
    have h : (b : ℕ) < m / 2 := b.isLt
    simp only [rk]; omega⟩

lemma chi_skipA (m : ℕ) (a : Fin (m / 2 + 1)) (t : Fin (rk (m + 2)) → ℂˣ) (q : Fin (m + 1))
    (x : Fin (m + 3)) (hx : (x : ℕ) = skipA m (a + 1) q) :
    chi (m + 2) t x = chi m (t ∘ sA m a) q := by
  have ha := a.isLt
  have hq := q.isLt
  rcases coord_cases m q with ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | h
  · rw [chi_pos m _ q ⟨c, hc⟩ h]
    refine chi_pos _ t x (sA m a ⟨c, hc⟩) ?_
    rw [hx]; unfold skipA sA; dsimp only; split_ifs <;> omega
  · rw [chi_neg m _ q ⟨c, hc⟩ h]
    refine chi_neg _ t x (sA m a ⟨c, hc⟩) ?_
    rw [hx]; unfold skipA sA; dsimp only; split_ifs <;> omega
  · rw [chi_one m _ q h]
    refine chi_one _ t x fun c hc => ?_
    rcases Nat.eq_zero_or_pos (q : ℕ) with h0 | h0
    · have : (x : ℕ) = 0 := by rw [hx]; unfold skipA; rw [ite_eq_left h0]
      omega
    · -- the middle coordinate
      have hm : 2 * (q : ℕ) = m + 1 := by
        by_contra hne
        rcases le_or_gt (q : ℕ) (m / 2) with h1 | h1
        · exact (h ((q : ℕ) - 1) (by omega)).1 (by omega)
        · exact (h (m - q) (by omega)).2 (by omega)
      have : (x : ℕ) = q + 1 := by
        rw [hx]; unfold skipA
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      omega

lemma chi_shift (m j : ℕ) (t : Fin (rk (m + 2 * (j + 1))) → ℂˣ) (q : Fin (m + 1))
    (hq0 : (q : ℕ) ≠ 0) (x : Fin (m + 2 * (j + 1) + 1)) (hx : (x : ℕ) = j + 1 + q) :
    chi (m + 2 * (j + 1)) t x = chi m (t ∘ sB m j) q := by
  have hq := q.isLt
  rcases coord_cases m q with ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | h
  · rw [chi_pos m _ q ⟨c, hc⟩ h]
    refine chi_pos _ t x (sB m j ⟨c, hc⟩) ?_
    rw [hx]; unfold sB; dsimp only; omega
  · rw [chi_neg m _ q ⟨c, hc⟩ h]
    refine chi_neg _ t x (sB m j ⟨c, hc⟩) ?_
    rw [hx]; unfold sB; dsimp only; omega
  · rw [chi_one m _ q h]
    refine chi_one _ t x fun c hc => ?_
    have hm : 2 * (q : ℕ) = m + 1 := by
      by_contra hne
      rcases le_or_gt (q : ℕ) (m / 2) with h1 | h1
      · exact (h ((q : ℕ) - 1) (by omega)).1 (by omega)
      · exact (h (m - q) (by omega)).2 (by omega)
    omega

lemma torus_embedA (m : ℕ) (a : Fin (m / 2 + 1)) (t : Fin (rk (m + 2)) → ℂˣ) (v : Vec m) :
    torusElt (m + 2) t *ᵥ embedA m (a + 1) v
      = embedA m (a + 1) (torusElt m (t ∘ sA m a) *ᵥ v) := by
  funext x
  rw [torusElt_mulVec]
  unfold embedA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rw [torusElt_mulVec, chi_skipA m a t q x h]
  · rw [mul_zero]

lemma torus_embedB2 (m j : ℕ) (t : Fin (rk (m + 2 * (j + 1))) → ℂˣ)
    (hj : j < rk (m + 2 * (j + 1))) (ht : t ⟨j, hj⟩ = 1) (v : Vec m) :
    torusElt (m + 2 * (j + 1)) t *ᵥ embedB2 m (j + 1) v
      = embedB2 m (j + 1) (torusElt m (t ∘ sB m j) *ᵥ v) := by
  funext x
  rw [torusElt_mulVec]
  have h1 : 1 ≤ j + 1 := by omega
  have hx := x.isLt
  by_cases c0 : (x : ℕ) = 0
  · have e : chi (m + 2 * (j + 1)) t x = 1 := chi_one _ t x (fun c hc => by omega)
    have e' : chi m (t ∘ sB m j) 0 = 1 := chi_one _ _ _ (fun c hc => by simp; omega)
    rw [e, embedB2_zero m _ h1 v x c0, embedB2_zero m _ h1 _ x c0, torusElt_mulVec, e']
  by_cases cj : (x : ℕ) = j + 1
  · have e : chi (m + 2 * (j + 1)) t x = 1 := by
      rw [chi_pos _ t x ⟨j, hj⟩ cj, ht]
    have e' : chi m (t ∘ sB m j) 0 = 1 := chi_one _ _ _ (fun c hc => by simp; omega)
    rw [e, embedB2_jj m _ h1 v x cj, embedB2_jj m _ h1 _ x cj, torusElt_mulVec, e']
    simp
  by_cases cr : (x : ℕ) < j + 1 ∨ j + 1 + m < (x : ℕ)
  · rw [embedB2_out m _ v x c0 cr, embedB2_out m _ _ x c0 cr, mul_zero]
  · obtain ⟨q, hq⟩ : ∃ q : Fin (m + 1), (x : ℕ) = j + 1 + q :=
      ⟨⟨(x : ℕ) - (j + 1), by omega⟩, by simp; omega⟩
    have hq0 : (q : ℕ) ≠ 0 := by omega
    rw [embedB2_shift m _ h1 v x q hq0 hq, embedB2_shift m _ h1 _ x q hq0 hq, torusElt_mulVec,
      chi_shift m j t q hq0 x hq]

/-! #### The torus `T_C` of a representative -/

lemma good_B2_iff {m j : ℕ} (ins : Fin j → ℕ × Bool)
    (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2)
    (pmid : Rep m) (t : Fin (rk (m + 2 * (j + 1))) → ℂˣ) (hj : j < rk (m + 2 * (j + 1))) :
    Good (torusElt (m + 2 * (j + 1)) t) (flagVecs (Rep.B2 j ins hins pmid)) ↔
      t ⟨j, hj⟩ = 1 ∧ Good (torusElt m (t ∘ sB m j)) (flagVecs pmid) := by
  have h1 : 1 ≤ j + 1 := by omega
  set M := torusElt (m + 2 * (j + 1)) t with hM
  have h0n : (0 : ℕ) < m + 2 * (j + 1) + 1 := by omega
  have h1n : j + 1 < m + 2 * (j + 1) + 1 := by omega
  have a2 : ¬ (j + 1 = 0) := by omega
  have a6 : ¬ (0 = j + 1) := by omega
  have a8 : ¬ (0 = m + 2 * (j + 1) - j) := by omega
  have a9 : ¬ (j + 1 = m + 2 * (j + 1) - j) := by omega
  have w0 : wvec (m + 2 * (j + 1)) (j + 1) ⟨0, h0n⟩ = 1 := by
    have a7 : ¬ (0 = m + 2 * (j + 1) + 1 - (j + 1)) := by omega
    simp [wvec, fvec, e0, coord, a8]
  have wj : wvec (m + 2 * (j + 1)) (j + 1) ⟨j + 1, h1n⟩ = -(1 / 2) := by
    have a3 : ¬ (j + 1 = m + 2 * (j + 1) + 1 - (j + 1)) := by omega
    simp [wvec, fvec, e0, coord, a9]
  have chi0 : chi (m + 2 * (j + 1)) t ⟨0, h0n⟩ = 1 :=
    chi_one _ t _ (fun c hc => by simp; omega)
  have chij : chi (m + 2 * (j + 1)) t ⟨j + 1, h1n⟩ = t ⟨j, hj⟩ := chi_pos _ t _ ⟨j, hj⟩ rfl
  -- the first vector forces `t_j = 1`
  have first : Good M (flagVecs (Rep.B2 j ins hins pmid)) → t ⟨j, hj⟩ = 1 := by
    intro g
    have hw : (flagVecs (Rep.B2 j ins hins pmid)).take 1 = [wvec (m + 2 * (j + 1)) (j + 1)] := by
      simp [flagVecs]
    have := g 1 (wvec (m + 2 * (j + 1)) (j + 1)) (by rw [hw]; simp)
    rw [hw] at this
    simp only [List.mem_singleton, Set.ofPred_eq_eq_singleton, Submodule.mem_span_singleton] at this
    obtain ⟨c, hc⟩ := this
    have c1 := congrFun hc ⟨0, h0n⟩
    rw [hM, torusElt_mulVec, chi0, Pi.smul_apply, w0] at c1
    simp at c1
    have c2 := congrFun hc ⟨j + 1, h1n⟩
    rw [hM, torusElt_mulVec, chij, Pi.smul_apply, wj, c1, one_smul] at c2
    apply Units.ext
    have : (-(1 / 2) : ℂ) ≠ 0 := by norm_num
    exact mul_right_cancel₀ this (by rw [Units.val_one, one_mul]; exact c2.symm)
  suffices t ⟨j, hj⟩ = 1 →
      (Good M (flagVecs (Rep.B2 j ins hins pmid)) ↔
        Good (torusElt m (t ∘ sB m j)) (flagVecs pmid)) by
    constructor
    · intro g; exact ⟨first g, (this (first g)).mp g⟩
    · rintro ⟨ht, g⟩; exact (this ht).mpr g
  intro ht
  have hc : ∀ a : Fin j,
      fidx (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2 < m + 2 * (j + 1) + 1 := fun a => by
    have := a.isLt
    unfold fidx; split_ifs <;> omega
  have hMv : ∀ (v : Vec (m + 2 * (j + 1))) (x), v x = 0 → (M *ᵥ v) x = 0 := by
    intro v x h; rw [hM, torusElt_mulVec, h, mul_zero]
  have himg : ∀ a : Fin j, ∀ y ∈ (flagVecs pmid).map (embedB2 m (j + 1)), y ⟨_, hc a⟩ = 0 := by
    intro a y hy
    obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
    have := a.isLt
    refine embedB2_out m _ y' _ ?_ ?_ <;>
    · show _
      simp only [fidx]; split_ifs <;> omega
  have hff : ∀ a b : Fin j, a ≠ b →
      fvec (m + 2 * (j + 1)) ((b : ℕ) + 1) (ins b).2 ⟨_, hc a⟩ = 0 := by
    intro a b hab
    refine ite_eq_right ?_
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 : (a : ℕ) ≠ (b : ℕ) := fun e => hab (Fin.ext e)
    show fidx _ _ _ ≠ fidx _ _ _
    unfold fidx; split_ifs <;> omega
  have hfold := good_foldr M (fun a : Fin j => (ins a).1 - 1)
    (fun a : Fin j => fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2)
    (fun a => (chi (m + 2 * (j + 1)) t ⟨_, hc a⟩ : ℂ)) (fun a => ⟨_, hc a⟩)
    ((flagVecs pmid).map (embedB2 m (j + 1)))
    (fun a => by
      funext x
      rw [hM, torusElt_mulVec, Pi.smul_apply, smul_eq_mul]
      by_cases hx : (x : ℕ) = fidx (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2
      · have : x = ⟨_, hc a⟩ := Fin.ext hx
        rw [this]
      · have : fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2 x = 0 := ite_eq_right hx
        rw [this, mul_zero, mul_zero])
    hMv (fun a => by simp [fvec_eq, coord]) hff himg (List.finRange j) (List.nodup_finRange _)
  have hmem : ∀ y ∈ (List.finRange j).foldr
      (fun a L => L.insertIdx ((ins a).1 - 1)
        (fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2))
      ((flagVecs pmid).map (embedB2 m (j + 1))),
      y ⟨0, h0n⟩ + y ⟨j + 1, h1n⟩ = 0 := by
    intro y hy
    have hp := (foldr_insert_perm (fun a : Fin j => (ins a).1 - 1)
      (fun a : Fin j => fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2)
      ((flagVecs pmid).map (embedB2 m (j + 1))) (fun a => by
        have := hins a
        have := a.isLt
        simp only [List.length_map, flagVecs_length, dd]
        omega)).mem_iff.mp hy
    rcases List.mem_append.mp hp with hy | hy
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
      have := a.isLt
      have z : ∀ x : Fin (m + 2 * (j + 1) + 1),
          (x : ℕ) ≠ fidx (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2 →
          fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2 x = 0 := fun x hx => ite_eq_right hx
      rw [z, z, add_zero]
      all_goals
        show _ ≠ fidx _ _ _
        simp only [fidx]; split_ifs <;> omega
    · obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
      rw [embedB2_zero m _ h1 y' _ rfl, embedB2_jj m _ h1 y' _ rfl, add_neg_cancel]
  have hw : M *ᵥ wvec (m + 2 * (j + 1)) (j + 1) = (1 : ℂ) • wvec (m + 2 * (j + 1)) (j + 1) := by
    rw [one_smul]
    funext x
    rw [hM, torusElt_mulVec]
    by_cases c0 : (x : ℕ) = 0
    · have : x = ⟨0, h0n⟩ := Fin.ext c0
      rw [this, chi0, Units.val_one, one_mul]
    by_cases cj : (x : ℕ) = j + 1
    · have : x = ⟨j + 1, h1n⟩ := Fin.ext cj
      rw [this, chij, ht, Units.val_one, one_mul]
    by_cases cn : (x : ℕ) = m + 2 * (j + 1) - j
    · rw [chi_neg _ t x ⟨j, hj⟩ cn, ht, inv_one, Units.val_one, one_mul]
    have : wvec (m + 2 * (j + 1)) (j + 1) x = 0 := by
      have a10 : ¬ ((x : ℕ) = m + 2 * (j + 1) + 1 - (j + 1)) := by omega
      simp [wvec, fvec, e0, coord, c0, cj, cn]
    rw [this, mul_zero]
  have hcons := good_insertIdx M _ 0 (wvec (m + 2 * (j + 1)) (j + 1)) 1 hw
    (LinearMap.proj ⟨0, h0n⟩ + LinearMap.proj ⟨j + 1, h1n⟩)
    (by
      simp only [LinearMap.add_apply, LinearMap.proj_apply, w0, wj]
      norm_num)
    (fun y hy => by simpa using hmem y hy)
    (fun y hy => by
      simp only [LinearMap.add_apply, LinearMap.proj_apply, hM, torusElt_mulVec, chi0, chij, ht,
        Units.val_one, one_mul]
      exact hmem y hy)
  have hm := good_map M (torusElt m (t ∘ sB m j)) (embedB2L m (j + 1))
    (embedB2L_injective m _ h1) (fun v => torus_embedB2 m j t hj ht v) (flagVecs pmid)
  rw [List.insertIdx_zero] at hcons
  simp only [flagVecs]
  exact hcons.trans (hfold.trans hm)

/-- `T_C` is a coordinate subtorus, and trivial exactly for the representatives of open type. -/
lemma torus_structure {n : ℕ} (p : Rep n) :
    ∃ J : Set (Fin (rk n)),
      (∀ t, Good (torusElt n t) (flagVecs p) ↔ ∀ a, a ∉ J → t a = 1) ∧
      (J = ∅ ↔ p.IsOpenType) := by
  induction p with
  | pt =>
    refine ⟨∅, fun t => ⟨fun _ a => absurd a.isLt (Nat.not_lt_zero _), fun _ k v hv => ?_⟩,
      by simp [Rep.IsOpenType]⟩
    simp [flagVecs] at hv
  | line α =>
    refine ⟨∅, fun t => ⟨fun _ a => absurd a.isLt (Nat.not_lt_zero _), fun _ k v hv => ?_⟩,
      by simp [Rep.IsOpenType]⟩
    have e : torusElt 1 t *ᵥ v = v := by
      funext x
      rw [torusElt_mulVec, chi_one 1 t x (fun c hc => by omega), Units.val_one, one_mul]
    rw [e]
    exact Submodule.subset_span hv
  | @A m a pos p' ih =>
    obtain ⟨J, hJ, _⟩ := ih
    have ha := a.isLt
    have hrk : rk (m + 2) = m / 2 + 1 := by simp only [rk]; omega
    let a' : Fin (rk (m + 2)) := ⟨a, by omega⟩
    have sne : ∀ b, sA m a b ≠ a' := by
      intro b h
      have := congrArg Fin.val h
      simp only [sA, a'] at this
      split_ifs at this <;> omega
    have sinj : Function.Injective (sA m a) := by
      intro b b' h
      have := congrArg Fin.val h
      simp only [sA] at this
      exact Fin.ext (by split_ifs at this <;> omega)
    have ssur : ∀ c, c ≠ a' → ∃ b, sA m a b = c := by
      intro c hc
      have hc' : (c : ℕ) ≠ a := fun h => hc (Fin.ext h)
      have hcl : (c : ℕ) < rk (m + 2) := c.isLt
      rcases lt_or_gt_of_ne hc' with h | h
      · refine ⟨⟨c, by simp only [rk]; omega⟩, Fin.ext ?_⟩
        simp only [sA, ite_eq_left h]
      · refine ⟨⟨c - 1, by simp only [rk]; omega⟩, Fin.ext ?_⟩
        simp only [sA]; rw [ite_eq_right (by omega)]; omega
    have key : ∀ t, Good (torusElt (m + 2) t) (flagVecs (Rep.A a pos p'))
        ↔ Good (torusElt m (t ∘ sA m a)) (flagVecs p') := by
      intro t
      have hk : 1 ≤ (a : ℕ) + 1 := by omega
      have hk' : 2 * ((a : ℕ) + 1) ≤ m + 2 := by omega
      have hc : fidx (m + 2) ((a : ℕ) + 1) pos < m + 2 + 1 := by unfold fidx; split_ifs <;> omega
      have van : ∀ y ∈ (flagVecs p').map (embedA m ((a : ℕ) + 1)), y ⟨_, hc⟩ = 0 := by
        intro y hy
        obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
        refine embedA_fidx m _ hk hk' y' _ ?_
        simp only [fidx]; split_ifs <;> omega
      have hcons := good_insertIdx (torusElt (m + 2) t)
        ((flagVecs p').map (embedA m ((a : ℕ) + 1))) 0 (fvec (m + 2) ((a : ℕ) + 1) pos)
        (chi (m + 2) t ⟨_, hc⟩ : ℂ)
        (by
          funext x
          rw [torusElt_mulVec, Pi.smul_apply, smul_eq_mul]
          by_cases hx : (x : ℕ) = fidx (m + 2) ((a : ℕ) + 1) pos
          · have : x = ⟨_, hc⟩ := Fin.ext hx
            rw [this]
          · have : fvec (m + 2) ((a : ℕ) + 1) pos x = 0 := ite_eq_right hx
            rw [this, mul_zero, mul_zero])
        (LinearMap.proj ⟨_, hc⟩) (by simp [fvec_eq, coord]) (fun y hy => by simpa using van y hy)
        (fun y hy => by
          rw [LinearMap.proj_apply, torusElt_mulVec, van y hy, mul_zero])
      rw [List.insertIdx_zero] at hcons
      have hm := good_map (torusElt (m + 2) t) (torusElt m (t ∘ sA m a))
        (embedAL m ((a : ℕ) + 1)) (embedAL_injective m _)
        (fun v => torus_embedA m a t v) (flagVecs p')
      simp only [flagVecs]
      exact hcons.trans hm
    refine ⟨{c | c = a' ∨ ∃ b ∈ J, sA m a b = c}, fun t => ?_, ?_⟩
    · rw [key, hJ]
      constructor
      · intro h c hc
        simp only [Set.mem_ofPred_eq, not_or] at hc
        obtain ⟨b, rfl⟩ := ssur c hc.1
        exact h b (fun hb => hc.2 ⟨b, hb, rfl⟩)
      · intro h b hb
        refine h (sA m a b) ?_
        rintro (e | ⟨b', hb', e⟩)
        · exact sne b e
        · exact hb (sinj e ▸ hb')
    · simp only [Rep.IsOpenType, iff_false]
      intro h
      have : a' ∈ ({c | c = a' ∨ ∃ b ∈ J, sA m a b = c} : Set _) := Or.inl rfl
      rw [h] at this
      exact this
  | B1 s α σ ε =>
    have hrk : rk (2 * s + 3) = s + 1 := by simp only [rk]; omega
    refine ⟨Set.univ, fun t => ⟨fun _ a h => absurd (Set.mem_univ a) h, fun _ => ?_⟩, ?_⟩
    swap
    · simp only [Rep.IsOpenType, iff_false]
      intro h
      have : (⟨0, by omega⟩ : Fin (rk (2 * s + 3))) ∈ (Set.univ : Set _) := Set.mem_univ _
      rw [h] at this
      exact this
    intro k v hv
    have hv' := List.mem_of_mem_take hv
    have eig : ∃ μ : ℂ, torusElt (2 * s + 3) t *ᵥ v = μ • v := by
      simp only [flagVecs, List.mem_cons, List.mem_ofFn] at hv'
      rcases hv' with rfl | ⟨l, rfl⟩
      · refine ⟨1, ?_⟩
        rw [one_smul]
        funext x
        rw [torusElt_mulVec]
        by_cases h0 : (x : ℕ) = 0
        · rw [chi_one _ t x (fun c hc => by omega), Units.val_one, one_mul]
        by_cases h1 : (x : ℕ) = s + 2
        · rw [chi_one _ t x (fun c hc => by omega), Units.val_one, one_mul]
        have hr : rk (2 * s + 3) + 1 = s + 2 := by omega
        have : (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3)) x = 0 := by
          simp [f0, e0, coord, hr, h0, h1]
        rw [this, mul_zero]
      · have := (σ l).isLt
        have hc : fidx (2 * s + 3) ((σ l : ℕ) + 1) (ε l) < 2 * s + 3 + 1 := by
          unfold fidx; split_ifs <;> omega
        refine ⟨chi (2 * s + 3) t ⟨_, hc⟩, ?_⟩
        funext x
        rw [torusElt_mulVec, Pi.smul_apply, smul_eq_mul]
        by_cases hx : (x : ℕ) = fidx (2 * s + 3) ((σ l : ℕ) + 1) (ε l)
        · have : x = ⟨_, hc⟩ := Fin.ext hx
          rw [this]
        · have : fvec (2 * s + 3) ((σ l : ℕ) + 1) (ε l) x = 0 := ite_eq_right hx
          rw [this, mul_zero, mul_zero]
    obtain ⟨μ, hμ⟩ := eig
    rw [hμ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
  | @B2 m j ins hins pmid ih =>
    obtain ⟨J, hJ, hJe⟩ := ih
    have hrk : rk (m + 2 * (j + 1)) = m / 2 + (j + 1) := by simp only [rk]; omega
    have hj : j < rk (m + 2 * (j + 1)) := by omega
    have sinj : Function.Injective (sB m j) := by
      intro b b' h
      have := congrArg Fin.val h
      simp only [sB] at this
      exact Fin.ext (by omega)
    refine ⟨{c : Fin (rk (m + 2 * (j + 1))) | (c : ℕ) < j ∨ ∃ b ∈ J, sB m j b = c},
      fun t => ?_, ?_⟩
    · rw [good_B2_iff ins hins pmid t hj, hJ]
      constructor
      · rintro ⟨h1, h2⟩ c hc
        simp only [Set.mem_ofPred_eq, not_or] at hc
        rcases eq_or_lt_of_le (not_lt.mp hc.1) with h | h
        · have : c = ⟨j, hj⟩ := Fin.ext h.symm
          rw [this]; exact h1
        · have hcl : (c : ℕ) < rk (m + 2 * (j + 1)) := c.isLt
          obtain ⟨b, rfl⟩ : ∃ b, sB m j b = c := by
            refine ⟨⟨c - (j + 1), by simp only [rk]; omega⟩, Fin.ext ?_⟩
            simp only [sB]; omega
          exact h2 b (fun hb => hc.2 ⟨b, hb, rfl⟩)
      · intro h
        refine ⟨h _ ?_, fun b hb => h (sB m j b) ?_⟩
        · rintro (h' | ⟨b, _, e⟩)
          · exact lt_irrefl _ h'
          · have := congrArg Fin.val e
            simp only [sB] at this
            omega
        · rintro (h' | ⟨b', hb', e⟩)
          · simp only [sB] at h'; omega
          · exact hb (sinj e ▸ hb')
    · simp only [Rep.IsOpenType]
      rw [← hJe]
      constructor
      · intro h
        constructor
        · by_contra hj0
          have : (⟨0, by omega⟩ : Fin (rk (m + 2 * (j + 1)))) ∈
              {c : Fin (rk (m + 2 * (j + 1))) | (c : ℕ) < j ∨ ∃ b ∈ J, sB m j b = c} :=
            Or.inl (Nat.pos_of_ne_zero hj0)
          rw [h] at this
          exact this
        · refine Set.eq_empty_of_forall_notMem fun b hb => ?_
          have : sB m j b ∈ {c : Fin (rk (m + 2 * (j + 1))) | (c : ℕ) < j ∨ ∃ b ∈ J, sB m j b = c} :=
            Or.inr ⟨b, hb, rfl⟩
          rw [h] at this
          exact this
      · rintro ⟨hj0, hJ0⟩
        refine Set.eq_empty_of_forall_notMem fun c hc => ?_
        rcases hc with h | ⟨b, hb, _⟩
        · omega
        · rw [hJ0] at hb; exact hb

lemma cochar_single (n : ℕ) (a : Fin (rk n)) (z : ℂˣ) :
    cochar n (Pi.single a 1) z = torusElt n (Pi.mulSingle a z) := by
  unfold cochar torusElt
  congr 1
  funext x
  have h1 : pair n (Pi.single a 1) x = wt n x a := by
    unfold pair
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h2 : ∏ b, (Pi.mulSingle a z : Fin (rk n) → ℂˣ) b ^ wt n x b = z ^ wt n x a := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h1, h2]

/-- `TCcoords p` is the set `J` of `torus_structure`. -/
lemma torus_main {n : ℕ} (p : Rep n) :
    (∀ t, Stabilizes p (torusElt n t) → ∀ a, a ∉ TCcoords p → t a = 1) ∧
      (TCcoords p = ∅ ↔ p.IsOpenType) := by
  obtain ⟨J, hJ, hJe⟩ := torus_structure p
  have e : TCcoords p = J := by
    ext a
    constructor
    · intro h
      by_contra ha
      have := (hJ _).mp ((stabilizes_iff_good p _).mp (cochar_single n a (-1) ▸ h (-1))) a ha
      rw [Pi.mulSingle_eq_same] at this
      have h' := congrArg Units.val this
      norm_num at h'
    · intro ha z
      rw [cochar_single, stabilizes_iff_good, hJ]
      intro b hb
      have hne : b ≠ a := fun h => hb (by rw [h]; exact ha)
      simp [hne]
  rw [e]
  exact ⟨fun t ht => (hJ t).mp ((stabilizes_iff_good p t).mp ht), hJe⟩

/-- Theorem 8.6 of [MultOne] (i): `T_C = T_L ∩ B_p` is the coordinate subtorus
`T_J`, `J = TCcoords p`: an element of `T_L` stabilizing the flag has `t_a = 1` for `a ∉ J`. -/
theorem torus_coordinate {n : ℕ} (p : Rep n) (t : Fin (rk n) → ℂˣ)
    (ht : Stabilizes p (torusElt n t)) : ∀ a, a ∉ TCcoords p → t a = 1 := by
  exact (torus_main p).1 t ht

/-- Theorem 8.6 of [MultOne] (iii), combinatorial part: `dim T_C = 0` exactly for the
representatives
obtained by case (B2) with `j = 1` at every step. -/
theorem TCcoords_eq_empty_iff {n : ℕ} (p : Rep n) : TCcoords p = ∅ ↔ p.IsOpenType := by
  exact (torus_main p).2

end AutomorphicPeriods.HCMultiplicityOne.RS
