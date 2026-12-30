module

public import AutomorphicPeriods.HCMultiplicityOne.RS.LPCases

/-!
# Theorem 8.10 of [MultOne]: transport along a sub-datum

An isometric embedding `I : V' → V` with left inverse `R = I^†` whose image meets the full flag
of `p` in the full flag of `p'`. The flag of `p` is an interleaving
of the image of the flag of `p'` with vectors orthogonal to the image and killed by `R`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-- `L` is obtained from `L'.map ι` by inserting elements of `J`. -/
inductive Interleave {n m : ℕ} (J : Set (Vec n)) (ι : Vec m → Vec n) :
    List (Vec m) → List (Vec n) → Prop
  | nil : Interleave J ι [] []
  | junk {L' L} (e : Vec n) (he : e ∈ J) (h : Interleave J ι L' L) : Interleave J ι L' (e :: L)
  | emb {L' L} (x : Vec m) (h : Interleave J ι L' L) : Interleave J ι (x :: L') (ι x :: L)

lemma interleave_map {n m : ℕ} (J : Set (Vec n)) (ι : Vec m → Vec n) (L' : List (Vec m)) :
    Interleave J ι L' (L'.map ι) := by
  induction L' with
  | nil => exact Interleave.nil
  | cons x L' ih => exact Interleave.emb x ih

lemma interleave_insertIdx {n m : ℕ} {J : Set (Vec n)} {ι : Vec m → Vec n} {L' : List (Vec m)}
    {L : List (Vec n)} (h : Interleave J ι L' L) (e : Vec n) (he : e ∈ J) (k : ℕ) :
    Interleave J ι L' (L.insertIdx k e) := by
  induction h generalizing k with
  | nil =>
    cases k with
    | zero => exact Interleave.junk e he Interleave.nil
    | succ k => simpa using Interleave.nil
  | junk e' he' h ih =>
    cases k with
    | zero => exact Interleave.junk e he (Interleave.junk e' he' h)
    | succ k => exact Interleave.junk e' he' (ih k)
  | emb x h ih =>
    cases k with
    | zero => exact Interleave.junk e he (Interleave.emb x h)
    | succ k => exact Interleave.emb x (ih k)

lemma interleave_mem {n m : ℕ} {J : Set (Vec n)} {ι : Vec m → Vec n} {L' : List (Vec m)}
    {L : List (Vec n)} (h : Interleave J ι L' L) :
    ∀ v ∈ L, v ∈ J ∨ ∃ x ∈ L', v = ι x := by
  induction h with
  | nil => simp
  | junk e he h ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Or.inl he
    · exact ih v hv
  | emb x h ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
    · rcases ih v hv with h | ⟨y, hy, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

lemma interleave_emb_mem {n m : ℕ} {J : Set (Vec n)} {ι : Vec m → Vec n} {L' : List (Vec m)}
    {L : List (Vec n)} (h : Interleave J ι L' L) : ∀ x ∈ L', ι x ∈ L := by
  induction h with
  | nil => simp
  | junk e he h ih => exact fun x hx => List.mem_cons_of_mem _ (ih x hx)
  | emb x h ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih y hy)

/-- The prefixes of an interleaving. -/
lemma interleave_prefix {n m : ℕ} {J : Set (Vec n)} {ι : Vec m → Vec n} {L' : List (Vec m)}
    {L : List (Vec n)} (h : Interleave J ι L' L) :
    ∀ k ≤ L'.length, ∃ ℓ ≤ L.length, (k = 0 → ℓ = 0) ∧ (k < L'.length → ℓ < L.length) ∧
      (∀ x ∈ L'.take k, ι x ∈ L.take ℓ) ∧
      (∀ v ∈ L.take ℓ, v ∈ J ∨ ∃ x ∈ L'.take k, v = ι x) ∧
      (1 ≤ k → 1 ≤ ℓ ∧ ∀ v ∈ L.take (ℓ - 1), v ∈ J ∨ ∃ x ∈ L'.take (k - 1), v = ι x) := by
  induction h with
  | nil =>
    intro k hk
    refine ⟨0, le_rfl, fun _ => rfl, fun h => by simp at h, by simp, by simp, fun h => ?_⟩
    simp at hk; omega
  | @junk L' L e he h ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨0, Nat.zero_le _, fun _ => rfl, fun _ => by simp, by simp, by simp, by omega⟩
    obtain ⟨ℓ, hℓ, h0, hs, h1, h2, h3⟩ := ih k hk
    obtain ⟨hℓ1, h3⟩ := h3 hk0
    refine ⟨ℓ + 1, by simp; omega, fun h => by omega, fun h' => by simp; exact hs h', ?_, ?_,
      fun _ => ⟨by omega, ?_⟩⟩
    · intro x hx
      rw [List.take_succ_cons]
      exact List.mem_cons_of_mem _ (h1 x hx)
    · intro v hv
      rw [List.take_succ_cons] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl he
      · exact h2 v hv
    · intro v hv
      obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
      simp only [Nat.add_sub_cancel, List.take_succ_cons] at hv h3
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl he
      · exact h3 v hv
  | @emb L' L x h ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨0, Nat.zero_le _, fun _ => rfl, fun _ => by simp, by simp, by simp, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.length_cons] at hk
    obtain ⟨ℓ, hℓ, h0, hs, h1, h2, h3⟩ := ih k' (by omega)
    refine ⟨ℓ + 1, by simp; omega, fun h => by omega, fun h' => by simp at h' ⊢; exact hs h',
      ?_, ?_, fun _ => ⟨by omega, ?_⟩⟩
    · intro y hy
      rw [List.take_succ_cons] at hy ⊢
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h1 y hy)
    · intro v hv
      rw [List.take_succ_cons] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inr ⟨x, by simp, rfl⟩
      · rcases h2 v hv with h | ⟨y, hy, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨y, by rw [List.take_succ_cons]; exact List.mem_cons_of_mem _ hy, rfl⟩
    · intro v hv
      simp only [Nat.add_sub_cancel] at hv ⊢
      rcases Nat.eq_zero_or_pos k' with rfl | hk'
      · rw [h0 rfl] at hv; simp at hv
      obtain ⟨hℓ1, h3⟩ := h3 hk'
      obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
      obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
      rw [List.take_succ_cons] at hv
      rw [List.take_succ_cons]
      simp only [Nat.add_sub_cancel] at h3
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
      · rcases h3 v hv with h | ⟨y, hy, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

/-! #### Span and orthogonal along the embedding -/

section Transport

variable {n m : ℕ} (I : Matrix (Fin (n + 1)) (Fin (m + 1)) ℂ) (R : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ)

lemma span_fwd (T : List (Vec n)) (T' : List (Vec m)) (h1 : ∀ x ∈ T', I *ᵥ x ∈ T) (u : Vec m)
    (hu : u ∈ Submodule.span ℂ {x | x ∈ T'}) : I *ᵥ u ∈ Submodule.span ℂ {v | v ∈ T} := by
  have : (Submodule.span ℂ {x | x ∈ T'}).map (Matrix.mulVecLin I) ≤ Submodule.span ℂ {v | v ∈ T} := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span (h1 x hx)
  exact this ⟨u, hu, rfl⟩

lemma span_bwd (hRI : R * I = 1) (J : Set (Vec n)) (hJ : ∀ e ∈ J, R *ᵥ e = 0)
    (T : List (Vec n)) (T' : List (Vec m)) (h2 : ∀ v ∈ T, v ∈ J ∨ ∃ x ∈ T', v = I *ᵥ x) (u : Vec m)
    (hu : I *ᵥ u ∈ Submodule.span ℂ {v | v ∈ T}) : u ∈ Submodule.span ℂ {x | x ∈ T'} := by
  have : (Submodule.span ℂ {v | v ∈ T}).map (Matrix.mulVecLin R) ≤ Submodule.span ℂ {x | x ∈ T'} := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rcases h2 v hv with h | ⟨x, hx, rfl⟩
    · simp only [Matrix.mulVecLin_apply, hJ v h, SetLike.mem_coe]
      exact Submodule.zero_mem _
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hRI, Matrix.one_mulVec]
      exact Submodule.subset_span hx
  have h := this ⟨_, hu, rfl⟩
  simpa [Matrix.mulVec_mulVec, hRI] using h

variable (hadj : ∀ a v, form n (I *ᵥ a) v = form m a (R *ᵥ v)) (hRI : R * I = 1)
include hadj hRI

lemma form_I_I (a b : Vec m) : form n (I *ᵥ a) (I *ᵥ b) = form m a b := by
  rw [hadj, Matrix.mulVec_mulVec, hRI, Matrix.one_mulVec]

omit hRI in
lemma form_R (a : Vec m) (v : Vec n) : form m (R *ᵥ v) a = form n v (I *ᵥ a) := by
  rw [form_comm, ← hadj, form_comm]

lemma orth_fwd (J : Set (Vec n)) (hJ : ∀ e ∈ J, ∀ u, form n e (I *ᵥ u) = 0)
    (T : List (Vec n)) (T' : List (Vec m)) (h2 : ∀ v ∈ T, v ∈ J ∨ ∃ x ∈ T', v = I *ᵥ x) (u : Vec m)
    (hu : u ∈ orth m (Submodule.span ℂ {x | x ∈ T'})) :
    I *ᵥ u ∈ orth n (Submodule.span ℂ {v | v ∈ T}) := by
  rw [mem_orth_span] at hu ⊢
  intro v hv
  rcases h2 v hv with h | ⟨x, hx, rfl⟩
  · exact hJ v h u
  · rw [form_I_I I R hadj hRI]; exact hu x hx

lemma orth_bwd (T : List (Vec n)) (T' : List (Vec m)) (h1 : ∀ x ∈ T', I *ᵥ x ∈ T) (u : Vec m)
    (hu : I *ᵥ u ∈ orth n (Submodule.span ℂ {v | v ∈ T})) :
    u ∈ orth m (Submodule.span ℂ {x | x ∈ T'}) := by
  rw [mem_orth_span] at hu ⊢
  intro x hx
  rw [← form_I_I I R hadj hRI]
  exact hu _ (h1 x hx)

/-- The flag of `p'` is the trace of the flag of `p` on the image of `I`. -/
lemma flag_transport (p : Rep n) (p' : Rep m) (J : Set (Vec n))
    (hJR : ∀ e ∈ J, R *ᵥ e = 0) (hJf : ∀ e ∈ J, ∀ u, form n e (I *ᵥ u) = 0)
    (hI : Interleave J (fun x => I *ᵥ x) (flagVecs p') (flagVecs p)) (hpar : n % 2 = m % 2) :
    (∀ k ≤ m + 1, ∃ ℓ ≤ n + 1, (∀ u ∈ fullFlag p' k, I *ᵥ u ∈ fullFlag p ℓ) ∧
      (∀ u, I *ᵥ u ∈ fullFlag p ℓ → u ∈ fullFlag p' k)) ∧
    (∀ k, 1 ≤ k → k ≤ m + 1 → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ n + 1 ∧
      (∀ u ∈ fullFlag p' k, I *ᵥ u ∈ fullFlag p ℓ) ∧
      (∀ u, I *ᵥ u ∈ fullFlag p (ℓ - 1) → u ∈ fullFlag p' (k - 1))) := by
  set L := flagVecs p
  set L' := flagVecs p'
  have hL : L.length = dd n := flagVecs_length p
  have hL' : L'.length = dd m := flagVecs_length p'
  have pre := interleave_prefix hI
  rw [hL, hL'] at pre
  have spanFF : ∀ k ≤ dd n, fullFlag p k = Submodule.span ℂ {v | v ∈ L.take k} := by
    intro k hk; unfold fullFlag; rw [ite_eq_left hk]
  have spanFF' : ∀ k ≤ dd m, fullFlag p' k = Submodule.span ℂ {v | v ∈ L'.take k} := by
    intro k hk; unfold fullFlag; rw [ite_eq_left hk]
  have orthFF : ∀ k, dd n < k → k ≤ n + 1 →
      fullFlag p k = orth n (Submodule.span ℂ {v | v ∈ L.take (n + 1 - k)}) := by
    intro k hk _; unfold fullFlag; rw [ite_eq_right (by omega)]
  have orthFF' : ∀ k, dd m < k → fullFlag p' k = orth m (Submodule.span ℂ {v | v ∈ L'.take (m + 1 - k)}) := by
    intro k hk; unfold fullFlag; rw [ite_eq_right (by omega)]
  have takeL : L.take (dd n) = L := List.take_of_length_le (by omega)
  have takeL' : L'.take (dd m) = L' := List.take_of_length_le (by omega)
  have hall2 := interleave_mem hI
  have hall1 := interleave_emb_mem hI
  have hdn : dd n = (n + 1) / 2 := rfl
  have hdm : dd m = (m + 1) / 2 := rfl
  constructor
  · intro k hk
    by_cases hkd : k ≤ dd m
    · obtain ⟨ℓ, hℓ, -, -, h1, h2, -⟩ := pre k hkd
      refine ⟨ℓ, by omega, fun u hu => ?_, fun u hu => ?_⟩
      · rw [spanFF ℓ hℓ]; rw [spanFF' k hkd] at hu
        exact span_fwd I _ _ h1 u hu
      · rw [spanFF ℓ hℓ] at hu; rw [spanFF' k hkd]
        exact span_bwd I R hRI J hJR _ _ h2 u hu
    · obtain ⟨i, hi, -, hs, h1, h2, -⟩ := pre (m + 1 - k) (by omega)
      have hi' : i < n + 1 - dd n := by
        rcases Nat.even_or_odd n with ⟨c, hc⟩ | ⟨c, hc⟩
        · omega
        · have := hs (by omega); omega
      refine ⟨n + 1 - i, by omega, fun u hu => ?_, fun u hu => ?_⟩
      · rw [orthFF _ (by omega) (by omega), show n + 1 - (n + 1 - i) = i by omega]
        rw [orthFF' k (by omega)] at hu
        exact orth_fwd I R hadj hRI J hJf _ _ h2 u hu
      · rw [orthFF _ (by omega) (by omega), show n + 1 - (n + 1 - i) = i by omega] at hu
        rw [orthFF' k (by omega)]
        exact orth_bwd I R hadj hRI _ _ h1 u hu
  · intro k hk1 hk
    by_cases hkd : k ≤ dd m
    · obtain ⟨ℓ, hℓ, -, -, h1, -, h3⟩ := pre k hkd
      obtain ⟨hℓ1, h3⟩ := h3 hk1
      refine ⟨ℓ, hℓ1, by omega, fun u hu => ?_, fun u hu => ?_⟩
      · rw [spanFF ℓ hℓ]; rw [spanFF' k hkd] at hu
        exact span_fwd I _ _ h1 u hu
      · rw [spanFF (ℓ - 1) (by omega)] at hu; rw [spanFF' (k - 1) (by omega)]
        exact span_bwd I R hRI J hJR _ _ h3 u hu
    by_cases hk2 : k = dd m + 1
    · subst hk2
      rcases Nat.even_or_odd n with ⟨c, hc⟩ | ⟨c, hc⟩
      · -- `n`, `m` even
        refine ⟨dd n + 1, by omega, by omega, fun u hu => ?_, fun u hu => ?_⟩
        · rw [orthFF _ (by omega) (by omega), show n + 1 - (dd n + 1) = dd n by omega, takeL]
          rw [orthFF' _ (by omega), show m + 1 - (dd m + 1) = dd m by omega, takeL'] at hu
          exact orth_fwd I R hadj hRI J hJf _ _ hall2 u hu
        · rw [Nat.add_sub_cancel, spanFF _ le_rfl, takeL] at hu
          rw [Nat.add_sub_cancel, spanFF' _ le_rfl, takeL']
          exact span_bwd I R hRI J hJR _ _ hall2 u hu
      · -- `n`, `m` odd
        have hm1 : 1 ≤ dd m := by omega
        obtain ⟨i, hi, -, -, h1, -, h3⟩ := pre (dd m) le_rfl
        obtain ⟨hi1, h3⟩ := h3 hm1
        refine ⟨n + 2 - i, by omega, by omega, fun u hu => ?_, fun u hu => ?_⟩
        · rw [orthFF _ (by omega) (by omega), show n + 1 - (n + 2 - i) = i - 1 by omega]
          rw [orthFF' _ (by omega), show m + 1 - (dd m + 1) = dd m - 1 by omega] at hu
          exact orth_fwd I R hadj hRI J hJf _ _ h3 u hu
        · rw [Nat.add_sub_cancel, spanFF' _ le_rfl]
          rcases eq_or_lt_of_le hi with hie | hie
          · rw [show n + 2 - i - 1 = dd n by omega, spanFF _ le_rfl, takeL] at hu
            rw [takeL']
            exact span_bwd I R hRI J hJR _ _ hall2 u hu
          · rw [orthFF _ (by omega) (by omega), show n + 1 - (n + 2 - i - 1) = i by omega] at hu
            have := orth_bwd I R hadj hRI _ _ h1 u hu
            rw [takeL', orth_span_flag p' (by omega)] at this
            rw [takeL']
            exact this
    · obtain ⟨i, hi, -, hs, -, -, h3⟩ := pre (m + 2 - k) (by omega)
      obtain ⟨hi1, h3⟩ := h3 (by omega)
      obtain ⟨i₁, hi₁, -, hs₁, h1₁, -, h3₁⟩ := pre (m + 2 - k) (by omega)
      obtain ⟨hi₁1, h3₁⟩ := h3₁ (by omega)
      have hi' : i₁ < n + 1 - dd n := by
        rcases Nat.even_or_odd n with ⟨c, hc⟩ | ⟨c, hc⟩
        · omega
        · have := hs₁ (by omega); omega
      refine ⟨n + 2 - i₁, by omega, by omega, fun u hu => ?_, fun u hu => ?_⟩
      · rw [orthFF _ (by omega) (by omega), show n + 1 - (n + 2 - i₁) = i₁ - 1 by omega]
        rw [orthFF' _ (by omega), show m + 1 - k = m + 2 - k - 1 by omega] at hu
        exact orth_fwd I R hadj hRI J hJf _ _ h3₁ u hu
      · rw [orthFF _ (by omega) (by omega), show n + 1 - (n + 2 - i₁ - 1) = i₁ by omega] at hu
        rw [orthFF' _ (by omega), show m + 1 - (k - 1) = m + 2 - k by omega]
        exact orth_bwd I R hadj hRI _ _ h1₁ u hu

end Transport

/-! #### Matrix transfer -/

lemma mat_ext_mulVec {n m : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (m + 1)) ℂ)
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma form_adj (n : ℕ) (X : Mat n) (u v : Vec n) :
    form n (X *ᵥ u) v = form n u (adj n X *ᵥ v) := by
  rw [form_eq, form_eq]
  simp only [Matrix.mulVec, dotProduct, adj_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sig_sig]
  exact Fintype.sum_bijective (sig n) (Function.Involutive.bijective (sig_sig n)) _ _
    (fun x => by rw [sig_sig]; ring)

section MatTransfer

variable {n m : ℕ} (I : Matrix (Fin (n + 1)) (Fin (m + 1)) ℂ) (R : Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ)
  (hadj : ∀ a v, form n (I *ᵥ a) v = form m a (R *ᵥ v)) (hRI : R * I = 1)

lemma form_sub_right (n : ℕ) (u a b : Vec n) : form n u (a - b) = form n u a - form n u b := by
  rw [sub_eq_add_neg, form_add_right, ← neg_one_smul ℂ b, form_smul_right]; ring

include hadj hRI in
lemma adj_transfer (Y : Mat n) (hY : Y * I = I * (R * Y * I)) (ε : ℂ) (h : adj n Y = ε • Y) :
    adj m (R * Y * I) = ε • (R * Y * I) := by
  set Y' := R * Y * I
  have hYv : ∀ u, Y *ᵥ (I *ᵥ u) = I *ᵥ (Y' *ᵥ u) := by
    intro u; rw [Matrix.mulVec_mulVec, hY, ← Matrix.mulVec_mulVec]
  refine mat_ext_mulVec _ _ fun v => sub_eq_zero.mp (form_eq_zero_left _ fun u => ?_)
  have e1 : form m u (adj m Y' *ᵥ v) = ε * form m u (Y' *ᵥ v) := by
    rw [← form_adj, ← form_I_I I R hadj hRI, ← hYv, form_adj, h, Matrix.smul_mulVec,
      form_smul_right, hYv, form_I_I I R hadj hRI]
  rw [form_sub_right, e1, Matrix.smul_mulVec, form_smul_right, sub_self]

lemma up_transfer (p : Rep n) (p' : Rep m)
    (F2 : ∀ k, 1 ≤ k → k ≤ m + 1 → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ n + 1 ∧
      (∀ u ∈ fullFlag p' k, I *ᵥ u ∈ fullFlag p ℓ) ∧
      (∀ u, I *ᵥ u ∈ fullFlag p (ℓ - 1) → u ∈ fullFlag p' (k - 1)))
    (Y : Mat n) (Y' : Mat m) (hY : ∀ u, Y *ᵥ (I *ᵥ u) = I *ᵥ (Y' *ᵥ u)) (h : Y ∈ up p) :
    Y' ∈ up p' := by
  intro k hk1 hk v hv
  obtain ⟨ℓ, hℓ1, hℓ, hf, hb⟩ := F2 k hk1 hk
  refine hb _ ?_
  rw [← hY]
  exact h ℓ hℓ1 hℓ _ (hf v hv)

lemma bp_transfer (p : Rep n) (p' : Rep m)
    (F1 : ∀ k ≤ m + 1, ∃ ℓ ≤ n + 1, (∀ u ∈ fullFlag p' k, I *ᵥ u ∈ fullFlag p ℓ) ∧
      (∀ u, I *ᵥ u ∈ fullFlag p ℓ → u ∈ fullFlag p' k))
    (Y : Mat n) (Y' : Mat m) (hY : ∀ u, Y *ᵥ (I *ᵥ u) = I *ᵥ (Y' *ᵥ u)) (h : Y ∈ bp p) :
    Y' ∈ bp p' := by
  intro k hk v hv
  obtain ⟨ℓ, hℓ, hf, hb⟩ := F1 k hk
  refine hb _ ?_
  rw [← hY]
  exact h ℓ hℓ _ (hf v hv)

lemma trOrth_transfer (Y : Mat n) (S : Set (Mat n))
    (S' : Set (Mat m)) (hS : ∀ W ∈ S', I * W * R ∈ S) (h : Y ∈ trOrth n S) :
    R * Y * I ∈ trOrth m S' := by
  intro W hW
  have e : Matrix.trace (R * Y * I * W) = Matrix.trace (Y * (I * W * R)) := by
    rw [show R * Y * I * W = R * (Y * I * W) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact h _ (hS W hW)

include hadj in
lemma adj_embed (W : Mat m) (ε : ℂ) (h : adj m W = ε • W) : adj n (I * W * R) = ε • (I * W * R) := by
  have hv : ∀ v, (I * W * R) *ᵥ v = I *ᵥ (W *ᵥ (R *ᵥ v)) := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine mat_ext_mulVec _ _ fun v => sub_eq_zero.mp (form_eq_zero_left _ fun u => ?_)
  have e1 : form n u (adj n (I * W * R) *ᵥ v) = ε * form n u ((I * W * R) *ᵥ v) := by
    rw [← form_adj, hv, hadj, form_adj, h, Matrix.smul_mulVec, form_smul_right,
      form_R I R hadj, hv]
  rw [form_sub_right, e1, Matrix.smul_mulVec, form_smul_right, sub_self]

/-- Entries of `I * Y' * R` come from entries of `Y'`. -/
lemma entry_IYR (Y' : Mat m) (x y : Fin (n + 1)) (h : (I * Y' * R) x y ≠ 0) :
    ∃ q q', I x q ≠ 0 ∧ Y' q q' ≠ 0 ∧ R q' y ≠ 0 := by
  simp only [Matrix.mul_apply] at h
  obtain ⟨q', -, hq'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hq')
  exact ⟨q, q', left_ne_zero_of_mul hq, right_ne_zero_of_mul hq, right_ne_zero_of_mul hq'⟩

end MatTransfer

end AutomorphicPeriods.HCMultiplicityOne.RS
