module

public import AutomorphicPeriods.HCMultiplicityOne.RS.Datum

/-!
# Proofs for the RS encoding: `flagVecs_length`, `flagVecs_isotropic`, `flagVecs_linearIndependent`,
`card_rep_two`, `card_rep_three`, `card_rep_four`
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-- Iterated insertion is a permutation of "inserted vectors, then the old list", provided every
insertion position is in range. -/
lemma foldr_insert_perm {α : Type*} {j : ℕ} (pos : Fin j → ℕ) (x : Fin j → α) (L : List α)
    (h : ∀ a : Fin j, pos a ≤ L.length + (j - 1 - (a : ℕ))) :
    ((List.finRange j).foldr (fun a L => L.insertIdx (pos a) (x a)) L).Perm
      ((List.finRange j).map x ++ L) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map, List.map_cons, List.map_map]
    have ih' := ih (fun a => pos a.succ) (fun a => x a.succ) (by
      intro a
      have := h a.succ
      simp only [Fin.val_succ] at this
      omega)
    have hlen := ih'.length_eq
    simp only [List.length_append, List.length_map, List.length_finRange] at hlen
    refine (List.perm_insertIdx _ _ ?_).trans (List.Perm.cons _ ih')
    have h0 := h 0
    simp only [Fin.val_zero] at h0
    omega

lemma flagVecs_B2_perm {m j : ℕ} (ins : Fin j → ℕ × Bool)
    (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2)
    (pmid : Rep m) (hlen : (flagVecs pmid).length = dd m) :
    (flagVecs (Rep.B2 j ins hins pmid)).Perm
      (wvec (m + 2 * (j + 1)) (j + 1) ::
        ((List.finRange j).map
            (fun a : Fin j => fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2)
          ++ (flagVecs pmid).map (embedB2 m (j + 1)))) := by
  simp only [flagVecs]
  refine List.Perm.cons _ (foldr_insert_perm (fun a => (ins a).1 - 1) _ _ ?_)
  intro a
  have := hins a
  have ha := a.isLt
  simp only [List.length_map, hlen, dd]
  omega

/-- The flag of a representative has `d = ⌊(n+1)/2⌋` vectors. -/
theorem flagVecs_length {n : ℕ} (p : Rep n) : (flagVecs p).length = dd n := by
  induction p with
  | pt => rfl
  | line α => rfl
  | A a pos p' ih =>
    simp only [flagVecs, List.length_cons, List.length_map, ih, dd]
    omega
  | B1 s α σ ε =>
    simp only [flagVecs, List.length_cons, List.length_ofFn, dd]
    omega
  | B2 j ins hins pmid ih =>
    rw [(flagVecs_B2_perm ins hins pmid ih).length_eq]
    simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange, ih, dd]
    omega

/-- The index involution of the Gram matrix: `0 ↦ 0`, `i ↦ n+1-i`. -/
def sig (n : ℕ) (x : Fin (n + 1)) : Fin (n + 1) :=
  ⟨if (x : ℕ) = 0 then 0 else n + 1 - (x : ℕ), by split_ifs <;> omega⟩

lemma gram_eq (n : ℕ) (x y : Fin (n + 1)) : gram n x y = if y = sig n x then 1 else 0 := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [gram, sig, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma form_eq (n : ℕ) (u v : Vec n) : form n u v = ∑ x, u x * v (sig n x) := by
  have h : gram n *ᵥ v = fun x => v (sig n x) := by
    funext x
    simp [Matrix.mulVec, dotProduct, gram_eq]
  unfold form
  rw [h]
  rfl

lemma sig_sig (n : ℕ) (x : Fin (n + 1)) : sig n (sig n x) = x := by
  have hx := x.isLt
  ext
  simp only [sig]
  split_ifs <;> omega

lemma form_comm (n : ℕ) (u v : Vec n) : form n u v = form n v u := by
  rw [form_eq, form_eq]
  exact Fintype.sum_bijective (sig n)
    (Function.Involutive.bijective (sig_sig n)) _ _ (fun x => by rw [sig_sig, mul_comm])

lemma form_add_left (n : ℕ) (u u' v : Vec n) : form n (u + u') v = form n u v + form n u' v := by
  simp only [form, add_dotProduct]

lemma form_smul_left (n : ℕ) (c : ℂ) (u v : Vec n) : form n (c • u) v = c * form n u v := by
  simp only [form, smul_dotProduct, smul_eq_mul]

lemma form_sum_left (n : ℕ) {ι : Type*} (s : Finset ι) (u : ι → Vec n) (v : Vec n) :
    form n (∑ i ∈ s, u i) v = ∑ i ∈ s, form n (u i) v := by
  simp only [form, sum_dotProduct]

lemma form_coord (n i : ℕ) (hi : i < n + 1) (v : Vec n) :
    form n (coord n i) v = v (sig n ⟨i, hi⟩) := by
  rw [form_eq, Finset.sum_eq_single ⟨i, hi⟩]
  · simp [coord]
  · intro b _ hb
    have : (b : ℕ) ≠ i := fun h => hb (Fin.ext h)
    simp [coord, this]
  · simp

/-- The coordinate index of `f_{±k}`. -/
def fidx (n k : ℕ) (pos : Bool) : ℕ := if pos then k else n + 1 - k

lemma fvec_eq (n k : ℕ) (pos : Bool) : fvec n k pos = coord n (fidx n k pos) := rfl

/-! #### The embedding of case (A) -/

lemma skipA_lt (m k q : ℕ) (hq : q < m + 1) : skipA m k q < m + 3 := by
  unfold skipA; split_ifs <;> omega

lemma skipA_inj (m k q q' : ℕ) (h : skipA m k q = skipA m k q') : q = q' := by
  unfold skipA at h; split_ifs at h <;> omega

lemma embedA_skip (m k : ℕ) (v : Vec m) (q : Fin (m + 1)) :
    embedA m k v ⟨skipA m k q, skipA_lt m k q q.isLt⟩ = v q := by
  unfold embedA
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right]
    intro h
    exact hb (Fin.ext (skipA_inj m k q b h).symm)
  · simp

lemma embedA_eq_zero (m k : ℕ) (v : Vec m) (x : Fin (m + 3))
    (hx : ∀ q, q < m + 1 → (x : ℕ) ≠ skipA m k q) : embedA m k v x = 0 := by
  unfold embedA
  exact Finset.sum_eq_zero fun q _ => ite_eq_right (hx q q.isLt)

lemma embedA_fidx (m k : ℕ) (hk : 1 ≤ k) (hk' : 2 * k ≤ m + 2) (v : Vec m) (x : Fin (m + 3))
    (hx : (x : ℕ) = k ∨ (x : ℕ) = m + 3 - k) : embedA m k v x = 0 := by
  refine embedA_eq_zero m k v x fun q hq => ?_
  unfold skipA; split_ifs <;> omega

lemma embedA_expand (m k : ℕ) (u : Vec m) :
    embedA m k u = ∑ q : Fin (m + 1), u q • coord (m + 2) (skipA m k q) := by
  funext x
  simp only [embedA, Finset.sum_apply, Pi.smul_apply, coord, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

lemma sig_skipA (m k q : ℕ) (hk' : 2 * k ≤ m + 2) (hq : q < m + 1) :
    sig (m + 2) ⟨skipA m k q, skipA_lt m k q hq⟩ =
      ⟨skipA m k (sig m ⟨q, hq⟩), skipA_lt m k _ (sig m ⟨q, hq⟩).isLt⟩ := by
  have e2 : ((sig m ⟨q, hq⟩ : Fin (m + 1)) : ℕ) = if q = 0 then 0 else m + 1 - q := rfl
  ext
  show _ = skipA m k ((sig m ⟨q, hq⟩ : Fin (m + 1)) : ℕ)
  rw [e2]
  obtain ⟨c, hc⟩ : ∃ c, c + q = m + 1 := ⟨m + 1 - q, by omega⟩
  have e : m + 1 - q = c := by omega
  by_cases h0 : q = 0
  · subst h0; simp [sig, skipA]
  rw [ite_eq_right h0, e]
  have s1 : q < k → skipA m k q = q := fun h => by
    unfold skipA; rw [ite_eq_right h0, ite_eq_left h]
  have s2 : k ≤ q → q ≤ m + 1 - k → skipA m k q = q + 1 := fun h h' => by
    unfold skipA; rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_left h']
  have s3 : m + 1 - k < q → skipA m k q = q + 2 := fun h => by
    unfold skipA; rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega)]
  have c0 : c ≠ 0 := by omega
  have t1 : c < k → skipA m k c = c := fun h => by
    unfold skipA; rw [ite_eq_right c0, ite_eq_left h]
  have t2 : k ≤ c → c ≤ m + 1 - k → skipA m k c = c + 1 := fun h h' => by
    unfold skipA; rw [ite_eq_right c0, ite_eq_right (by omega), ite_eq_left h']
  have t3 : m + 1 - k < c → skipA m k c = c + 2 := fun h => by
    unfold skipA; rw [ite_eq_right c0, ite_eq_right (by omega), ite_eq_right (by omega)]
  show (if skipA m k q = 0 then 0 else m + 2 + 1 - skipA m k q) = skipA m k c
  rcases lt_or_ge q k with h | h
  · rw [s1 h, t3 (by omega), ite_eq_right h0]; omega
  rcases le_or_gt q (m + 1 - k) with h' | h'
  · rw [s2 h h', t2 (by omega) (by omega), ite_eq_right (by omega)]; omega
  · rw [s3 h', t1 (by omega), ite_eq_right (by omega)]; omega

lemma form_embedA (m k : ℕ) (hk' : 2 * k ≤ m + 2) (u v : Vec m) :
    form (m + 2) (embedA m k u) (embedA m k v) = form m u v := by
  rw [embedA_expand m k u, form_sum_left, form_eq m]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [form_smul_left, form_coord _ _ (skipA_lt m k q q.isLt), sig_skipA m k q hk' q.isLt,
    embedA_skip m k]

lemma form_fvec_embedA (m k : ℕ) (hk : 1 ≤ k) (hk' : 2 * k ≤ m + 2) (pos : Bool) (v : Vec m) :
    form (m + 2) (fvec (m + 2) k pos) (embedA m k v) = 0 := by
  have h : fidx (m + 2) k pos < m + 2 + 1 := by unfold fidx; split_ifs <;> omega
  rw [fvec_eq, form_coord _ _ h]
  refine embedA_fidx m k hk hk' v _ ?_
  simp only [sig, fidx]
  split_ifs <;> omega

/-! #### The embedding of case (B2) -/

/-- The image of the `q`-th coordinate vector under `embedB2`. -/
def cB (m jj q : ℕ) : Vec (m + 2 * jj) :=
  if q = 0 then coord (m + 2 * jj) 0 - coord (m + 2 * jj) jj else coord (m + 2 * jj) (jj + q)

lemma embedB2_expand (m jj : ℕ) (u : Vec m) :
    embedB2 m jj u = ∑ q : Fin (m + 1), u q • cB m jj q := by
  funext x
  simp only [embedB2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ (fun q : Fin (m+1) => u q * cB m jj q x), Fin.sum_univ_succ]
  simp [cB, coord, mul_sub]

lemma embedB2_zero (m jj : ℕ) (hj : 1 ≤ jj) (v : Vec m) (x : Fin (m + 2 * jj + 1))
    (hx : (x : ℕ) = 0) : embedB2 m jj v x = v 0 := by
  have h1 : ¬ (0 = jj) := by omega
  have h2 : ∑ q : Fin (m + 1), (if (q : ℕ) ≠ 0 ∧ (x : ℕ) = jj + q then v q else 0) = 0 :=
    Finset.sum_eq_zero fun q _ => ite_eq_right (by omega)
  simp only [embedB2, h2]
  simp [hx, h1]

lemma embedB2_jj (m jj : ℕ) (hj : 1 ≤ jj) (v : Vec m) (x : Fin (m + 2 * jj + 1))
    (hx : (x : ℕ) = jj) : embedB2 m jj v x = -v 0 := by
  have h1 : ¬ (jj = 0) := by omega
  have h2 : ∑ q : Fin (m + 1), (if (q : ℕ) ≠ 0 ∧ (x : ℕ) = jj + q then v q else 0) = 0 :=
    Finset.sum_eq_zero fun q _ => ite_eq_right (by omega)
  simp only [embedB2, h2]
  simp [hx, h1]

lemma embedB2_shift (m jj : ℕ) (hj : 1 ≤ jj) (v : Vec m) (x : Fin (m + 2 * jj + 1))
    (q : Fin (m + 1)) (hq : (q : ℕ) ≠ 0) (hx : (x : ℕ) = jj + q) : embedB2 m jj v x = v q := by
  have h1 : ¬ ((x : ℕ) = 0) := by omega
  have h3 : ¬ ((x : ℕ) = jj) := by omega
  have h2 : ∑ q' : Fin (m + 1), (if (q' : ℕ) ≠ 0 ∧ (x : ℕ) = jj + q' then v q' else 0) = v q := by
    rw [Finset.sum_eq_single q]
    · rw [ite_eq_left ⟨hq, hx⟩]
    · intro b _ hb
      refine ite_eq_right fun h => hb (Fin.ext (by omega))
    · simp
  simp only [embedB2, h2, ite_eq_right h1, ite_eq_right h3]
  ring

lemma embedB2_out (m jj : ℕ) (v : Vec m) (x : Fin (m + 2 * jj + 1))
    (h0 : (x : ℕ) ≠ 0) (h1 : (x : ℕ) < jj ∨ jj + m < (x : ℕ)) : embedB2 m jj v x = 0 := by
  have h3 : ¬ ((x : ℕ) = jj) := by omega
  have h2 : ∑ q : Fin (m + 1), (if (q : ℕ) ≠ 0 ∧ (x : ℕ) = jj + q then v q else 0) = 0 :=
    Finset.sum_eq_zero fun q _ => ite_eq_right (by have := q.isLt; omega)
  simp only [embedB2, h2, ite_eq_right h0, ite_eq_right h3]
  ring

lemma form_embedB2 (m jj : ℕ) (hj : 1 ≤ jj) (u v : Vec m) :
    form (m + 2 * jj) (embedB2 m jj u) (embedB2 m jj v) = form m u v := by
  rw [embedB2_expand m jj u, form_sum_left, form_eq m]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [form_smul_left]
  congr 1
  have hq := q.isLt
  unfold cB
  split_ifs with h
  · have e : q = 0 := Fin.ext h
    subst e
    have hs : sig m (0 : Fin (m + 1)) = 0 := by ext; simp [sig]
    have key : form (m + 2 * jj) (coord (m + 2 * jj) 0 - coord (m + 2 * jj) jj) (embedB2 m jj v)
        = form (m + 2 * jj) (coord (m + 2 * jj) 0) (embedB2 m jj v)
          - form (m + 2 * jj) (coord (m + 2 * jj) jj) (embedB2 m jj v) := by
      simp only [form, sub_dotProduct]
    rw [key, form_coord _ _ (by omega : 0 < m + 2 * jj + 1),
      form_coord _ _ (by omega : jj < m + 2 * jj + 1), hs,
      embedB2_zero m jj hj v _ (by simp [sig]),
      embedB2_out m jj v _ (by simp only [sig]; split_ifs <;> omega)
        (by simp only [sig]; split_ifs <;> omega), sub_zero]
  · rw [form_coord _ _ (by omega : jj + (q : ℕ) < m + 2 * jj + 1)]
    refine embedB2_shift m jj hj v _ (sig m q) ?_ ?_
    · simp only [sig, h, ite_false]; omega
    · have : ¬ (jj + (q : ℕ) = 0) := by omega
      simp only [sig, h, this, ite_false]; omega

lemma wvec_form (n j : ℕ) (hj : j < n + 1) (hj' : n + 1 - j < n + 1) (v : Vec n) :
    form n (wvec n j) v = (-(1 / 2 : ℂ)) * v (sig n ⟨j, hj⟩) + v (sig n ⟨0, by omega⟩)
      + v (sig n ⟨n + 1 - j, hj'⟩) := by
  have e : wvec n j = (-(1 / 2 : ℂ)) • coord n j + coord n 0 + coord n (n + 1 - j) := rfl
  rw [e, form_add_left, form_add_left, form_smul_left, form_coord n j hj,
    form_coord n 0 (by omega), form_coord n _ hj']

lemma form_wvec_wvec (m jj : ℕ) (hj : 1 ≤ jj) :
    form (m + 2 * jj) (wvec (m + 2 * jj) jj) (wvec (m + 2 * jj) jj) = 0 := by
  rw [wvec_form _ _ (by omega) (by omega)]
  have a1 : ¬ (jj = 0) := by omega
  have a2 : ¬ (m + 2 * jj + 1 - jj = 0) := by omega
  have a3 : ¬ (m + 2 * jj + 1 - jj = jj) := by omega
  have a4 : m + 2 * jj + 1 - (m + 2 * jj + 1 - jj) = jj := by omega
  have a5 : ¬ (jj = m + 2 * jj + 1 - jj) := by omega
  have a6 : ¬ (0 = jj) := by omega
  have a7 : ¬ (0 = m + 2 * jj + 1 - jj) := by omega
  simp [wvec, fvec, e0, coord, sig, a1, a2, a3, a4, a5, a6, a7]
  norm_num

lemma form_wvec_embedB2 (m jj : ℕ) (hj : 1 ≤ jj) (v : Vec m) :
    form (m + 2 * jj) (wvec (m + 2 * jj) jj) (embedB2 m jj v) = 0 := by
  rw [wvec_form _ _ (by omega) (by omega),
    embedB2_out m jj v (sig _ ⟨jj, _⟩) (by simp only [sig]; split_ifs <;> omega)
      (by simp only [sig]; split_ifs <;> omega),
    embedB2_zero m jj hj v (sig _ ⟨0, _⟩) (by simp [sig]),
    embedB2_jj m jj hj v (sig _ ⟨_, _⟩) (by simp only [sig]; split_ifs <;> omega)]
  ring

lemma form_fvec_embedB2 (m jj a : ℕ) (ha : 1 ≤ a) (ha' : a < jj) (pos : Bool) (v : Vec m) :
    form (m + 2 * jj) (fvec (m + 2 * jj) a pos) (embedB2 m jj v) = 0 := by
  have h : fidx (m + 2 * jj) a pos < m + 2 * jj + 1 := by unfold fidx; split_ifs <;> omega
  rw [fvec_eq, form_coord _ _ h]
  refine embedB2_out m jj v _ ?_ ?_ <;>
  · simp only [sig, fidx]; split_ifs <;> omega

/-- `f_{±a}`, `f_{±b}` are orthogonal if `a ≠ b` or the signs agree (`a, b` below the middle). -/
lemma form_fvec_fvec (n a b : ℕ) (pos pos' : Bool) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : 2 * a ≤ n) (hb' : 2 * b ≤ n) (h : a = b → pos = pos') :
    form n (fvec n a pos) (fvec n b pos') = 0 := by
  have h1 : fidx n a pos < n + 1 := by unfold fidx; split_ifs <;> omega
  rw [fvec_eq, form_coord _ _ h1, fvec_eq]
  refine ite_eq_right ?_
  simp only [sig, fidx]
  cases pos <;> cases pos' <;> simp at h ⊢ <;> split_ifs <;> omega

lemma form_wvec_fvec (m jj a : ℕ) (ha : 1 ≤ a) (ha' : a < jj) (pos : Bool) :
    form (m + 2 * jj) (wvec (m + 2 * jj) jj) (fvec (m + 2 * jj) a pos) = 0 := by
  rw [wvec_form _ _ (by omega) (by omega)]
  have key : ∀ x : Fin (m + 2 * jj + 1), (x : ℕ) ≠ fidx (m + 2 * jj) a pos →
      fvec (m + 2 * jj) a pos x = 0 := fun x hx => ite_eq_right hx
  rw [key, key, key]
  · ring
  all_goals
    simp only [sig, fidx]; split_ifs <;> omega

/-- The flag of a representative is isotropic: `(wᵢ, w_k) = 0`. -/
theorem flagVecs_isotropic {n : ℕ} (p : Rep n) :
    ∀ u ∈ flagVecs p, ∀ v ∈ flagVecs p, form n u v = 0 := by
  induction p with
  | pt => simp [flagVecs]
  | line α =>
    intro u hu v hv
    simp only [flagVecs, List.mem_singleton] at hu hv
    subst hu hv
    have h : sgnI α * sgnI α = -1 := by cases α <;> simp [sgnI]
    simp [form_eq, Fin.sum_univ_two, sig, f0, e0, coord, rk, h]
  | @A m a pos p' ih =>
    have hk : 1 ≤ (a : ℕ) + 1 := by omega
    have hk' : 2 * ((a : ℕ) + 1) ≤ m + 2 := by have := a.isLt; omega
    intro u hu v hv
    simp only [flagVecs, List.mem_cons, List.mem_map] at hu hv
    rcases hu with rfl | ⟨u', hu', rfl⟩ <;> rcases hv with rfl | ⟨v', hv', rfl⟩
    · exact form_fvec_fvec _ _ _ _ _ hk hk hk' hk' (fun _ => rfl)
    · exact form_fvec_embedA m _ hk hk' pos v'
    · rw [form_comm]; exact form_fvec_embedA m _ hk hk' pos u'
    · rw [form_embedA m _ hk']; exact ih u' hu' v' hv'
  | B1 s α σ ε =>
    have h : sgnI α * sgnI α = -1 := by cases α <;> simp [sgnI]
    have hww : form (2 * s + 3) (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3))
        (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3)) = 0 := by
      have hr : rk (2 * s + 3) + 1 = s + 2 := by simp only [rk]; omega
      have a1 : 2 * s + 3 + 1 - (s + 2) = s + 2 := by omega
      simp only [f0, e0, hr]
      rw [form_add_left, form_smul_left, form_coord _ _ (by omega : s + 2 < 2 * s + 3 + 1),
        form_coord _ _ (by omega : 0 < 2 * s + 3 + 1)]
      simp [sig, coord, a1, h]
    have hwf : ∀ k : Fin (s + 1), form (2 * s + 3) (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3))
        (fvec (2 * s + 3) ((σ k : ℕ) + 1) (ε k)) = 0 := by
      intro k
      have hk := (σ k).isLt
      have hr : rk (2 * s + 3) + 1 = s + 2 := by simp only [rk]; omega
      have a1 : 2 * s + 3 + 1 - (s + 2) = s + 2 := by omega
      simp only [f0, e0, hr]
      rw [form_add_left, form_smul_left, form_coord _ _ (by omega : s + 2 < 2 * s + 3 + 1),
        form_coord _ _ (by omega : 0 < 2 * s + 3 + 1)]
      have key : ∀ x : Fin (2 * s + 3 + 1), (x : ℕ) ≠ fidx (2 * s + 3) ((σ k : ℕ) + 1) (ε k) →
          fvec (2 * s + 3) ((σ k : ℕ) + 1) (ε k) x = 0 := fun x hx => ite_eq_right hx
      rw [key, key]
      · ring
      all_goals
        simp only [sig, fidx]; split_ifs <;> omega
    intro u hu v hv
    simp only [flagVecs, List.mem_cons, List.mem_ofFn] at hu hv
    rcases hu with rfl | ⟨k, rfl⟩ <;> rcases hv with rfl | ⟨l, rfl⟩
    · exact hww
    · exact hwf l
    · rw [form_comm]; exact hwf k
    · have hk := (σ k).isLt
      have hl := (σ l).isLt
      refine form_fvec_fvec _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) fun e => ?_
      have : σ k = σ l := Fin.ext (by omega)
      rw [σ.injective this]
  | @B2 m j ins hins pmid ih =>
    have hperm := flagVecs_B2_perm ins hins pmid (flagVecs_length pmid)
    have hj : 1 ≤ j + 1 := by omega
    intro u hu v hv
    rw [hperm.mem_iff] at hu hv
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu hv
    have ha : ∀ a : Fin j, 1 ≤ (a : ℕ) + 1 ∧ (a : ℕ) + 1 < j + 1 := fun a => by
      have := a.isLt; omega
    rcases hu with rfl | ⟨a, rfl⟩ | ⟨u', hu', rfl⟩ <;>
      rcases hv with rfl | ⟨b, rfl⟩ | ⟨v', hv', rfl⟩
    · exact form_wvec_wvec m _ hj
    · exact form_wvec_fvec m _ _ (ha b).1 (ha b).2 _
    · exact form_wvec_embedB2 m _ hj v'
    · rw [form_comm]; exact form_wvec_fvec m _ _ (ha a).1 (ha a).2 _
    · refine form_fvec_fvec _ _ _ _ _ (ha a).1 (ha b).1 (by have := (ha a).2; omega)
        (by have := (ha b).2; omega) fun e => ?_
      have : a = b := Fin.ext (by omega)
      rw [this]
    · exact form_fvec_embedB2 m _ _ (ha a).1 (ha a).2 _ v'
    · rw [form_comm]; exact form_wvec_embedB2 m _ hj u'
    · rw [form_comm]; exact form_fvec_embedB2 m _ _ (ha b).1 (ha b).2 _ u'
    · rw [form_embedB2 m _ hj]; exact ih u' hu' v' hv'

/-- Linear independence of the vectors of a list. -/
def LIL {n : ℕ} (L : List (Vec n)) : Prop :=
  LinearIndependent ℂ (fun i : Fin L.length => L.get i)

lemma LIL_nil {n : ℕ} : LIL ([] : List (Vec n)) := by
  have : IsEmpty (Fin ([] : List (Vec n)).length) := Fin.isEmpty
  exact linearIndependent_empty_type

lemma LIL_cons {n : ℕ} {L : List (Vec n)} {x : Vec n} (ℓ : Vec n →ₗ[ℂ] ℂ)
    (h0 : ∀ y ∈ L, ℓ y = 0) (hx : ℓ x ≠ 0) (hL : LIL L) : LIL (x :: L) := by
  have e : (fun i : Fin (x :: L).length => (x :: L).get i) = Fin.cons x (fun i => L.get i) := by
    funext i
    induction i using Fin.cases <;> rfl
  unfold LIL
  rw [e]
  refine linearIndependent_finCons.mpr ⟨hL, fun hmem => hx ?_⟩
  have : Submodule.span ℂ (Set.range fun i : Fin L.length => L.get i) ≤ LinearMap.ker ℓ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h0 _ (L.get_mem i)
  exact this hmem

lemma LIL_perm {n : ℕ} {L L' : List (Vec n)} (h : L.Perm L') (hL : LIL L') : LIL L := by
  have r : ∀ M : List (Vec n), Set.range (fun i : Fin M.length => M.get i) = {x | x ∈ M} := by
    intro M
    exact Set.range_list_get M
  unfold LIL at *
  rw [linearIndependent_iff_card_eq_finrank_span] at hL ⊢
  rw [r] at hL ⊢
  have s : {x | x ∈ L} = {x | x ∈ L'} := Set.ext fun x => h.mem_iff
  rw [s, Fintype.card_fin, h.length_eq]
  rwa [Fintype.card_fin] at hL

lemma LIL_map {n n' : ℕ} {L : List (Vec n)} (f : Vec n →ₗ[ℂ] Vec n') (hf : Function.Injective f)
    (hL : LIL L) : LIL (L.map f) := by
  have h := LinearIndependent.map' hL f (LinearMap.ker_eq_bot.mpr hf)
  have h' := h.comp (finCongr (List.length_map f : (L.map f).length = L.length))
    (finCongr _).injective
  unfold LIL
  convert h' using 1
  funext i
  simp

/-- Prepending distinct coordinate-type vectors, detected by separate coordinates. -/
lemma LIL_prepend {n : ℕ} {ι : Type*} (f : ι → Vec n) (c : ι → Fin (n + 1)) (L : List (Vec n))
    (hf : ∀ a, f a (c a) ≠ 0) (hff : ∀ a b, a ≠ b → f b (c a) = 0)
    (hL0 : ∀ a, ∀ y ∈ L, y (c a) = 0) (hL : LIL L) :
    ∀ l : List ι, l.Nodup → LIL (l.map f ++ L) := by
  intro l hl
  induction l with
  | nil => simpa using hL
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    refine LIL_cons (LinearMap.proj (c a)) (fun y hy => ?_) (hf a) (ih hl.2)
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      exact hff a b (fun e => hl.1 (e ▸ hb))
    · exact hL0 a y hy

def embedAL (m k : ℕ) : Vec m →ₗ[ℂ] Vec (m + 2) where
  toFun := embedA m k
  map_add' u v := by
    simp only [embedA_expand, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [embedA_expand, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      mul_smul]

lemma embedAL_injective (m k : ℕ) :
    Function.Injective (embedAL m k) := by
  intro u v h
  funext q
  have := congrFun h ⟨skipA m k q, skipA_lt m k q q.isLt⟩
  simpa only [embedAL, LinearMap.coe_mk, AddHom.coe_mk, embedA_skip m k] using this

def embedB2L (m jj : ℕ) : Vec m →ₗ[ℂ] Vec (m + 2 * jj) where
  toFun := embedB2 m jj
  map_add' u v := by
    simp only [embedB2_expand, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [embedB2_expand, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      mul_smul]

lemma embedB2L_injective (m jj : ℕ) (hj : 1 ≤ jj) : Function.Injective (embedB2L m jj) := by
  intro u v h
  funext q
  by_cases hq : (q : ℕ) = 0
  · have e : q = 0 := Fin.ext hq
    have := congrFun h ⟨0, by omega⟩
    simp only [embedB2L, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [embedB2_zero m jj hj u _ rfl, embedB2_zero m jj hj v _ rfl] at this
    rwa [e]
  · have hq' := q.isLt
    have := congrFun h ⟨jj + q, by omega⟩
    simp only [embedB2L, LinearMap.coe_mk, AddHom.coe_mk] at this
    rwa [embedB2_shift m jj hj u _ q hq rfl, embedB2_shift m jj hj v _ q hq rfl] at this

/-- The vectors of the flag are linearly independent. -/
theorem flagVecs_linearIndependent {n : ℕ} (p : Rep n) :
    LinearIndependent ℂ (fun i : Fin (flagVecs p).length => (flagVecs p).get i) := by
  show LIL (flagVecs p)
  induction p with
  | pt => exact LIL_nil
  | line α =>
    refine LIL_cons (LinearMap.proj 0) (by simp) ?_ LIL_nil
    simp [f0, e0, coord, rk]
  | @A m a pos p' ih =>
    have hk : 1 ≤ (a : ℕ) + 1 := by omega
    have hk' : 2 * ((a : ℕ) + 1) ≤ m + 2 := by have := a.isLt; omega
    have hc : fidx (m + 2) ((a : ℕ) + 1) pos < m + 2 + 1 := by unfold fidx; split_ifs <;> omega
    refine LIL_cons (LinearMap.proj ⟨_, hc⟩) (fun y hy => ?_) ?_
      (LIL_map (embedAL m _) (embedAL_injective m _) ih)
    · obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
      refine embedA_fidx m _ hk hk' y' _ ?_
      simp only [fidx]; split_ifs <;> omega
    · simp [fvec_eq, coord]
  | B1 s α σ ε =>
    have hc : ∀ k : Fin (s + 1),
        fidx (2 * s + 3) ((σ k : ℕ) + 1) (ε k) < 2 * s + 3 + 1 := fun k => by
      have := (σ k).isLt
      unfold fidx; split_ifs <;> omega
    simp only [flagVecs, List.ofFn_eq_map]
    have hfs := LIL_prepend
      (fun k : Fin (s + 1) => fvec (2 * s + 3) ((σ k : ℕ) + 1) (ε k))
      (fun k => ⟨_, hc k⟩) [] (fun k => by simp [fvec_eq, coord])
      (fun k l hkl => by
        refine ite_eq_right ?_
        have h1 := (σ k).isLt
        have h2 := (σ l).isLt
        have h3 : (σ k : ℕ) ≠ (σ l : ℕ) := fun e => hkl (σ.injective (Fin.ext e))
        show fidx _ _ _ ≠ fidx _ _ _
        unfold fidx; split_ifs <;> omega)
      (by simp) LIL_nil (List.finRange (s + 1)) (List.nodup_finRange _)
    rw [List.append_nil] at hfs
    refine LIL_cons (LinearMap.proj 0) (fun y hy => ?_) ?_ hfs
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
      have := (σ k).isLt
      refine ite_eq_right ?_
      show (0 : ℕ) ≠ fidx _ _ _
      unfold fidx; split_ifs <;> omega
    · simp [f0, e0, coord, rk]
  | @B2 m j ins hins pmid ih =>
    have hj : 1 ≤ j + 1 := by omega
    refine LIL_perm (flagVecs_B2_perm ins hins pmid (flagVecs_length pmid)) ?_
    have hc : ∀ a : Fin j,
        fidx (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2 < m + 2 * (j + 1) + 1 := fun a => by
      have := a.isLt
      unfold fidx; split_ifs <;> omega
    have hfs := LIL_prepend
      (fun a : Fin j => fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2)
      (fun a => ⟨_, hc a⟩) ((flagVecs pmid).map (embedB2 m (j + 1)))
      (fun a => by simp [fvec_eq, coord])
      (fun a b hab => by
        refine ite_eq_right ?_
        have h1 := a.isLt
        have h2 := b.isLt
        have h3 : (a : ℕ) ≠ (b : ℕ) := fun e => hab (Fin.ext e)
        show fidx _ _ _ ≠ fidx _ _ _
        unfold fidx; split_ifs <;> omega)
      (fun a y hy => by
        obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
        have := a.isLt
        refine embedB2_out m _ y' _ ?_ ?_ <;>
        · show _
          simp only [fidx]; split_ifs <;> omega)
      (LIL_map (embedB2L m (j + 1)) (embedB2L_injective m _ hj) ih)
      (List.finRange j) (List.nodup_finRange _)
    have h0 : (0 : ℕ) < m + 2 * (j + 1) + 1 := by omega
    have h1 : j + 1 < m + 2 * (j + 1) + 1 := by omega
    refine LIL_cons (LinearMap.proj ⟨0, h0⟩ + LinearMap.proj ⟨j + 1, h1⟩) (fun y hy => ?_) ?_ hfs
    · simp only [LinearMap.add_apply, LinearMap.proj_apply]
      rcases List.mem_append.mp hy with hy | hy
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
        rw [embedB2_zero m _ hj y' _ rfl, embedB2_jj m _ hj y' _ rfl, add_neg_cancel]
    · have a2 : ¬ (j + 1 = 0) := by omega
      have a3 : ¬ (j + 1 = m + 2 * (j + 1) + 1 - (j + 1)) := by omega
      have a6 : ¬ (0 = j + 1) := by omega
      have a7 : ¬ (0 = m + 2 * (j + 1) + 1 - (j + 1)) := by omega
      have a8 : ¬ (0 = m + 2 * (j + 1) - j) := by omega
      have a9 : ¬ (j + 1 = m + 2 * (j + 1) - j) := by omega
      simp [wvec, fvec, e0, coord, a8, a9]
      norm_num

lemma card_rep_zero : Nat.card (Rep 0) = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨Rep.pt, fun p => ?_⟩
  suffices ∀ n (p : Rep n) (h : n = 0), h ▸ p = Rep.pt from this 0 p rfl
  intro n p h
  cases p with
  | pt => rfl
  | line α => omega
  | A a pos p' => omega
  | B1 s α σ ε => omega
  | B2 j ins hins pmid => omega

lemma card_rep_one : Nat.card (Rep 1) = 2 := by
  have hb : Function.Bijective (fun α : Bool => Rep.line α) := by
    refine ⟨fun a b h => by injection h, fun p => ?_⟩
    suffices ∀ n (p : Rep n) (h : n = 1), ∃ α, Rep.line α = h ▸ p from this 1 p rfl
    intro n p h
    cases p with
    | pt => omega
    | line α => exact ⟨α, rfl⟩
    | A a pos p' => omega
    | B1 s α σ ε => omega
    | B2 j ins hins pmid => omega
  rw [← Nat.card_eq_of_bijective _ hb]
  simp

lemma finite_of_card {α : Type} {k : ℕ} (h : Nat.card α = k + 1) : Finite α :=
  Nat.finite_of_card_ne_zero (by omega)

/-- Orbit counts in small rank (for `n = 3`: five orbits per component; for `n = 4`: sixteen
non-open orbits), a check of the classification of Theorem 8.6 of [MultOne] (partial: [MultOne] does
not state the counts). -/
theorem card_rep_two : Nat.card (Rep 2) = 3 := by
  have := finite_of_card card_rep_zero
  let f : (Fin 1 × Bool × Rep 0) ⊕ Rep 0 → Rep 2 := fun x => match x with
    | .inl (a, pos, p') => Rep.A (m := 0) a pos p'
    | .inr p => Rep.B2 (m := 0) 0 Fin.elim0 (fun a => a.elim0) p
  have hb : Function.Bijective f := by
    constructor
    · rintro (⟨a, pos, p⟩ | p) (⟨a', pos', q⟩ | q) h <;>
        simp only [f] at h <;> cases h <;> rfl
    · intro p
      suffices ∀ n (p : Rep n) (h : n = 2), ∃ x, f x = h ▸ p from this 2 p rfl
      intro n p h
      cases p with
      | pt => omega
      | line α => omega
      | @A m a pos p' =>
        obtain rfl : m = 0 := by omega
        exact ⟨.inl (a, pos, p'), rfl⟩
      | B1 s α σ ε => omega
      | @B2 m j ins hins pmid =>
        obtain rfl : j = 0 := by omega
        obtain rfl : m = 0 := by omega
        obtain rfl : ins = Fin.elim0 := funext fun a => a.elim0
        exact ⟨.inr pmid, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hb]
  simp [Nat.card_sum, Nat.card_prod, card_rep_zero]

/-- Part of the same target. -/
theorem card_rep_three : Nat.card (Rep 3) = 10 := by
  have := finite_of_card card_rep_one
  let f : (Fin 1 × Bool × Rep 1) ⊕ (Bool × Equiv.Perm (Fin 1) × (Fin 1 → Bool)) ⊕ Rep 1 → Rep 3 :=
    fun x => match x with
    | .inl (a, pos, p') => Rep.A (m := 1) a pos p'
    | .inr (.inl (α, σ, ε)) => Rep.B1 0 α σ ε
    | .inr (.inr p) => Rep.B2 (m := 1) 0 Fin.elim0 (fun a => a.elim0) p
  have hb : Function.Bijective f := by
    constructor
    · rintro (⟨a, pos, p⟩ | ⟨α, σ, ε⟩ | p) (⟨a', pos', q⟩ | ⟨α', σ', ε'⟩ | q) h <;>
        simp only [f] at h <;> cases h <;> rfl
    · intro p
      suffices ∀ n (p : Rep n) (h : n = 3), ∃ x, f x = h ▸ p from this 3 p rfl
      intro n p h
      cases p with
      | pt => omega
      | line α => omega
      | @A m a pos p' =>
        obtain rfl : m = 1 := by omega
        exact ⟨.inl (a, pos, p'), rfl⟩
      | B1 s α σ ε =>
        obtain rfl : s = 0 := by omega
        exact ⟨.inr (.inl (α, σ, ε)), rfl⟩
      | @B2 m j ins hins pmid =>
        obtain rfl : j = 0 := by omega
        obtain rfl : m = 1 := by omega
        obtain rfl : ins = Fin.elim0 := funext fun a => a.elim0
        exact ⟨.inr (.inr pmid), rfl⟩
  rw [← Nat.card_eq_of_bijective _ hb]
  simp [Nat.card_sum, Nat.card_prod, card_rep_one]

/-- Part of the same target. -/
theorem card_rep_four : Nat.card (Rep 4) = 17 := by
  have := finite_of_card card_rep_zero
  have := finite_of_card card_rep_two
  let f : (Fin 2 × Bool × Rep 2) ⊕ Rep 2 ⊕ (Bool × Rep 0) → Rep 4 :=
    fun x => match x with
    | .inl (a, pos, p') => Rep.A (m := 2) a pos p'
    | .inr (.inl p) => Rep.B2 (m := 2) 0 Fin.elim0 (fun a => a.elim0) p
    | .inr (.inr (b, p)) => Rep.B2 (m := 0) 1 (fun _ => (1, b))
        (fun a => by have := a.isLt; constructor <;> simp) p
  have hb : Function.Bijective f := by
    constructor
    · rintro (⟨a, pos, p⟩ | p | ⟨b, p⟩) (⟨a', pos', q⟩ | q | ⟨b', q⟩) h <;>
        simp only [f] at h
      · cases h; rfl
      · cases h
      · cases h
      · cases h
      · cases h; rfl
      · cases h
      · cases h
      · cases h
      · have h' := Rep.B2.inj h
        have h1 : (fun _ : Fin 1 => (1, b)) = (fun _ => (1, b')) := by
          first | exact h'.1
        have h2 : p = q := by
          first | exact h'.2
        have hb : b = b' := congrArg Prod.snd (congrFun h1 0)
        rw [hb, h2]
    · intro p
      suffices ∀ n (p : Rep n) (h : n = 4), ∃ x, f x = h ▸ p from this 4 p rfl
      intro n p h
      cases p with
      | pt => omega
      | line α => omega
      | @A m a pos p' =>
        obtain rfl : m = 2 := by omega
        exact ⟨.inl (a, pos, p'), rfl⟩
      | B1 s α σ ε => omega
      | @B2 m j ins hins pmid =>
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · obtain rfl : m = 2 := by omega
          obtain rfl : ins = Fin.elim0 := funext fun a => a.elim0
          exact ⟨.inr (.inl pmid), rfl⟩
        · obtain rfl : m = 0 := by omega
          obtain ⟨b, rfl⟩ : ∃ b, ins = fun _ => (1, b) := by
            refine ⟨(ins 0).2, funext fun a => ?_⟩
            obtain rfl : a = 0 := Subsingleton.elim _ _
            have := hins 0
            refine Prod.ext ?_ rfl
            simp at this ⊢
            omega
          exact ⟨.inr (.inr (b, pmid)), rfl⟩
  rw [← Nat.card_eq_of_bijective _ hb]
  simp [Nat.card_sum, Nat.card_prod, card_rep_zero, card_rep_two]

end AutomorphicPeriods.HCMultiplicityOne.RS
