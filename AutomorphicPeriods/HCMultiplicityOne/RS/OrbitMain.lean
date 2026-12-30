module

public import AutomorphicPeriods.HCMultiplicityOne.RS.OrbitLineNormal

/-!
# Theorem 8.6 of [MultOne]: the recursion

Paper label: Theorem 8.6 of [MultOne], classification.

Source: proof of Theorem 8.6 of [MultOne], first paragraph. Proved *relative to the six case
steps* `StepAExists`, `StepAUnique`, `StepB1Exists`, `StepB1Unique`, `StepB2Exists`, `StepB2Unique`
(Lemma 8.5 of [MultOne] with Lemma 8.4 of [MultOne]), which are hypotheses here. All
six are proved
(`RS/OrbitCaseAStep.lean`,
`RS/OrbitB1Unique.lean`, `RS/OrbitSteps.lean`).

* `normalize_first`: by Lemma 8.3 of [MultOne] (`line_normal`) the first line of a flag is
  moved to a normal line;
* `exists_rep`: induction on `n`; the first line decides the case (A), (B1) (`n = 1`: `Rep.line`),
  (B2);
* `unique_rep`: the first lines of two representatives in one orbit are equal (`line_unique`), so both
  have the same constructor and first datum (`eq_A_of_head`, `eq_B1_of_head`, `eq_B2_of_head`), and
  the case steps conclude.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-! ### Flags under `B_L` -/

lemma BL_injective {n : ℕ} {g : Mat n} (hg : g ∈ BL n) : Function.Injective (Matrix.toLin' g) := by
  intro u v h
  have := congrArg (BLinv n g *ᵥ ·) h
  simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, BLinv_mul hg.2.1, Matrix.one_mulVec] using this

lemma mem_list_set {n : ℕ} (L : List (Vec n)) :
    Set.range (fun i : Fin L.length => L.get i) = {v | v ∈ L} := Set.range_list_get L

lemma spanTake_map {n : ℕ} (g : Mat n) (L : List (Vec n)) (k : ℕ) :
    (spanTake L k).map (Matrix.toLin' g) = spanTake (L.map (g *ᵥ ·)) k := by
  rw [spanTake, spanTake, Submodule.map_span, ← List.map_take]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Matrix.toLin'_apply, List.mem_map]

lemma spanTake_cons_smul {n : ℕ} (c : ℂ) (hc : c ≠ 0) (x : Vec n) (L : List (Vec n)) (k : ℕ) :
    spanTake (c • x :: L) k = spanTake (x :: L) k := by
  cases k with
  | zero => simp [spanTake]
  | succ k =>
    simp only [spanTake, List.take_succ_cons, List.mem_cons]
    rw [show {v | v = c • x ∨ v ∈ L.take k} = insert (c • x) {v | v ∈ L.take k} from rfl,
      show {v | v = x ∨ v ∈ L.take k} = insert x {v | v ∈ L.take k} from rfl,
      Submodule.span_insert, Submodule.span_insert,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

lemma flagMap_cons_smul {n : ℕ} {g : Mat n} {L : List (Vec n)} {x : Vec n} {L' : List (Vec n)}
    (c : ℂ) (hc : c ≠ 0) (h : FlagMap g L (c • x :: L')) : FlagMap g L (x :: L') := by
  intro k; rw [h k, spanTake_cons_smul c hc]

lemma isotropic_span {n : ℕ} {L : List (Vec n)} (h : ∀ u ∈ L, ∀ v ∈ L, form n u v = 0) :
    ∀ a ∈ Submodule.span ℂ {v | v ∈ L}, ∀ b ∈ Submodule.span ℂ {v | v ∈ L}, form n a b = 0 := by
  have hle : Submodule.span ℂ {v | v ∈ L} ≤ orth n (Submodule.span ℂ {v | v ∈ L}) := by
    rw [Submodule.span_le]
    intro u hu
    exact (mem_orth_span _ u).mpr fun w hw => h w hw u hu
  intro a ha b hb
  exact hle hb a ha

lemma spanTake_full {n : ℕ} (L : List (Vec n)) (k : ℕ) (hk : L.length ≤ k) :
    spanTake L k = Submodule.span ℂ {v | v ∈ L} := by
  rw [spanTake, List.take_of_length_le hk]

/-- The image of an isotropic flag under `g ∈ B_L` is an isotropic flag. -/
lemma isoList_of_flagMap {n : ℕ} {g : Mat n} (hg : g ∈ BL n) {L L' : List (Vec n)}
    (hL : IsoList n L) (hlen : L'.length = dd n) (h : FlagMap g L L') : IsoList n L' := by
  have hspan : Submodule.span ℂ {v | v ∈ L'} = (Submodule.span ℂ {v | v ∈ L}).map (Matrix.toLin' g) := by
    rw [← spanTake_full L' (dd n) hlen.le, ← h (dd n), spanTake_full L (dd n) hL.1.le]
  refine ⟨hlen, ?_, ?_⟩
  · have h1 := hL.2.1
    unfold LIL at h1 ⊢
    rw [linearIndependent_iff_card_eq_finrank_span, mem_list_set] at h1 ⊢
    rw [Fintype.card_fin] at h1 ⊢
    simp only [Set.finrank] at h1 ⊢
    rw [hspan, ← (Submodule.equivMapOfInjective _ (BL_injective hg) _).finrank_eq, ← h1, hL.1, hlen]
  · intro u hu v hv
    have hu' : u ∈ (Submodule.span ℂ {v | v ∈ L}).map (Matrix.toLin' g) := by
      rw [← hspan]; exact Submodule.subset_span hu
    have hv' : v ∈ (Submodule.span ℂ {v | v ∈ L}).map (Matrix.toLin' g) := by
      rw [← hspan]; exact Submodule.subset_span hv
    obtain ⟨a, ha, rfl⟩ := hu'
    obtain ⟨b, hb, rfl⟩ := hv'
    simp only [Matrix.toLin'_apply]
    rw [form_orth ((orth_iff n g).mp hg.2.1)]
    exact isotropic_span hL.2.2 a ha b hb

/-- First step of the recursion: the first line of a flag is moved to a normal line
(Lemma 8.3 of [MultOne]). -/
lemma normalize_first {n : ℕ} (E1 : Vec n) (rest : List (Vec n)) (hL : IsoList n (E1 :: rest)) :
    ∃ g ∈ BL n, ∃ ℓ, IsNormalLine n ℓ ∧ IsoList n (ℓ :: rest.map (g *ᵥ ·)) ∧
      FlagMap g (E1 :: rest) (ℓ :: rest.map (g *ᵥ ·)) := by
  have hE1 : E1 ≠ 0 := by
    have := hL.2.1.ne_zero ⟨0, by simp⟩
    simpa using this
  obtain ⟨g, hg, ℓ, hℓ, c, hc, hgc⟩ := line_normal E1 hE1 (hL.2.2 E1 (by simp) E1 (by simp))
  have hfm : FlagMap g (E1 :: rest) (ℓ :: rest.map (g *ᵥ ·)) := by
    refine flagMap_cons_smul c hc ?_
    intro k
    rw [spanTake_map, List.map_cons, hgc]
  refine ⟨g, hg, ℓ, hℓ, isoList_of_flagMap hg hL ?_ hfm, hfm⟩
  simp only [List.length_cons, List.length_map]
  have := hL.1
  simp only [List.length_cons] at this
  exact this

/-- The first vector of a representative is a normal line. -/
lemma head_normal {n : ℕ} (p : Rep n) (hn : 1 ≤ n) :
    ∃ ℓ rest, flagVecs p = ℓ :: rest ∧ IsNormalLine n ℓ := by
  cases p with
  | pt => omega
  | line α => exact ⟨_, _, rfl, IsNormalLine.B1 α rfl⟩
  | A a pos p' =>
    exact ⟨_, _, rfl, IsNormalLine.A _ pos (by omega) (by have := a.isLt; omega)⟩
  | B1 s α σ ε => exact ⟨_, _, rfl, IsNormalLine.B1 α (by omega)⟩
  | B2 j ins hins pmid => exact ⟨_, _, rfl, IsNormalLine.B2 _ (by omega) (by omega)⟩

lemma fvec_inj {N k k' : ℕ} {pos pos' : Bool} (hk : 1 ≤ k) (hk2 : 2 * k ≤ N) (hk' : 1 ≤ k')
    (hk2' : 2 * k' ≤ N) (h : fvec N k pos = fvec N k' pos') : k = k' ∧ pos = pos' := by
  have hf : fidx N k pos < N + 1 := by cases pos <;> simp [fidx] <;> omega
  have := congrFun h ⟨fidx N k pos, hf⟩
  rw [fvec_apply, fvec_apply, ite_eq_left rfl] at this
  split_ifs at this with h'
  · simp only at h'
    cases pos <;> cases pos' <;> simp only [fidx, Bool.false_eq_true, ↓reduceIte] at h' <;>
      refine ⟨by omega, ?_⟩ <;> first | rfl | (exfalso; omega)
  · exact absurd this one_ne_zero

lemma head_e0 {N : ℕ} {u v : Vec N} (h : u = v) (hu : u 0 = 0) (hv : v 0 = 1) : False := by
  rw [h, hv] at hu; exact one_ne_zero hu

lemma fvec_zero (N k : ℕ) (pos : Bool) (hk : 1 ≤ k) (hk' : 2 * k ≤ N) : fvec N k pos 0 = 0 := by
  rw [fvec_apply, ite_eq_right]; cases pos <;> simp [fidx] <;> omega

lemma b1vec_zero (N : ℕ) (α : Bool) : (sgnI α • f0 N + e0 N) 0 = 1 := by
  rw [b1vec_apply]; simp

lemma wvec_zero (N k : ℕ) (hk : 1 ≤ k) (hk' : 2 * k ≤ N) : wvec N k 0 = 1 := by
  rw [wvec_apply3]
  split_ifs with h1 h2 h3 <;> simp only [Fin.val_zero, not_true_eq_false] at * <;> first | omega | norm_num

/-- `w_k` and `±i f₀ + e₀` differ at the coordinate `n+1−k` of `f_{-k}`. -/
lemma wvec_ne_b1 {N k : ℕ} (α : Bool) (hN : N % 2 = 1) (hk : 1 ≤ k) (hk' : 2 * k ≤ N) :
    wvec N k ≠ sgnI α • f0 N + e0 N := by
  intro h
  have hr : rk N = N / 2 := rfl
  have := congrFun h ⟨N + 1 - k, by omega⟩
  rw [wvec_apply3, b1vec_apply] at this
  simp only at this
  split_ifs at this <;> first | omega | norm_num at this

lemma wvec_inj {N k k' : ℕ} (hk : 1 ≤ k) (hk2 : 2 * k ≤ N) (hk' : 1 ≤ k') (hk2' : 2 * k' ≤ N)
    (h : wvec N k = wvec N k') : k = k' := by
  by_contra hne
  have := congrFun h ⟨k, by omega⟩
  rw [wvec_apply3, wvec_apply3] at this
  simp only at this
  split_ifs at this <;> first | omega | norm_num at this

lemma eq_A_of_head {N : ℕ} (q : Rep N) (k : ℕ) (pos : Bool) (hk : 1 ≤ k) (hk' : 2 * k ≤ N)
    (h : (flagVecs q).head? = some (fvec N k pos)) :
    ∃ (m : ℕ) (a : Fin (m / 2 + 1)) (q' : Rep m), N = m + 2 ∧ (a : ℕ) + 1 = k ∧ HEq q (Rep.A a pos q') := by
  cases q with
  | pt => simp [flagVecs] at h
  | line α => omega
  | A a pos' q' =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    have hh := fvec_inj (by omega) (by have := a.isLt; omega) hk hk' h
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨_, a, q', rfl, h1, HEq.rfl⟩
  | B1 s α σ ε =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    exact (head_e0 h.symm (fvec_zero _ k pos hk hk') (b1vec_zero _ α)).elim
  | B2 j ins hins pmid =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    exact (head_e0 h.symm (fvec_zero _ k pos hk hk') (wvec_zero _ _ (by omega) (by omega))).elim

lemma b1_inj {N : ℕ} {α α' : Bool} (hN : N % 2 = 1) (h : sgnI α' • f0 N + e0 N = sgnI α • f0 N + e0 N) :
    α' = α := by
  have := congrFun h ⟨rk N + 1, by simp only [rk]; omega⟩
  rw [b1vec_apply, b1vec_apply] at this
  simp only [↓reduceIte, Nat.add_one_ne_zero, add_zero] at this
  exact sgnI_inj this

lemma eq_B1_of_head {N : ℕ} (q : Rep N) (α : Bool) (hN : N % 2 = 1)
    (h : (flagVecs q).head? = some (sgnI α • f0 N + e0 N)) :
    (N = 1 ∧ HEq q (Rep.line α)) ∨
      ∃ (s : ℕ) (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool), N = 2 * s + 3 ∧
        HEq q (Rep.B1 s α σ ε) := by
  cases q with
  | pt => simp [flagVecs] at h
  | line α' =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    rw [b1_inj hN h]
    exact Or.inl ⟨rfl, HEq.rfl⟩
  | A a pos q' =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    exact (head_e0 h (fvec_zero _ _ pos (by omega) (by have := a.isLt; omega)) (b1vec_zero _ α)).elim
  | B1 s α' σ ε =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    rw [b1_inj hN h]
    exact Or.inr ⟨s, σ, ε, rfl, HEq.rfl⟩
  | B2 j ins hins pmid =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    exact (wvec_ne_b1 α hN (by omega) (by omega) h).elim

lemma eq_B2_of_head {N : ℕ} (q : Rep N) (j : ℕ) (hj : 2 * (j + 1) ≤ N)
    (h : (flagVecs q).head? = some (wvec N (j + 1))) :
    ∃ (m : ℕ) (ins : Fin j → ℕ × Bool)
      (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2) (qmid : Rep m),
      N = m + 2 * (j + 1) ∧ HEq q (Rep.B2 j ins hins qmid) := by
  cases q with
  | pt => simp [flagVecs] at h
  | line α => omega
  | A a pos q' =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    exact (head_e0 h (fvec_zero _ _ pos (by omega) (by have := a.isLt; omega))
      (wvec_zero _ _ (by omega) hj)).elim
  | B1 s α σ ε =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    exact (wvec_ne_b1 α (by omega) (by omega) hj h.symm).elim
  | B2 j' ins hins pmid =>
    simp only [flagVecs, List.head?_cons, Option.some.injEq] at h
    have := wvec_inj (by omega) (by omega) (by omega) hj h
    obtain rfl : j' = j := by omega
    exact ⟨_, ins, hins, pmid, rfl, HEq.rfl⟩

/-! ### The case steps (hypotheses of the recursion) -/

/-- Every flag of the datum of size `n` is `B_L`-conjugate to a representative. -/
def ExistsRep (n : ℕ) : Prop :=
  ∀ L, IsoList n L → ∃ p : Rep n, ∃ g ∈ BL n, FlagMap g L (flagVecs p)

/-- Representatives in one `B_L`-orbit are equal. -/
def UniqueRep (n : ℕ) : Prop :=
  ∀ (p q : Rep n) (g : Mat n), g ∈ BL n → FlagMap g (flagVecs p) (flagVecs q) → p = q

/-- Case (A), existence (Lemma 8.5 of [MultOne] (A); Theorem 8.6 of [MultOne] proof).
-/
def StepAExists : Prop :=
  ∀ (m : ℕ) (a : Fin (m / 2 + 1)) (pos : Bool), ExistsRep m →
    ∀ rest : List (Vec (m + 2)), IsoList (m + 2) (fvec (m + 2) ((a : ℕ) + 1) pos :: rest) →
      ∃ p' : Rep m, ∃ g ∈ BL (m + 2),
        FlagMap g (fvec (m + 2) ((a : ℕ) + 1) pos :: rest) (flagVecs (Rep.A a pos p'))

/-- Case (A), uniqueness: `g ↦ ḡ ∈ B_{L'}` (Lemma 8.5 of [MultOne] (A)). -/
def StepAUnique : Prop :=
  ∀ (m : ℕ) (a : Fin (m / 2 + 1)) (pos : Bool) (p' q' : Rep m) (g : Mat (m + 2)), g ∈ BL (m + 2) →
    FlagMap g (flagVecs (Rep.A a pos p')) (flagVecs (Rep.A a pos q')) →
      ∃ g' ∈ BL m, FlagMap g' (flagVecs p') (flagVecs q')

/-- Case (B1), existence (Lemma 8.5 of [MultOne] (B1); Lemma 8.4 of [MultOne] applied
`r` times). -/
def StepB1Exists : Prop :=
  ∀ (s : ℕ) (α : Bool) (rest : List (Vec (2 * s + 3))),
    IsoList (2 * s + 3) ((sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3)) :: rest) →
      ∃ (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool), ∃ g ∈ BL (2 * s + 3),
        FlagMap g ((sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3)) :: rest) (flagVecs (Rep.B1 s α σ ε))

/-- Case (B1), uniqueness. -/
def StepB1Unique : Prop :=
  ∀ (s : ℕ) (α : Bool) (σ σ' : Equiv.Perm (Fin (s + 1))) (ε ε' : Fin (s + 1) → Bool)
    (g : Mat (2 * s + 3)), g ∈ BL (2 * s + 3) →
      FlagMap g (flagVecs (Rep.B1 s α σ ε)) (flagVecs (Rep.B1 s α σ' ε')) → σ = σ' ∧ ε = ε'

/-- Case (B2), existence (Lemma 8.5 of [MultOne] (B2); Lemma 8.4 of [MultOne] applied
`j−1` times). -/
def StepB2Exists : Prop :=
  ∀ (m j : ℕ), ExistsRep m →
    ∀ rest : List (Vec (m + 2 * (j + 1))),
      IsoList (m + 2 * (j + 1)) (wvec (m + 2 * (j + 1)) (j + 1) :: rest) →
        ∃ (ins : Fin j → ℕ × Bool)
          (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2) (pmid : Rep m),
          ∃ g ∈ BL (m + 2 * (j + 1)),
            FlagMap g (wvec (m + 2 * (j + 1)) (j + 1) :: rest) (flagVecs (Rep.B2 j ins hins pmid))

/-- Case (B2), uniqueness. -/
def StepB2Unique : Prop :=
  ∀ (m j : ℕ), UniqueRep m →
    ∀ (ins ins' : Fin j → ℕ × Bool)
      (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2)
      (hins' : ∀ a : Fin j, 1 ≤ (ins' a).1 ∧ (ins' a).1 ≤ j - (a : ℕ) + (m + 1) / 2)
      (pmid qmid : Rep m) (g : Mat (m + 2 * (j + 1))), g ∈ BL (m + 2 * (j + 1)) →
        FlagMap g (flagVecs (Rep.B2 j ins hins pmid)) (flagVecs (Rep.B2 j ins' hins' qmid)) →
          ins = ins' ∧ pmid = qmid

/-! ### The recursion -/

theorem exists_rep (hA : StepAExists) (hB1 : StepB1Exists) (hB2 : StepB2Exists) (n : ℕ) :
    ExistsRep n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : L = [] := List.length_eq_zero_iff.mp hL.1
    subst this
    exact ⟨Rep.pt, 1, one_mem_BL 0, FlagMap.one _⟩
  obtain ⟨E1, rest, rfl⟩ : ∃ E1 rest, L = E1 :: rest := by
    cases L with
    | nil => have := hL.1; simp only [List.length_nil, dd] at this; omega
    | cons E1 rest => exact ⟨_, _, rfl⟩
  obtain ⟨g1, hg1, ℓ, hℓ, hiso1, hfm1⟩ := normalize_first E1 rest hL
  suffices H : ∃ p : Rep n, ∃ g ∈ BL n, FlagMap g (ℓ :: rest.map (g1 *ᵥ ·)) (flagVecs p) by
    obtain ⟨p, g, hg, hfm⟩ := H
    exact ⟨p, g * g1, mul_mem_BL hg hg1, hfm1.trans hfm⟩
  generalize rest.map (g1 *ᵥ ·) = rest1 at hiso1
  cases hℓ with
  | A k pos hk hk' =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨a, rfl⟩ : ∃ a : Fin (m / 2 + 1), k = (a : ℕ) + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
    obtain ⟨p', g, hg, hfm⟩ := hA m a pos (ih m (by omega)) rest1 hiso1
    exact ⟨_, g, hg, hfm⟩
  | B1 α hn' =>
    rcases (show n = 1 ∨ ∃ s, n = 2 * s + 3 from by
        rcases Nat.lt_or_ge n 3 with h | h
        · left; omega
        · right; exact ⟨(n - 3) / 2, by omega⟩) with rfl | ⟨s, rfl⟩
    · have : rest1 = [] := by
        have := hiso1.1
        simp only [List.length_cons, dd] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst this
      exact ⟨Rep.line α, 1, one_mem_BL 1, FlagMap.one _⟩
    · obtain ⟨σ, ε, g, hg, hfm⟩ := hB1 s α rest1 hiso1
      exact ⟨_, g, hg, hfm⟩
  | B2 k hk hk' =>
    obtain ⟨m, j, rfl, rfl⟩ : ∃ m j, n = m + 2 * (j + 1) ∧ k = j + 1 :=
      ⟨n - 2 * k, k - 1, by omega, by omega⟩
    obtain ⟨ins, hins, pmid, g, hg, hfm⟩ := hB2 m j (ih m (by omega)) rest1 hiso1
    exact ⟨_, g, hg, hfm⟩

lemma flagMap_head {n : ℕ} {g : Mat n} {ℓ ℓ' : Vec n} {L L' : List (Vec n)}
    (h : FlagMap g (ℓ :: L) (ℓ' :: L')) : ∃ c : ℂ, g *ᵥ ℓ = c • ℓ' := by
  have h1 := h 1
  simp only [spanTake, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
    or_false, Set.ofPred_eq_eq_singleton] at h1
  have : g *ᵥ ℓ ∈ Submodule.span ℂ {ℓ'} := by
    rw [← h1]
    exact ⟨ℓ, Submodule.mem_span_singleton_self ℓ, by simp [Matrix.toLin'_apply]⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
  exact ⟨c, hc.symm⟩

theorem unique_rep (hA : StepAUnique) (hB1 : StepB1Unique) (hB2 : StepB2Unique) (n : ℕ) :
    UniqueRep n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q g hg hfm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases p; cases q; rfl
  obtain ⟨ℓ, restp, hp, hℓ⟩ := head_normal p hn
  obtain ⟨ℓq, restq, hq, hℓq⟩ := head_normal q hn
  have hfm' := hfm
  rw [hp, hq] at hfm'
  obtain ⟨c, hc⟩ := flagMap_head hfm'
  have hpq := line_unique hg hℓ hℓq c hc
  subst hpq
  have hp' : (flagVecs p).head? = some ℓ := by rw [hp]; rfl
  have hq' : (flagVecs q).head? = some ℓ := by rw [hq]; rfl
  cases hℓ with
  | A k pos hk hk' =>
    obtain ⟨m, a, p', rfl, hak, hpA⟩ := eq_A_of_head p k pos hk hk' hp'
    obtain ⟨m', a', q', hm, hak', hqA⟩ := eq_A_of_head q k pos hk hk' hq'
    obtain rfl : m = m' := by omega
    obtain rfl : a = a' := Fin.ext (by omega)
    obtain rfl := eq_of_heq hpA
    obtain rfl := eq_of_heq hqA
    obtain ⟨g', hg', hfm2⟩ := hA m a pos p' q' g hg hfm
    rw [ih m (by omega) p' q' g' hg' hfm2]
  | B1 α hn' =>
    rcases eq_B1_of_head p α hn' hp' with ⟨rfl, hpl⟩ | ⟨s, σ, ε, rfl, hpB⟩ <;>
    rcases eq_B1_of_head q α hn' hq' with ⟨h1, hql⟩ | ⟨s', σ', ε', h1, hqB⟩
    · rw [eq_of_heq hpl, eq_of_heq hql]
    · omega
    · omega
    · obtain rfl : s = s' := by omega
      obtain rfl := eq_of_heq hpB
      obtain rfl := eq_of_heq hqB
      obtain ⟨rfl, rfl⟩ := hB1 s α σ σ' ε ε' g hg hfm
      rfl
  | B2 k hk hk' =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, ins, hins, pmid, rfl, hpB⟩ := eq_B2_of_head p j hk' hp'
    obtain ⟨m', ins', hins', qmid, hm, hqB⟩ := eq_B2_of_head q j hk' hq'
    obtain rfl : m = m' := by omega
    obtain rfl := eq_of_heq hpB
    obtain rfl := eq_of_heq hqB
    obtain ⟨rfl, rfl⟩ := hB2 m j (ih m (by omega)) ins ins' hins hins' pmid qmid g hg hfm
    rfl

/-- Theorem 8.6 of [MultOne] (classification) from the case steps. -/
theorem rsorbits_of_steps (hAe : StepAExists) (hAu : StepAUnique) (hB1e : StepB1Exists)
    (hB1u : StepB1Unique) (hB2e : StepB2Exists) (hB2u : StepB2Unique) {n : ℕ}
    (E : Fin (dd n) → Vec n) (hE : LinearIndependent ℂ E)
    (hiso : ∀ i j, form n (E i) (E j) = 0) :
    ∃! p : Rep n, ∃ g ∈ BL n, ∀ k ≤ dd n,
      (Submodule.span ℂ (E '' {i | (i : ℕ) < k})).map (Matrix.toLin' g) = fullFlag p k :=
  rsorbits_of (exists_rep hAe hB1e hB2e n) (unique_rep hAu hB1u hB2u n) E hE hiso

end AutomorphicPeriods.HCMultiplicityOne.RS
