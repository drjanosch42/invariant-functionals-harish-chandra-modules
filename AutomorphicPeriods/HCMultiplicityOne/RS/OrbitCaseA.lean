module

public import AutomorphicPeriods.HCMultiplicityOne.RS.OrbitMain
public import AutomorphicPeriods.HCMultiplicityOne.RS.LPCaseA

/-!
# Theorem 8.6 of [MultOne]: case (A)

Source: Lemma 8.5 of [MultOne] (A) and its proof and the
paragraph "(A) `g` acts on `W₁` by some `λ` …"; proof of Theorem 8.6 of [MultOne].

`W₁ = ℂ f_j`, `k = |j|`; `IA`/`RA` (from `LPCaseA.lean`) are the embedding `V' → V` and the
compression `V → V'` deleting the coordinates of `f_{±k}`.
* `liftA g'`: the element of `B_L` acting by `g' ∈ B_{L'}` on `V'` and trivially on `f_{±k}`
  ("the subgroup of `B_L` acting trivially on `f_{±k}`, which is `B_{L'}`");
* `stepA_exists`: project the flag to `W₁^⟂/W₁ ≅ V'`, apply the induction hypothesis, lift;
* `stepA_unique`: `ḡ = RA g IA ∈ B_{L'}` maps `p'` to `q'`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

lemma spanTake_cons_succ {n : ℕ} (x : Vec n) (L : List (Vec n)) (k : ℕ) :
    spanTake (x :: L) (k + 1) = Submodule.span ℂ {x} ⊔ spanTake L k := by
  simp only [spanTake, List.take_succ_cons, List.mem_cons]
  rw [show {v | v = x ∨ v ∈ L.take k} = insert x {v | v ∈ L.take k} from rfl, Submodule.span_insert]

lemma spanTake_le {n : ℕ} (L : List (Vec n)) (k : ℕ) : spanTake L k ≤ Submodule.span ℂ {v | v ∈ L} :=
  Submodule.span_mono fun _v hv => List.mem_of_mem_take hv

lemma sup_map_congr {n : ℕ} (W X : Submodule ℂ (Vec n)) (φ ψ : Vec n →ₗ[ℂ] Vec n)
    (h : ∀ v ∈ X, φ v - ψ v ∈ W) : W ⊔ X.map φ = W ⊔ X.map ψ := by
  have key : ∀ φ ψ : Vec n →ₗ[ℂ] Vec n, (∀ v ∈ X, φ v - ψ v ∈ W) → W ⊔ X.map φ ≤ W ⊔ X.map ψ := by
    intro φ ψ h
    refine sup_le le_sup_left ?_
    rintro _ ⟨v, hv, rfl⟩
    have : φ v = (φ v - ψ v) + ψ v := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h v hv))
      (Submodule.mem_sup_right ⟨v, hv, rfl⟩)
  refine le_antisymm (key φ ψ h) (key ψ φ fun v hv => ?_)
  rw [← neg_sub]; exact W.neg_mem (h v hv)

lemma LIL_cons_iff {n : ℕ} (x : Vec n) (L : List (Vec n)) :
    LIL (x :: L) ↔ LIL L ∧ x ∉ Submodule.span ℂ {v | v ∈ L} := by
  have e : (fun i : Fin (x :: L).length => (x :: L).get i) = Fin.cons x (fun i => L.get i) := by
    funext i
    induction i using Fin.cases <;> rfl
  unfold LIL
  rw [e, linearIndependent_finCons, Set.range_list_get]

lemma LIL_map_disjoint {n n' : ℕ} {L : List (Vec n)} (f : Vec n →ₗ[ℂ] Vec n')
    (hd : Disjoint (Submodule.span ℂ {v | v ∈ L}) (LinearMap.ker f)) (hL : LIL L) : LIL (L.map f) := by
  have hd' : Disjoint (Submodule.span ℂ (Set.range fun i : Fin L.length => L.get i)) (LinearMap.ker f) := by
    rwa [Set.range_list_get]
  have h := hL.map hd'
  have h' := h.comp (finCongr (List.length_map f : (L.map f).length = L.length))
    (finCongr _).injective
  unfold LIL
  convert h' using 1
  funext i
  simp

section CaseA

variable {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool)

lemma c0A_ne_zero : ((c0A a pos : Fin (m + 2 + 1)) : ℕ) ≠ 0 := by
  have := hkA a; rcases c0A_val a pos with h | h <;> have := hkA' a <;> omega

lemma sig_c0A_ne : sig (m + 2) (c0A a pos) ≠ c0A a pos := by
  intro h
  have := congrArg Fin.val h
  rw [sig_c0A_val] at this
  have := hkA' a; have := hkA a
  rcases c0A_val a pos with h | h <;> omega

lemma skip_ne_c0A (q : Fin (m + 1)) :
    (⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩ : Fin (m + 2 + 1)) ≠ c0A a pos ∧
    (⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩ : Fin (m + 2 + 1)) ≠ sig (m + 2) (c0A a pos) := by
  have h := skipA_ne m _ q (hkA a) (hkA' a) q.isLt
  have h1 := c0A_val a pos
  have h2 := sig_c0A_val a pos
  constructor <;> intro e <;> have := congrArg Fin.val e <;> simp only at this <;> omega

lemma exists_skip (x : Fin (m + 2 + 1)) (hx : x ≠ c0A a pos) (hx' : x ≠ sig (m + 2) (c0A a pos)) :
    ∃ q : Fin (m + 1), x = ⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩ := by
  have h1 := c0A_val a pos
  have h2 := sig_c0A_val a pos
  have hx1 : (x : ℕ) ≠ (c0A a pos : ℕ) := fun e => hx (Fin.ext e)
  have hx2 : (x : ℕ) ≠ (sig (m + 2) (c0A a pos) : ℕ) := fun e => hx' (Fin.ext e)
  obtain ⟨q, hq⟩ := skipA_surj m _ (hkA a) (hkA' a) x x.isLt (by omega) (by omega)
  exact ⟨q, Fin.ext hq⟩

/-- `v = IA (RA v) + v_c b_c + v_{c'} b_{c'}`, `c`, `c'` the coordinates of `f_{±k}`. -/
lemma decompA (v : Vec (m + 2)) :
    v = IA m ((a : ℕ) + 1) *ᵥ (RA m ((a : ℕ) + 1) *ᵥ v) + v (c0A a pos) • coord (m + 2) (c0A a pos) +
      v (sig (m + 2) (c0A a pos)) • coord (m + 2) (sig (m + 2) (c0A a pos)) := by
  have hne := sig_c0A_ne a pos
  have h1 := c0A_val a pos
  have h2 := sig_c0A_val a pos
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord_apply, IA_mulVec]
  by_cases hx : x = c0A a pos
  · subst hx
    rw [embedA_fidx m _ (hkA a) (hkA' a) _ _ (by omega), ite_eq_left rfl,
      ite_eq_right (fun e => hne (Fin.ext e).symm)]
    ring
  by_cases hx' : x = sig (m + 2) (c0A a pos)
  · subst hx'
    rw [embedA_fidx m _ (hkA a) (hkA' a) _ _ (by omega), ite_eq_left rfl,
      ite_eq_right (fun e => hne (Fin.ext e))]
    ring
  obtain ⟨q, rfl⟩ := exists_skip a pos x hx hx'
  rw [embedA_skip m _, RA_mulVec, ite_eq_right (fun e => hx (Fin.ext e)),
    ite_eq_right (fun e => hx' (Fin.ext e))]
  ring

lemma RA_coord_c0A : RA m ((a : ℕ) + 1) *ᵥ coord (m + 2) (c0A a pos) = 0 ∧
    RA m ((a : ℕ) + 1) *ᵥ coord (m + 2) (sig (m + 2) (c0A a pos)) = 0 := by
  constructor <;> funext q <;> rw [RA_mulVec, coord_apply, Pi.zero_apply, ite_eq_right] <;>
    intro e <;> have := skip_ne_c0A a pos q
  · exact this.1 (Fin.ext e)
  · exact this.2 (Fin.ext e)

lemma fvec_c0A : fvec (m + 2) ((a : ℕ) + 1) pos = coord (m + 2) (c0A a pos) := rfl

lemma form_c0A (v : Vec (m + 2)) :
    form (m + 2) (coord (m + 2) (c0A a pos)) v = v (sig (m + 2) (c0A a pos)) :=
  form_coord _ _ _ v

lemma form_c0A_sig (v : Vec (m + 2)) :
    form (m + 2) (coord (m + 2) (sig (m + 2) (c0A a pos))) v = v (c0A a pos) := by
  rw [form_coord _ _ (sig (m + 2) (c0A a pos)).isLt]
  congr 1
  rw [Fin.eta, sig_sig]

lemma form_IA_c0A (u : Vec m) : form (m + 2) (IA m ((a : ℕ) + 1) *ᵥ u) (coord (m + 2) (c0A a pos)) = 0 ∧
    form (m + 2) (IA m ((a : ℕ) + 1) *ᵥ u) (coord (m + 2) (sig (m + 2) (c0A a pos))) = 0 := by
  rw [form_comm, form_comm _ _ (coord _ _), form_c0A, form_c0A_sig, IA_mulVec]
  have h1 := c0A_val a pos
  have h2 := sig_c0A_val a pos
  exact ⟨embedA_fidx m _ (hkA a) (hkA' a) _ _ (by omega),
    embedA_fidx m _ (hkA a) (hkA' a) _ _ (by omega)⟩

/-- The form in the decomposition `decompA`. -/
lemma form_decompA (u v : Vec (m + 2)) :
    form (m + 2) u v = form m (RA m ((a : ℕ) + 1) *ᵥ u) (RA m ((a : ℕ) + 1) *ᵥ v) +
      u (c0A a pos) * v (sig (m + 2) (c0A a pos)) + u (sig (m + 2) (c0A a pos)) * v (c0A a pos) := by
  conv_lhs => rw [decompA a pos u]
  rw [form_add_left, form_add_left, form_smul_left, form_smul_left, form_c0A, form_c0A_sig,
    hadjA m _ (hkA' a)]

/-! #### The lift `B_{L'} → B_L` -/

/-- `g'` on `V'`, identity on `f_{±k}`. -/
noncomputable def liftA (g' : Mat m) : Mat (m + 2) :=
  IA m ((a : ℕ) + 1) * g' * RA m ((a : ℕ) + 1) +
    Matrix.diagonal fun x => if x = c0A a pos ∨ x = sig (m + 2) (c0A a pos) then 1 else 0

lemma liftA_mulVec (g' : Mat m) (v : Vec (m + 2)) :
    liftA a pos g' *ᵥ v = IA m ((a : ℕ) + 1) *ᵥ (g' *ᵥ (RA m ((a : ℕ) + 1) *ᵥ v)) +
      v (c0A a pos) • coord (m + 2) (c0A a pos) +
      v (sig (m + 2) (c0A a pos)) • coord (m + 2) (sig (m + 2) (c0A a pos)) := by
  have hne := sig_c0A_ne a pos
  have hD : (Matrix.diagonal fun x => if x = c0A a pos ∨ x = sig (m + 2) (c0A a pos) then (1 : ℂ) else 0)
      *ᵥ v = v (c0A a pos) • coord (m + 2) (c0A a pos) +
        v (sig (m + 2) (c0A a pos)) • coord (m + 2) (sig (m + 2) (c0A a pos)) := by
    funext x
    simp only [Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord_apply]
    by_cases h1 : x = c0A a pos
    · subst h1; rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right (fun e => hne (Fin.ext e).symm)]; ring
    by_cases h2 : x = sig (m + 2) (c0A a pos)
    · subst h2; rw [ite_eq_left (Or.inr rfl), ite_eq_left rfl, ite_eq_right (fun e => hne (Fin.ext e))]; ring
    rw [ite_eq_right (by tauto), ite_eq_right (fun e => h1 (Fin.ext e)), ite_eq_right (fun e => h2 (Fin.ext e))]
    ring
  rw [liftA, Matrix.add_mulVec, hD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (add_assoc _ _ _).symm

lemma IWR_skip (W : Mat m) (q q' : Fin (m + 1)) :
    (IA m ((a : ℕ) + 1) * W * RA m ((a : ℕ) + 1))
      ⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩ ⟨skipA m ((a : ℕ) + 1) q', skipA_lt m _ q' q'.isLt⟩
      = W q q' := by
  have hk := hkA a; have hk' := hkA' a
  have hinj : ∀ q1 q2 : Fin (m + 1), skipA m ((a : ℕ) + 1) q1 = skipA m ((a : ℕ) + 1) q2 → q1 = q2 :=
    fun q1 q2 h => Fin.ext (skipA_inj m _ _ _ h)
  rw [Matrix.mul_apply, Finset.sum_eq_single q']
  · rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · simp [IA, RA]
    · intro b _ hb
      rw [IA, ite_eq_right (fun h => hb (hinj _ _ h).symm), zero_mul]
    · simp
  · intro b _ hb
    rw [RA, Matrix.transpose_apply, IA, ite_eq_right (fun h => hb (hinj _ _ h.symm)), mul_zero]
  · simp

lemma diag_c0A (x y : Fin (m + 2 + 1)) (hxy : x ≠ y) :
    (Matrix.diagonal fun x => if x = c0A a pos ∨ x = sig (m + 2) (c0A a pos) then (1 : ℂ) else 0) x y = 0 :=
  Matrix.diagonal_apply_ne _ hxy

/-- `∏_x f x = f(c) f(c') ∏_q f(skip q)`. -/
lemma prod_skipA (f : Fin (m + 2 + 1) → ℂ) :
    ∏ x, f x = f (c0A a pos) * f (sig (m + 2) (c0A a pos)) *
      ∏ q : Fin (m + 1), f ⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩ := by
  have hk := hkA a; have hk' := hkA' a
  set s : Fin (m + 1) → Fin (m + 2 + 1) := fun q => ⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩
  have hinj : Function.Injective s := fun q1 q2 h =>
    Fin.ext (skipA_inj m _ _ _ (congrArg Fin.val h))
  have hne := sig_c0A_ne a pos
  have hcompl : (Finset.univ \ Finset.univ.image s) = {c0A a pos, sig (m + 2) (c0A a pos)} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      obtain ⟨q, hq⟩ := exists_skip a pos x h'.1 h'.2
      exact h q hq.symm
    · rintro (rfl | rfl) q hq
      · exact (skip_ne_c0A a pos q).1 hq
      · exact (skip_ne_c0A a pos q).2 hq
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image s)), hcompl,
    Finset.prod_pair (Ne.symm hne), Finset.prod_image fun q1 _ q2 _ h => hinj h]

lemma liftA_mem_BL {g' : Mat m} (hg' : g' ∈ BL m) : liftA a pos g' ∈ BL (m + 2) := by
  have hk := hkA a; have hk' := hkA' a
  have hne := sig_c0A_ne a pos
  have h0 := c0A_ne_zero a pos
  have hs0 : ((sig (m + 2) (c0A a pos) : Fin (m + 2 + 1)) : ℕ) ≠ 0 := sig_ne_zero _ _ h0
  -- entries
  have hentry : ∀ x y : Fin (m + 2 + 1), liftA a pos g' x y ≠ (if x = y then 1 else 0) →
      ∃ q q' : Fin (m + 1), x = ⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩ ∧
        y = ⟨skipA m ((a : ℕ) + 1) q', skipA_lt m _ q' q'.isLt⟩ := by
    intro x y hxy
    by_contra hno
    apply hxy
    rw [liftA, Matrix.add_apply]
    have hI : (IA m ((a : ℕ) + 1) * g' * RA m ((a : ℕ) + 1)) x y = 0 := by
      by_contra hI
      obtain ⟨q, q', h1, h2, -⟩ := IWR_entry m _ g' x y hI
      exact hno ⟨q, q', Fin.ext h1, Fin.ext h2⟩
    rw [hI, zero_add]
    by_cases e : x = y
    · subst e
      rw [Matrix.diagonal_apply_eq, ite_eq_left rfl, ite_eq_left]
      by_contra hc
      push Not at hc
      obtain ⟨q, hq⟩ := exists_skip a pos x hc.1 hc.2
      exact hno ⟨q, q, hq, hq⟩
    · rw [Matrix.diagonal_apply_ne _ e, ite_eq_right e]
  have hlow : ∀ x y : Fin (m + 2 + 1), y < x → liftA a pos g' x y = 0 := by
    intro x y hxy
    by_contra hne0
    obtain ⟨q, q', rfl, rfl⟩ := hentry x y (by rw [ite_eq_right (ne_of_gt hxy)]; exact hne0)
    rw [liftA, Matrix.add_apply, IWR_skip, diag_c0A a pos _ _ (ne_of_gt hxy), add_zero] at hne0
    apply hne0
    apply hg'.2.2.2.2
    by_contra hc
    rcases eq_or_lt_of_le (not_lt.mp hc) with e | e
    · subst e; exact absurd hxy (lt_irrefl _)
    · have := skipA_mono m ((a : ℕ) + 1) _ _ e; rw [Fin.lt_def] at hxy; simp only at hxy; omega
  have hdiag : ∀ q : Fin (m + 1), liftA a pos g' ⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩
      ⟨skipA m ((a : ℕ) + 1) q, skipA_lt m _ q q.isLt⟩ = g' q q := by
    intro q
    rw [liftA, Matrix.add_apply, IWR_skip, Matrix.diagonal_apply_eq, ite_eq_right, add_zero]
    have := skip_ne_c0A a pos q
    tauto
  have hdc : liftA a pos g' (c0A a pos) (c0A a pos) = 1 := by
    rw [liftA, Matrix.add_apply, Matrix.diagonal_apply_eq, ite_eq_left (Or.inl rfl)]
    have : (IA m ((a : ℕ) + 1) * g' * RA m ((a : ℕ) + 1)) (c0A a pos) (c0A a pos) = 0 := by
      by_contra hI
      obtain ⟨q, q', h1, -, -⟩ := IWR_entry m _ g' _ _ hI
      exact (skip_ne_c0A a pos q).1 (Fin.ext h1.symm)
    rw [this, zero_add]
  have hdc' : liftA a pos g' (sig (m + 2) (c0A a pos)) (sig (m + 2) (c0A a pos)) = 1 := by
    rw [liftA, Matrix.add_apply, Matrix.diagonal_apply_eq, ite_eq_left (Or.inr rfl)]
    have : (IA m ((a : ℕ) + 1) * g' * RA m ((a : ℕ) + 1)) (sig (m + 2) (c0A a pos))
        (sig (m + 2) (c0A a pos)) = 0 := by
      by_contra hI
      obtain ⟨q, q', h1, -, -⟩ := IWR_entry m _ g' _ _ hI
      exact (skip_ne_c0A a pos q).2 (Fin.ext h1.symm)
    rw [this, zero_add]
  refine ⟨?_, ?_, ?_, ?_, hlow⟩
  · rw [Matrix.det_of_isUpperTriangular (fun x y h => hlow x y h), prod_skipA a pos, hdc, hdc',
      one_mul, one_mul]
    simp_rw [hdiag]
    rw [← Matrix.det_of_isUpperTriangular (BL_upper hg'), hg'.1]
  · rw [orth_iff]
    refine adj_mul_of_form fun u v => ?_
    have hc := RA_coord_c0A a pos
    have hRI := RA_IA m ((a : ℕ) + 1)
    have hR : ∀ w : Vec m, RA m ((a : ℕ) + 1) *ᵥ (IA m ((a : ℕ) + 1) *ᵥ w) = w := by
      intro w; rw [Matrix.mulVec_mulVec, hRI, Matrix.one_mulVec]
    have hval : ∀ (w : Vec (m + 2)) (x : Fin (m + 2 + 1)), (x = c0A a pos ∨ x = sig (m + 2) (c0A a pos)) →
        (liftA a pos g' *ᵥ w) x = w x := by
      intro w x hx
      rw [liftA_mulVec, IA_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord_apply]
      have h1 := c0A_val a pos
      have h2 := sig_c0A_val a pos
      rcases hx with rfl | rfl
      · rw [embedA_fidx m _ hk hk' _ _ (by omega), ite_eq_left rfl, ite_eq_right (fun e => hne (Fin.ext e).symm)]
        ring
      · rw [embedA_fidx m _ hk hk' _ _ (by omega), ite_eq_left rfl, ite_eq_right (fun e => hne (Fin.ext e))]
        ring
    have hRl : ∀ w : Vec (m + 2), RA m ((a : ℕ) + 1) *ᵥ (liftA a pos g' *ᵥ w) =
        g' *ᵥ (RA m ((a : ℕ) + 1) *ᵥ w) := by
      intro w
      rw [liftA_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hc.1, hc.2, hR]
      simp
    rw [form_decompA a pos, form_decompA a pos u v, hRl, hRl, form_orth ((orth_iff m g').mp hg'.2.1),
      hval u _ (Or.inl rfl), hval u _ (Or.inr rfl), hval v _ (Or.inl rfl), hval v _ (Or.inr rfl)]
  · rw [liftA_mulVec]
    have he0 : RA m ((a : ℕ) + 1) *ᵥ e0 (m + 2) = e0 m := by
      funext q
      rw [RA_mulVec]
      by_cases hq : (q : ℕ) = 0
      · have h' : skipA m ((a : ℕ) + 1) q = 0 := (skipA_zero_iff m _ q).mpr hq
        simp only [e0, coord_apply]
        rw [ite_eq_left h', ite_eq_left hq]
      · have h' : skipA m ((a : ℕ) + 1) q ≠ 0 := fun e => hq ((skipA_zero_iff m _ q).mp e)
        simp only [e0, coord_apply]
        rw [ite_eq_right h', ite_eq_right hq]
    have hIe : IA m ((a : ℕ) + 1) *ᵥ e0 m = e0 (m + 2) := by
      have hs00 : skipA m ((a : ℕ) + 1) ((0 : Fin (m + 1)) : ℕ) = 0 := (skipA_zero_iff m _ 0).mpr rfl
      rw [IA_mulVec, embedA_expand, Finset.sum_eq_single 0]
      · have h0' : skipA m ((a : ℕ) + 1) 0 = 0 := by unfold skipA; rw [ite_eq_left rfl]
        simp [e0, coord, h0']
      · intro b _ hb
        rw [show e0 m b = 0 from by rw [e0, coord_apply, ite_eq_right (show ¬ ((b : ℕ) = 0) from fun e => hb (Fin.ext e))], zero_smul]
      · simp
    have hz : e0 (m + 2) (c0A a pos) = 0 := by rw [e0, coord_apply, ite_eq_right h0]
    have hz' : e0 (m + 2) (sig (m + 2) (c0A a pos)) = 0 := by rw [e0, coord_apply, ite_eq_right hs0]
    rw [he0, hg'.2.2.1, hIe, hz, hz', zero_smul, zero_smul, add_zero, add_zero]
  · intro y hy
    rw [liftA, Matrix.add_apply, Matrix.diagonal_apply_ne _ (fun e => hy (by rw [← e]; rfl)), add_zero]
    by_contra hI
    obtain ⟨q, q', h1, h2, h3⟩ := IWR_entry m _ g' 0 y hI
    have hq : (q : ℕ) = 0 := (skipA_zero_iff m _ q).mp h1.symm
    have hq' : (q' : ℕ) ≠ 0 := fun e => hy (by rw [h2, (skipA_zero_iff m _ q').mpr e])
    have : q = 0 := Fin.ext hq
    subst this
    exact h3 (hg'.2.2.2.1 q' hq')

end CaseA

end AutomorphicPeriods.HCMultiplicityOne.RS
