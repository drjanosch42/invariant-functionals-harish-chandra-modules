module

public import AutomorphicPeriods.HCMultiplicityOne.RS.LPTransport

/-!
# Theorem 8.6 of [MultOne]: the group `B_L` and maps of flags

Source: Section 8.1 of [MultOne] (`B_L`), proof of
Theorem 8.6 of [MultOne].

* `B_L` is a group: `one_mem_BL`, `mul_mem_BL`, `BLinv_mem` (`g⁻¹ = G gᵀ G`).
* `FlagMap g L L'`: `g` maps the flag spanned by the prefixes of `L` onto that of `L'`.
* `rsorbits_of`: the statement of Theorem 8.6 of [MultOne] (classification) from an existence
  and a uniqueness
  statement over lists of vectors ("every orbit contains" / "distinct orbits").
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

attribute [local instance high] AutomorphicPeriods.Common.neZero_succ in
/-- `B_L`: elements of `SO(V)` fixing `e₀` and preserving every `V_k = ⟨b₁,…,b_k⟩`, as matrices in
the coordinate basis. -/
def BL (n : ℕ) : Set (Mat n) :=
  {g | g.det = 1 ∧ gᵀ * gram n * g = gram n ∧ g *ᵥ e0 n = e0 n ∧
    (∀ y : Fin (n + 1), (y : ℕ) ≠ 0 → g 0 y = 0) ∧ ∀ x y : Fin (n + 1), y < x → g x y = 0}

/-! ### The form and orthogonal matrices -/

lemma gram_mul_gram (n : ℕ) : gram n * gram n = 1 := by
  ext x y
  simp only [Matrix.mul_apply, gram_eq, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (sig n x)]
  · simp only [ite_true]
    by_cases h : x = y
    · subst h; simp [sig_sig]
    · rw [ite_eq_right (fun e => h (by rw [e, sig_sig])), ite_eq_right h]
  · intro b _ hb; rw [ite_eq_right hb]; split_ifs <;> rfl
  · simp

/-- `gᵀ G g = G` iff `g† g = 1`. -/
lemma orth_iff (n : ℕ) (g : Mat n) : gᵀ * gram n * g = gram n ↔ adj n g * g = 1 := by
  have e : adj n g * g = gram n * (gᵀ * gram n * g) := by
    simp only [adj, Matrix.mul_assoc]
  constructor
  · intro h; rw [e, h, gram_mul_gram]
  · intro h
    rw [e] at h
    have := congrArg (gram n * ·) h
    simp only [← Matrix.mul_assoc, gram_mul_gram, Matrix.one_mul, Matrix.mul_one] at this
    simpa only [Matrix.mul_assoc] using this

lemma form_orth {n : ℕ} {g : Mat n} (h : adj n g * g = 1) (u v : Vec n) :
    form n (g *ᵥ u) (g *ᵥ v) = form n u v := by
  rw [form_adj, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma adj_mul_of_form {n : ℕ} {g : Mat n} (h : ∀ u v, form n (g *ᵥ u) (g *ᵥ v) = form n u v) :
    adj n g * g = 1 := by
  refine mat_ext_mulVec _ _ fun v => ?_
  rw [Matrix.one_mulVec, ← sub_eq_zero]
  refine form_eq_zero_left _ fun u => ?_
  rw [form_sub_right, ← Matrix.mulVec_mulVec, ← form_adj, h, sub_self]

/-! ### `B_L` is a group -/

/-- The inverse `g† = G gᵀ G` of an orthogonal matrix. -/
def BLinv (n : ℕ) (g : Mat n) : Mat n := adj n g

lemma BLinv_mul {n : ℕ} {g : Mat n} (hg : gᵀ * gram n * g = gram n) : BLinv n g * g = 1 :=
  (orth_iff n g).mp hg

lemma mul_BLinv {n : ℕ} {g : Mat n} (hg : gᵀ * gram n * g = gram n) : g * BLinv n g = 1 :=
  mul_eq_one_comm.mp (BLinv_mul hg)

lemma one_mem_BL (n : ℕ) : (1 : Mat n) ∈ BL n := by
  refine ⟨Matrix.det_one, ?_, Matrix.one_mulVec _, ?_, ?_⟩
  · rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  · intro y hy
    rw [Matrix.one_apply_ne]
    intro h; apply hy; rw [← h]; rfl
  · intro x y h
    exact Matrix.one_apply_ne (ne_of_gt h)

lemma mul_mem_BL {n : ℕ} {g h : Mat n} (hg : g ∈ BL n) (hh : h ∈ BL n) : g * h ∈ BL n := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hh
  refine ⟨by rw [Matrix.det_mul, g1, h1, mul_one], ?_, ?_, ?_, ?_⟩
  · have e : (g * h)ᵀ * gram n * (g * h) = hᵀ * (gᵀ * gram n * g) * h := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, g2, h2]
  · rw [← Matrix.mulVec_mulVec, h3, g3]
  · intro y hy
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : (z : ℕ) = 0
    · have : z = 0 := Fin.ext hz
      subst this
      rw [h4 y hy, mul_zero]
    · rw [g4 z hz, zero_mul]
  · intro x y hxy
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rcases lt_or_ge z x with hz | hz
    · rw [g5 x z hz, zero_mul]
    · rw [h5 z y (lt_of_lt_of_le hxy hz), mul_zero]

lemma e0_eq_single (n : ℕ) : e0 n = Pi.single 0 1 := by
  funext x
  by_cases h : x = 0
  · subst h; simp [e0, coord]
  · rw [Pi.single_eq_of_ne h]
    simp only [e0, coord]
    rw [ite_eq_right (fun e => h (Fin.ext (by simpa using e)))]

lemma BL_col0 {n : ℕ} {g : Mat n} (hg : g ∈ BL n) (x : Fin (n + 1)) : g x 0 = if x = 0 then 1 else 0 := by
  have := congrFun hg.2.2.1 x
  rw [e0_eq_single, Matrix.mulVec_single_one] at this
  rw [Pi.single_apply] at this
  exact this

lemma BLinv_mem {n : ℕ} {g : Mat n} (hg : g ∈ BL n) : BLinv n g ∈ BL n := by
  have hinv := BLinv_mul hg.2.1
  have hinv' := mul_BLinv hg.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Matrix.det hinv
    rw [Matrix.det_mul, hg.1, mul_one, Matrix.det_one] at this
    exact this
  · rw [orth_iff, BLinv, adj_adj]
    exact hinv' 
  · have := congrArg (BLinv n g *ᵥ ·) hg.2.2.1
    simp only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
    exact this.symm
  · intro y hy
    unfold BLinv
    rw [adj_apply, sig_zero, BL_col0 hg, ite_eq_right]
    intro h; exact sig_ne_zero n y hy (by rw [h]; rfl)
  · intro x y hxy
    unfold BLinv
    rw [adj_apply]
    have hx : (x : ℕ) ≠ 0 := by
      have : (y : ℕ) < x := hxy; omega
    by_cases hy : (y : ℕ) = 0
    · have : y = 0 := Fin.ext hy
      subst this
      rw [sig_zero]
      exact hg.2.2.2.1 _ (sig_ne_zero n x hx)
    · apply hg.2.2.2.2
      show ((sig n x : Fin (n + 1)) : ℕ) < sig n y
      rw [sig_val n x hx, sig_val n y hy]
      have : (y : ℕ) < x := hxy
      have := x.isLt
      omega

/-! ### Maps of flags -/

/-- The span of the first `k` vectors of `L`. -/
noncomputable def spanTake {n : ℕ} (L : List (Vec n)) (k : ℕ) : Submodule ℂ (Vec n) :=
  Submodule.span ℂ {v | v ∈ L.take k}

/-- `g` maps the flag of `L` (spans of prefixes) onto that of `L'`. -/
def FlagMap {n : ℕ} (g : Mat n) (L L' : List (Vec n)) : Prop :=
  ∀ k, (spanTake L k).map (Matrix.toLin' g) = spanTake L' k

lemma FlagMap.one {n : ℕ} (L : List (Vec n)) : FlagMap 1 L L := by
  intro k
  rw [Matrix.toLin'_one, Submodule.map_id]

lemma FlagMap.trans {n : ℕ} {g h : Mat n} {L L' L'' : List (Vec n)} (h1 : FlagMap g L L')
    (h2 : FlagMap h L' L'') : FlagMap (h * g) L L'' := by
  intro k
  rw [Matrix.toLin'_mul, Submodule.map_comp, h1 k, h2 k]

lemma FlagMap.symm {n : ℕ} {g : Mat n} {L L' : List (Vec n)} (hg : gᵀ * gram n * g = gram n)
    (h : FlagMap g L L') : FlagMap (BLinv n g) L' L := by
  intro k
  rw [← h k, ← Submodule.map_comp, ← Matrix.toLin'_mul, BLinv_mul hg, Matrix.toLin'_one,
    Submodule.map_id]

/-- An isotropic flag of `Q(V)` given by vectors. -/
def IsoList (n : ℕ) (L : List (Vec n)) : Prop :=
  L.length = dd n ∧ LIL L ∧ ∀ u ∈ L, ∀ v ∈ L, form n u v = 0

lemma isoList_flagVecs {n : ℕ} (p : Rep n) : IsoList n (flagVecs p) :=
  ⟨flagVecs_length p, flagVecs_linearIndependent p, flagVecs_isotropic p⟩

lemma take_ofFn_set {α : Type*} {d : ℕ} (E : Fin d → α) (k : ℕ) :
    {v | v ∈ (List.ofFn E).take k} = E '' {i | (i : ℕ) < k} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_iff_getElem, List.length_take,
    List.length_ofFn, List.getElem_take, List.getElem_ofFn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, by simp only; omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩

lemma isoList_ofFn {n : ℕ} (E : Fin (dd n) → Vec n) (hE : LinearIndependent ℂ E)
    (hiso : ∀ i j, form n (E i) (E j) = 0) : IsoList n (List.ofFn E) := by
  refine ⟨List.length_ofFn, ?_, ?_⟩
  · unfold LIL
    have e : (fun i : Fin (List.ofFn E).length => (List.ofFn E).get i) =
        E ∘ finCongr List.length_ofFn := by
      funext i
      simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
      rfl
    rw [e]
    exact hE.comp _ (finCongr _).injective
  · intro u hu v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact hiso i j

/-- Reduction of Theorem 8.6 of [MultOne] (classification) to existence and uniqueness over
lists. -/
lemma rsorbits_of {n : ℕ}
    (hex : ∀ L, IsoList n L → ∃ p : Rep n, ∃ g ∈ BL n, FlagMap g L (flagVecs p))
    (huniq : ∀ (p q : Rep n) (g : Mat n), g ∈ BL n → FlagMap g (flagVecs p) (flagVecs q) → p = q)
    (E : Fin (dd n) → Vec n) (hE : LinearIndependent ℂ E)
    (hiso : ∀ i j, form n (E i) (E j) = 0) :
    ∃! p : Rep n, ∃ g ∈ BL n, ∀ k ≤ dd n,
      (Submodule.span ℂ (E '' {i | (i : ℕ) < k})).map (Matrix.toLin' g) = fullFlag p k := by
  have hspan : ∀ k, Submodule.span ℂ (E '' {i | (i : ℕ) < k}) = spanTake (List.ofFn E) k := by
    intro k; rw [spanTake, take_ofFn_set]
  have hfull : ∀ (p : Rep n) k, k ≤ dd n → fullFlag p k = spanTake (flagVecs p) k := by
    intro p k hk; rw [fullFlag, ite_eq_left hk]; rfl
  have htake : ∀ (L : List (Vec n)) k, L.length = dd n → dd n ≤ k → spanTake L k = spanTake L (dd n) := by
    intro L k hL hk
    rw [spanTake, spanTake, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have hFM : ∀ (p : Rep n) (g : Mat n), FlagMap g (List.ofFn E) (flagVecs p) ↔
      ∀ k ≤ dd n, (Submodule.span ℂ (E '' {i | (i : ℕ) < k})).map (Matrix.toLin' g) = fullFlag p k := by
    intro p g
    constructor
    · intro h k hk; rw [hspan, hfull p k hk]; exact h k
    · intro h k
      rcases le_or_gt k (dd n) with hk | hk
      · rw [← hspan, ← hfull p k hk]; exact h k hk
      · rw [htake _ k List.length_ofFn hk.le, htake _ k (flagVecs_length p) hk.le, ← hspan,
          ← hfull p _ le_rfl]
        exact h _ le_rfl
  obtain ⟨p, g, hg, hpg⟩ := hex _ (isoList_ofFn E hE hiso)
  refine ⟨p, ⟨g, hg, (hFM p g).mp hpg⟩, ?_⟩
  rintro q ⟨g', hg', hq⟩
  have hq' := (hFM q g').mpr hq
  exact (huniq p q _ (mul_mem_BL hg' (BLinv_mem hg)) ((FlagMap.symm hg.2.1 hpg).trans hq')).symm

end AutomorphicPeriods.HCMultiplicityOne.RS
