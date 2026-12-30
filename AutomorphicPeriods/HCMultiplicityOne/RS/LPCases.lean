module

public import AutomorphicPeriods.HCMultiplicityOne.RS.LPBasic

/-!
# Theorem 8.10 of [MultOne]: forms, base cases, case (B1), the torus of (A), (B2)

Source: Theorem 8.10 of [MultOne].
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix

/-! #### The form as a bilinear form -/

lemma form_add_right (n : ℕ) (u v v' : Vec n) : form n u (v + v') = form n u v + form n u v' := by
  rw [form_comm, form_add_left, form_comm, form_comm n v']

lemma form_smul_right (n : ℕ) (c : ℂ) (u v : Vec n) : form n u (c • v) = c * form n u v := by
  rw [form_comm, form_smul_left, form_comm]

/-- `( , )` as a bilinear form. -/
noncomputable def formB (n : ℕ) : LinearMap.BilinForm ℂ (Vec n) :=
  LinearMap.mk₂ ℂ (form n) (form_add_left n) (form_smul_left n) (form_add_right n)
    (form_smul_right n)

lemma formB_apply (n : ℕ) (u v : Vec n) : formB n u v = form n u v := rfl

lemma form_right_coord (n : ℕ) (u : Vec n) (i : Fin (n + 1)) :
    form n u (coord n (sig n i)) = u i := by
  rw [form_comm, form_coord _ _ (sig n i).isLt]
  simp [sig_sig]

lemma form_eq_zero_right {n : ℕ} (u : Vec n) (h : ∀ v, form n u v = 0) : u = 0 := by
  funext i
  rw [← form_right_coord n u i]
  exact h _

lemma form_eq_zero_left {n : ℕ} (v : Vec n) (h : ∀ u, form n u v = 0) : v = 0 :=
  form_eq_zero_right v fun u => by rw [form_comm]; exact h u

lemma mem_orth_span {n : ℕ} (S : Set (Vec n)) (v : Vec n) :
    v ∈ orth n (Submodule.span ℂ S) ↔ ∀ w ∈ S, form n w v = 0 := by
  constructor
  · intro h w hw
    exact h w (Submodule.subset_span hw)
  · intro h w hw
    have : Submodule.span ℂ S ≤ LinearMap.ker ((formB n).flip v) := by
      rw [Submodule.span_le]
      intro x hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      exact h x hx
    have := this hw
    simpa [formB_apply] using this

lemma orth_eq_orthogonal (n : ℕ) (W : Submodule ℂ (Vec n)) :
    orth n W = (formB n).orthogonal W := by
  ext v
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

lemma formB_nondegenerate (n : ℕ) : (formB n).Nondegenerate :=
  ⟨fun u hu => form_eq_zero_right u fun v => hu v, fun v hv => form_eq_zero_left v fun u => hv u⟩

/-- For `n` odd the isotropic flag of `p` is maximal isotropic: `W_d^⟂ = W_d`. -/
lemma orth_span_flag {n : ℕ} (p : Rep n) (hn : n + 1 = 2 * dd n) :
    orth n (Submodule.span ℂ {v | v ∈ flagVecs p}) = Submodule.span ℂ {v | v ∈ flagVecs p} := by
  set W := Submodule.span ℂ {v | v ∈ flagVecs p}
  have hW : W = Submodule.span ℂ (Set.range (flagVecs p).get) := by
    rw [Set.range_list_get]
  have hd : Module.finrank ℂ W = dd n := by
    rw [hW, finrank_span_eq_card (flagVecs_linearIndependent p), Fintype.card_fin,
      flagVecs_length]
  have hle : W ≤ orth n W := by
    intro u hu
    rw [mem_orth_span]
    intro w hw
    have : Submodule.span ℂ {v | v ∈ flagVecs p} ≤ LinearMap.ker ((formB n) w) := by
      rw [Submodule.span_le]
      intro x hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker, formB_apply]
      exact flagVecs_isotropic p w hw x hx
    simpa [formB_apply] using this hu
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [orth_eq_orthogonal, LinearMap.BilinForm.finrank_orthogonal (formB_nondegenerate n), hd]
  simp only [Module.finrank_fin_fun]
  omega

/-! #### Open representatives and rank zero -/

lemma pair_of_rk_zero {n : ℕ} (h : rk n = 0) (φ : Fin (rk n) → ℤ) (x : Fin (n + 1)) :
    pair n φ x = 0 := by
  unfold pair
  refine Finset.sum_eq_zero fun a _ => ?_
  exact absurd a.isLt (by omega)

lemma goodPhi_rk_zero {n : ℕ} (p : Rep n) (h : rk n = 0)
    (hN : PairsGE (0 : Fin (rk n) → ℤ) (Nstar p) 1) (hZ : PairsGE (0 : Fin (rk n) → ℤ) (Zsp p) 1) :
    GoodPhi p 0 := by
  have hTC : TCcoords p = ∅ := Set.eq_empty_of_forall_notMem fun a _ => absurd a.isLt (by omega)
  have hS : {a : Fin (rk n) | (0 : Fin (rk n) → ℤ) a ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun a _ => absurd a.isLt (by omega)
  refine ⟨by rw [hS, hTC], ?_, hN, hZ, ?_, ?_⟩
  · rw [hTC]
    simp
  · intro X _ x y _; rw [pair_of_rk_zero h, pair_of_rk_zero h]; simp
  · intro X _ x y _; rw [pair_of_rk_zero h, pair_of_rk_zero h]; simp

lemma stab_one {n : ℕ} (p : Rep n) : Stabilizes p 1 := by
  intro k _ v hv
  rwa [Matrix.one_mulVec]

lemma up_pt (X : Mat 0) (hX : X ∈ up Rep.pt) : X = 0 := by
  have h1 : ∀ v : Vec 0, v ∈ fullFlag Rep.pt 1 := by
    intro v
    unfold fullFlag
    rw [ite_eq_right (by simp [dd])]
    intro w hw
    simp only [flagVecs, List.take_nil, List.not_mem_nil, Set.ofPred_false,
      Submodule.span_empty, Submodule.mem_bot] at hw
    rw [hw]
    simp [form]
  have h0 : fullFlag Rep.pt 0 = ⊥ := by
    unfold fullFlag
    simp [flagVecs]
  have hv := hX 1 le_rfl le_rfl (fun _ => 1) (h1 _)
  rw [Nat.sub_self, h0, Submodule.mem_bot] at hv
  ext x y
  have hx : x = 0 := Fin.ext (by have := x.isLt; simp)
  have hy : y = 0 := Fin.ext (by have := y.isLt; simp)
  subst hx hy
  have := congrFun hv 0
  simpa [Matrix.mulVec, dotProduct] using this

lemma goodPhi_pt : GoodPhi Rep.pt 0 := by
  refine goodPhi_rk_zero Rep.pt rfl ?_ ?_
  · intro X hX x y hne
    exact absurd (by rw [up_pt X hX.1.1]; rfl) hne
  · intro X hX x y hne
    exact absurd (by rw [up_pt X hX.1.1]; rfl) hne

lemma goodPhi_line (α : Bool) : GoodPhi (Rep.line α) 0 := by
  have hu0 : (sgnI α • f0 1) 0 = 0 := by simp [f0, coord]
  have h := rsnegative (Rep.line α) (sgnI α • f0 1) hu0 rfl 0
    (fun z => by rw [cochar_zero]; exact stab_one _)
    (fun i k _ _ => by rw [pair_of_rk_zero rfl, pair_of_rk_zero rfl])
  have h' := h.2.2.2.2 (fun i k hi hik => by
    have := k.isLt; have : (i : ℕ) < k := hik; omega)
  exact goodPhi_rk_zero _ rfl h'.1 h'.2.1

/-! #### Case (B1) -/

lemma good_B1 (s : ℕ) (α : Bool) (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool)
    (t : Fin (rk (2 * s + 3)) → ℂˣ) :
    Good (torusElt (2 * s + 3) t) (flagVecs (Rep.B1 s α σ ε)) := by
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
      have hr : rk (2 * s + 3) + 1 = s + 2 := by simp only [rk]; omega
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

lemma TC_B1 (s : ℕ) (α : Bool) (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool) :
    TCcoords (Rep.B1 s α σ ε) = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  rw [mem_TC_iff]
  exact fun z => good_B1 s α σ ε _

/-- The cocharacter of case (B1): `∑ (r+1-a) e_a^∨` (1-based `a`). -/
def phiB1 (s : ℕ) : Fin (rk (2 * s + 3)) → ℤ := fun a => (s : ℤ) + 1 - a

lemma pair_phiB1 (s : ℕ) (x : Fin (2 * s + 3 + 1)) (hx : 1 ≤ (x : ℕ)) :
    pair (2 * s + 3) (phiB1 s) x = (s : ℤ) + 2 - (x : ℕ) := by
  have hxl := x.isLt
  have hr : rk (2 * s + 3) = s + 1 := by simp only [rk]; omega
  by_cases h1 : (x : ℕ) ≤ s + 1
  · rw [pair_pos _ _ x ⟨(x : ℕ) - 1, by rw [hr]; omega⟩ (by simp only; omega)]
    simp only [phiB1]; push_cast [show (1 : ℕ) ≤ x from hx]; ring
  by_cases h2 : (x : ℕ) = s + 2
  · rw [pair_mid _ _ x (fun a => by have := a.isLt; omega)]
    rw [h2]; push_cast; ring
  · rw [pair_neg _ _ x ⟨2 * s + 3 - (x : ℕ), by rw [hr]; omega⟩ (by simp only; omega)]
    simp only [phiB1]
    have : ((2 * s + 3 - (x : ℕ) : ℕ) : ℤ) = 2 * s + 3 - (x : ℕ) := by omega
    rw [this]; ring

lemma goodPhi_B1 (s : ℕ) (α : Bool) (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool) :
    GoodPhi (Rep.B1 s α σ ε) (phiB1 s) := by
  have hr : rk (2 * s + 3) = s + 1 := by simp only [rk]; omega
  have hTC := TC_B1 s α σ ε
  have hu0 : (sgnI α • f0 (2 * s + 3)) 0 = 0 := by simp [f0, coord]
  have hstab : ∀ z : ℂˣ, Stabilizes (Rep.B1 s α σ ε) (cochar _ (phiB1 s) z) :=
    stab_of_support _ _ (fun a ha => absurd (hTC ▸ Set.mem_univ a) ha)
  have h := rsnegative (Rep.B1 s α σ ε) (sgnI α • f0 (2 * s + 3)) hu0 rfl (phiB1 s) hstab
    (fun i k hi hik => by
      rw [pair_phiB1 s i hi, pair_phiB1 s k (le_trans hi hik)]
      have : (i : ℕ) ≤ k := hik
      omega)
  have h' := h.2.2.2.2 (fun i k hi hik => by
    rw [pair_phiB1 s i hi, pair_phiB1 s k (by have : (i : ℕ) < k := hik; omega)]
    have : (i : ℕ) < k := hik
    omega)
  have hcard : Nat.card (TCcoords (Rep.B1 s α σ ε)) = s + 1 := by
    rw [hTC, Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin, hr]
  refine ⟨?_, ?_, h'.1, h'.2.1, h.2.2.1, fun X hX x y hne => le_trans (by norm_num)
    (h'.2.2 X hX x y hne)⟩
  · rw [hTC]
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, phiB1]
    have := a.isLt
    omega
  · rw [hcard, hTC]
    refine ⟨fun a _ => ?_, fun a _ b _ hab => ?_, fun k hk => ?_⟩
    · have := a.isLt
      simp only [phiB1, Set.mem_Icc]
      omega
    · simp only [phiB1] at hab
      have := a.isLt; have := b.isLt
      exact Fin.ext (by omega)
    · simp only [Set.mem_Icc] at hk
      refine ⟨⟨s + 1 - k, by omega⟩, Set.mem_univ _, ?_⟩
      simp only [phiB1]
      omega

/-! #### The torus in cases (A) and (B2) -/

lemma good_A_iff {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool) (p' : Rep m)
    (t : Fin (rk (m + 2)) → ℂˣ) :
    Good (torusElt (m + 2) t) (flagVecs (Rep.A a pos p'))
      ↔ Good (torusElt m (t ∘ sA m a)) (flagVecs p') := by
  have ha := a.isLt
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

/-- The coordinate of `f_{±(a+1)}` in `T_L` for case (A). -/
def aA (m : ℕ) (a : Fin (m / 2 + 1)) : Fin (rk (m + 2)) := ⟨a, by simp only [rk]; omega⟩

lemma sA_ne (m : ℕ) (a : Fin (m / 2 + 1)) (b : Fin (rk m)) : sA m a b ≠ aA m a := by
  intro h
  have := congrArg Fin.val h
  simp only [sA, aA] at this
  split_ifs at this <;> omega

lemma sA_inj (m : ℕ) (a : Fin (m / 2 + 1)) : Function.Injective (sA m a) := by
  intro b b' h
  have := congrArg Fin.val h
  simp only [sA] at this
  exact Fin.ext (by split_ifs at this <;> omega)

lemma sA_surj (m : ℕ) (a : Fin (m / 2 + 1)) (c : Fin (rk (m + 2))) (hc : c ≠ aA m a) :
    ∃ b, sA m a b = c := by
  have ha := a.isLt
  have hc' : (c : ℕ) ≠ a := fun h => hc (Fin.ext h)
  have hcl : (c : ℕ) < rk (m + 2) := c.isLt
  simp only [rk] at hcl
  rcases lt_or_gt_of_ne hc' with h | h
  · refine ⟨⟨c, by simp only [rk]; omega⟩, Fin.ext ?_⟩
    simp only [sA, ite_eq_left h]
  · refine ⟨⟨c - 1, by simp only [rk]; omega⟩, Fin.ext ?_⟩
    simp only [sA]; rw [ite_eq_right (by omega)]; omega

lemma mulSingle_neg_one_ne {k : ℕ} (c : Fin k) : (Pi.mulSingle c (-1 : ℂˣ) : Fin k → ℂˣ) c ≠ 1 := by
  rw [Pi.mulSingle_eq_same]
  intro h
  have := congrArg Units.val h
  norm_num at this

lemma mulSingle_ne' {k : ℕ} {c i : Fin k} (z : ℂˣ) (h : i ≠ c) :
    (Pi.mulSingle c z : Fin k → ℂˣ) i = 1 := by simp [h]

lemma TC_A {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool) (p' : Rep m) (c : Fin (rk (m + 2))) :
    c ∈ TCcoords (Rep.A a pos p') ↔ c = aA m a ∨ ∃ b ∈ TCcoords p', sA m a b = c := by
  rw [mem_TC_iff]
  simp only [good_A_iff]
  simp only [good_iff_TC, Function.comp_apply]
  constructor
  · intro h
    by_cases hc : c = aA m a
    · exact Or.inl hc
    obtain ⟨b, rfl⟩ := sA_surj m a c hc
    refine Or.inr ⟨b, ?_, rfl⟩
    by_contra hb
    exact mulSingle_neg_one_ne _ (h (-1) b hb)
  · rintro (rfl | ⟨b, hb, rfl⟩) z b' hb'
    · exact mulSingle_ne' z (sA_ne m a b')
    · have : b' ≠ b := fun e => hb' (e ▸ hb)
      exact mulSingle_ne' z (fun e => this (sA_inj m a e))

lemma sB_inj (m j : ℕ) : Function.Injective (sB m j) := by
  intro b b' h
  have := congrArg Fin.val h
  simp only [sB] at this
  exact Fin.ext (by omega)

lemma TC_B2 {m j : ℕ} (ins : Fin j → ℕ × Bool)
    (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2)
    (pmid : Rep m) (c : Fin (rk (m + 2 * (j + 1)))) :
    c ∈ TCcoords (Rep.B2 j ins hins pmid) ↔ (c : ℕ) < j ∨ ∃ b ∈ TCcoords pmid, sB m j b = c := by
  have hj : j < rk (m + 2 * (j + 1)) := by simp only [rk]; omega
  rw [mem_TC_iff]
  simp only [good_B2_iff ins hins pmid _ hj]
  simp only [good_iff_TC, Function.comp_apply]
  constructor
  · intro h
    rcases lt_trichotomy (c : ℕ) j with h1 | h1 | h1
    · exact Or.inl h1
    · exfalso
      have := (h (-1)).1
      have e : (⟨j, hj⟩ : Fin _) = c := Fin.ext h1.symm
      rw [e] at this
      exact mulSingle_neg_one_ne _ this
    · have hcl : (c : ℕ) < rk (m + 2 * (j + 1)) := c.isLt
      obtain ⟨b, rfl⟩ : ∃ b, sB m j b = c := by
        refine ⟨⟨c - (j + 1), by simp only [rk] at hcl ⊢; omega⟩, Fin.ext ?_⟩
        simp only [sB]; omega
      refine Or.inr ⟨b, ?_, rfl⟩
      by_contra hb
      exact mulSingle_neg_one_ne _ ((h (-1)).2 b hb)
  · rintro (h1 | ⟨b, hb, rfl⟩) z
    · refine ⟨mulSingle_ne' z (fun e => ?_), fun b' _ => mulSingle_ne' z (fun e => ?_)⟩
      · have := congrArg Fin.val e; simp at this; omega
      · have := congrArg Fin.val e; simp only [sB] at this; omega
    · refine ⟨mulSingle_ne' z (fun e => ?_), fun b' hb' => ?_⟩
      · have := congrArg Fin.val e; simp only [sB] at this; omega
      · have : b' ≠ b := fun e => hb' (e ▸ hb)
        exact mulSingle_ne' z (fun e => this (sB_inj m j e))

end AutomorphicPeriods.HCMultiplicityOne.RS
