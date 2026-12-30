module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.KindB
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Monotone
public import AutomorphicPeriods.HCMultiplicityOne.GGP.PhiSt

/-!
# Weights of `𝓛'_y`, the partial sums, and the first-kind conclusion

Paper labels: Lemma 8.34 of [MultOne],
the decomposition `λ̃' = c·𝟏 + Σ α_t 𝟏_{[1,t]}`, "Conclusion for the first kind".

* `ggpweight`: the pairing `⟨ϱ, wt 𝓛'_y⟩` of a cocharacter `ϱ = (φ, ϱ⁻)` with the weight of the line bundle is
  taken as the displayed formula of the lemma (geometric: fibre of `𝓛_λ` at the flags `(c_k)`, `(d_a)`); here
  it is the definition `pairL lam = Σ_t coef t · lam t`, the entry at position `t` of `𝔒` carrying the
  coefficient `g_{p-j}` (`j`-th `v⁺`), `ϱ_{ϖ(β)}` (`β`-th `v⁻`), `-φ_i` (`i`-th `w⁺`), `-ϱ_b` (`b`-th `w⁻`);
  `g_k = Σ_{ς⁻¹(i) = k} φ_i` (`= φ_{ς(k)}`, `= 0` for `k = k₀`).
* Proved: the prefix sums of `coef` are `Σ⁺_t + Σ⁻_t` (`prefix_eq`); the total is `0`; the Abel summation of
  `pairL λ̃'` as `Σ_t α_t (Σ⁺_t + Σ⁻_t)`; and the first-kind inequality `⟨ϱ, ν_𝒞⟩ ≤ -1` (`ggpfirstkind`).
* Hypothesis `Nplus ≥ 1` of `ggpfirstkind`: `Nplus = ⟨φ, Σ wt N^{+,*}⟩`; by
  Theorem 8.32 of [MultOne] (weights of `N^{+,*}`
  are positive under `φ`) and `N^{+,*} ≠ 0` at a non-open orbit. The weights of `N^{+,*}` are geometric and not
  formalized.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

open Mark

/-- Abel summation: for `N ≥ 1`,
`Σ_{t<N} c_t f_t = f_{N-1} Σ_{t<N} c_t + Σ_{s=1}^{N-1} (f_{s-1} - f_s) Σ_{u<s} c_u`. -/
theorem abel_sum (c f : ℕ → ℚ) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), c t * f t =
      f N * ∑ t ∈ Finset.range (N + 1), c t +
        ∑ s ∈ Finset.Ico 1 (N + 1), (f (s - 1) - f s) * ∑ u ∈ Finset.range s, c u := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ (fun t => c t * f t) (N + 1), ih, Finset.sum_range_succ c (N + 1),
      Finset.sum_Ico_succ_top (Nat.le_add_left 1 N)]
    simp only [Nat.add_sub_cancel]
    ring


/-- `β ↦ ϖ(β)` on `ℕ` (junk `0` outside `[0,q)`). -/
def piN {q : ℕ} (pi : Equiv.Perm (Fin q)) (β : ℕ) : ℕ := if h : β < q then (pi ⟨β, h⟩).val else 0

theorem piN_lt {q : ℕ} (pi : Equiv.Perm (Fin q)) {β : ℕ} (h : β < q) : piN pi β < q := by
  simp only [piN, h, ↓reduceDIte]; exact (pi ⟨β, h⟩).2

theorem piN_inj {q : ℕ} (pi : Equiv.Perm (Fin q)) {β β' : ℕ} (h : β < q) (h' : β' < q)
    (e : piN pi β = piN pi β') : β = β' := by
  simp only [piN, h, h', ↓reduceDIte] at e
  have := pi.injective (Fin.ext e)
  simpa using congrArg Fin.val this

theorem sum_range_fin {q : ℕ} (G : Fin q → ℤ) (F : ℕ → ℤ) (hFG : ∀ β : Fin q, F β.val = G β) {C : ℕ}
    (hC : C ≤ q) :
    ∑ β ∈ Finset.univ.filter (fun β : Fin q => β.val < C), G β = ∑ x ∈ Finset.range C, F x := by
  have himg : (Finset.univ.filter (fun β : Fin q => β.val < C)).image Fin.val = Finset.range C := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨β, hβ, rfl⟩; exact hβ
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.ext h)]
  exact Finset.sum_congr rfl (fun β _ => (hFG β).symm)

namespace HCOrder

variable {p q : ℕ} (o : HCOrder p q)

/-- `Σ_{u<t, mark u = m} F(cnt_m u) = Σ_{j < cnt_m t} F j`. -/
theorem sum_mark (m : Mark) (F : ℕ → ℤ) {t : ℕ} (ht : t ≤ N p q) :
    ∑ u ∈ Finset.range t, (if o.mark u = m then F (o.cnt m u) else 0) =
      ∑ j ∈ Finset.range (o.cnt m t), F j := by
  induction t with
  | zero => simp [cnt_zero]
  | succ t ih =>
    have ht' : t < N p q := ht
    have e := o.cnt_succ m t ht'
    rw [Finset.sum_range_succ, ih ht'.le, e]
    by_cases hm : o.mark t = m
    · simp [hm, Finset.sum_range_succ]
    · simp [hm]

end HCOrder

namespace OrbitDatum

variable {p q : ℕ} (d : OrbitDatum p) (o : HCOrder p q) (pi : Equiv.Perm (Fin q))

/-- `g_k = Σ_{ς⁻¹(i) = k} φ_i` (`= φ_{ς(k)}`, `= 0` for `k = k₀`). -/
noncomputable def gv (k : ℕ) : ℤ := ∑ i ∈ Finset.range p, if d.sinv i = k then d.phi i else 0

/-- `ϱ_b` on `ℕ` (junk `0` outside `[0,q)`). -/
noncomputable def rhoN (b : ℕ) : ℤ := if h : b < q then d.rhoB o pi ⟨b, h⟩ else 0

/-- The coefficient of `λ'_t` in `⟨ϱ, wt 𝓛'_y⟩` (Lemma 8.34 of [MultOne]): the entry at
position `t` of `𝔒`
carries `g_{p-j}` (`j`-th `v⁺`), `-φ_i` (`i`-th `w⁺`), `ϱ_{ϖ(β)}` (`β`-th `v⁻`), `-ϱ_b` (`b`-th `w⁻`). -/
noncomputable def coef (t : ℕ) : ℤ :=
  if o.mark t = vp then d.gv (p - o.cnt vp t)
  else if o.mark t = wp then - d.phi (o.cnt wp t)
  else if o.mark t = vm then d.rhoN o pi (piN pi (o.cnt vm t))
  else - d.rhoN o pi (o.cnt wm t)

theorem coef_split (t : ℕ) :
    d.coef o pi t = (if o.mark t = vp then d.gv (p - o.cnt vp t) else 0)
      + (if o.mark t = wp then - d.phi (o.cnt wp t) else 0)
      + (if o.mark t = vm then d.rhoN o pi (piN pi (o.cnt vm t)) else 0)
      + (if o.mark t = wm then - d.rhoN o pi (o.cnt wm t) else 0) := by
  cases hm : o.mark t <;> simp [coef, hm]

theorem rhoN_val (b : Fin q) : d.rhoN o pi b.val = d.rhoB o pi b := by
  simp [rhoN]

theorem rhoN_piN_val (β : Fin q) : d.rhoN o pi (piN pi β.val) = d.rhoB o pi (pi β) := by
  have : piN pi β.val = (pi β).val := by simp [piN]
  rw [this, rhoN_val]

/-- `Σ_{j<A} g_{p-j} = Σ_{i<p, ς⁻¹(i) ≥ p+1-A} φ_i`, for `A ≤ p+1`. -/
theorem sum_gv {A : ℕ} (hA : A ≤ p + 1) :
    ∑ j ∈ Finset.range A, d.gv (p - j) =
      ∑ i ∈ (Finset.range p).filter (fun i => p + 1 - A ≤ d.sinv i), d.phi i := by
  unfold gv
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hs := d.sinv_le i hi'
  have : ∀ j ∈ Finset.range A, (if d.sinv i = p - j then d.phi i else 0) =
      (if j = p - d.sinv i then d.phi i else 0) := by
    intro j hj
    have := Finset.mem_range.mp hj
    split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  by_cases h : p + 1 - A ≤ d.sinv i
  · have h2 : p - d.sinv i ∈ Finset.range A := Finset.mem_range.mpr (by omega)
    simp [h, h2]
  · have h2 : p - d.sinv i ∉ Finset.range A := by rw [Finset.mem_range]; omega
    simp [h, h2]

theorem SigPlus_eq (r s : ℕ) :
    d.SigPlus r s = ∑ i ∈ (Finset.range p).filter (fun i => r ≤ d.sinv i), d.phi i
      - ∑ i ∈ (Finset.range p).filter (fun i => i < s), d.phi i := by
  classical
  unfold SigPlus
  rw [sum_sub_sum_eq ((Finset.range p).filter (fun i => r ≤ d.sinv i))
    ((Finset.range p).filter (fun i => i < s)) d.phi]
  have h1 : (Finset.range p).filter (fun i => r ≤ d.sinv i) \ (Finset.range p).filter (fun i => i < s)
      = d.Pset r s := by
    ext i; simp only [Pset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]; omega
  have h2 : (Finset.range p).filter (fun i => i < s) \ (Finset.range p).filter (fun i => r ≤ d.sinv i)
      = d.Nset r s := by
    ext i; simp only [Nset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]; omega
  rw [h1, h2]

/-- The prefix sums of the coefficients are `Σ⁺_t + Σ⁻_t`. -/
theorem prefix_eq {t : ℕ} (ht : t ≤ HCOrder.N p q) :
    ∑ u ∈ Finset.range t, d.coef o pi u =
      d.SigPlus (p + 1 - o.cnt vp t) (o.cnt wp t) + d.SigMinus o pi t := by
  classical
  have hA : o.cnt vp t ≤ p + 1 := by
    have := o.cnt_mono vp ht; rw [o.cnt_N_vp] at this; exact this
  have hB : o.cnt wp t ≤ p := by
    have := o.cnt_mono wp ht; rw [o.cnt_N_wp] at this; exact this
  have hC : o.cnt vm t ≤ q := by
    have := o.cnt_mono vm ht; rw [o.cnt_N_vm] at this; exact this
  have hD : o.cnt wm t ≤ q := by
    have := o.cnt_mono wm ht; rw [o.cnt_N_wm] at this; exact this
  have e : ∑ u ∈ Finset.range t, d.coef o pi u =
      ∑ j ∈ Finset.range (o.cnt vp t), d.gv (p - j) + ∑ i ∈ Finset.range (o.cnt wp t), (- d.phi i)
      + ∑ β ∈ Finset.range (o.cnt vm t), d.rhoN o pi (piN pi β)
      + ∑ b ∈ Finset.range (o.cnt wm t), (- d.rhoN o pi b) := by
    simp only [coef_split, Finset.sum_add_distrib]
    rw [o.sum_mark vp (fun j => d.gv (p - j)) ht, o.sum_mark wp (fun i => - d.phi i) ht,
      o.sum_mark vm (fun β => d.rhoN o pi (piN pi β)) ht, o.sum_mark wm (fun b => - d.rhoN o pi b) ht]
  rw [e, d.sum_gv hA, SigPlus_eq]
  unfold SigMinus
  simp only [Finset.sum_neg_distrib]
  rw [← sum_range_fin (fun β : Fin q => d.rhoB o pi (pi β)) (fun β => d.rhoN o pi (piN pi β))
      (fun β => d.rhoN_piN_val o pi β) hC,
    ← sum_range_fin (fun b : Fin q => d.rhoB o pi b) (fun b => d.rhoN o pi b)
      (fun b => d.rhoN_val o pi b) hD]
  have h2 : (Finset.range p).filter (fun i => i < o.cnt wp t) = Finset.range (o.cnt wp t) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h2]
  ring

/-- The total of the coefficients is `0`. -/
theorem coef_total : ∑ u ∈ Finset.range (HCOrder.N p q), d.coef o pi u = 0 := by
  classical
  rw [d.prefix_eq o pi le_rfl, o.cnt_N_vp, o.cnt_N_wp, SigPlus_eq]
  unfold SigMinus
  rw [o.cnt_N_vm, o.cnt_N_wm]
  have hf : (Finset.univ.filter (fun β : Fin q => β.val < q)) = Finset.univ := by
    ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact β.2
  rw [hf]
  have h1 : (Finset.range p).filter (fun i => p + 1 - (p + 1) ≤ d.sinv i) = Finset.range p := by
    ext i; simp
  have h2 : (Finset.range p).filter (fun i => i < p) = Finset.range p := by
    ext i; simp
  rw [h1, h2, Equiv.sum_comp pi (fun b => d.rhoB o pi b)]
  ring

/-- `ζ_b > ζ_{b'}` on `N^{-,*}`-pairs: (a), (d) of Theorem 8.32 of [MultOne] for `φ_st`, with
`(r(b), s(b)) ≤ (r(b'), s(b'))` from `rB_sB_cone`. -/
theorem zeta_decreasing_cone (hq : ℕ) {b b' : Fin q} (h : b < b') (h' : pi.symm b' < pi.symm b) :
    d.zeta hq (o.rB pi b') (o.sB b') b'.val < d.zeta hq (o.rB pi b) (o.sB b) b.val := by
  have := o.rB_sB_cone pi h h'
  exact d.zeta_decreasing hq this.1 this.2 h

end OrbitDatum



namespace HCOrder

variable {p q : ℕ} (o : HCOrder p q)

/-- `#{v (resp. w) before t}`, as an integer (`v` for the marks `v^±`, `w` for `w^±`). -/
def cb (t : ℕ) : ℤ :=
  if o.mark t = vp ∨ o.mark t = vm then ((o.cnt vp t + o.cnt vm t : ℕ) : ℤ)
    else ((o.cnt wp t + o.cnt wm t : ℕ) : ℤ)

/-- `1` at the first entry of a minus pair, `0` elsewhere. -/
def isFirstI (t : ℕ) : ℤ := if (o.mark t = vm ∨ o.mark t = wm) ∧ o.cnt vm t = o.cnt wm t then 1 else 0

/-- `λ'_t = γ_t - n/2 + #{v before t}` (mark `v^±`), `γ_t - (n-1)/2 + #{w before t}` (mark `w^±`).
Defined in Lemma 8.34 of [MultOne]. -/
noncomputable def lam (t : ℕ) : ℚ := o.val t - o.off t + o.cb t

theorem lamTilde_eq (t : ℕ) : o.lamTilde t = o.lam t - o.isFirstI t := by
  unfold lamTilde lam kk cb isFirstI; push_cast; ring

theorem cnt_lt_of_mark (m : Mark) {t : ℕ} (ht : t < N p q) (hm : o.mark t = m) :
    o.cnt m t < o.cnt m (N p q) := by
  have e := o.cnt_succ m t ht
  have := o.cnt_mono m (show t + 1 ≤ N p q from ht)
  simp only [hm, ite_true] at e
  omega

theorem cnt_inj (m : Mark) {t t' : ℕ} (ht : t < N p q) (ht' : t' < N p q) (hm : o.mark t = m)
    (hm' : o.mark t' = m) (e : o.cnt m t = o.cnt m t') : t = t' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have e1 := o.cnt_succ m t ht
    have := o.cnt_mono m (show t + 1 ≤ t' from h)
    simp only [hm, ite_true] at e1
    omega
  · have e1 := o.cnt_succ m t' ht'
    have := o.cnt_mono m (show t' + 1 ≤ t from h)
    simp only [hm', ite_true] at e1
    omega

end HCOrder

namespace OrbitDatum

variable {p q : ℕ} (d : OrbitDatum p) (o : HCOrder p q) (pi : Equiv.Perm (Fin q))

/-- `⟨ϱ, wt 𝓛⟩` for the entries `lam` of `λ'` along `𝔒` (Lemma 8.34 of [MultOne]):
`Σ_t coef_t · lam_t`. -/
noncomputable def pairL (lam : ℕ → ℚ) : ℚ :=
  ∑ t ∈ Finset.range (HCOrder.N p q), (d.coef o pi t : ℚ) * lam t

/-- `⟨ϱ, wt 𝓛̃'⟩ = Σ_t α_t (Σ⁺_t + Σ⁻_t) ≤ 0` (`α_t ≥ 0` by `ggpmonotone`, `Σ⁺_t + Σ⁻_t ≤ 0` by
`ggpbracket`; the constant term pairs to `0`). -/
theorem pairL_tilde_le (hg : o.IsGGP) (hi : o.PlusInterlacing) : d.pairL o pi o.lamTilde ≤ 0 := by
  classical
  unfold pairL
  have hN : HCOrder.N p q = 2 * (p + q) + 1 := rfl
  rw [hN]
  rw [abel_sum (fun t => (d.coef o pi t : ℚ)) o.lamTilde (2 * (p + q))]
  have h0 : ∑ t ∈ Finset.range (2 * (p + q) + 1), (d.coef o pi t : ℚ) = 0 := by
    have h := d.coef_total o pi
    rw [hN] at h
    exact_mod_cast h
  rw [h0, mul_zero, zero_add]
  apply Finset.sum_nonpos
  intro s hs
  rw [Finset.mem_Ico] at hs
  have hsN : s ≤ HCOrder.N p q := by rw [hN]; omega
  have hpre : ∑ u ∈ Finset.range s, (d.coef o pi u : ℚ) ≤ 0 := by
    have := d.prefix_eq o pi hsN
    have hb := d.ggpbracket o pi hg hi hsN
    have : (∑ u ∈ Finset.range s, (d.coef o pi u : ℚ)) =
        ((d.SigPlus (p + 1 - o.cnt vp s) (o.cnt wp s) + d.SigMinus o pi s : ℤ) : ℚ) := by
      rw [← this]; push_cast; rfl
    rw [this]; exact_mod_cast hb
  have hmono := (o.ggpmonotone hg hi).2 (s - 1) (by rw [hN]; omega)
  rw [show s - 1 + 1 = s by omega] at hmono
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hpre

/-- The sum of the coefficients over the first entries of minus pairs, `≤ Σ_b |ϱ_b|`: the terms of the
`v⁻`-firsts (sign `+`) and of the `w⁻`-firsts (sign `-`) have distinct `b` within each kind, and cancel on
overlaps. -/
theorem shift_le : ∑ t ∈ Finset.range (HCOrder.N p q), d.coef o pi t * o.isFirstI t ≤
    ∑ b : Fin q, |d.rhoB o pi b| := by
  classical
  set M := HCOrder.N p q with hM
  have hpt : ∀ t, d.coef o pi t * o.isFirstI t =
      (if o.mark t = vm ∧ o.cnt vm t = o.cnt wm t then d.rhoN o pi (piN pi (o.cnt vm t)) else 0)
      - (if o.mark t = wm ∧ o.cnt vm t = o.cnt wm t then d.rhoN o pi (o.cnt wm t) else 0) := by
    intro t
    cases hm : o.mark t <;> simp [coef, HCOrder.isFirstI, hm]; split_ifs <;> simp
  simp only [hpt, Finset.sum_sub_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  set Tv := (Finset.range M).filter (fun t => o.mark t = vm ∧ o.cnt vm t = o.cnt wm t) with hTv
  set Tw := (Finset.range M).filter (fun t => o.mark t = wm ∧ o.cnt vm t = o.cnt wm t) with hTw
  set X1 := Tv.image (fun t => piN pi (o.cnt vm t)) with hX1
  set Y1 := Tw.image (fun t => o.cnt wm t) with hY1
  have hq1 : ∀ x ∈ X1, x < q := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ht1, ht2, _⟩ := Finset.mem_filter.mp ht
    have := o.cnt_lt_of_mark vm (Finset.mem_range.mp ht1) ht2
    rw [o.cnt_N_vm] at this
    exact piN_lt pi this
  have hq2 : ∀ x ∈ Y1, x < q := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ht1, ht2, _⟩ := Finset.mem_filter.mp ht
    have := o.cnt_lt_of_mark wm (Finset.mem_range.mp ht1) ht2
    rwa [o.cnt_N_wm] at this
  have e1 : ∑ t ∈ Tv, d.rhoN o pi (piN pi (o.cnt vm t)) = ∑ x ∈ X1, d.rhoN o pi x := by
    rw [hX1, Finset.sum_image]
    intro t ht t' ht' e
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
    obtain ⟨b1, b2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht')
    have l1 := o.cnt_lt_of_mark vm (Finset.mem_range.mp a1) a2.1
    have l2 := o.cnt_lt_of_mark vm (Finset.mem_range.mp b1) b2.1
    rw [o.cnt_N_vm] at l1 l2
    exact o.cnt_inj vm (Finset.mem_range.mp a1) (Finset.mem_range.mp b1) a2.1 b2.1 (piN_inj pi l1 l2 e)
  have e2 : ∑ t ∈ Tw, d.rhoN o pi (o.cnt wm t) = ∑ x ∈ Y1, d.rhoN o pi x := by
    rw [hY1, Finset.sum_image]
    intro t ht t' ht' e
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
    obtain ⟨b1, b2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht')
    exact o.cnt_inj wm (Finset.mem_range.mp a1) (Finset.mem_range.mp b1) a2.1 b2.1 e
  rw [e1, e2, sum_sub_sum_eq X1 Y1]
  have hsub1 : X1 \ Y1 ⊆ Finset.range q := fun x hx => Finset.mem_range.mpr (hq1 x (Finset.mem_sdiff.mp hx).1)
  have hsub2 : Y1 \ X1 ⊆ Finset.range q := fun x hx => Finset.mem_range.mpr (hq2 x (Finset.mem_sdiff.mp hx).1)
  have hdis : Disjoint (X1 \ Y1) (Y1 \ X1) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hfin : ∑ b : Fin q, |d.rhoB o pi b| = ∑ x ∈ Finset.range q, |d.rhoN o pi x| := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun b _ => by rw [d.rhoN_val o pi])
  rw [hfin]
  calc ∑ x ∈ X1 \ Y1, d.rhoN o pi x - ∑ y ∈ Y1 \ X1, d.rhoN o pi y
      ≤ ∑ x ∈ X1 \ Y1, |d.rhoN o pi x| + ∑ y ∈ Y1 \ X1, |d.rhoN o pi y| := by
        have a := Finset.sum_le_sum (s := X1 \ Y1) (fun x _ => le_abs_self (d.rhoN o pi x))
        have b := Finset.sum_le_sum (s := Y1 \ X1) (fun x _ => neg_abs_le (d.rhoN o pi x))
        have : ∑ y ∈ Y1 \ X1, -|d.rhoN o pi y| ≤ ∑ y ∈ Y1 \ X1, d.rhoN o pi y := b
        rw [Finset.sum_neg_distrib] at this
        linarith
    _ = ∑ x ∈ (X1 \ Y1) ∪ (Y1 \ X1), |d.rhoN o pi x| := (Finset.sum_union hdis).symm
    _ ≤ ∑ x ∈ Finset.range q, |d.rhoN o pi x| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.union_subset hsub1 hsub2
        · intro x _ _; exact abs_nonneg _

/-- On `N^{-,*}`: `ϱ_b ≥ ϱ_{b'}` for `b < b'`, `ϖ⁻¹(b) > ϖ⁻¹(b')` (`r`, `s` weakly increase along such pairs,
`ϱ` is weakly decreasing). -/
theorem rhoB_cone {b b' : Fin q} (h : b < b') (h' : pi.symm b' < pi.symm b) :
    d.rhoB o pi b' ≤ d.rhoB o pi b := by
  unfold rhoB
  have := o.rB_sB_cone pi h h'
  exact d.rho_mono this.1 this.2

/-- `⟨ϱ, Σ wt N^{-,*}⟩ = Σ_{b<b', ϖ⁻¹(b) > ϖ⁻¹(b')} (ϱ_b - ϱ_{b'})`. -/
noncomputable def Nminus : ℤ :=
  ∑ b : Fin q, ∑ b' : Fin q, if b < b' ∧ pi.symm b' < pi.symm b then (d.rhoB o pi b - d.rhoB o pi b') else 0

theorem Nminus_nonneg : 0 ≤ d.Nminus o pi := by
  unfold Nminus
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro b' _
  by_cases h : b < b' ∧ pi.symm b' < pi.symm b
  · simp only [h, and_self, ↓reduceIte]
    have := d.rhoB_cone o pi h.1 h.2
    omega
  · simp [h]

/-- `⟨ϱ, Σ wt Z_y⟩ = Σ_b` (the `ϱ`-pairing of the weights of `Z^±_{[b]}`),
Proposition 8.31 of [MultOne] (ii). -/
noncomputable def Zsum : ℤ := ∑ b : Fin q, d.Zpair (o.rB pi b) (o.sB b) (d.rhoB o pi b)

/-- `⟨ϱ, ν_𝒞⟩ = ⟨ϱ, wt 𝓛'_y⟩ - ⟨ϱ, Σ wt N^{-,*}⟩ - ⟨φ, Σ wt N^{+,*}⟩ - ⟨ϱ, Σ wt Z_y⟩`, with
`Nplus = ⟨φ, Σ wt N^{+,*}⟩` an input. -/
noncomputable def nuPair (Nplus : ℤ) : ℚ :=
  d.pairL o pi o.lam - (d.Nminus o pi : ℚ) - (Nplus : ℚ) - (d.Zsum o pi : ℚ)

/-- **Conclusion for the first kind** (Lemma 8.34 of [MultOne], `ggpbracket`, `ggpcancel`,
`ggpmonotone`,
Theorem 8.32 of [MultOne]): `⟨ϱ, ν_𝒞⟩ ≤ -1` for `ϱ = (φ, ϱ_b = ϱ(r(b), s(b)))`, given
`⟨φ, Σ wt N^{+,*}⟩ ≥ 1`.
`hN` is the step "`φ ≥ 1` on the weights of `N^{+,*}` (Theorem 8.32 of [MultOne]), and
`N^{+,*} ≠ 0`"
of the printed argument; `Nplus` is a free integer, not computed from the
weights of `N^{+,*}` (not in the Lean datum), so the step is not a statement on the Lean data.
Not mapped: Section 8.4.5 of [MultOne], paragraph "Conclusion for the first kind"; the formula of
Lemma 8.34 of [MultOne] is the definition
`pairL`, not proved, and that row is `omitted` (D-HCMultiplicityOne-07, withdrawn). -/
theorem ggpfirstkind (hg : o.IsGGP) (hi : o.PlusInterlacing) {Nplus : ℤ} (hN : 1 ≤ Nplus) :
    d.nuPair o pi Nplus ≤ -1 := by
  have h1 := d.pairL_tilde_le o pi hg hi
  have h2 := d.shift_le o pi
  have h3 : ∑ b : Fin q, |d.rhoB o pi b| ≤ d.Zsum o pi := by
    unfold Zsum
    apply Finset.sum_le_sum
    intro b _
    exact d.ggpcancel (o.rB pi b) (o.sB b)
  have h4 := d.Nminus_nonneg o pi
  have hsplit : d.pairL o pi o.lam = d.pairL o pi o.lamTilde +
      ((∑ t ∈ Finset.range (HCOrder.N p q), d.coef o pi t * o.isFirstI t : ℤ) : ℚ) := by
    unfold pairL
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [o.lamTilde_eq]; ring
  have h2' : ((∑ t ∈ Finset.range (HCOrder.N p q), d.coef o pi t * o.isFirstI t : ℤ) : ℚ)
      ≤ ((∑ b : Fin q, |d.rhoB o pi b| : ℤ) : ℚ) := by exact_mod_cast h2
  have h3' : ((∑ b : Fin q, |d.rhoB o pi b| : ℤ) : ℚ) ≤ (d.Zsum o pi : ℚ) := by exact_mod_cast h3
  have h4' : (0 : ℚ) ≤ (d.Nminus o pi : ℚ) := by exact_mod_cast h4
  have hN' : (1 : ℚ) ≤ (Nplus : ℚ) := by exact_mod_cast hN
  unfold nuPair
  rw [hsplit]
  linarith

end OrbitDatum


end AutomorphicPeriods.HCMultiplicityOne.GGP
