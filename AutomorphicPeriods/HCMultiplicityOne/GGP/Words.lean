module

public import Mathlib

/-!
# Harish-Chandra orders for `U(p+1,q) × U(p,q)`

Paper labels: Section 7.5 of [MultOne]
(Harish-Chandra order, GGP order, `+`-interlacing), Lemma 7.9 of [MultOne],
Lemma 8.33 of [MultOne], equation (9) of [MultOne], the open-orbit computation after
Lemma 8.33 of [MultOne] and
Corollary 8.42 of [MultOne].

The Harish-Chandra order is modelled by a word `mark : ℕ → Mark` of length `N = 2(p+q)+1` (only the
positions `< N` count) together with the decreasing real values `val` (the Harish-Chandra parameters), with
the integrality (coset) condition of Section 7.5 of [MultOne] and the block counts `p+1, q, p, q`
of `v⁺, v⁻, w⁺,
w⁻`. Counts before a position are `Nat.count`. Everything here is combinatorics; nothing is a hypothesis
beyond the datum.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

/-- The four marks `v⁺, v⁻` (entries of `γ_π` in the first and second block) and `w⁺, w⁻` (the same for
`γ_{σ*}`). -/
inductive Mark | vp | vm | wp | wm
  deriving DecidableEq

open Mark

/-- `𝒜 = {v⁺, w⁻}` (Lemma 7.9 of [MultOne]). -/
def Mark.inA (m : Mark) : Prop := m = vp ∨ m = wm

/-- `ℬ = {v⁻, w⁺}`. -/
def Mark.inB (m : Mark) : Prop := m = vm ∨ m = wp

/-- The marks of an entry of `γ_π`. -/
def Mark.isV (m : Mark) : Prop := m = vp ∨ m = vm

/-- The Harish-Chandra order of `(π, σ)` for `U(p+1,q) ⊇ U(p,q)`: the `2n+1` entries, `n = p+q`, of
`γ_π` (`n+1` entries in `ℤ + n/2`) and `γ_{σ*}` (`n` entries in `ℤ + (n-1)/2`), in decreasing order, each
marked by its block. Positions are `0, …, 2n` (the paper counts from `1`). Defined in
Section 7.5 of [MultOne]. -/
structure HCOrder (p q : ℕ) where
  mark : ℕ → Mark
  val : ℕ → ℚ
  anti : ∀ i j, i < j → j < 2 * (p + q) + 1 → val j < val i
  coset : ∀ i, i < 2 * (p + q) + 1 → ∃ z : ℤ,
    val i = z + (if mark i = vp ∨ mark i = vm then ((p + q : ℕ) : ℚ) / 2 else (((p + q : ℕ) : ℚ) - 1) / 2)
  nvp : Nat.count (fun i => i < 2 * (p + q) + 1 ∧ mark i = vp) (2 * (p + q) + 1) = p + 1
  nvm : Nat.count (fun i => i < 2 * (p + q) + 1 ∧ mark i = vm) (2 * (p + q) + 1) = q
  nwp : Nat.count (fun i => i < 2 * (p + q) + 1 ∧ mark i = wp) (2 * (p + q) + 1) = p
  nwm : Nat.count (fun i => i < 2 * (p + q) + 1 ∧ mark i = wm) (2 * (p + q) + 1) = q

namespace HCOrder

variable {p q : ℕ} (o : HCOrder p q)

/-- The length `N = 2n + 1`. -/
abbrev N (p q : ℕ) : ℕ := 2 * (p + q) + 1

/-- `𝖠_t, 𝖡_t, 𝖢_t, 𝖣_t`, generalized: the number of marks `m` among the first `t` entries. -/
def cnt (m : Mark) (t : ℕ) : ℕ := Nat.count (fun i => i < N p q ∧ o.mark i = m) t

/-- GGP order: odd positions (counted from `1`, i.e. even indices here) carry `v⁺` or `w⁻`, even positions
`v⁻` or `w⁺`. Defined in Section 7.5 of [MultOne]. -/
def IsGGP : Prop :=
  ∀ i, i < N p q → (i % 2 = 0 → (o.mark i).inA) ∧ (i % 2 = 1 → (o.mark i).inB)

/-- `+`-interlacing: the marks `+` read `v⁺ w⁺ v⁺ ⋯ w⁺ v⁺` (the `k`-th mark `+`, from `0`, is `v⁺` iff `k` is
even). Defined in Section 7.5 of [MultOne]. -/
def PlusInterlacing : Prop :=
  ∀ i, i < N p q → (o.mark i = vp ∨ o.mark i = wp) →
    (o.mark i = vp ↔ (o.cnt vp i + o.cnt wp i) % 2 = 0)

lemma cnt_succ (m : Mark) (t : ℕ) (ht : t < N p q) :
    o.cnt m (t + 1) = o.cnt m t + if o.mark t = m then 1 else 0 := by
  have : t ≤ 2 * (p + q) := by simp only [N] at ht; omega
  simp [cnt, Nat.count_succ, this]

lemma cnt_zero (m : Mark) : o.cnt m 0 = 0 := by simp [cnt]

lemma cnt_N_vp : o.cnt vp (N p q) = p + 1 := o.nvp
lemma cnt_N_vm : o.cnt vm (N p q) = q := o.nvm
lemma cnt_N_wp : o.cnt wp (N p q) = p := o.nwp
lemma cnt_N_wm : o.cnt wm (N p q) = q := o.nwm

section Comb

variable {o}

/-- `𝖠_t + 𝖣_t = ⌈t/2⌉` and `𝖡_t + 𝖢_t = ⌊t/2⌋` (first line of the proof of
Lemma 8.33 of [MultOne]). -/
lemma AD (hg : o.IsGGP) (t : ℕ) (ht : t ≤ N p q) :
    o.cnt vp t + o.cnt wm t = (t + 1) / 2 ∧ o.cnt wp t + o.cnt vm t = t / 2 := by
  induction t with
  | zero => simp [cnt_zero]
  | succ t ih =>
    have ht' : t < N p q := ht
    obtain ⟨ih1, ih2⟩ := ih ht'.le
    have h := hg t ht'
    have e1 := o.cnt_succ vp t ht'
    have e2 := o.cnt_succ wm t ht'
    have e3 := o.cnt_succ wp t ht'
    have e4 := o.cnt_succ vm t ht'
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · have hA := h.1 h0
      rcases hA with hA | hA <;> simp [hA] at e1 e2 e3 e4 <;> omega
    · have hB := h.2 h1
      rcases hB with hB | hB <;> simp [hB] at e1 e2 e3 e4 <;> omega

/-- Under `+`-interlacing and the GGP condition, `𝖠_t - 𝖡_t ∈ {0,1}`, and `𝖠_t = 𝖡_t + (𝖠_t + 𝖡_t) mod 2`. -/
lemma ABpar (hi : o.PlusInterlacing) (t : ℕ) (ht : t ≤ N p q) :
    o.cnt vp t = o.cnt wp t + (o.cnt vp t + o.cnt wp t) % 2 := by
  induction t with
  | zero => simp [cnt_zero]
  | succ t ih =>
    have ht' : t < N p q := ht
    have ih := ih ht'.le
    have h := hi t ht'
    have e1 := o.cnt_succ vp t ht'
    have e3 := o.cnt_succ wp t ht'
    by_cases hv : o.mark t = vp
    · have := h (Or.inl hv)
      simp only [hv, true_iff] at this
      simp [hv] at e1 e3
      omega
    · by_cases hw : o.mark t = wp
      · have := h (Or.inr hw)
        simp only [hw] at this
        have hv' : wp ≠ vp := by decide
        simp [hw, hv'] at e1 e3
        have : ¬ ((o.cnt vp t + o.cnt wp t) % 2 = 0) := by
          intro hc
          have := (h (Or.inr hw)).mpr hc
          rw [hw] at this; exact absurd this (by decide)
        omega
      · simp [hv, hw] at e1 e3
        omega

/-- `𝖢_t - 𝖣_t = (𝖠_t - 𝖡_t) - (t mod 2)` (Lemma 8.33 of [MultOne], first assertion).
The other assertions of the lemma are `pair` (second and third), `pairs_ordered` and `gap_ge`
(last).
Trust: b* (the fields `anti`, `coset` of `HCOrder` encode Harish-Chandra's parametrization of the
discrete series, a cited [b] untracked entry of the row; open gap D-HCMultiplicityOne-32, fields of
`HCOrder`). -/
lemma CD (hg : o.IsGGP) (hi : o.PlusInterlacing) (t : ℕ) (ht : t ≤ N p q) :
    (o.cnt vm t : ℤ) - o.cnt wm t = ((o.cnt vp t : ℤ) - o.cnt wp t) - (t % 2 : ℕ) ∧
      ((o.cnt vp t : ℤ) - o.cnt wp t = 0 ∨ (o.cnt vp t : ℤ) - o.cnt wp t = 1) := by
  have h1 := AD hg t ht
  have h2 := ABpar hi t ht
  constructor <;> omega


lemma mod2_of_mark_vm (hg : o.IsGGP) {t : ℕ} (ht : t < N p q) (hm : o.mark t = vm) : t % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · have := (hg t ht).1 h0
    rw [hm] at this
    exact absurd this (by simp [Mark.inA])
  · exact h1

lemma mod2_of_mark_wm (hg : o.IsGGP) {t : ℕ} (ht : t < N p q) (hm : o.mark t = wm) : t % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · exact h0
  · have := (hg t ht).2 h1
    rw [hm] at this
    exact absurd this (by simp [Mark.inB])

/-- A mark `v⁻` is the first or the second entry of an adjacent pair `{v⁻_b, w⁻_b}`
(Lemma 8.33 of [MultOne]):
either `𝖢_t = 𝖣_t` and the next mark is `w⁻`, or `𝖣_t = 𝖢_t + 1` and the previous mark is `w⁻`. -/
lemma vm_cases (hg : o.IsGGP) (hi : o.PlusInterlacing) {t : ℕ} (ht : t < N p q) (hm : o.mark t = vm) :
    (o.cnt vm t = o.cnt wm t ∧ t + 1 < N p q ∧ o.mark (t + 1) = wm) ∨
    (o.cnt wm t = o.cnt vm t + 1 ∧ ∃ s, t = s + 1 ∧ o.mark s = wm) := by
  have hodd := mod2_of_mark_vm hg ht hm
  have c0 := CD hg hi t ht.le
  have c1 := CD hg hi (t + 1) ht
  have e1 := o.cnt_succ vp t ht
  have e2 := o.cnt_succ wm t ht
  have e3 := o.cnt_succ wp t ht
  have e4 := o.cnt_succ vm t ht
  simp [hm] at e1 e2 e3 e4
  have hv : (vm = vp) = False := by simp
  by_cases hcd : o.cnt vm t = o.cnt wm t
  · left
    have hlt : t + 1 < N p q := by simp only [N] at ht ⊢; omega
    refine ⟨hcd, hlt, ?_⟩
    have hA := (hg (t + 1) hlt).1 (by omega)
    rcases hA with hA | hA
    · exfalso
      have := (hi (t + 1) hlt (Or.inl hA)).mp hA
      omega
    · exact hA
  · right
    refine ⟨by omega, ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    refine ⟨s, rfl, ?_⟩
    have hs : s < N p q := by omega
    have f1 := o.cnt_succ vp s hs
    have f2 := o.cnt_succ wm s hs
    have f3 := o.cnt_succ wp s hs
    have f4 := o.cnt_succ vm s hs
    have d0 := CD hg hi s hs.le
    have hA := (hg s hs).1 (by omega)
    rcases hA with hA | hA
    · exfalso
      simp [hA] at f1 f2 f3 f4
      omega
    · exact hA

lemma wm_cases (hg : o.IsGGP) (hi : o.PlusInterlacing) {t : ℕ} (ht : t < N p q) (hm : o.mark t = wm) :
    (o.cnt vm t = o.cnt wm t ∧ t + 1 < N p q ∧ o.mark (t + 1) = vm) ∨
    (o.cnt vm t = o.cnt wm t + 1 ∧ ∃ s, t = s + 1 ∧ o.mark s = vm) := by
  have heven := mod2_of_mark_wm hg ht hm
  have c0 := CD hg hi t ht.le
  have c1 := CD hg hi (t + 1) ht
  have e1 := o.cnt_succ vp t ht
  have e2 := o.cnt_succ wm t ht
  have e3 := o.cnt_succ wp t ht
  have e4 := o.cnt_succ vm t ht
  simp [hm] at e1 e2 e3 e4
  have tot := CD hg hi (N p q) le_rfl
  rw [o.cnt_N_vm, o.cnt_N_wm] at tot
  by_cases hcd : o.cnt vm t = o.cnt wm t
  · left
    have hlt : t + 1 < N p q := by
      by_contra hn
      have : t + 1 = N p q := by simp only [N] at ht hn ⊢; omega
      rw [← this] at tot
      omega
    refine ⟨hcd, hlt, ?_⟩
    have hB := (hg (t + 1) hlt).2 (by omega)
    rcases hB with hB | hB
    · exact hB
    · exfalso
      have h1 := (hi (t + 1) hlt (Or.inr hB))
      rw [hB] at h1
      have h2 : ¬ (wp = vp) := by decide
      have : (o.cnt vp (t + 1) + o.cnt wp (t + 1)) % 2 ≠ 0 := fun h => h2 (h1.mpr h)
      omega
  · right
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hcd (by simp [cnt_zero])
    refine ⟨by omega, ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    refine ⟨s, rfl, ?_⟩
    have hs : s < N p q := by omega
    have f1 := o.cnt_succ vp s hs
    have f2 := o.cnt_succ wm s hs
    have f3 := o.cnt_succ wp s hs
    have f4 := o.cnt_succ vm s hs
    have d0 := CD hg hi s hs.le
    have hB := (hg s hs).2 (by omega)
    rcases hB with hB | hB
    · exact hB
    · exfalso
      simp [hB] at f1 f2 f3 f4
      omega


end Comb

/-- The position of the `b`-th entry (from `0`) with mark `m`. -/
noncomputable def posOf (m : Mark) (b : ℕ) : ℕ := Nat.nth (fun i => i < N p q ∧ o.mark i = m) b

lemma exists_pos_aux (P : ℕ → Prop) [DecidablePred P] :
    ∀ n b, b < Nat.count P n → ∃ t, t < n ∧ P t ∧ Nat.count P t = b := by
  intro n
  induction n with
  | zero => intro b hb; simp at hb
  | succ n ih =>
    intro b hb
    rw [Nat.count_succ] at hb
    by_cases hP : P n
    · simp only [hP, ite_true] at hb
      by_cases hlt : b < Nat.count P n
      · obtain ⟨t, ht, h1, h2⟩ := ih b hlt
        exact ⟨t, by omega, h1, h2⟩
      · exact ⟨n, by omega, hP, by omega⟩
    · simp only [hP, ite_false] at hb
      obtain ⟨t, ht, h1, h2⟩ := ih b (by omega)
      exact ⟨t, by omega, h1, h2⟩

lemma posOf_cnt (m : Mark) {t : ℕ} (ht : t < N p q) (hm : o.mark t = m) : o.posOf m (o.cnt m t) = t :=
  Nat.nth_count (p := fun i => i < N p q ∧ o.mark i = m) ⟨ht, hm⟩

lemma posOf_spec (m : Mark) {b : ℕ} (hb : b < o.cnt m (N p q)) :
    ∃ t, t < N p q ∧ o.mark t = m ∧ o.cnt m t = b ∧ o.posOf m b = t := by
  obtain ⟨t, ht, ⟨h1, h2⟩, h3⟩ := exists_pos_aux (fun i => i < N p q ∧ o.mark i = m) (N p q) b hb
  refine ⟨t, h1, h2, h3, ?_⟩
  rw [← h3]; exact posOf_cnt o m h1 h2

lemma cnt_mono (m : Mark) {s t : ℕ} (h : s ≤ t) : o.cnt m s ≤ o.cnt m t :=
  Nat.count_monotone _ h

/-- The marks of the `b`-th pair; `b < q`. -/
lemma pos_vm (b : ℕ) (hb : b < q) :
    ∃ t, t < N p q ∧ o.mark t = vm ∧ o.cnt vm t = b ∧ o.posOf vm b = t :=
  o.posOf_spec vm (by rw [o.cnt_N_vm]; exact hb)

lemma pos_wm (b : ℕ) (hb : b < q) :
    ∃ t, t < N p q ∧ o.mark t = wm ∧ o.cnt wm t = b ∧ o.posOf wm b = t :=
  o.posOf_spec wm (by rw [o.cnt_N_wm]; exact hb)

/-- `δ⁰_b = 1 - r'_b + s'_b`, `r'_b = #{v⁺ before v⁻_b}`, `s'_b = #{w⁺ before w⁻_b}`. Defined in
Section 8.4.1 of [MultOne]. -/
noncomputable def delta0 (b : ℕ) : ℤ :=
  1 - (o.cnt vp (o.posOf vm b) : ℤ) + o.cnt wp (o.posOf wm b)

/-- `γ⁻_{π,b}` and `γ⁻_{σ*,b}`. -/
noncomputable def gPi (b : ℕ) : ℚ := o.val (o.posOf vm b)
noncomputable def gSig (b : ℕ) : ℚ := o.val (o.posOf wm b)

/-- The minus marks come in adjacent pairs `{v⁻_b, w⁻_b}`; a pair `(v⁻ w⁻)` has `δ⁰_b = 0`, a pair `(w⁻ v⁻)` has
`δ⁰_b = 1` (Lemma 8.33 of [MultOne], second and third assertions). -/
lemma pair (hg : o.IsGGP) (hi : o.PlusInterlacing) {b : ℕ} (hb : b < q) :
    (o.posOf vm b + 1 = o.posOf wm b ∧ o.delta0 b = 0) ∨
    (o.posOf wm b + 1 = o.posOf vm b ∧ o.delta0 b = 1) := by
  obtain ⟨t, ht, hm, hc, hp⟩ := o.pos_vm b hb
  have c0 := CD hg hi t ht.le
  have e1 := o.cnt_succ vp t ht
  have e2 := o.cnt_succ wm t ht
  have e3 := o.cnt_succ wp t ht
  have e4 := o.cnt_succ vm t ht
  simp [hm] at e1 e2 e3 e4
  rcases vm_cases hg hi ht hm with ⟨h1, h2, h3⟩ | ⟨h1, s, rfl, h3⟩
  · have hw : o.posOf wm b = t + 1 := by
      have := o.posOf_cnt wm h2 h3
      have e : o.cnt wm (t + 1) = b := by omega
      rw [e] at this; exact this
    have hodd := mod2_of_mark_vm hg ht hm
    left
    refine ⟨by omega, ?_⟩
    unfold delta0
    rw [hp, hw]
    omega
  · have hs : s < N p q := by omega
    have f2 := o.cnt_succ wm s hs
    have f1 := o.cnt_succ vp s hs
    have f3 := o.cnt_succ wp s hs
    have f4 := o.cnt_succ vm s hs
    simp [h3] at f1 f2 f3 f4
    have hw : o.posOf wm b = s := by
      have := o.posOf_cnt wm hs h3
      have e : o.cnt wm s = b := by omega
      rw [e] at this; exact this
    have d0 := CD hg hi s hs.le
    have hev := mod2_of_mark_wm hg hs h3
    right
    refine ⟨by omega, ?_⟩
    unfold delta0
    rw [hp, hw]
    omega

lemma val_gap (t₁ t₂ : ℕ) (h₁ : t₁ < N p q) (h₂ : t₂ < N p q) (hv : o.mark t₁ = vm) (hw : o.mark t₂ = wm) :
    ∃ z : ℤ, o.val t₁ - o.val t₂ = z + 1 / 2 := by
  obtain ⟨z₁, e₁⟩ := o.coset t₁ h₁
  obtain ⟨z₂, e₂⟩ := o.coset t₂ h₂
  have h1 : (o.mark t₁ = vp ∨ o.mark t₁ = vm) := Or.inr hv
  have h2 : ¬ (o.mark t₂ = vp ∨ o.mark t₂ = vm) := by rw [hw]; simp
  simp only [h1, ↓reduceIte] at e₁
  simp only [h2, ↓reduceIte] at e₂
  exact ⟨z₁ - z₂, by rw [e₁, e₂]; push_cast; ring⟩

/-- `|γ⁻_{π,b} - γ⁻_{σ*,b}| ≥ 1/2` (Lemma 8.33 of [MultOne], last assertion; entries of
different blocks differ by at
least `1/2`). -/
lemma gap_ge (b : ℕ) (hb : b < q) : 1 / 2 ≤ |o.gPi b - o.gSig b| := by
  obtain ⟨t₁, h₁, hm₁, -, hp₁⟩ := o.pos_vm b hb
  obtain ⟨t₂, h₂, hm₂, -, hp₂⟩ := o.pos_wm b hb
  obtain ⟨z, hz⟩ := o.val_gap t₁ t₂ h₁ h₂ hm₁ hm₂
  have : o.gPi b - o.gSig b = z + 1 / 2 := by unfold gPi gSig; rw [hp₁, hp₂]; exact hz
  rw [this]
  rcases le_or_gt 0 z with hz0 | hz0
  · have : (0 : ℚ) ≤ z := by exact_mod_cast hz0
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (z : ℚ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    rw [abs_of_nonpos (by linarith)]; linarith

/-- The sign: `γ⁻_{π,b} > γ⁻_{σ*,b}` iff `δ⁰_b = 0`. -/
lemma sign_delta (hg : o.IsGGP) (hi : o.PlusInterlacing) {b : ℕ} (hb : b < q) :
    (o.delta0 b = 0 ∧ o.gSig b < o.gPi b) ∨ (o.delta0 b = 1 ∧ o.gPi b < o.gSig b) := by
  obtain ⟨t₁, h₁, hm₁, -, hp₁⟩ := o.pos_vm b hb
  obtain ⟨t₂, h₂, hm₂, -, hp₂⟩ := o.pos_wm b hb
  have hN₁ : t₁ < 2 * (p + q) + 1 := h₁
  have hN₂ : t₂ < 2 * (p + q) + 1 := h₂
  rcases o.pair hg hi hb with ⟨e, d⟩ | ⟨e, d⟩
  · left
    refine ⟨d, ?_⟩
    unfold gPi gSig
    rw [hp₁, hp₂]
    rw [hp₁, hp₂] at e
    exact o.anti t₁ t₂ (by omega) hN₂
  · right
    refine ⟨d, ?_⟩
    unfold gPi gSig
    rw [hp₁, hp₂]
    rw [hp₁, hp₂] at e
    exact o.anti t₂ t₁ (by omega) hN₁


/-- For `b₁ < b₂`, every entry of the `b₁`-th pair is larger than every entry of the `b₂`-th
(Lemma 8.33 of [MultOne]: `min(γ⁻_{π,b₁}, γ⁻_{σ*,b₁}) > max(γ⁻_{π,b₂}, γ⁻_{σ*,b₂})`). -/
lemma pairs_ordered (hg : o.IsGGP) (hi : o.PlusInterlacing) {b₁ b₂ : ℕ} (h : b₁ < b₂) (hb₂ : b₂ < q) :
    max (o.gPi b₂) (o.gSig b₂) < min (o.gPi b₁) (o.gSig b₁) := by
  have hb₁ : b₁ < q := h.trans hb₂
  obtain ⟨v₁, hv₁, mv₁, cv₁, pv₁⟩ := o.pos_vm b₁ hb₁
  obtain ⟨v₂, hv₂, mv₂, cv₂, pv₂⟩ := o.pos_vm b₂ hb₂
  obtain ⟨w₁, hw₁, mw₁, cw₁, pw₁⟩ := o.pos_wm b₁ hb₁
  obtain ⟨w₂, hw₂, mw₂, cw₂, pw₂⟩ := o.pos_wm b₂ hb₂
  have hvv : v₁ < v₂ := by
    by_contra hc
    have := o.cnt_mono vm (not_lt.mp hc)
    omega
  have hww : w₁ < w₂ := by
    by_contra hc
    have := o.cnt_mono wm (not_lt.mp hc)
    omega
  have hne1 : v₂ ≠ w₁ := fun e => by rw [e] at mv₂; rw [mv₂] at mw₁; exact absurd mw₁ (by decide)
  have hne2 : w₂ ≠ v₁ := fun e => by rw [e] at mw₂; rw [mw₂] at mv₁; exact absurd mv₁ (by decide)
  have P1 := o.pair hg hi hb₁
  have P2 := o.pair hg hi hb₂
  rw [pv₁, pw₁] at P1
  rw [pv₂, pw₂] at P2
  have hN : ∀ x, x < N p q → x < 2 * (p + q) + 1 := fun x hx => hx
  have key : ∀ x y, (x = v₁ ∨ x = w₁) → (y = v₂ ∨ y = w₂) → o.val y < o.val x := by
    intro x y hx hy
    apply o.anti x y _ (hN y (by rcases hy with rfl | rfl <;> assumption))
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  unfold gPi gSig
  rw [pv₁, pw₁, pv₂, pw₂]
  simp only [max_lt_iff, lt_min_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply key <;> simp

/-- `d₀ = Σ_b (|γ⁻_{π,b} - γ⁻_{σ*,b}| - 1/2)`, equation (9) of [MultOne]. -/
noncomputable def d0 : ℚ := ∑ b ∈ Finset.range q, (|o.gPi b - o.gSig b| - 1 / 2)

/-- The minus coordinates of the Blattner parameters `μ' = γ + ρ - 2ρ_c` of `π` and `σ*`, as displayed in the
open-orbit computation after Lemma 8.33 of [MultOne]:
`μ'⁻_{π,b} = γ⁻_{π,b} + (p+1)/2 - r'_b - (q-1)/2 + b`,
`μ'⁻_{σ*,b} = γ⁻_{σ*,b} + p/2 - s'_b - (q-1)/2 + b`. The paper's formulas are the definition here;
the derivation from `ρ`, `2ρ_c` is not formalized. -/
noncomputable def muPi (b : ℕ) : ℚ :=
  o.gPi b + ((p : ℚ) + 1) / 2 - (o.cnt vp (o.posOf vm b) : ℚ) - ((q : ℚ) - 1) / 2 + b

noncomputable def muSig (b : ℕ) : ℚ :=
  o.gSig b + (p : ℚ) / 2 - (o.cnt wp (o.posOf wm b) : ℚ) - ((q : ℚ) - 1) / 2 + b

/-- `W_b = μ'⁻_{π,b} - μ'⁻_{σ*,b} = (γ⁻_{π,b} - γ⁻_{σ*,b}) + δ⁰_b - 1/2`. -/
lemma muPi_sub_muSig (b : ℕ) : o.muPi b - o.muSig b = (o.gPi b - o.gSig b) + (o.delta0 b : ℚ) - 1 / 2 := by
  unfold muPi muSig delta0
  push_cast
  ring

/-- `|W_b| = |γ⁻_{π,b} - γ⁻_{σ*,b}| - 1/2`: `W_b ≤ 0` if `δ⁰_b = 1` and `W_b ≥ 0` if `δ⁰_b = 0`
(Lemma 8.33 of [MultOne], with the displayed formula for `W_b`). -/
lemma abs_W (hg : o.IsGGP) (hi : o.PlusInterlacing) {b : ℕ} (hb : b < q) :
    |o.muPi b - o.muSig b| = |o.gPi b - o.gSig b| - 1 / 2 := by
  rw [muPi_sub_muSig]
  have hgap := o.gap_ge b hb
  rcases o.sign_delta hg hi hb with ⟨hd, hs⟩ | ⟨hd, hs⟩
  · rw [hd] at *
    rw [abs_of_pos (sub_pos.mpr hs)] at hgap ⊢
    rw [abs_of_nonneg (by simp; linarith)]
    simp
  · rw [hd] at *
    rw [abs_of_neg (sub_neg.mpr hs)] at hgap ⊢
    rw [abs_of_nonpos (by simp; linarith)]
    simp; ring

/-- **Corollary 8.42 of [MultOne]** (combinatorial part): `d₀ = Σ_b |μ'⁻_{π,b} - μ'⁻_{σ*,b}|`, and
`d₀ = 0` iff
`μ'⁻_π = μ'⁻_{σ*}`. (The last equivalence of the corollary, with `Hom_L(τ_π ⊗ τ_σ, ℂ) ≠ 0`, is
the third conjunct of `GGP.cor_ggpdzero`.) -/
theorem d0_eq_sum_abs (hg : o.IsGGP) (hi : o.PlusInterlacing) :
    o.d0 = ∑ b ∈ Finset.range q, |o.muPi b - o.muSig b| := by
  unfold d0
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [abs_W o hg hi (Finset.mem_range.mp hb)]

theorem d0_eq_zero_iff (hg : o.IsGGP) (hi : o.PlusInterlacing) :
    o.d0 = 0 ↔ ∀ b < q, o.muPi b = o.muSig b := by
  rw [d0_eq_sum_abs o hg hi]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => abs_nonneg _)]
  simp [sub_eq_zero]

lemma d0_nonneg (hg : o.IsGGP) (hi : o.PlusInterlacing) : 0 ≤ o.d0 := by
  rw [d0_eq_sum_abs o hg hi]
  exact Finset.sum_nonneg fun b _ => abs_nonneg _

/-- `W_b` is an integer, so `d₀` is a natural number. -/
lemma W_int {b : ℕ} (hb : b < q) :
    ∃ z : ℤ, o.muPi b - o.muSig b = z := by
  obtain ⟨t₁, h₁, hm₁, -, hp₁⟩ := o.pos_vm b hb
  obtain ⟨t₂, h₂, hm₂, -, hp₂⟩ := o.pos_wm b hb
  obtain ⟨z, hz⟩ := o.val_gap t₁ t₂ h₁ h₂ hm₁ hm₂
  refine ⟨z + o.delta0 b, ?_⟩
  rw [muPi_sub_muSig]
  have : o.gPi b - o.gSig b = z + 1 / 2 := by unfold gPi gSig; rw [hp₁, hp₂]; exact hz
  rw [this]
  push_cast
  ring

theorem d0_natCast (hg : o.IsGGP) (hi : o.PlusInterlacing) :
    o.d0 = ((∑ b ∈ Finset.range q, (⌊o.muPi b - o.muSig b⌋).natAbs : ℕ) : ℚ) := by
  rw [d0_eq_sum_abs o hg hi]
  push_cast
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨z, hz⟩ := W_int o (Finset.mem_range.mp hb)
  rw [hz, Int.floor_intCast]
  have : (((z.natAbs : ℕ) : ℤ) : ℚ) = |(z : ℚ)| := by
    rw [Int.natCast_natAbs]; push_cast; rfl
  rw [← this]
  simp


/-- He's eight adjacent pairs `(⊕+), (+⊕), (-⊖), (⊖-), (+-), (-+), (⊕⊖), (⊖⊕)`, under
`+ ↔ v⁺, - ↔ v⁻, ⊕ ↔ w⁺, ⊖ ↔ w⁻` (Lemma 7.9 of [MultOne]; He, Invent. Math. 209 (2017),
Definition 1, p. 838
and p. 839). -/
def heAdj (a b : Mark) : Prop :=
  (a, b) ∈ [(wp, vp), (vp, wp), (vm, wm), (wm, vm), (vp, vm), (vm, vp), (wp, wm), (wm, wp)]

lemma heAdj_iff (a b : Mark) : heAdj a b ↔ (a.inA ∧ b.inB) ∨ (a.inB ∧ b.inA) := by
  cases a <;> cases b <;> simp [heAdj, Mark.inA, Mark.inB]

lemma not_inA_inB {a : Mark} (h : a.inA) : ¬ a.inB := by
  cases a <;> simp [Mark.inA, Mark.inB] at *

lemma not_inB_inA {a : Mark} (h : a.inB) : ¬ a.inA := by
  cases a <;> simp [Mark.inA, Mark.inB] at *

lemma inA_or_inB (a : Mark) : a.inA ∨ a.inB := by
  cases a <;> simp [Mark.inA, Mark.inB]

/-- The Gan--Gross--Prasad interlacing relation of He: all adjacent pairs of marks are among the eight. -/
def HeRelation : Prop := ∀ i, i + 1 < N p q → heAdj (o.mark i) (o.mark (i + 1))

/-- **Lemma 7.9 of [MultOne]**: the interlacing relation of He holds iff the
Harish-Chandra order is a GGP
order. (The `n+1` entries in `𝒜` and `n` in `ℬ` are the block counts of `HCOrder`.)
Trust: b* (the fields `anti`, `coset` of `HCOrder` encode Harish-Chandra's parametrization of the
discrete series, a cited [b] untracked entry of the row; open gap D-HCMultiplicityOne-32, fields of
`HCOrder`). -/
theorem hedictionary : o.HeRelation ↔ o.IsGGP := by
  constructor
  · intro hR
    -- the classes alternate along the word
    have alt : ∀ i, i + 1 < N p q →
        ((o.mark i).inA → (o.mark (i + 1)).inB) ∧ ((o.mark i).inB → (o.mark (i + 1)).inA) := by
      intro i hi
      have := (heAdj_iff _ _).mp (hR i hi)
      constructor
      · intro hA
        rcases this with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact (not_inB_inA h hA).elim
      · intro hB
        rcases this with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd hB (not_inA_inB h)
        · exact h
    -- the first mark is in `𝒜`, by counting
    have cntA : ∀ t, t ≤ N p q → (o.mark 0).inB →
        o.cnt vp t + o.cnt wm t = t / 2 := by
      intro t
      induction t with
      | zero => intro _ _; simp [cnt_zero]
      | succ t ih =>
        intro ht h0
        have ht' : t < N p q := ht
        have ih := ih ht'.le h0
        have P : ∀ i, i ≤ t → ((i % 2 = 0 ∧ (o.mark i).inB) ∨ (i % 2 = 1 ∧ (o.mark i).inA)) := by
          intro i
          induction i with
          | zero => intro _; exact Or.inl ⟨rfl, h0⟩
          | succ i ihi =>
            intro hit
            have := ihi (by omega)
            have hal := alt i (by omega)
            rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨by omega, hal.2 h2⟩
            · exact Or.inl ⟨by omega, hal.1 h2⟩
        have e1 := o.cnt_succ vp t ht'
        have e2 := o.cnt_succ wm t ht'
        rcases P t le_rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hnA := not_inB_inA h2
          have : o.mark t ≠ vp := fun e => hnA (by rw [e]; simp [Mark.inA])
          have : o.mark t ≠ wm := fun e => hnA (by rw [e]; simp [Mark.inA])
          simp [*] at e1 e2
          omega
        · have hv : o.mark t = vp ∨ o.mark t = wm := h2
          rcases hv with hv | hv <;> simp [hv] at e1 e2 <;> omega
    have h0A : (o.mark 0).inA := by
      rcases inA_or_inB (o.mark 0) with h | h
      · exact h
      · exfalso
        have := cntA (N p q) le_rfl h
        rw [o.cnt_N_vp, o.cnt_N_wm] at this
        simp only [N] at this
        omega
    have P : ∀ i, i < N p q → ((i % 2 = 0 ∧ (o.mark i).inA) ∨ (i % 2 = 1 ∧ (o.mark i).inB)) := by
      intro i
      induction i with
      | zero => intro _; exact Or.inl ⟨rfl, h0A⟩
      | succ i ihi =>
        intro hit
        have := ihi (by omega)
        have hal := alt i hit
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by omega, hal.1 h2⟩
        · exact Or.inl ⟨by omega, hal.2 h2⟩
    intro i hi
    rcases P i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun _ => h2⟩
  · intro hg i hi
    rw [heAdj_iff]
    have h1 := hg i (by omega)
    have h2 := hg (i + 1) hi
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · left; exact ⟨h1.1 h, h2.2 (by omega)⟩
    · right; exact ⟨h1.2 h, h2.1 (by omega)⟩

end HCOrder

end AutomorphicPeriods.HCMultiplicityOne.GGP
