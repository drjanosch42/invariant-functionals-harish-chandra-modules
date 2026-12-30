module

public import AutomorphicPeriods.HCMultiplicityOne.RSComplex.Model

/-!
# `φ > 0` on the weights of `N^{+,*}` (first assertion of
Theorem 8.32 of [MultOne], (G4) for the
Rankin–Selberg pair at a complex place)

Paper labels: Theorem 8.32 of [MultOne] (the paragraph "`N^{+,*}`" of its proof, four weight types),
Lemma 8.16 of [MultOne], Proposition 8.27 of [MultOne] (i). The four-case linear algebra of
the paper is carried out
here on the concrete subspace `Nstar` (Model.lean): every entry `x_{km}`, `k < m`, of an element of `N^{+,*}` whose
weight `w k - w m` is not positive under `φ` vanishes. Hence `φ > 0` on all weights of `N^{+,*}`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RSComplex

open AutomorphicPeriods.HCMultiplicityOne.GGP

variable {p : ℕ} (d : OrbitDatum p)

/-- The cocharacter `φ` of Lemma 8.16 of [MultOne] as a homomorphism `ℤ^p → ℤ`: `⟨φ, e_i⟩ = φ_i`.
Source: Lemma 8.16 of [MultOne]. -/
noncomputable def phiHom : Wt p →+ ℤ :=
  AddMonoidHom.mk' (fun β => ∑ i : Fin p, β i * d.phi i) (by intro a b; simp [add_mul, Finset.sum_add_distrib])

/-- `φ` on the weight of `c_k`. -/
noncomputable def phiW : Option (Fin p) → ℤ
  | none => 0
  | some i => d.phi i

theorem phi_of_mem_S {i : ℕ} (h : i ∈ d.S) : d.phi i = 0 := by
  apply OrbitDatum.phi_of_not_mem
  · intro hi; exact ((OrbitDatum.mem_Iact d).mp ((OrbitDatum.mem_Iplus d).mp hi).1).2 h
  · intro hi; exact ((OrbitDatum.mem_Iact d).mp ((OrbitDatum.mem_Iminus d).mp hi).1).2 h

theorem phiHom_ev (i : Fin p) : phiHom d (ev d i) = d.phi i := by
  unfold ev
  split_ifs with h
  · simp [phi_of_mem_S d h]
  · simp [phiHom]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem phiHom_wpos (a : Option (Fin p)) : phiHom d (wpos d a) = phiW d a := by
  cases a <;> simp [wpos, phiW, phiHom_ev]

theorem trichotomy (i : Fin p) :
    (i : ℕ) ∈ d.S ∨ (i : ℕ) ∈ d.Iplus ∨ (i : ℕ) ∈ d.Iminus := by
  by_cases hS : (i : ℕ) ∈ d.S
  · exact Or.inl hS
  · have hA : (i : ℕ) ∈ d.Iact := (OrbitDatum.mem_Iact d).mpr ⟨i.2, hS⟩
    by_cases hP : (i : ℕ) ∈ d.Iplus
    · exact Or.inr (Or.inl hP)
    · exact Or.inr (Or.inr ((OrbitDatum.mem_Iminus d).mpr ⟨hA, hP⟩))

theorem phi_pos_of_Iplus {i : ℕ} (h : i ∈ d.Iplus) : 0 < d.phi i := by
  rw [OrbitDatum.phi_of_mem_Iplus d h]; positivity

theorem phi_neg_of_Iminus {i : ℕ} (h : i ∈ d.Iminus) : d.phi i < 0 := by
  rw [OrbitDatum.phi_of_mem_Iminus d h]
  have : (0 : ℤ) < 2 ^ d.posMinus i := by positivity
  omega

variable (K : Type*) [Field K]

/-- The zero entries of `N^{+,*}` in the row `c_{k₀}`: if `j ∈ 𝖲`, or `j ∈ I₊` with `ς⁻¹ j > k₀` (then
`j ≺ l_*` for some `l_* ∈ 𝖲`, Lemma 8.16 of [MultOne] (iii)), then `x_{k₀, ς⁻¹ j} = 0` for
`x ∈ N^{+,*}`: the third and
fourth weight types of the proof of Theorem 8.32 of [MultOne] (`β = -e_j`, `β = 0`).
Source: Theorem 8.32 of [MultOne]. -/
theorem Nstar_none_zero {x : Coef p K} (hx : x ∈ Nstar d K) (j : Fin p)
    (hj : (j : ℕ) ∈ d.S ∨ ((j : ℕ) ∈ d.Iplus ∧ d.k0 < d.sinv j)) : x none (some j) = 0 := by
  rcases hj with hS | ⟨hP, hk⟩
  · have e := hx.2 j j le_rfl
    unfold eqN at e
    have hk := (d.S_sub j hS).2
    rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _)), ite_eq_left_of_eq_true _ _ (eq_true ⟨hS, hk⟩)] at e
    simpa using e
  · obtain ⟨l, hl, hjl⟩ := (OrbitDatum.ggpphi d).2.2.2.2.1 j hP hk
    have hlp : l < p := (d.S_sub l hl).1
    have e := hx.2 ⟨l, hlp⟩ j (by rw [Fin.le_def]; exact hjl.1.le)
    unfold eqN at e
    have hn : ¬ d.sinv l < d.sinv j := by have := hjl.2; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true ⟨hl, hk⟩)] at e
    simpa using e

/-- The entry lemma: for `x ∈ N^{+,*}` and `k < m` with `x_{km} ≠ 0`, `⟨φ, w k - w m⟩ > 0`. This is the first
assertion of Theorem 8.32 of [MultOne] for `N^{+,*}` (the four weight types `e_i - e_j`, `e_i`,
`-e_j`, `0`).
Source: Theorem 8.32 of [MultOne]. -/
theorem entry_pos {x : Coef p K} (hx : x ∈ Nstar d K) (a b : Option (Fin p)) (hlt : posn d a < posn d b)
    (hne : x a b ≠ 0) : 0 < phiW d a - phiW d b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := OrbitDatum.ggpphi d
  cases a with
  | none =>
    cases b with
    | none => simp [posn] at hlt
    | some j =>
      simp only [posn] at hlt
      rcases trichotomy d j with hS | hP | hM
      · exact absurd (Nstar_none_zero d K hx j (Or.inl hS)) hne
      · exact absurd (Nstar_none_zero d K hx j (Or.inr ⟨hP, hlt⟩)) hne
      · have := phi_neg_of_Iminus d hM
        simp [phiW]; omega
  | some i =>
    cases b with
    | none =>
      simp only [posn] at hlt
      rcases trichotomy d i with hS | hP | hM
      · have := (d.S_sub i hS).2; omega
      · have := phi_pos_of_Iplus d hP
        simp [phiW]; omega
      · have := (h6 i hM).1; omega
    | some j =>
      simp only [posn] at hlt
      by_cases hij : (i : ℕ) < j
      · have := h2 i j i.2 j.2 ⟨hij, hlt⟩
        simp [phiW]; omega
      · have hji : j ≤ i := by rw [Fin.le_def]; omega
        have e := hx.2 i j hji
        unfold eqN at e
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at e
        by_cases hiS : (i : ℕ) ∈ d.S
        · have hk := (d.S_sub i hiS).2
          have hkj : d.k0 < d.sinv j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hiS, hkj⟩)] at e
          have hnz : x none (some j) ≠ 0 := by
            intro h0; rw [h0, add_zero] at e; exact hne e
          rcases trichotomy d j with hS | hP | hM
          · exact absurd (Nstar_none_zero d K hx j (Or.inl hS)) hnz
          · exact absurd (Nstar_none_zero d K hx j (Or.inr ⟨hP, hkj⟩)) hnz
          · have := phi_neg_of_Iminus d hM
            have h0 := phi_of_mem_S d hiS
            simp [phiW]; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hiS h.1)), add_zero] at e
          exact absurd e hne

/-- **(G4), first assertion of Theorem 8.32 of [MultOne] for `N^{+,*}`**: `φ > 0` on every weight of
`N^{+,*}_𝒞`. This is
(a) of (LP′) at the complex place, and by `Z_y ≅ N_𝒞^*` also (b).
Source: Theorem 8.32 of [MultOne]. -/
theorem multN_pos {β : Wt p} (h : 0 < multN d K β) : 0 < phiHom d β := by
  have hn : Nontrivial ↥(Nstar d K ⊓ Wsp d K β) := Module.finrank_pos_iff.mp h
  obtain ⟨⟨x, hxm⟩, hne⟩ := exists_ne (0 : ↥(Nstar d K ⊓ Wsp d K β))
  have hx0 : x ≠ 0 := fun h0 => hne (Subtype.ext h0)
  have : ∃ a b, x a b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (funext fun a => funext fun b => hcon a b)
  obtain ⟨a, b, hab⟩ := this
  have hlt : posn d a < posn d b := by
    by_contra hc; exact hab (hxm.1.1 a b hc)
  have hw := hxm.2 a b hab
  have := entry_pos d K hxm.1 a b hlt hab
  rw [← hw, map_sub, phiHom_wpos, phiHom_wpos]
  exact this

end AutomorphicPeriods.HCMultiplicityOne.RSComplex
