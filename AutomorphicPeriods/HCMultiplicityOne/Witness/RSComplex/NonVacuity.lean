module

public import AutomorphicPeriods.HCMultiplicityOne.RSComplex.Bound

/-!
# Non-vacuity

The case `n = p = 1`, `k₀ = 0`, `ς⁻¹(0) = 1`, `𝖲 = ∅`: one of the two non-open `B_1`-orbits on `Fl(V₁⁺) = ℙ¹` (the fixed point
`⟨e₀⟩`), `T_𝒞 = T_1`, `N^{+,*}` the line of weight `-e₀`, `𝔲_𝒞 = 0`. All hypotheses of `prop_rscomplexlocal_ii` are
verified by computation (the slice polynomial `f = t`; the dimension inequality is the theorem `dimCount`), and the conclusion `⟨φ, ν_𝒞⟩ = -2 ≤ -1` is
substantive.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RSComplex

open AutomorphicPeriods.HCMultiplicityOne.GGP

/-- The non-open orbit datum for `p = 1`. -/
def d1 : OrbitDatum 1 where
  k0 := 0
  sinv := fun _ => 1
  k0_le := Nat.zero_le _
  sinv_le := fun _ _ => le_rfl
  sinv_ne := by intro i _; omega
  sinv_inj := by intro i j hi hj _; omega
  S := ∅
  S_sub := by simp
  S_anti := by simp

/-- The coordinate vector `x₀ = c_{k₀} ⊗ c_1^*`. -/
def x0 : Coef 1 ℚ := fun a b => if a = none ∧ b = some 0 then 1 else 0

/-- The weight `-e₀`. -/
def be : Wt 1 := fun _ => -1

theorem ex1_nonOpen : NonOpen d1 := by simp [NonOpen, d1]

theorem ex1_dimT : dimT d1 = 1 := by
  simp [dimT, OrbitDatum.Iact, d1]

/-- For `d1`, every coordinate of a point of `N^{+,*}` other than the coordinate `(none, some 0)`
of `x₀` vanishes. -/
theorem ex1_supp {x : Coef 1 ℚ} (hx : x ∈ Nstar d1 ℚ) (a b : Option (Fin 1))
    (h : ¬ (a = none ∧ b = some 0)) : x a b = 0 := by
  apply hx.1
  rcases a with _ | ⟨i, hi⟩ <;> rcases b with _ | ⟨j, hj⟩ <;> simp_all [posn, d1]
  all_goals omega

private theorem ex1_w : wpos d1 none - wpos d1 (some 0) = be := by
  funext i
  fin_cases i
  simp [wpos, ev, d1, be]

theorem ex1_mem (c : ℚ) : c • x0 ∈ Nstar d1 ℚ ⊓ Wsp d1 ℚ be := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a b h
    rcases a with _ | ⟨i, hi⟩ <;> rcases b with _ | ⟨j, hj⟩ <;> simp_all [posn, d1, x0]
  · intro i j _
    simp [eqN, d1]
  · intro a b h
    have : a = none ∧ b = some 0 := by
      by_contra hc
      apply h
      simp [x0, hc]
    obtain ⟨rfl, rfl⟩ := this
    exact ex1_w

theorem ex1_multN_be : multN d1 ℚ be = 1 := by
  unfold multN
  have : Nstar d1 ℚ ⊓ Wsp d1 ℚ be = Submodule.span ℚ {x0} := by
    ext x
    constructor
    · intro hx
      rw [Submodule.mem_span_singleton]
      refine ⟨x none (some 0), ?_⟩
      funext a b
      by_cases hc : a = none ∧ b = some 0
      · obtain ⟨rfl, rfl⟩ := hc; simp [x0]
      · simp [x0, hc, ex1_supp hx.1 a b hc]
    · intro hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact ex1_mem c
  rw [this, finrank_span_singleton]
  intro h
  have := congrFun (congrFun h none) (some 0)
  simp [x0] at this

theorem ex1_multN_ne {β : Wt 1} (hβ : β ≠ be) : multN d1 ℚ β = 0 := by
  unfold multN
  have : Nstar d1 ℚ ⊓ Wsp d1 ℚ β = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have h1 : x none (some 0) ≠ 0 := by
      intro h0
      apply hne
      funext a b
      by_cases hc : a = none ∧ b = some 0
      · obtain ⟨rfl, rfl⟩ := hc; simpa using h0
      · simpa using ex1_supp hx.1 a b hc
    exact hβ ((hx.2 none (some 0) h1).symm.trans ex1_w)
  rw [this]; simp

theorem ex1_multU (β : Wt 1) : multU d1 ℚ β = 0 := by
  unfold multU
  have : Ustar d1 ℚ ⊓ WspU d1 ℚ β = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro X hX
    funext i j
    apply hX.1.1
    simp [OrbitDatum.prec, d1]
  rw [this]; simp

theorem ex1_be_mem : be ∈ allW d1 := by
  unfold allW
  exact Finset.mem_image.mpr ⟨(none, some 0), Finset.mem_univ _, ex1_w⟩

/-- The only coordinate of the slice. -/
def ex1_l : SliceIdx d1 ℚ := ⟨⟨be, ex1_be_mem⟩, ⟨0, by rw [ex1_multN_be]; exact one_pos⟩⟩

/-- **Non-vacuity of `prop_rscomplexlocal_ii`**: all hypotheses hold for `d1` with `L = e₀` and `f = t`, and the
conclusion is `⟨φ, ν_𝒞⟩ ≤ -1` for the cocharacter `phiHom d1`. -/
theorem ex1_prop_ii :
    (∀ φ' : Wt 1 →+ ℤ, (∀ l : SliceIdx d1 ℚ, 0 < φ' (sliceW d1 ℚ l)) →
      φ' (nuC d1 ℚ (-be)) ≤ -(dimT d1 : ℤ)) ∧ phiHom d1 (nuC d1 ℚ (-be)) ≤ -1 := by
  refine prop_rscomplexlocal_ii d1 ℚ ex1_nonOpen (-be)
    (f := MvPolynomial.X ex1_l) ?_ (MvPolynomial.X_ne_zero _)
  rw [neg_neg]
  exact MvPolynomial.isWeightedHomogeneous_X _ _ _

/-- The conclusion of `ex1_prop_ii` is substantive: `⟨φ, ν_𝒞⟩ = -2` for `d1`. -/
theorem ex1_phi_nu : phiHom d1 (nuC d1 ℚ (-be)) = -2 := by
  have h0 : wtDetU d1 ℚ = 0 := by
    unfold wtDetU; simp [ex1_multU]
  have hN : wtDetN d1 ℚ = be := by
    unfold wtDetN
    rw [Finset.sum_eq_single_of_mem be ex1_be_mem (fun β _ hβ => by simp [ex1_multN_ne hβ])]
    simp [ex1_multN_be]
  have hphi : d1.phi 0 = -1 := by
    have hm : (0 : ℕ) ∈ d1.Iminus := by
      rw [OrbitDatum.mem_Iminus, OrbitDatum.mem_Iplus]
      simp [OrbitDatum.Iact, d1]
    rw [OrbitDatum.phi_of_mem_Iminus d1 hm]
    simp [OrbitDatum.posMinus]
  unfold nuC
  rw [h0, hN]
  simp only [add_zero, map_sub, map_neg]
  have : phiHom d1 be = 1 := by
    simp [phiHom, be, hphi]
  rw [this]; norm_num

end AutomorphicPeriods.HCMultiplicityOne.RSComplex
