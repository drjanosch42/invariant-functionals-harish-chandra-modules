module

public import AutomorphicPeriods.HCMultiplicityOne.Localization.Assembly
public import AutomorphicPeriods.HCMultiplicityOne.Witness.GGP.NonVacuity

/-!
# Non-vacuity of the localization hypotheses

* `orbitEx` is a non-open orbit with `X^*(T_𝒞) = ℤ²`, `c = 1`, one row in `I₀`, one in `I'` (`R_y ≠ 0`), one
  column in `J₀`, one in `J'` (`Z_y ≠ 0`), one weight of `𝔲_𝒞`, a `1 × 1` Schur minor (in
  `sliceEx`); it satisfies (G2), (G4), (G5) with (M), and (LV) is proved for it (not assumed).
  `orbitEx_displayed` exhibits a displayed weight.
* The data `bundleEx W` have one non-open orbit (`orbitEx`) and the GGP open orbit with `q = 1`, one
  coordinate of `im F` (the form `2 X₀`) and `Z_{y₀}^* = ⟨z₀⟩`; the wrappers
  `Deferred.Localization`, `SliceLocalWeights` hold tautologically (`inv = openTerm`, `localWeights
  = displayed`; `locEx`, `slEx`), which shows that they are consistent, not that they hold for the
  GGP pair.
* `ggpNumbersEx0`, `ggpNumbersEx1`: `ggpNumbers_of_geometry` reproduces the numbers of the
  witnesses `G0` (`d₀ = 0`, `W = 0`) and `G1` (`d₀ = 1`, `W = 1`), (G7) holding with equality;
  `theoremG_of_geometry` then gives Theorem G at both.
* `theoremA_geometry_G0`: all hypotheses of `theoremA_of_geometry` (Theorem A (1), (2)) hold at
  witness `G0`, together with the premise (An) of part (2).
* `lpweightbound_local_ex`, `mplus_local_ex`: all hypotheses of `lpweightbound_localWeights` (at
  `orbitEx`, with (M)) and of `mplus_localWeights` (at `orbitP`, with (M⁺) and not (M)) hold.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.Localization.NV

open Module MvPolynomial AutomorphicPeriods.HCMultiplicityOne.TheoremA AutomorphicPeriods.HCMultiplicityOne.GGP
  AutomorphicPeriods.InducedFunctionals.Datum AutomorphicPeriods.HCMultiplicityOne
open AutomorphicPeriods.HCMultiplicityOne.TheoremA.CoreNV AutomorphicPeriods.HCMultiplicityOne.GGP.NV

/-- The slice weights of the example orbit, in `ℤ²` (`e₁ = (1,0)`, `e₂ = (0,1)`). -/
noncomputable def sliceEx : SliceWeights (Fin 2 → ℤ) where
  c := 1
  k := 1
  m' := 1
  r := 1
  u := 1
  tw := fun _ => ![1, 0]
  ω₀ := fun _ => ![0, 1]
  ω' := fun _ => ![0, -1]
  κ₀ := fun _ => ![0, 1]
  κ' := fun _ => ![-1, 0]
  uw := fun _ => ![0, 1]
  wtL' := 0
  A := fun _ _ => 1

/-- The Schur minor `A = (1)` of `sliceEx`: homogeneous of weight `ω₀ - κ₀ = 0`, invertible at `0`.
-/
theorem sliceEx_schur : sliceEx.SchurMinor where
  schur_hom a b := by
    show IsWeightedHomogeneous (fun _ : Fin 1 => (![1, 0] : Fin 2 → ℤ)) (1 : MvPolynomial (Fin 1) ℂ)
      ((![0, 1] : Fin 2 → ℤ) - ![0, 1])
    rw [sub_self]; exact isWeightedHomogeneous_one _ _
  schur_inv := by
    show (Matrix.map (fun _ _ : Fin 1 => (1 : MvPolynomial (Fin 1) ℂ)) constantCoeff).det ≠ 0
    rw [Matrix.det_unique]
    show constantCoeff (1 : MvPolynomial (Fin 1) ℂ) ≠ 0
    simp

/-- The example orbit: `φ = e₁^*` (the minor of `sliceEx` is `A = (1)`). -/
noncomputable def orbitEx : OrbitInput where
  n := 2
  W := sliceEx
  φ := Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0

/-- (G2), the Schur minor, (G4), (G5) with (M), and `c ≥ 1` at the single non-open orbit `orbitEx`.
-/
theorem orbitEx_hyp : G2 (fun _ : Unit => orbitEx) ∧
    (∀ C : Unit, ((fun _ : Unit => orbitEx) C).W.SchurMinor) ∧
    G4 (fun _ : Unit => orbitEx) ∧ G5 (fun _ : Unit => orbitEx) ∧
    ∀ C : Unit, 1 ≤ ((fun _ : Unit => orbitEx) C).W.c := by
  refine ⟨fun _ => ?_, fun _ => ⟨sliceEx_schur.schur_hom, sliceEx_schur.schur_inv⟩, fun _ => ?_,
    fun _ => Or.inl (show (0 : ℤ) ≤ 0 from le_refl 0), fun _ => le_refl 1⟩
  · show ∑ a : Fin 1, (![0, 1] : Fin 2 → ℤ) + ∑ s : Fin 1, (![0, -1] : Fin 2 → ℤ) = 0
    ext i; fin_cases i <;> simp
  · exact ⟨fun _ => show (0 : ℤ) < 1 by decide, fun _ => show (-1 : ℤ) < 0 by decide,
      fun _ => show (0 : ℤ) ≤ 0 by decide, fun _ => show (0 : ℤ) ≤ 0 by decide⟩

/-- A displayed weight of the example orbit (`P = 𝔲`, `α = 0`, `β = 0`, `S = ∅`): `-e₂ - e₁ + wt 𝓛_y`. -/
theorem orbitEx_displayed :
    (-(![0, 1] : Fin 2 → ℤ) - ![1, 0] + (![0, 1] + ![-1, 0])) ∈ orbitEx.W.displayed := by
  refine ⟨Finset.univ, fun _ => 0, fun _ => 0, ∅, ?_⟩
  show _ = -(∑ j ∈ (Finset.univ : Finset (Fin 1)), (![0, 1] : Fin 2 → ℤ)) -
      ∑ l : Fin 1, (0 + 1) • (![1, 0] : Fin 2 → ℤ) + ∑ b : Fin 1, 0 • (![-1, 0] : Fin 2 → ℤ) +
      ∑ s ∈ (∅ : Finset (Fin 1)), (![0, -1] : Fin 2 → ℤ) +
      ((0 : Fin 2 → ℤ) + (∑ b : Fin 1, (![0, 1] : Fin 2 → ℤ) + ∑ b : Fin 1, (![-1, 0] : Fin 2 → ℤ)))
  ext i; fin_cases i <;> simp <;> rfl

/-- (LV) at the example orbit, from (G2), (G4), (G5) and the Schur minor (Theorem lpweightbound):
the displayed weight above is non-zero. -/
theorem orbitEx_lv : (-(![0, 1] : Fin 2 → ℤ) - ![1, 0] + (![0, 1] + ![-1, 0])) ≠ 0 :=
  lv_of_G orbitEx_hyp.1 orbitEx_hyp.2.1 orbitEx_hyp.2.2.1 orbitEx_hyp.2.2.2.1 orbitEx_hyp.2.2.2.2
    () orbitEx_displayed

/-- The forms of `F` at the open orbit: one form `2 X₀` on `N_{y₀} = ⟨X₀⟩ ⊕ ⟨z₀⟩`. -/
noncomputable def formEx : Unit → MvPolynomial (Unit ⊕ Fin 1) ℂ := fun _ => 2 * X (Sum.inl ())

theorem formEx_span : Submodule.span ℂ (Set.range formEx) =
    Submodule.span ℂ (Set.range fun i : Unit => (X (Sum.inl i) : MvPolynomial (Unit ⊕ Fin 1) ℂ)) := by
  have h1 : Set.range formEx = {2 * X (Sum.inl ())} := by
    ext p; simp [formEx, eq_comm]
  have h2 : (Set.range fun i : Unit => (X (Sum.inl i) : MvPolynomial (Unit ⊕ Fin 1) ℂ)) = {X (Sum.inl ())} := by
    ext p
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟩, rfl⟩; rfl
    · rintro rfl; exact ⟨(), rfl⟩
  rw [h1, h2]
  have : (2 : MvPolynomial (Unit ⊕ Fin 1) ℂ) * X (Sum.inl ()) = (2 : ℂ) • X (Sum.inl ()) := by
    rw [smul_eq_C_mul]; rfl
  rw [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ two_ne_zero)]

/-- Weights at the open orbit: `X₀` weight `0`, `z₀` weight `ggpZw δ`. -/
def wtEx (δ : Fin 1 → Bool) : Unit ⊕ Fin 1 → (Fin 1 → ℤ) := Sum.elim (fun _ => 0) (ggpZw δ)

/-- The example data. -/
noncomputable def bundleEx (W : Fin 1 → ℤ) (δ : Fin 1 → Bool) :
    LocalizationData Unit (fun _ => orbitEx) where
  inv d := Module.rank ℂ (H0 formEx (wtEx δ) d (-W))
  openTerm d := Module.rank ℂ (H0 formEx (wtEx δ) d (-W))
  localWeights _ := orbitEx.W.displayed

/-- The wrapper `Deferred.Localization` holds tautologically for `bundleEx`. -/
theorem locEx (W : Fin 1 → ℤ) (δ : Fin 1 → Bool) : Deferred.Localization (bundleEx W δ) := ⟨fun _ _
    => rfl⟩

/-- The wrapper `Deferred.SliceLocalWeights` holds tautologically for `bundleEx`. -/
theorem slEx (W : Fin 1 → ℤ) (δ : Fin 1 → Bool) : Deferred.SliceLocalWeights (bundleEx W δ) :=
  ⟨fun _ => le_refl _⟩

/-- The numbers (`Deferred.GGPInputNumbers`) of witness `G0` (`d₀ = 0`) derived from the geometry
(`W = 0`). -/
theorem ggpNumbersEx0 :
    Deferred.GGPInputNumbers (fun _ : Unit => Xop) (fun _ : Unit => sgn) Set.univ filW (gradedW Xop)
      (∑ b, ((0 : Fin 1 → ℤ) b).natAbs) :=
  have h := ggpNumbers_of_geometry (bundleEx 0 ![true]) (locEx _ _) (slEx _ _)
    ⟨orbitEx_hyp.1, orbitEx_hyp.2.1, orbitEx_hyp.2.2.1, orbitEx_hyp.2.2.2.1, orbitEx_hyp.2.2.2.2⟩
    formEx formEx_span (wtEx ![true]) ![true] ⟨rfl⟩ 0
    ⟨fun _ _ => le_refl 0, fun _ _ => le_refl 0⟩ ⟨fun _ => rfl⟩
    (gradedW Xop) ⟨fun r => by
      show _ = Module.rank ℂ (H0 formEx (wtEx ![true]) r (-0))
      rw [rank_H0_ggp formEx formEx_span (wtEx ![true]) ![true] rfl 0 (fun _ _ => le_refl 0)
        (fun _ _ => le_refl 0) r]
      by_cases hr : r = 0
      · subst hr; simpa using numbersG0.at_d₀
      · rw [numbersG0.off r hr]; simp [hr]⟩
  ⟨h.1, h.2⟩

/-- The numbers (`Deferred.GGPInputNumbers`) of witness `G1` (`d₀ = 1`) derived from the geometry
(`W = 1`, `δ⁰ = 0`). -/
theorem ggpNumbersEx1 :
    Deferred.GGPInputNumbers (fun _ : Unit => (0 : Module.End ℂ CoreNV.W)) (fun _ : Unit => sgn)
        Set.univ
      filW' gradedW' (∑ b, ((1 : Fin 1 → ℤ) b).natAbs) :=
  have h := ggpNumbers_of_geometry (bundleEx 1 ![false]) (locEx _ _) (slEx _ _)
    ⟨orbitEx_hyp.1, orbitEx_hyp.2.1, orbitEx_hyp.2.2.1, orbitEx_hyp.2.2.2.1, orbitEx_hyp.2.2.2.2⟩
    formEx formEx_span (wtEx ![false]) ![false] ⟨rfl⟩ 1
    ⟨fun b h => by fin_cases b; simp at h, fun _ _ => by simp⟩
    ⟨fun _ => rfl⟩ gradedW'
    ⟨fun r => by
      show _ = Module.rank ℂ (H0 formEx (wtEx ![false]) r (-1))
      rw [rank_H0_ggp formEx formEx_span (wtEx ![false]) ![false] rfl 1 (fun b h => by fin_cases b; simp at h)
        (fun _ _ => by simp) r]
      by_cases hr : r = 1
      · subst hr; simpa using numbersG1.at_d₀
      · rw [numbersG1.off r hr]; simp [hr]⟩
  ⟨h.1, h.2⟩

/-- Theorem G at witness `G1`, with the numbers derived from the geometry (the full conclusion of
`theoremG_of_geometry` is obtained; (1) and the equivalence of (4) are recorded here): the invariant functionals form a line,
and `d₀ = 1 ≠ 0`, so `Hom_L(B, 1) = 0`. -/
theorem theoremG_geometry_G1 :
    Module.rank ℂ (homHL (fun _ : Unit => (0 : Module.End ℂ CoreNV.W)) (fun _ : Unit => (0 : ℂ))
        (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ))) = 1 ∧
      Module.rank ℂ (homH sigmaG1 (fun _ : Unit => (1 : ℂ))) = 1 ∧
      ¬ (homLB (fun _ : Unit => (1 : ℂ)) (filW' 0) (gradedW'.stable 0) ≠ ⊥) := by
  have : FiniteDimensional ℂ ↥(filW' 0) := inferInstanceAs (FiniteDimensional ℂ ↥Fil0')
  obtain ⟨⟨h1, h2⟩, -, -, h3, -⟩ := theoremG_of_geometry (bundleEx 1 ![false]) (locEx _ _) (slEx _
      _)
    ⟨orbitEx_hyp.1, orbitEx_hyp.2.1, orbitEx_hyp.2.2.1, orbitEx_hyp.2.2.2.1, orbitEx_hyp.2.2.2.2⟩
    formEx formEx_span
    (wtEx ![false]) ![false] ⟨rfl⟩ 1 ⟨fun b h => by fin_cases b; simp at h, fun _ _ => by simp⟩
        ⟨fun _ => rfl⟩
    gradedW'
    ⟨fun r => by
      show _ = Module.rank ℂ (H0 formEx (wtEx ![false]) r (-1))
      rw [rank_H0_ggp formEx formEx_span (wtEx ![false]) ![false] rfl 1 (fun b h => by fin_cases b; simp at h)
        (fun _ _ => by simp) r]
      by_cases hr : r = 1
      · subst hr; simpa using numbersG1.at_d₀
      · rw [numbersG1.off r hr]; simp [hr]⟩
    GW hdiffG1 anG1
  refine ⟨h1, h2, fun h => ?_⟩
  have := h3.mpr h
  simp at this

/-- The slice weights of `sliceEx` with `wt 𝓛'_y = e₁`: (M) fails, (M⁺) holds. -/
noncomputable def sliceP : SliceWeights (Fin 2 → ℤ) := { sliceEx with wtL' := ![1, 0] }

/-- An orbit satisfying (M⁺) and not (M): `orbitEx` with `wt 𝓛'_y = e₁`. -/
noncomputable def orbitP : OrbitInput :=
  { n := 2, W := sliceP, φ := Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0 }

theorem orbitP_not_M : ¬ orbitP.W.CondM orbitP.φ := by
  show ¬ ((1 : ℤ) ≤ 0); decide

theorem orbitP_Mplus : orbitP.W.CondMplus orbitP.φ := by
  show (1 : ℤ) < ∑ l : Fin 1, (1 : ℤ) + ∑ b : Fin 1, -(-1 : ℤ); simp

/-- (G2), the Schur minor, (G4), (G5) through the branch (M⁺), without (M), and `c ≥ 1` at `orbitP`.
-/
theorem orbitP_hyp : G2 (fun _ : Unit => orbitP) ∧
    (∀ C : Unit, ((fun _ : Unit => orbitP) C).W.SchurMinor) ∧
    G4 (fun _ : Unit => orbitP) ∧ G5 (fun _ : Unit => orbitP) ∧
    ∀ C : Unit, 1 ≤ ((fun _ : Unit => orbitP) C).W.c := by
  refine ⟨fun _ => ?_, fun _ => ⟨sliceEx_schur.schur_hom, sliceEx_schur.schur_inv⟩, fun _ => ?_,
    fun _ => Or.inr orbitP_Mplus, fun _ => le_refl 1⟩
  · show ∑ a : Fin 1, (![0, 1] : Fin 2 → ℤ) + ∑ s : Fin 1, (![0, -1] : Fin 2 → ℤ) = 0
    ext i; fin_cases i <;> simp
  · exact ⟨fun _ => show (0 : ℤ) < 1 by decide, fun _ => show (-1 : ℤ) < 0 by decide,
      fun _ => show (0 : ℤ) ≤ 0 by decide, fun _ => show (0 : ℤ) ≤ 0 by decide⟩

/-- `lpweightbound_localWeights` at the example orbit: the data `bundleEx 0 ![true]` with
`SliceLocalWeights` (`slEx`), and (Ω), the Schur minor, (a)–(d) and (M) at `orbitEx`. -/
theorem lpweightbound_local_ex :
    ∀ x ∈ (bundleEx 0 ![true]).localWeights (), orbitEx.φ x ≤ -1 ∧ x ≠ 0 := fun _ hx =>
  (lpweightbound_localWeights (bundleEx 0 ![true]) (slEx _ _) () (orbitEx_hyp.1 ())
    (orbitEx_hyp.2.1 ()) (orbitEx_hyp.2.2.1 ()) (show (0 : ℤ) ≤ 0 from le_refl 0) hx).2.2
    (orbitEx_hyp.2.2.2.2 ())

/-- Localization data over the orbit `orbitP` (`localWeights` the displayed weights). -/
noncomputable def bundleP : LocalizationData Unit (fun _ => orbitP) where
  inv _ := 0
  openTerm _ := 0
  localWeights _ := orbitP.W.displayed

/-- The wrapper `Deferred.SliceLocalWeights` holds tautologically for `bundleP`. -/
theorem slP : Deferred.SliceLocalWeights bundleP := ⟨fun _ => le_refl _⟩

/-- `mplus_localWeights` at `orbitP`: (Ω), the Schur minor, (a)–(d) and (M⁺) hold, (M) fails. -/
theorem mplus_local_ex : ∀ x ∈ bundleP.localWeights (), orbitP.φ x ≤ -1 ∧ x ≠ 0 := fun _ hx =>
  mplus_localWeights bundleP slP () (orbitP_hyp.1 ()) (orbitP_hyp.2.1 ()) (orbitP_hyp.2.2.1 ())
    orbitP_Mplus hx

/-- (G6_{d₀}) for the data `bundleEx 1 ![false]` with `d₀ = 1` (witness `G1`). -/
theorem G6d0_ex : G6d0 (bundleEx 1 ![false]) 1 := by
  have h : ∀ d, (bundleEx 1 ![false]).openTerm d =
      if d = ∑ b, ((1 : Fin 1 → ℤ) b).natAbs then 1 else 0 := fun d =>
    rank_H0_ggp formEx formEx_span (wtEx ![false]) ![false] rfl 1 (fun b h => by fin_cases b; simp at h)
      (fun _ _ => by simp) d
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [h]; simp [hd]
  · rw [h]; simp

/-- (G7) for `bundleEx 1 ![false]` and the graded filtration of witness `G1`. -/
theorem G7_ex : G7 (bundleEx 1 ![false]) gradedW' (fun _ : Unit => (1 : ℂ)) := by
  intro r
  show _ ≤ Module.rank ℂ (H0 formEx (wtEx ![false]) r (-1))
  rw [rank_H0_ggp formEx formEx_span (wtEx ![false]) ![false] rfl 1 (fun b h => by fin_cases b; simp at h)
    (fun _ _ => by simp) r]
  by_cases hr : r = 1
  · subst hr; simpa using numbersG1.at_d₀.le
  · rw [numbersG1.off r hr]; simp

/-- `prop_core_of_geometry` at witness `G1`: the invariant functionals form a space of dimension `≤ 1`. -/
theorem prop_core_of_geometry_G1 :
    Module.rank ℂ (homHL (fun _ : Unit => (0 : Module.End ℂ CoreNV.W)) (fun _ : Unit => (0 : ℂ))
        (fun _ : Unit => sgn) (fun _ : Unit => (1 : ℂ))) ≤ 1 :=
  (prop_core_of_geometry (bundleEx 1 ![false]) (locEx _ _) (slEx _ _) orbitEx_hyp.1 orbitEx_hyp.2.1
    orbitEx_hyp.2.2.1 orbitEx_hyp.2.2.2.1 orbitEx_hyp.2.2.2.2
      G6d0_ex gradedW'
    G7_ex).1

/-- (G6) for the data `bundleEx 0 ![true]` (witness `G0`, `W = 0`): the open orbit term is `1` in
degree `0` and `0` otherwise. -/
theorem G6_ex0 : G6 (bundleEx 0 ![true]) := by
  have h : ∀ d, (bundleEx 0 ![true]).openTerm d =
      if d = ∑ b, ((0 : Fin 1 → ℤ) b).natAbs then 1 else 0 := fun d =>
    rank_H0_ggp formEx formEx_span (wtEx ![true]) ![true] rfl 0 (fun _ _ => le_refl 0)
      (fun _ _ => le_refl 0) d
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [h]; simp [show d ≠ 0 by omega]
  · rw [h]; simp

/-- (G7) for `bundleEx 0 ![true]` and the graded filtration of witness `G0` (with equality). -/
theorem G7_ex0 : G7 (bundleEx 0 ![true]) (gradedW Xop) (fun _ : Unit => (1 : ℂ)) := by
  intro r
  show _ ≤ Module.rank ℂ (H0 formEx (wtEx ![true]) r (-0))
  rw [rank_H0_ggp formEx formEx_span (wtEx ![true]) ![true] rfl 0 (fun _ _ => le_refl 0)
    (fun _ _ => le_refl 0) r]
  by_cases hr : r = 0
  · subst hr; simpa using numbersG0.at_d₀.le
  · rw [numbersG0.off r hr]; simp

/-- `theoremA_of_geometry` at witness `G0` (`d₀ = 0`): all its hypotheses hold for the data
`bundleEx 0 ![true]` over `orbitEx`, with (R1) given by the graded filtration of `G0` and
`B = Fil_0`, and the premise (An) of part (2) holds (`GGP.NV.anG0`). Recorded: (C1)
`V = B + W_ψ(V)`, `dim Hom_H(V^∞, 1) ≤ 1` from (1), and `dim Hom_{𝔥,L}(V, 1) = 1` from (2). -/
theorem theoremA_geometry_G0 :
    filW 0 ⊔ Wpsi (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
        (fun _ : Unit => (1 : ℂ)) = ⊤ ∧
      Module.rank ℂ (homH sigmaG0 (fun _ : Unit ⊕ Unit => (1 : ℂ))) ≤ 1 ∧
      finrank ℂ (homHL (fun _ : Unit => Xop) (fun _ : Unit => (0 : ℂ)) (fun _ : Unit => sgn)
        (fun _ : Unit => (1 : ℂ))) = 1 := by
  have : FiniteDimensional ℂ ↥(filW 0) := inferInstanceAs (FiniteDimensional ℂ ↥Fil0)
  obtain ⟨Λ, hΛ⟩ := anG0
  obtain ⟨⟨-, ⟨hV, -⟩, ⟨-, hH⟩, -⟩, h2⟩ :=
    theoremA_of_geometry (dψ := fun _ : Unit => (0 : ℂ)) (bundleEx 0 ![true]) (locEx _ _)
      (slEx _ _) (hB := (gradedW Xop).stable 0) ⟨gradedW Xop, rfl⟩ orbitEx_hyp.1
      orbitEx_hyp.2.1 orbitEx_hyp.2.2.1 orbitEx_hyp.2.2.2.1 orbitEx_hyp.2.2.2.2 G6_ex0 G7_ex0
      GW hdiffG0
  exact ⟨hV, hH, (h2 Λ hΛ).2.2.2.1⟩

/-- An orbit violating (a): `orbitEx` with `φ = 0`. -/
noncomputable def orbitBad : OrbitInput := { orbitEx with φ := 0 }

/-- Data over `orbitBad` with `inv 0 = 0 ≠ 1 = openTerm 0`: the wrapper `Deferred.Localization` is
conditional on (a) and (LV) and does not by itself force `inv = openTerm`. -/
noncomputable def bundleBad : LocalizationData Unit (fun _ => orbitBad) where
  inv _ := 0
  openTerm _ := 1
  localWeights _ := ∅

theorem locBad : Deferred.Localization bundleBad := ⟨fun h => by
    have : (0 : ℤ) < 0 := (h ()).1 (0 : Fin 1)
    exact absurd this (lt_irrefl 0)⟩

theorem slBad : Deferred.SliceLocalWeights bundleBad := ⟨fun _ => Set.empty_subset _⟩

theorem bundleBad_ne : bundleBad.inv 0 ≠ bundleBad.openTerm 0 := by
  simp [bundleBad]

/-- Over `orbitEx`, which satisfies (G2), (G4), (G5), all data satisfying the two wrappers have `inv
= openTerm` (`prop_axiomsG`): the conclusion is forced by the proved (LV), through
`SliceLocalWeights`, and not by the choice of the data. -/
theorem bundle_over_orbitEx (B : LocalizationData Unit (fun _ => orbitEx)) (hloc :
    Deferred.Localization B)
    (hsl : Deferred.SliceLocalWeights B) (d : ℕ) :
    B.inv d = B.openTerm d :=
  prop_axiomsG B hloc hsl orbitEx_hyp.1 orbitEx_hyp.2.1 orbitEx_hyp.2.2.1 orbitEx_hyp.2.2.2.1
    orbitEx_hyp.2.2.2.2 d

end AutomorphicPeriods.HCMultiplicityOne.Localization.NV
