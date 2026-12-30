module

public import AutomorphicPeriods.InducedFunctionals.Route2.MirabolicH

/-!
# Non-vacuity of the mirabolic lemma at `K = ℚ`, `N = 2` (`n = 1`)

The flag and mirabolic statements (`Route2/Flags.lean`, `FlagPairs.lean`, `MirabolicOrbits.lean`,
`MirabolicH.lean`) carry no analytic hypotheses; what must be excluded is vacuity of the
definitions (trivial actions, a single orbit). Witness at `K = ℚ`, `n = 1`:
* two complete flags of `ℚ²` in relative position `w₀`, i.e. `F_std ≠ w₀ F_std` (`std_ne_rev`), so the
  Bruhat statement `Flag.exists_common` produces a non-trivial permutation;
* two points `x₀, x₁ ∈ Y` of the `Hst`-space, with `x₀` having trivial stabilizer (the open orbit) and
  `x₁` having a stabilizer element `h ≠ 1` of determinant `2` (the cocharacter `τ(2)` of the boundary
  normal form `nf 1 [N]`, transported by a `g₁ ∈ GL_2(ℚ)`), and `x₁` not in the `Hst`-orbit of `x₀`
  (`two_orbits`): the action of `Hst` on `Y` is not transitive, and the stabilizers are not all trivial.
-/

@[expose] public section

open Matrix

namespace AutomorphicPeriods.InducedFunctionals.Route2.NonVacuity

/-- The unit `2 ∈ ℚˣ`. -/
def t2 : ℚˣ := Units.mk0 2 (by norm_num)

/-- `F_std ≠ w₀ F_std` for `N = 2`: `e_0 ∈ F_1` of the first but not of the second. -/
theorem std_ne_rev :
    (Flag.std : Flag ℚ 2) ≠ Flag.ofGL (permGL (Fin.revPerm : Equiv.Perm (Fin 2))) := by
  intro h
  have h1 := congrArg (fun F : Flag ℚ 2 => F.F 1) h
  have hmem : (Pi.single 0 1 : Fin 2 → ℚ) ∈ (Flag.std : Flag ℚ 2).F 1 := by
    rw [Flag.std_F, mem_stdFlag]
    intro j hj
    have : j ≠ 0 := fun e => by subst e; simp at hj
    simp [this]
  rw [h1] at hmem
  have hmem' : (Pi.single 0 1 : Fin 2 → ℚ) ∈ glMap (permGL (Fin.revPerm : Equiv.Perm (Fin 2)))
      (stdFlag (1 : Fin 3)) := hmem
  obtain ⟨x, hx, hxe⟩ := hmem'
  have := congrArg (fun w => (((permGL (Fin.revPerm : Equiv.Perm (Fin 2)) : GL (Fin 2) ℚ)⁻¹ :
    GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ w) hxe
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mulVec, permGL_inv_mulVec] at this
  have hx' : x ∈ stdFlag (K := ℚ) (1 : Fin 3) := hx
  rw [mem_stdFlag] at hx'
  have h1x := hx' 1 le_rfl
  have h2 := congrFun this 1
  simp [h1x] at h2

/-- Two `Hst`-orbits on `Y` (for `n = 1`, over `ℚ`), one with trivial stabilizer and one with a
non-trivial stabilizer element of determinant `2`. -/
theorem two_orbits :
    ∃ x₀ x₁ : Flag ℚ 2 × Flag ℚ 2, InY x₀ ∧ InY x₁ ∧
      (∀ h : GL (Fin 2) ℚ, Hst h → pairSmul h x₀ = x₀ → h = 1) ∧
      (∃ h : GL (Fin 2) ℚ, Hst h ∧ pairSmul h x₁ = x₁ ∧ h ≠ 1 ∧
        (h : Matrix (Fin 2) (Fin 2) ℚ).det = 2) ∧
      ¬ ∃ h : GL (Fin 2) ℚ, Hst h ∧ pairSmul h x₀ = x₁ := by
  obtain ⟨x₀, hx₀, h0, -, -⟩ := hst_open_orbit (K := ℚ) (n := 1)
  have hne : ¬ ((1 : Equiv.Perm (Fin 2)) = Fin.revPerm ∧ (Finset.univ : Finset (Fin 2)) = Finset.univ) := by
    rintro ⟨h, -⟩
    have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
    simp at this
  obtain ⟨τ, hτ⟩ := nf_boundary_cocharacter (K := ℚ) (N := 2) (1 : Equiv.Perm (Fin 2)) Finset.univ hne
  -- `nf 1 [N]` has `ind univ ∉ F'_{N-1}`
  obtain ⟨g₁, F₁, hg₁⟩ := Triple.exists_smul_eq_psi (K := ℚ) (n := 1)
    (nf (1 : Equiv.Perm (Fin 2)) Finset.univ) (ind_univ_not_mem _)
  have hx₁ : InY ((F₁, Flag.std) : Flag ℚ 2 × Flag ℚ 2) := by
    show (Flag.std : Flag ℚ 2).F (hypIdx 1) = hyp ℚ 1
    rw [Flag.std_F]; rfl
  set h₁ : GL (Fin 2) ℚ := g₁ * τ t2 * g₁⁻¹ with hh₁
  have hfix : Triple.smul h₁ (psi (F₁, Flag.std)) = psi (F₁, Flag.std) := by
    rw [← hg₁, hh₁, Triple.smul_smul]
    have e : g₁ * τ t2 * g₁⁻¹ * g₁ = g₁ * τ t2 := by group
    rw [e, ← Triple.smul_smul, (hτ t2).1]
  have hdet : (h₁ : Matrix (Fin 2) (Fin 2) ℚ).det = 2 := by
    rw [hh₁, det_conj_GL]; exact (hτ t2).2.trans (by simp [t2])
  have hh1ne : h₁ ≠ 1 := by
    intro e; rw [e] at hdet; simp at hdet
  obtain ⟨hH, hP⟩ := (psi_smul_iff hx₁ hx₁ h₁).1 hfix
  refine ⟨x₀, (F₁, Flag.std), hx₀, hx₁, h0, ⟨h₁, hH, hP, hh1ne, hdet⟩, ?_⟩
  rintro ⟨h, hh, hh'⟩
  have : h⁻¹ * h₁ * h = 1 := by
    apply h0 _ ?_ ?_
    · exact Hst_mul (Hst_mul (Hst_inv hh) hH) hh
    · rw [← pairSmul_smul, ← pairSmul_smul, hh', hP, ← hh', pairSmul_smul, inv_mul_cancel,
        pairSmul_one]
  apply hh1ne
  calc h₁ = h * (h⁻¹ * h₁ * h) * h⁻¹ := by group
    _ = 1 := by rw [this]; group

end AutomorphicPeriods.InducedFunctionals.Route2.NonVacuity
