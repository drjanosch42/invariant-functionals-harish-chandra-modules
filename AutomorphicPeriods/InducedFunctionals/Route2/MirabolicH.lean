module

public import AutomorphicPeriods.InducedFunctionals.Route2.MirabolicOrbits

/-!
# The group `diag(GL_n, 1)` and the reduction to triples

Paper label: Lemma 6.5 of [IndFunct], first
paragraph of the proof: "`diag(GL_n, 1)` is the stabilizer in `GL_N` of the pair `(e_N, ℂⁿ)`, and `GL_N`
acts transitively on the pairs `(v, P)` with `v ∉ P`. So `(V_•, W_•) ↦ (V_•, W'_•, e_N)` is a bijection,
preserving stabilizers, from the `H_ℂ`-orbits on `𝒳` onto the `GL_N`-orbits on the triples `(F, F', v)`
with `v ∉ F'_{N−1}`."

Encoding: `N = n + 1`; `hyp = ⟨e_1,…,e_n⟩ = F_std,n` is `ℂⁿ`;
`Hst g` says `g e_N = e_N` and `g hyp = hyp` (the group `diag(GL_n, 1)`, characterized as the
stabilizer, as in the paper; the isomorphism `h ↦ diag(h, 1)` from `GL_n` and the identification
`Fl_n ≅ Y := {F' ∈ Fl_N : F'_n = hyp}`, `W ↦ W'`, are on paper); `ν` is `det_N`
(the paper: "`ν` corresponds to `det` on `GL_N`"). The pairs `(V_•, W'_•)` are the points `x` of `Y`.
Proved: transitivity on pairs `(v, P)`, `v ∉ P` (`Triple.exists_smul_eq_psi`), equivalence of orbits and
stabilizers (`psi_smul_iff`), the orbit count `≤ N! 2^N`, the unique open orbit with trivial stabilizer,
and the cocharacter outside it, for `Hst`-orbits on `Y`.
-/

@[expose] public section

open Matrix

namespace AutomorphicPeriods.InducedFunctionals.Route2

variable {K : Type*} [Field K] {n : ℕ}

/-- The index `N − 1 = n` of the hyperplane in the chain `F_0 ≤ … ≤ F_N`, `N = n + 1`. -/
def hypIdx (n : ℕ) : Fin (n + 1 + 1) := Fin.castSucc (Fin.last n)

/-- `ℂⁿ ⊂ ℂ^N`: the hyperplane `x_N = 0`. -/
def hyp (K : Type*) [Field K] (n : ℕ) : Submodule K (Fin (n + 1) → K) := stdFlag (hypIdx n)

/-- The vector `e_N`. -/
def eN (K : Type*) [Field K] (n : ℕ) : Fin (n + 1) → K := Pi.single (Fin.last n) 1

/-- `Hst g`: `g` lies in the stabilizer of the pair `(e_N, ℂⁿ)`, i.e. in `diag(GL_n, 1)`. -/
def Hst (g : GL (Fin (n + 1)) K) : Prop :=
  (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ eN K n = eN K n ∧ glMap g (hyp K n) = hyp K n

/-- `Y`: pairs of flags `(F, F')` with `F'_{N−1} = ℂⁿ` (the pairs `(V_•, W'_•)`). -/
def InY (x : Flag K (n + 1) × Flag K (n + 1)) : Prop := x.2.F (hypIdx n) = hyp K n

/-- The action of `GL_N` on pairs of flags. -/
def pairSmul (g : GL (Fin (n + 1)) K) (x : Flag K (n + 1) × Flag K (n + 1)) :
    Flag K (n + 1) × Flag K (n + 1) := (x.1.smul g, x.2.smul g)

theorem pairSmul_smul (g h : GL (Fin (n + 1)) K) (x : Flag K (n + 1) × Flag K (n + 1)) :
    pairSmul g (pairSmul h x) = pairSmul (g * h) x := by
  simp [pairSmul, Flag.smul_smul]

theorem pairSmul_one (x : Flag K (n + 1) × Flag K (n + 1)) : pairSmul (1 : GL (Fin (n + 1)) K) x = x := by
  simp [pairSmul, Flag.smul_one]

/-- `x ↦ (F, F', e_N)`. -/
def psi (x : Flag K (n + 1) × Flag K (n + 1)) : Triple K (n + 1) := (x.1, x.2, eN K n)

theorem Flag.std_F {N : ℕ} (i : Fin (N + 1)) : (Flag.std (K := K) (N := N)).F i = stdFlag i := by
  show glMap 1 (stdFlag i) = stdFlag i
  exact glMap_one _

theorem std_inY : InY ((Flag.std, Flag.std) : Flag K (n + 1) × Flag K (n + 1)) := by
  show Flag.std.F (hypIdx n) = hyp K n
  rw [Flag.std_F]; rfl

/-- Orbits and stabilizers: `g · ψ(x) = ψ(x')` for `x, x' ∈ Y` iff `g ∈ Hst` and `g · x = x'`
(the bijection of `H`-orbits with `GL_N`-orbits on `{v ∉ F'_{N−1}}` preserves stabilizers). -/
theorem psi_smul_iff {x x' : Flag K (n + 1) × Flag K (n + 1)} (hx : InY x) (hx' : InY x')
    (g : GL (Fin (n + 1)) K) :
    Triple.smul g (psi x) = psi x' ↔ Hst g ∧ pairSmul g x = x' := by
  constructor
  · intro h
    simp only [Triple.smul, psi, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨h3, ?_⟩, Prod.ext h1 h2⟩
    have := congrArg (fun F : Flag K (n + 1) => F.F (hypIdx n)) h2
    simp only [Flag.smul] at this
    rw [hx] at this
    rw [this]; exact hx'
  · rintro ⟨⟨h3, -⟩, h⟩
    simp only [pairSmul, Prod.ext_iff] at h
    simp [Triple.smul, psi, h.1, h.2, h3]

/-- `v ∈ F_{N−1}` for `F = ofGL a` iff the last coordinate of `a⁻¹ v` vanishes. -/
theorem mem_ofGL_hyp_iff (a : GL (Fin (n + 1)) K) (v : Fin (n + 1) → K) :
    v ∈ (Flag.ofGL a).F (hypIdx n) ↔
      (((a⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v) (Fin.last n) = 0 := by
  have hlast : ∀ j : Fin (n + 1), (hypIdx n).val ≤ j.val → j = Fin.last n := by
    intro j hj
    have hv : (hypIdx n).val = n := rfl
    rw [hv] at hj
    exact Fin.ext (by rw [Fin.val_last]; have := j.2; omega)
  have hinv : ((a : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) *ᵥ
      (((a⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul]; simp
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ stdFlag (hypIdx n) := hx
    rw [mem_stdFlag] at hx'
    have : ((a⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ
        ((a : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul]; simp
    simp only [Matrix.mulVecLin_apply] at *
    rw [this]; exact hx' _ le_rfl
  · intro h
    refine ⟨_, ?_, hinv⟩
    show _ ∈ stdFlag (hypIdx n)
    rw [mem_stdFlag]
    intro j hj
    rw [hlast j hj]; exact h

/-- An upper triangular invertible matrix whose `m`-th column is a prescribed vector `u` supported on
`{r ≤ m}` with `u m ≠ 0`. -/
theorem exists_upper_col {N : ℕ} (u : Fin N → K) (m : Fin N) (hm : u m ≠ 0)
    (hmax : ∀ r, u r ≠ 0 → r ≤ m) :
    ∃ c : GL (Fin N) K, (c : Matrix (Fin N) (Fin N) K).BlockTriangular id ∧
      (c : Matrix (Fin N) (Fin N) K) *ᵥ Pi.single m 1 = u := by
  classical
  set M : Matrix (Fin N) (Fin N) K := Matrix.updateCol 1 m u with hM
  have hMapp : ∀ r c, M r c = if c = m then u r else (1 : Matrix (Fin N) (Fin N) K) r c := by
    intro r c; by_cases h : c = m <;> simp [hM, h]
  have hMtri : M.BlockTriangular id := by
    intro r c hcr
    rw [hMapp]
    by_cases h : c = m
    · subst h
      simp only [ite_true]
      by_contra hne
      exact absurd (hmax r hne) (not_le.2 hcr)
    · have hcr' : c < r := hcr
      simp [h, hcr'.ne']
  have hMdet : M.det = u m := by
    rw [Matrix.det_of_isUpperTriangular hMtri, Finset.prod_eq_single m]
    · simp [hMapp]
    · intro c _ hc; simp [hMapp, hc]
    · simp
  have hMunit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, hMdet]; exact isUnit_iff_ne_zero.2 hm
  refine ⟨hMunit.unit, by simpa [hMunit.unit_spec] using hMtri, ?_⟩
  rw [hMunit.unit_spec, Matrix.mulVec_single_one]
  ext r; simp [hMapp, Matrix.col]

/-- **Transitivity of `GL_N` on pairs `(v, P)`, `v ∉ P`** (with the flag `F'` along): a triple with
`v ∉ F'_{N−1}` is moved by some `g ∈ GL_N` to `(F'', F_std, e_N)`. -/
theorem Triple.exists_smul_eq_psi (x : Triple K (n + 1)) (hv : x.2.2 ∉ x.2.1.F (hypIdx n)) :
    ∃ (g : GL (Fin (n + 1)) K) (F'' : Flag K (n + 1)),
      Triple.smul g x = psi (F'', Flag.std) := by
  obtain ⟨F, F', v⟩ := x
  obtain ⟨a, rfl⟩ := F'.exists_ofGL_eq
  simp only at hv
  rw [mem_ofGL_hyp_iff] at hv
  set u := ((a⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v with hu
  obtain ⟨c, hctri, hcu⟩ := exists_upper_col u (Fin.last n) hv fun r _ => Fin.le_last r
  refine ⟨c⁻¹ * a⁻¹, F.smul (c⁻¹ * a⁻¹), ?_⟩
  simp only [Triple.smul, psi, Prod.mk.injEq, true_and]
  constructor
  · rw [Flag.smul_ofGL, Flag.std]
    have : c⁻¹ * a⁻¹ * a = c⁻¹ := by group
    rw [this, Flag.ofGL_eq_ofGL_iff]
    simpa using hctri
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hu, ← hcu, Matrix.mulVec_mulVec, ← Units.val_mul]
    simp only [inv_mul_cancel, Units.val_one, Matrix.one_mulVec, eN]

/-- The vector `𝟙_β` with `β = [N]` lies outside `F'_{N−1}` for every flag `F' = ofGL P_σ`. -/
theorem ind_univ_not_mem (σ : Equiv.Perm (Fin (n + 1))) :
    (ind (K := K) Finset.univ) ∉ (Flag.ofGL (permGL σ : GL (Fin (n + 1)) K)).F (hypIdx n) := by
  rw [mem_ofGL_hyp_iff]
  show ¬ (((permGL σ : GL (Fin (n + 1)) K)⁻¹ : GL (Fin (n + 1)) K).val *ᵥ ind (K := K) Finset.univ)
    (Fin.last n) = 0
  rw [permGL_inv_mulVec]
  simp [ind]

/-- **Orbit count** (first assertion of Lemma 6.5 of [IndFunct]): the `Hst`-orbits on `Y` are
at most
`N! · 2^N`, `N = n + 1`: there is a set `R ⊂ Y` of at most `N! 2^N` pairs such that every point of `Y` is
`Hst`-conjugate to a point of `R`. The row's declaration of the lemma, which covers only this assertion. Further
counterparts: `hst_open_orbit` (the second and third assertions, without the openness of the orbit and without
the shape `τ(t) = 1 + (t − 1)X` of the cocharacter, omitted part D-InducedFunctionals-43), `places_mirabolic`.
Encoding of `GL_n` and `Fl_n` by `Hst` and `Y`: D-InducedFunctionals-44. Trust: a. -/
theorem hst_orbit_count :
    ∃ R : Finset (Flag K (n + 1) × Flag K (n + 1)),
      R.card ≤ (n + 1).factorial * 2 ^ (n + 1) ∧ (∀ r ∈ R, InY r) ∧
      ∀ x, InY x → ∃ r ∈ R, ∃ h : GL (Fin (n + 1)) K, Hst h ∧ pairSmul h r = x := by
  classical
  let rep : Equiv.Perm (Fin (n + 1)) × Finset (Fin (n + 1)) → Flag K (n + 1) × Flag K (n + 1) :=
    fun p => if hex : ∃ x, InY x ∧ ∃ g, Triple.smul g (nf (K := K) p.1 p.2) = psi x then hex.choose
      else (Flag.std, Flag.std)
  have hrep : ∀ p, InY (rep p) := by
    intro p
    by_cases hex : ∃ x, InY x ∧ ∃ g, Triple.smul g (nf (K := K) p.1 p.2) = psi x
    · simp only [rep, hex, ↓reduceDIte]; exact hex.choose_spec.1
    · simp only [rep, hex, ↓reduceDIte]; exact std_inY
  refine ⟨Finset.univ.image rep, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ, card_normalForms])
  · intro r hr
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    exact hrep p
  · intro x hx
    obtain ⟨g, σ, β, hg⟩ := Triple.exists_nf (psi x)
    have hex : ∃ x', InY x' ∧ ∃ g, Triple.smul g (nf (K := K) (σ, β).1 (σ, β).2) = psi x' :=
      ⟨x, hx, g, hg⟩
    have hspec := hex.choose_spec
    obtain ⟨g₀, hg₀⟩ := hspec.2
    refine ⟨rep (σ, β), Finset.mem_image_of_mem _ (Finset.mem_univ _), g * g₀⁻¹, ?_⟩
    have hrepeq : rep (σ, β) = hex.choose := by simp only [rep, hex, ↓reduceDIte]
    rw [hrepeq]
    refine (psi_smul_iff hspec.1 hx _).1 ?_
    rw [← hg₀, Triple.smul_smul, inv_mul_cancel_right, hg]

/-- **The open orbit.** There is `x₀ ∈ Y` with trivial stabilizer in `Hst`; every `x ∈ Y` with trivial
stabilizer is `Hst`-conjugate to `x₀` (uniqueness of the open orbit, for `|K| > 2`; the openness
of the orbit by dimension is on paper), and every `x ∈ Y` outside the orbit of `x₀` has a cocharacter
`τ : K^× → Hst` in its stabilizer with `det τ(t) = t` (`ν = det_N`). -/
theorem hst_open_orbit :
    ∃ x₀ : Flag K (n + 1) × Flag K (n + 1), InY x₀ ∧
      (∀ h : GL (Fin (n + 1)) K, Hst h → pairSmul h x₀ = x₀ → h = 1) ∧
      ((∃ t : Kˣ, t ≠ 1) → ∀ x, InY x →
        (∀ h : GL (Fin (n + 1)) K, Hst h → pairSmul h x = x → h = 1) →
        ∃ h : GL (Fin (n + 1)) K, Hst h ∧ pairSmul h x₀ = x) ∧
      (∀ x, InY x → (¬ ∃ h : GL (Fin (n + 1)) K, Hst h ∧ pairSmul h x₀ = x) →
        ∃ τ : Kˣ →* GL (Fin (n + 1)) K, ∀ t : Kˣ, Hst (τ t) ∧ pairSmul (τ t) x = x ∧
          ((τ t : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det = t) := by
  obtain ⟨g₀, F'', hg₀⟩ := Triple.exists_smul_eq_psi (K := K)
    (nf (Fin.revPerm : Equiv.Perm (Fin (n + 1))) Finset.univ) (ind_univ_not_mem _)
  have hx₀ : InY ((F'', Flag.std) : Flag K (n + 1) × Flag K (n + 1)) := by
    show (Flag.std : Flag K (n + 1)).F (hypIdx n) = hyp K n
    rw [Flag.std_F]; rfl
  -- `Triple.smul g₀ n₀ = psi x₀`
  have key : ∀ x : Flag K (n + 1) × Flag K (n + 1), InY x →
      (∃ g, Triple.smul g (nf (Fin.revPerm : Equiv.Perm (Fin (n + 1))) (Finset.univ : Finset (Fin (n + 1)))
        : Triple K (n + 1)) = psi x) →
      ∃ h : GL (Fin (n + 1)) K, Hst h ∧ pairSmul h (F'', Flag.std) = x := by
    rintro x hx ⟨g, hg⟩
    refine ⟨g * g₀⁻¹, (psi_smul_iff hx₀ hx _).1 ?_⟩
    rw [← hg₀, Triple.smul_smul, inv_mul_cancel_right, hg]
  refine ⟨(F'', Flag.std), hx₀, ?_, fun hK x hx hstab => ?_, fun x hx hnot => ?_⟩
  · intro h hh hfix
    have h1 := (psi_smul_iff hx₀ hx₀ h).2 ⟨hh, hfix⟩
    have h2 : Triple.smul (g₀⁻¹ * h * g₀) (nf (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
        (Finset.univ : Finset (Fin (n + 1))) : Triple K (n + 1)) = nf Fin.revPerm Finset.univ := by
      rw [← Triple.smul_smul, ← Triple.smul_smul, hg₀, h1, ← hg₀, Triple.smul_smul, inv_mul_cancel,
        Triple.smul_one]
    have h3 := nf_open_stabilizer_trivial _ h2
    calc h = g₀ * (g₀⁻¹ * h * g₀) * g₀⁻¹ := by group
      _ = 1 := by rw [h3]; group
  · have h1 : ∀ g : GL (Fin (n + 1)) K, Triple.smul g (psi x) = psi x → g = 1 := fun g hg =>
      hstab g ((psi_smul_iff hx hx g).1 hg).1 ((psi_smul_iff hx hx g).1 hg).2
    exact key x hx (Triple.exists_smul_open_of_stabilizer_trivial hK (psi x) h1)
  · have hnot' : ¬ ∃ g, Triple.smul g (nf (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
        (Finset.univ : Finset (Fin (n + 1))) : Triple K (n + 1)) = psi x := fun h => hnot (key x hx h)
    obtain ⟨τ, hτ⟩ := Triple.exists_cocharacter_of_not_open (psi x) hnot'
    refine ⟨τ, fun t => ?_⟩
    obtain ⟨h1, h2⟩ := (psi_smul_iff hx hx _).1 (hτ t).1
    exact ⟨h1, h2, (hτ t).2⟩

theorem Hst_one : Hst (1 : GL (Fin (n + 1)) K) := by
  refine ⟨by simp, by simpa using glMap_one (hyp K n)⟩

theorem Hst_mul {g h : GL (Fin (n + 1)) K} (hg : Hst g) (hh : Hst h) : Hst (g * h) := by
  refine ⟨by rw [Units.val_mul, ← Matrix.mulVec_mulVec, hh.1, hg.1], by rw [glMap_mul, hh.2, hg.2]⟩

theorem Hst_inv {g : GL (Fin (n + 1)) K} (hg : Hst g) : Hst g⁻¹ := by
  refine ⟨?_, ?_⟩
  · have := congrArg (fun w => ((g⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ w) hg.1
    simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at this
    exact this.symm
  · have := congrArg (glMap g⁻¹) hg.2
    rw [← glMap_mul, inv_mul_cancel, glMap_one] at this
    exact this.symm

/-- The group `diag(GL_n, 1)` as a subgroup of `GL_N`. -/
def HstSubgroup (K : Type*) [Field K] (n : ℕ) : Subgroup (GL (Fin (n + 1)) K) where
  carrier := {g | Hst g}
  mul_mem' := Hst_mul
  one_mem' := Hst_one
  inv_mem' := Hst_inv

/-- Points of `Y`, with the action of `HstSubgroup`. -/
abbrev YPt (K : Type*) [Field K] (n : ℕ) := {x : Flag K (n + 1) × Flag K (n + 1) // InY x}

def YPt.smul (g : HstSubgroup K n) (x : YPt K n) : YPt K n :=
  ⟨pairSmul (g : GL (Fin (n + 1)) K) x.1, by
    show (x.1.2.smul (g : GL (Fin (n + 1)) K)).F (hypIdx n) = hyp K n
    simp only [Flag.smul]
    rw [x.2]; exact g.2.2⟩

/-- `ν = det_N` restricted to `diag(GL_n, 1)`. -/
noncomputable def nuHst (K : Type*) [Field K] (n : ℕ) : HstSubgroup K n →* Kˣ :=
  Matrix.GeneralLinearGroup.det.comp (HstSubgroup K n).subtype

/-- The distinguished point of the open orbit. -/
noncomputable def openPt (K : Type*) [Field K] (n : ℕ) : YPt K n :=
  ⟨(hst_open_orbit (K := K) (n := n)).choose, (hst_open_orbit (K := K) (n := n)).choose_spec.1⟩

/-- **Products over places.** For a finite family of places, if at each place a point outside the open
orbit has a cocharacter `τ_i` in its stabilizer with `ν_i ∘ τ_i = id`, then so has every point of the
product outside the open orbit of the product group (take `τ = (1, …, τ_i, …, 1)`); the pairing
`⟨ν, τ⟩ = ∏ ν_i(τ_i(t)) = t`. Abstract form (a group acting on each factor). -/
theorem product_places {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
    {X : ι → Type*} (act : ∀ i, G i → X i → X i) (act_one : ∀ i y, act i 1 y = y)
    (ν : ∀ i, G i →* Kˣ) (x₀ : ∀ i, X i)
    (hloc : ∀ i (y : X i), (¬ ∃ g, act i g (x₀ i) = y) →
      ∃ τ : Kˣ →* G i, (∀ t, act i (τ t) y = y) ∧ ∀ t, ν i (τ t) = t)
    (x : ∀ i, X i) (hx : ¬ ∃ g : ∀ i, G i, ∀ i, act i (g i) (x₀ i) = x i) :
    ∃ τ : Kˣ →* (∀ i, G i), (∀ t i, act i (τ t i) (x i) = x i) ∧ ∀ t, ∏ i, ν i (τ t i) = t := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ¬ ∃ g, act i g (x₀ i) = x i := by
    by_contra hcon
    push Not at hcon
    exact hx ⟨fun i => (hcon i).choose, fun i => (hcon i).choose_spec⟩
  obtain ⟨τ, hτ1, hτ2⟩ := hloc i (x i) hi
  refine ⟨(MonoidHom.mulSingle G i).comp τ, fun t j => ?_, fun t => ?_⟩
  · by_cases hj : j = i
    · subst hj; simpa using hτ1 t
    · simp [hj, act_one]
  · rw [Finset.prod_eq_single i]
    · simpa using hτ2 t
    · intro j _ hj; simp [hj]
    · simp

/-- **Products over places for the Rankin–Selberg datum.** For finitely many places (real: `GL_n(ℝ)`,
complex: the two factors of `GL_n(ℂ)²`), every point of the product of the `Y`'s outside the open
orbit has a cocharacter of the product group fixing it with `⟨ν, τ⟩ = 1`, `ν = ∏ ν_i`:
the `(Tr_ν)` part for finitely many places. Not stated here: `(Orb)` for the product (finiteness of the
orbits, trivial stabilizer of the product point, uniqueness; all immediate from the factors), and the
algebraic shape `τ = 1 + (t − 1)X` of the factors (`Triple.exists_cocharacter_shape_of_not_open`; the
transport to `Hst` is not formalized). -/
theorem places_mirabolic {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
    (x : ∀ i, YPt K (n i))
    (hx : ¬ ∃ g : ∀ i, HstSubgroup K (n i), ∀ i, YPt.smul (g i) (openPt K (n i)) = x i) :
    ∃ τ : Kˣ →* (∀ i, HstSubgroup K (n i)), (∀ t i, YPt.smul (τ t i) (x i) = x i) ∧
      ∀ t, ∏ i, nuHst K (n i) (τ t i) = t := by
  refine product_places (fun i g y => YPt.smul g y) ?_ (fun i => nuHst K (n i))
    (fun i => openPt K (n i)) ?_ x hx
  · intro i y; apply Subtype.ext; exact pairSmul_one _
  · intro i y hy
    have h := (hst_open_orbit (K := K) (n := n i)).choose_spec.2.2.2 y.1 y.2 (by
      rintro ⟨h, hh, hh2⟩
      exact hy ⟨⟨h, hh⟩, Subtype.ext hh2⟩)
    obtain ⟨τ, hτ⟩ := h
    refine ⟨τ.codRestrict (HstSubgroup K (n i)) (fun t => (hτ t).1), fun t => ?_, fun t => ?_⟩
    · exact Subtype.ext (hτ t).2.1
    · refine Units.ext ?_
      exact (hτ t).2.2

end AutomorphicPeriods.InducedFunctionals.Route2
