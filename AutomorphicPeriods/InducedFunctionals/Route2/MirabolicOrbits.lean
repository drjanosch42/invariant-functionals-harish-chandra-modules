module

public import AutomorphicPeriods.InducedFunctionals.Route2.Mirabolic
public import AutomorphicPeriods.InducedFunctionals.Route2.FlagPairs
public import Mathlib.Algebra.Group.Pi.Units

/-!
# Orbits of `GL_N` on triples `(F, F', v)`; normal forms, count, stabilizers

Paper label: Lemma 6.5 of [IndFunct], proof, the paragraph beginning "The `GL_N`-orbits
on `Fl_N × Fl_N` are the Bruhat cells".

Triples: `Triple K N = Fl_N × Fl_N × K^N` with the `GL_N`-action `Triple.smul`; normal forms
`nf σ β = (F_std, wF_std, 𝟙_β)` (`wF_std = ofGL P_σ`). Proved (arbitrary field `K`, every `N`):
`Triple.exists_nf` (every triple is `g · nf σ β`; hence at most `N! · 2^N` orbits, `card_normalForms`),
`smul_nf_eq_iff` (the group stabilizer of `nf σ β` is `{g | bw σ g, g 𝟙_β = 𝟙_β}`, so the group version
of the Lie algebra statement of `Route2/Mirabolic.lean`), `nf_open_stabilizer_trivial`,
`nf_boundary_cocharacter`
(the cocharacter `τ(t) = 1 + (t − 1)X` of `Route2/Mirabolic.lean` as a group statement), their
transport to every triple
(`Triple.exists_cocharacter_of_not_open`, `Triple.exists_smul_open_of_stabilizer_trivial`: uniqueness of the
orbit with trivial stabilizer, for `|K| > 2`).
-/

@[expose] public section

open Matrix

namespace AutomorphicPeriods.InducedFunctionals.Route2

variable {K : Type*} [Field K] {N : ℕ}

/-- The inverse permutation matrix acts by `w ↦ w ∘ σ`. -/
theorem permGL_inv_mulVec (σ : Equiv.Perm (Fin N)) (w : Fin N → K) :
    ((permGL σ : GL (Fin N) K)⁻¹ : GL (Fin N) K).val *ᵥ w = fun i => w (σ i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  show ∑ l, (if i = σ.symm l then (1 : K) else 0) * w l = w (σ i)
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro l _ hl
    have : i ≠ σ.symm l := fun h => hl (by rw [h]; simp)
    simp [this]
  · simp

/-- `P_σ⁻¹ g P_σ = g(σ ·, σ ·)`. -/
theorem permGL_conj (σ : Equiv.Perm (Fin N)) (g : GL (Fin N) K) :
    (((permGL σ : GL (Fin N) K)⁻¹ * (g * permGL σ) : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) =
      (g : Matrix (Fin N) (Fin N) K).submatrix σ σ := by
  ext i j
  have h1 : ((((permGL σ : GL (Fin N) K)⁻¹ * (g * permGL σ) : GL (Fin N) K) : Matrix (Fin N) (Fin N) K)
      *ᵥ Pi.single j 1) = fun i => (g : Matrix (Fin N) (Fin N) K) (σ i) (σ j) := by
    rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      permGL_mulVec_single, Matrix.mulVec_single_one, permGL_inv_mulVec]
    ext i; simp [Matrix.col]
  have := congrFun h1 i
  rwa [Matrix.mulVec_single_one] at this

/-- Triples `(F, F', v)` of two complete flags and a vector. -/
abbrev Triple (K : Type*) [Field K] (N : ℕ) := Flag K N × Flag K N × (Fin N → K)

/-- The diagonal action of `GL_N(K)` on triples. -/
def Triple.smul (g : GL (Fin N) K) (x : Triple K N) : Triple K N :=
  (x.1.smul g, x.2.1.smul g, (g : Matrix (Fin N) (Fin N) K) *ᵥ x.2.2)

theorem Triple.smul_smul (g h : GL (Fin N) K) (x : Triple K N) :
    Triple.smul g (Triple.smul h x) = Triple.smul (g * h) x := by
  simp [Triple.smul, Flag.smul_smul, Matrix.mulVec_mulVec]

theorem Triple.smul_one (x : Triple K N) : Triple.smul (1 : GL (Fin N) K) x = x := by
  simp [Triple.smul, Flag.smul_one]

/-- The normal form `(F_std, wF_std, 𝟙_β)` attached to `(σ, β)`. -/
def nf (σ : Equiv.Perm (Fin N)) (β : Finset (Fin N)) : Triple K N :=
  (Flag.std, Flag.ofGL (permGL σ), ind β)

theorem smul_std_eq_std_iff (g : GL (Fin N) K) :
    Flag.std.smul g = Flag.std ↔ (g : Matrix (Fin N) (Fin N) K).BlockTriangular id := by
  have := Flag.ofGL_eq_ofGL_iff (K := K) 1 g
  simpa [Flag.std, Flag.smul_ofGL, eq_comm] using this

theorem smul_perm_eq_iff (g : GL (Fin N) K) (σ : Equiv.Perm (Fin N)) :
    (Flag.ofGL (permGL σ)).smul g = Flag.ofGL (permGL σ) ↔
      (g : Matrix (Fin N) (Fin N) K).BlockTriangular σ.symm := by
  rw [Flag.smul_ofGL, eq_comm, Flag.ofGL_eq_ofGL_iff, permGL_conj, ← blockTriangular_symm_iff]

/-- **Group stabilizer of a normal form** (the group form of the Lie algebra statement
`Lie Stab(F_std, wF_std, 𝟙_β) = {X ∈ 𝔟 ∩ Ad(w)𝔟 : X 𝟙_β = 0}`): `g · nf σ β = nf σ β` iff
`g ∈ B ∩ wBw⁻¹` and `g 𝟙_β = 𝟙_β`. -/
theorem smul_nf_eq_iff (g : GL (Fin N) K) (σ : Equiv.Perm (Fin N)) (β : Finset (Fin N)) :
    Triple.smul g (nf σ β) = nf σ β ↔
      bw σ (g : Matrix (Fin N) (Fin N) K) ∧ (g : Matrix (Fin N) (Fin N) K) *ᵥ ind β = ind β := by
  simp only [Triple.smul, nf, Prod.mk.injEq, smul_std_eq_std_iff, smul_perm_eq_iff, bw]
  tauto

/-- The invertible diagonal matrix `diag(d)`. -/
noncomputable def diagGL (d : Fin N → K) (hd : ∀ i, d i ≠ 0) : GL (Fin N) K :=
  (show IsUnit (Matrix.diagonal d) from by
    rw [Matrix.isUnit_diagonal]
    exact (Pi.isUnit_iff.2 fun i => isUnit_iff_ne_zero.2 (hd i))).unit

theorem diagGL_val (d : Fin N → K) (hd : ∀ i, d i ≠ 0) :
    (diagGL d hd : Matrix (Fin N) (Fin N) K) = Matrix.diagonal d := rfl

/-- **Every triple is in the orbit of a normal form** (Bruhat + torus normalization; steps (2) of the
proof). -/
theorem Triple.exists_nf (x : Triple K N) :
    ∃ (g : GL (Fin N) K) (σ : Equiv.Perm (Fin N)) (β : Finset (Fin N)),
      Triple.smul g (nf σ β) = x := by
  classical
  obtain ⟨F, F', v⟩ := x
  obtain ⟨g, σ, rfl, rfl⟩ := Flag.exists_common F F'
  set u : Fin N → K := ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ v with hu
  obtain ⟨d, hd, hdu⟩ := exists_diagonal_mulVec_ind u
  set β := Finset.univ.filter fun i => u i ≠ 0
  set D := diagGL d hd
  have hDval : (D : Matrix (Fin N) (Fin N) K) = Matrix.diagonal d := rfl
  have hD1 : Flag.std.smul D = (Flag.std : Flag K N) := by
    rw [smul_std_eq_std_iff, hDval]; exact blockTriangular_diagonal d
  have hD2 : (Flag.ofGL (permGL σ)).smul D = Flag.ofGL (permGL σ) := by
    rw [smul_perm_eq_iff, hDval]; exact (bw_diagonal σ d).2
  refine ⟨g * D, σ, β, ?_⟩
  rw [← Triple.smul_smul]
  have hnf : Triple.smul D (nf σ β) = ((Flag.std : Flag K N), Flag.ofGL (permGL σ), u) := by
    simp [Triple.smul, nf, hD1, hD2, hDval, hdu]
  rw [hnf]
  have hgu : (g : Matrix (Fin N) (Fin N) K) *ᵥ u = v := by
    rw [hu, Matrix.mulVec_mulVec]
    have : (g : Matrix (Fin N) (Fin N) K) * ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = 1 := by
      rw [← Units.val_mul]; simp
    rw [this, Matrix.one_mulVec]
  simp [Triple.smul, Flag.std, Flag.smul_ofGL, hgu]

/-- The set of normal forms has `N! · 2^N` elements, hence there are at most `N! · 2^N` orbits of
`GL_N(K)` on triples (Lemma 6.5 of [IndFunct], first assertion). -/
theorem card_normalForms :
    Fintype.card (Equiv.Perm (Fin N) × Finset (Fin N)) = N.factorial * 2 ^ N := by
  simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_finset]

/-- **The open normal form has trivial stabilizer** (step (3), case `w = w₀`, `β = [N]`). -/
theorem nf_open_stabilizer_trivial (g : GL (Fin N) K)
    (h : Triple.smul g (nf Fin.revPerm (Finset.univ : Finset (Fin N))) = nf Fin.revPerm Finset.univ) :
    g = 1 := by
  rw [smul_nf_eq_iff] at h
  exact Matrix.GeneralLinearGroup.ext fun i j => by
    have := congrFun (congrFun ((open_stabilizer_trivial (K := K) (N := N)).1 _ h.1 h.2) i) j
    simpa using this

/-- **Boundary normal forms contain the cocharacter** `τ(t) = 1 + (t − 1)X` in their stabilizer, as a
homomorphism `K^× → GL_N(K)` with `det τ(t) = t` (step (3), group form). -/
theorem nf_boundary_cocharacter (σ : Equiv.Perm (Fin N)) (β : Finset (Fin N))
    (h : ¬ (σ = Fin.revPerm ∧ β = Finset.univ)) :
    ∃ τ : Kˣ →* GL (Fin N) K, ∀ t : Kˣ, Triple.smul (τ t) (nf σ β) = nf σ β ∧
      ((τ t : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det = t := by
  have h' := (open_or_boundary (N := N) σ β).resolve_left h
  obtain ⟨X, -, -, -, -, -, hX, hτ⟩ := exists_trace_one_cocharacter (K := K) σ β h'
  refine ⟨tauHom X hX, fun t => ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := hτ t
  exact ⟨(smul_nf_eq_iff _ _ _).2 ⟨h1, h2⟩, h3⟩

/-- **Shape of the cocharacter at a boundary normal form**. Besides the stabilizer
property and `det τ(t) = t`, `τ(t) = 1 + (t − 1)X` with `X` a rank-one idempotent of trace one, i.e.
`τ` is the algebraic cocharacter of the paper. -/
theorem nf_boundary_cocharacter_shape (σ : Equiv.Perm (Fin N)) (β : Finset (Fin N))
    (h : ¬ (σ = Fin.revPerm ∧ β = Finset.univ)) :
    ∃ τ : Kˣ →* GL (Fin N) K, (∀ t : Kˣ, Triple.smul (τ t) (nf σ β) = nf σ β ∧
      ((τ t : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det = t) ∧
      ∃ X : Matrix (Fin N) (Fin N) K, X * X = X ∧ X.rank = 1 ∧ X.trace = 1 ∧
        ∀ t : Kˣ, ((τ t : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = 1 + ((t : K) - 1) • X := by
  have h' := (open_or_boundary (N := N) σ β).resolve_left h
  obtain ⟨X, -, hr, htr, -, -, hX, hτ⟩ := exists_trace_one_cocharacter (K := K) σ β h'
  refine ⟨tauHom X hX, fun t => ?_, X, hX, hr, htr, fun t => (hτ t).1⟩
  obtain ⟨-, h1, h2, h3⟩ := hτ t
  exact ⟨(smul_nf_eq_iff _ _ _).2 ⟨h1, h2⟩, h3⟩

theorem det_conj_GL (g c : GL (Fin N) K) :
    ((g * c * g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det =
      ((c : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det := by
  have h : (g : Matrix (Fin N) (Fin N) K).det * ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul]; simp
  simp only [Units.val_mul, Matrix.det_mul]
  calc _ = (g : Matrix (Fin N) (Fin N) K).det * ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det
        * (c : Matrix (Fin N) (Fin N) K).det := by ring
    _ = _ := by rw [h, one_mul]

/-- **Transport to an arbitrary triple.** A triple outside the orbit of the open normal form has a
cocharacter `τ : K^× → GL_N(K)` in its stabilizer with `det τ(t) = t` ("Conjugate back"). -/
theorem Triple.exists_cocharacter_of_not_open (x : Triple K N)
    (hx : ¬ ∃ g : GL (Fin N) K, Triple.smul g (nf Fin.revPerm (Finset.univ : Finset (Fin N))) = x) :
    ∃ τ : Kˣ →* GL (Fin N) K, ∀ t : Kˣ, Triple.smul (τ t) x = x ∧
      ((τ t : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det = t := by
  obtain ⟨g, σ, β, rfl⟩ := Triple.exists_nf x
  have hnot : ¬ (σ = Fin.revPerm ∧ β = Finset.univ) := by
    rintro ⟨rfl, rfl⟩; exact hx ⟨g, rfl⟩
  obtain ⟨τ0, hτ0⟩ := nf_boundary_cocharacter (K := K) σ β hnot
  refine ⟨(MulAut.conj g).toMonoidHom.comp τ0, fun t => ⟨?_, ?_⟩⟩
  · have e : ((MulAut.conj g).toMonoidHom.comp τ0) t = g * τ0 t * g⁻¹ := rfl
    rw [e, ← Triple.smul_smul, ← Triple.smul_smul, Triple.smul_smul g⁻¹ g, inv_mul_cancel,
      Triple.smul_one, (hτ0 t).1]
  · have e : ((MulAut.conj g).toMonoidHom.comp τ0) t = g * τ0 t * g⁻¹ := rfl
    rw [e, det_conj_GL]; exact (hτ0 t).2

/-- **Shape of the cocharacter at an arbitrary triple outside the open orbit**:
as `Triple.exists_cocharacter_of_not_open`, with `τ(t) = 1 + (t − 1)X`, `X` a rank-one idempotent of
trace one (the conjugate `g X g⁻¹` of the idempotent at the normal form). -/
theorem Triple.exists_cocharacter_shape_of_not_open (x : Triple K N)
    (hx : ¬ ∃ g : GL (Fin N) K, Triple.smul g (nf Fin.revPerm (Finset.univ : Finset (Fin N))) = x) :
    ∃ τ : Kˣ →* GL (Fin N) K, (∀ t : Kˣ, Triple.smul (τ t) x = x ∧
      ((τ t : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det = t) ∧
      ∃ X : Matrix (Fin N) (Fin N) K, X * X = X ∧ X.rank = 1 ∧ X.trace = 1 ∧
        ∀ t : Kˣ, ((τ t : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = 1 + ((t : K) - 1) • X := by
  obtain ⟨g, σ, β, rfl⟩ := Triple.exists_nf x
  have hnot : ¬ (σ = Fin.revPerm ∧ β = Finset.univ) := by
    rintro ⟨rfl, rfl⟩; exact hx ⟨g, rfl⟩
  obtain ⟨τ0, hτ0, X, hX, hr, htr, hτX⟩ := nf_boundary_cocharacter_shape (K := K) σ β hnot
  have hgg : (g : Matrix (Fin N) (Fin N) K) * ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = 1 := by
    rw [← Units.val_mul]; simp
  have hgg' : ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) * (g : Matrix (Fin N) (Fin N) K) = 1 := by
    rw [← Units.val_mul]; simp
  have hdet : IsUnit (g : Matrix (Fin N) (Fin N) K).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact g.isUnit
  have hdet' : IsUnit ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact (g⁻¹).isUnit
  refine ⟨(MulAut.conj g).toMonoidHom.comp τ0, fun t => ⟨?_, ?_⟩,
    (g : Matrix (Fin N) (Fin N) K) * X * ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K), ?_, ?_, ?_, fun t => ?_⟩
  · have e : ((MulAut.conj g).toMonoidHom.comp τ0) t = g * τ0 t * g⁻¹ := rfl
    rw [e, ← Triple.smul_smul, ← Triple.smul_smul, Triple.smul_smul g⁻¹ g, inv_mul_cancel,
      Triple.smul_one, (hτ0 t).1]
  · have e : ((MulAut.conj g).toMonoidHom.comp τ0) t = g * τ0 t * g⁻¹ := rfl
    rw [e, det_conj_GL]; exact (hτ0 t).2
  · calc (g : Matrix (Fin N) (Fin N) K) * X * ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *
          ((g : Matrix (Fin N) (Fin N) K) * X * ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K))
        = (g : Matrix (Fin N) (Fin N) K) * X * (((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *
          (g : Matrix (Fin N) (Fin N) K)) * X * ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hgg', Matrix.mul_one, Matrix.mul_assoc _ X X, hX]
  · rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet', Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]
    · exact hr
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgg', Matrix.one_mul]; exact htr
  · have e : ((MulAut.conj g).toMonoidHom.comp τ0) t = g * τ0 t * g⁻¹ := rfl
    rw [e, Units.val_mul, Units.val_mul, hτX t, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      hgg, Matrix.mul_smul, Matrix.smul_mul]

/-- **Uniqueness of the orbit with trivial stabilizer** (for `K ≠ 𝔽₂`): a triple with trivial
stabilizer lies in the orbit of the open normal form. -/
theorem Triple.exists_smul_open_of_stabilizer_trivial (hK : ∃ t : Kˣ, t ≠ 1) (x : Triple K N)
    (hx : ∀ g : GL (Fin N) K, Triple.smul g x = x → g = 1) :
    ∃ g : GL (Fin N) K, Triple.smul g (nf Fin.revPerm (Finset.univ : Finset (Fin N))) = x := by
  by_contra hcon
  obtain ⟨τ, hτ⟩ := Triple.exists_cocharacter_of_not_open x hcon
  obtain ⟨t, ht⟩ := hK
  have h1 := hx _ (hτ t).1
  have h2 := (hτ t).2
  rw [h1] at h2
  simp only [Units.val_one, Matrix.det_one] at h2
  exact ht (Units.ext h2.symm)

end AutomorphicPeriods.InducedFunctionals.Route2
