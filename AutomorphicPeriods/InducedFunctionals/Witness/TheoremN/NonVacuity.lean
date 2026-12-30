module

public import AutomorphicPeriods.InducedFunctionals.TheoremN.Assembly
public import AutomorphicPeriods.InducedFunctionals.TheoremN.LemmaAInduced
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Order.SupIndep
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Non-vacuity witnesses for Lemma P, Lemma A and Theorem N

Cases: "Lemma P at `sl₂` with the standard module, plus
the Jordan-block counterexample".

* **Lemma P, positive** (`lemmaP_gl2`): `𝔨 = 𝔤𝔩₂ = End(ℂ²)`, `W = ℂ²`, `𝔟` the upper triangular matrices (the
  stabilizer of `P = ℂe₀`), `𝔫 = ℂE₀₁`, `𝔩 = ℂE₁₀`, `χ = 0`. All hypotheses hold, `W^{(𝔩,0)} = ℂe₁ ≠ 0` and
  `𝔫W = ℂe₀ ≠ 0`, and the conclusion `W^{(𝔩,0)} ∩ 𝔫W = 0` is not trivial. (`𝔤𝔩₂` instead of `𝔰𝔩₂`: `𝔩` and `𝔫`
  lie in `𝔰𝔩₂`, `𝔟` contains the centre; the module is the standard one.)
* **Jordan block** (`jordan_not_complemented`): `𝔨 = 𝔟 = 𝔫 = ℂE₀₁` (one-dimensional), `𝔩 = 0`, `W = ℂ²`: every
  hypothesis of Lemma P except complete reducibility holds and the conclusion fails
  (Lemma 5.1 of [IndFunct]), so
  `lemmaP` shows that `W` is not completely reducible.
* **Lemma A** (`lemmaA_S2`): `K = S₂` permuting the coordinates of `B = ℂ²`, `K′ = 1`, `L = K`, `B° = ℂe₀`:
  two cosets, `B = B° ⊕ swap·B°`, all hypotheses hold, and `Hom_L(B, 1) ∋ v ↦ v₀ + v₁` is non-zero.
* **Theorem N** (`theoremN_witness`): `K = K′ = L = ℤˣ` acting on `B = B° = ℂ²` by `u ↦ diag(u, 1)`, `ε = 1`,
  with the `𝔤𝔩₂`-data of `lemmaP_gl2` on `B°`. All hypotheses of `theoremN` hold with `Hom_L(B, ε) ≠ 0`,
  `(B°)^{(L′,ε)} = ℂe₁ ≠ 0`, `𝔫B° ≠ 0`. One coset only (`K = K′`); the two-coset case of Lemma A is
  `lemmaA_S2`.
* **Theorem N, two cosets** (`TwoCosets.theoremN_two_cosets`): `K = S₂ × ℤˣ`, `K′ = 1 × ℤˣ`, `L = K`, `B = (ℂ²)²`,
  `B° = ℂ² ⊕ 0`; all hypotheses of `theoremN` hold with `Hom_L(B, ε) ≠ 0`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.TheoremN.NonVacuity

open LieModule Module

-- `End(ℂ²)` as a Lie algebra via the commutator (Mathlib makes this instance local, see `OfAssociative.lean`).
attribute [local instance 100] LieRing.ofAssociativeRing

/-- `ℂ²`. -/
abbrev V := Fin 2 → ℂ

/-- `𝔤𝔩₂ = End(ℂ²)`. -/
abbrev gl := Module.End ℂ V

/-- `P = ℂe₀ = {v | v₁ = 0}`. -/
def P : Submodule ℂ V := LinearMap.ker (LinearMap.proj 1)

/-- `Q = ℂe₁ = {v | v₀ = 0}`. -/
def Q : Submodule ℂ V := LinearMap.ker (LinearMap.proj 0)

theorem mem_P {v : V} : v ∈ P ↔ v 1 = 0 := by simp [P]
theorem mem_Q {v : V} : v ∈ Q ↔ v 0 = 0 := by simp [Q]

/-- The stabilizer of a subspace, a Lie subalgebra of `End`. -/
def stab (S : Submodule ℂ V) : LieSubalgebra ℂ gl where
  carrier := {f | ∀ v ∈ S, f v ∈ S}
  add_mem' {f g} hf hg v hv := S.add_mem (hf v hv) (hg v hv)
  zero_mem' v _ := S.zero_mem
  smul_mem' c f hf v hv := S.smul_mem c (hf v hv)
  lie_mem' {f g} hf hg v hv := by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    exact S.sub_mem (hf _ (hg v hv)) (hg _ (hf v hv))

/-- The maps with image in `S` that vanish on `S` (for `S` a line in `ℂ²`: the line `ℂE`, `E² = 0`). -/
def nilp (S : Submodule ℂ V) : LieSubalgebra ℂ gl where
  carrier := {f | (∀ v, f v ∈ S) ∧ ∀ v ∈ S, f v = 0}
  add_mem' {f g} hf hg := ⟨fun v => S.add_mem (hf.1 v) (hg.1 v), fun v hv => by
    simp [hf.2 v hv, hg.2 v hv]⟩
  zero_mem' := ⟨fun _ => S.zero_mem, fun _ _ => rfl⟩
  smul_mem' c f hf := ⟨fun v => S.smul_mem c (hf.1 v), fun v hv => by simp [hf.2 v hv]⟩
  lie_mem' {f g} hf hg := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
      exact S.sub_mem (hf.1 _) (hg.1 _)
    · rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        hf.2 v hv, hg.2 v hv, map_zero, map_zero, sub_zero]

theorem nilp_sq {S : Submodule ℂ V} {f : gl} (hf : f ∈ nilp S) (v : V) : f (f v) = 0 :=
  hf.2 _ (hf.1 v)

/-- `E_{ij}`: `v ↦ v_j e_i`. -/
def E (i j : Fin 2) : gl := LinearMap.single ℂ (fun _ : Fin 2 => ℂ) i ∘ₗ LinearMap.proj j

@[simp] theorem E_apply (i j : Fin 2) (v : V) : E i j v = Pi.single i (v j) := rfl

theorem E01_mem : E 0 1 ∈ nilp P := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · rw [mem_P]; simp
  · rw [mem_P] at hv; simp [hv]

theorem E10_mem : E 1 0 ∈ nilp Q := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · rw [mem_Q]; simp
  · rw [mem_Q] at hv; simp [hv]

theorem eq_smul_e0 {v : V} (hv : v 1 = 0) : v = v 0 • Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [hv]

theorem e0_ne_zero : (Pi.single 0 1 : V) ≠ 0 := by
  intro h; simpa using congrFun h 0

theorem e1_ne_zero : (Pi.single 1 1 : V) ≠ 0 := by
  intro h; simpa using congrFun h 1

/-- `𝔤𝔩₂ = 𝔩 + 𝔟` with `𝔩 = ℂE₁₀`, `𝔟` upper triangular. -/
theorem hsum_gl2 : (nilp Q).toSubmodule ⊔ (stab P).toSubmodule = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  set a := f (Pi.single 0 1) 1
  refine Submodule.mem_sup.mpr ⟨a • E 1 0, (nilp Q).smul_mem a E10_mem, f - a • E 1 0, ?_,
    by abel⟩
  intro v hv
  rw [mem_P] at hv ⊢
  rw [eq_smul_e0 hv]
  simp [a, map_smul]

/-- `𝔫 = ℂE₀₁` is an ideal of `𝔟`. -/
theorem hideal_gl2 : ∀ b ∈ stab P, ∀ n ∈ nilp P, ⁅b, n⁆ ∈ nilp P := by
  intro b hb n hn
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    exact P.sub_mem (hb _ (hn.1 v)) (hn.1 _)
  · rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      hn.2 v hv, hn.2 _ (hb v hv), map_zero, sub_zero]

/-! ### Generic criteria on a `𝔤𝔩₂`-module `W` -/

section Generic

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule gl W] [LieModule ℂ gl W]

omit [LieModule ℂ gl W] in
/-- If `End(ℂ²)` moves any non-zero vector to any vector, the lattice of Lie submodules is `{⊥, ⊤}`. -/
theorem isSimpleOrder_of_transitive [Nontrivial W]
    (htr : ∀ w : W, w ≠ 0 → ∀ w' : W, ∃ f : gl, ⁅f, w⁆ = w') :
    IsSimpleOrder (LieSubmodule ℂ gl W) where
  eq_bot_or_eq_top N := by
    by_cases h : N = ⊥
    · exact Or.inl h
    · right
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp
        (fun h' => h ((LieSubmodule.toSubmodule_eq_bot N).mp h'))
      refine eq_top_iff.mpr fun w' _ => ?_
      obtain ⟨f, rfl⟩ := htr w hw0 w'
      exact N.lie_mem hw

/-- If `W` is finite-dimensional and every element of `𝔫` squares to zero on `W`, `LocallyFiniteNil`. -/
theorem locallyFiniteNil_of_sq [FiniteDimensional ℂ W] {𝔫 : LieSubalgebra ℂ gl}
    (hsq : ∀ x ∈ 𝔫, ∀ m : W, ⁅x, ⁅x, m⁆⁆ = 0) : LocallyFiniteNil W 𝔫 := by
  intro w
  refine ⟨⊤, LieSubmodule.mem_top w, ?_, fun x hx => ⟨2, fun m _ => ?_⟩⟩
  · exact inferInstanceAs (FiniteDimensional ℂ ((⊤ : LieSubmodule ℂ gl W) : Submodule ℂ W))
  · rw [pow_two, Module.End.mul_apply, toEnd_apply_apply, toEnd_apply_apply]
    exact hsq x hx m

end Generic

theorem transitive_V (w : V) (hw : w ≠ 0) (w' : V) : ∃ f : gl, ⁅f, w⁆ = w' := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℂ V, φ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hw ((Module.forall_dual_apply_eq_zero_iff ℂ w).mp h)
  refine ⟨(φ w)⁻¹ • φ.smulRight w', ?_⟩
  simp [Module.End.lie_apply, LinearMap.smulRight_apply, smul_smul, inv_mul_cancel₀ hφ]

instance : IsSimpleOrder (LieSubmodule ℂ gl V) := isSimpleOrder_of_transitive transitive_V

/-! ### Lemma P at `𝔤𝔩₂` with the standard module -/

/-- **Non-vacuity of Lemma P**: `lemmaP` applies at `𝔤𝔩₂ ⊇ 𝔩 = ℂE₁₀, 𝔟 = 𝔟_upper ⊇ 𝔫 = ℂE₀₁`, `W = ℂ²`. -/
theorem lemmaP_gl2 : eigen (W := V) (nilp Q) 0 ⊓ nW (nilp P) = ⊥ :=
  lemmaP hsum_gl2 hideal_gl2
    (locallyFiniteNil_of_sq fun x hx m => by simpa using nilp_sq hx m) 0

/-- The eigenspace is non-zero: `e₁ ∈ W^{(𝔩,0)}`. -/
theorem e1_mem_eigen : (Pi.single 1 1 : V) ∈ eigen (W := V) (nilp Q) 0 := by
  intro x
  have hx : (x : gl) ∈ nilp Q := x.2
  simp only [Module.End.lie_apply, Pi.zero_apply, zero_smul]
  exact hx.2 _ (by rw [mem_Q]; simp)

/-- `𝔫W` is non-zero: `e₀ = E₀₁ e₁ ∈ 𝔫W`. -/
theorem e0_mem_nW : (Pi.single 0 1 : V) ∈ nW (W := V) (nilp P) := by
  have := lie_mem_nW (W := V) E01_mem (Pi.single 1 1)
  simpa using this

/-! ### The Jordan block -/

/-- `𝔨 = ℂE₀₁` acting on `ℂ²` (a nilpotent Jordan block): not completely reducible, by `lemmaP`
(the remark after Lemma 5.1 of [IndFunct]). -/
theorem jordan_not_complemented : ¬ ComplementedLattice (LieSubmodule ℂ (nilp P) V) := by
  intro hc
  have hsum : (⊥ : LieSubalgebra ℂ (nilp P)).toSubmodule ⊔ (⊤ : LieSubalgebra ℂ (nilp P)).toSubmodule
      = ⊤ := by simp
  have hideal : ∀ b ∈ (⊤ : LieSubalgebra ℂ (nilp P)), ∀ n ∈ (⊤ : LieSubalgebra ℂ (nilp P)),
      ⁅b, n⁆ ∈ (⊤ : LieSubalgebra ℂ (nilp P)) := fun _ _ _ _ => trivial
  have hfin : LocallyFiniteNil V (⊤ : LieSubalgebra ℂ (nilp P)) := by
    intro w
    refine ⟨⊤, LieSubmodule.mem_top w, ?_, fun x _ => ⟨2, fun m _ => ?_⟩⟩
    · exact inferInstanceAs (FiniteDimensional ℂ ((⊤ : LieSubmodule ℂ (nilp P) V) : Submodule ℂ V))
    · rw [pow_two, Module.End.mul_apply, toEnd_apply_apply, toEnd_apply_apply]
      simp only [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply]
      exact nilp_sq x.2 m
  have h := lemmaP (W := V) hsum hideal hfin (0 : (⊥ : LieSubalgebra ℂ (nilp P)) → ℂ)
  have he : (Pi.single 0 1 : V) ∈ eigen (W := V) (⊥ : LieSubalgebra ℂ (nilp P)) 0 ⊓
      nW (W := V) (⊤ : LieSubalgebra ℂ (nilp P)) := by
    refine Submodule.mem_inf.mpr ⟨fun x => ?_, ?_⟩
    · have hx : (x : nilp P) = 0 := (LieSubalgebra.mem_bot _).mp x.2
      rw [hx, zero_lie, Pi.zero_apply, zero_smul]
    · have := lie_mem_nW (W := V) (𝔫 := (⊤ : LieSubalgebra ℂ (nilp P)))
        (x := (⟨E 0 1, E01_mem⟩ : nilp P)) trivial (Pi.single 1 1)
      simpa using this
  rw [h, Submodule.mem_bot] at he
  exact e0_ne_zero he

/-! ### Lemma A with two cosets: `S₂` permuting the coordinates of `ℂ²` -/

/-- `S₂` acting on `ℂ²` by permuting coordinates, `(σ v)_i = v_{σ⁻¹ i}`. -/
def ρS : Representation ℂ (Equiv.Perm (Fin 2)) V where
  toFun σ := LinearMap.funLeft ℂ ℂ σ.symm
  map_one' := by ext v i; simp [LinearMap.funLeft_apply, Equiv.Perm.one_def]
  map_mul' σ τ := by ext v i; simp [LinearMap.funLeft_apply, Equiv.Perm.mul_def]

@[simp] theorem ρS_apply (σ : Equiv.Perm (Fin 2)) (v : V) (i : Fin 2) : ρS σ v i = v (σ.symm i) := rfl

theorem perm2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

theorem hB0_S2 : ∀ g ∈ (⊥ : Subgroup (Equiv.Perm (Fin 2))), ∀ b ∈ P, ρS g b ∈ P := by
  intro g hg b hb
  rw [Subgroup.mem_bot] at hg
  subst hg
  simpa using hb

theorem translate_swap : translate ρS hB0_S2 (QuotientGroup.mk (Equiv.swap (0 : Fin 2) 1)) = Q := by
  rw [translate_mk]
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_P] at hw
    rw [mem_Q]
    simp [hw]
  · intro hv
    rw [mem_Q] at hv
    refine ⟨Pi.single 0 (v 1), by rw [SetLike.mem_coe, mem_P]; simp, ?_⟩
    ext i; fin_cases i <;> simp [hv]

theorem quot_cases (q : Equiv.Perm (Fin 2) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 2)))) :
    q = QuotientGroup.mk 1 ∨ q = QuotientGroup.mk (Equiv.swap 0 1) := by
  induction q using QuotientGroup.induction_on with
  | H σ => rcases perm2_cases σ with rfl | rfl <;> simp

theorem mk_one_ne_swap : (QuotientGroup.mk 1 : Equiv.Perm (Fin 2) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 2))))
    ≠ QuotientGroup.mk (Equiv.swap 0 1) := by
  rw [Ne, QuotientGroup.eq, Subgroup.mem_bot]
  decide

theorem hindep_S2 : iSupIndep (translate ρS hB0_S2) := by
  rw [iSupIndep_pair mk_one_ne_swap quot_cases, translate_one, translate_swap,
    Submodule.disjoint_def]
  intro v hP hQ
  rw [mem_P] at hP; rw [mem_Q] at hQ
  ext i; fin_cases i <;> simp [hP, hQ]

theorem htop_S2 : iSup (translate ρS hB0_S2) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  have h0 : Pi.single 0 (v 0) ∈ iSup (translate ρS hB0_S2) :=
    Submodule.mem_iSup_of_mem (QuotientGroup.mk 1) (by rw [translate_one, mem_P]; simp)
  have h1 : Pi.single 1 (v 1) ∈ iSup (translate ρS hB0_S2) :=
    Submodule.mem_iSup_of_mem (QuotientGroup.mk (Equiv.swap 0 1)) (by rw [translate_swap, mem_Q]; simp)
  have : v = Pi.single 0 (v 0) + Pi.single 1 (v 1) := by ext i; fin_cases i <;> simp
  rw [this]
  exact Submodule.add_mem _ h0 h1

theorem hLK_S2 : ∀ g : Equiv.Perm (Fin 2), ∃ l ∈ (⊤ : Subgroup (Equiv.Perm (Fin 2))),
    ∃ k ∈ (⊥ : Subgroup (Equiv.Perm (Fin 2))), g = l * k :=
  fun g => ⟨g, Subgroup.mem_top _, 1, Subgroup.one_mem _, (mul_one g).symm⟩

/-- The coordinate functional `v ↦ v_i`. -/
def pr (i : Fin 2) : Dual ℂ V := LinearMap.proj i

@[simp] theorem pr_apply (i : Fin 2) (v : V) : pr i v = v i := rfl

/-- **Non-vacuity of Lemma A** with two cosets: restriction `Hom_{S₂}(ℂ², 1) → Hom_1(ℂe₀, 1)` is
bijective; the input `BottomInduced` holds (`hindep_S2`, `htop_S2`). -/
theorem lemmaA_S2 :
    Function.Bijective
      (resLA ρS (1 : (⊤ : Subgroup (Equiv.Perm (Fin 2))) →* ℂ) hB0_S2) :=
  lemmaA ⟨hindep_S2, htop_S2⟩ hLK_S2

/-- The functional `v ↦ v₀ + v₁` is a non-zero element of `Hom_{S₂}(ℂ², 1)`. -/
theorem sum_mem_homL_S2 :
    (pr 0 + pr 1) ∈
      homL ρS ⊤ (1 : (⊤ : Subgroup (Equiv.Perm (Fin 2))) →* ℂ) := by
  intro l v
  rcases perm2_cases (l : Equiv.Perm (Fin 2)) with h | h <;>
    simp [h, add_comm]

theorem homL_S2_ne_bot : homL ρS ⊤ (1 : (⊤ : Subgroup (Equiv.Perm (Fin 2))) →* ℂ) ≠ ⊥ := by
  intro h
  have := sum_mem_homL_S2
  rw [h, Submodule.mem_bot] at this
  have h2 := LinearMap.congr_fun this (Pi.single 0 1)
  simp at h2

/-! ### Theorem N: `ℤˣ` acting on `ℂ²` by `diag(u, 1)`, with the `𝔤𝔩₂`-data of `lemmaP_gl2` -/

/-- `u ↦ diag(u, 1)`. -/
def ρZ : Representation ℂ ℤˣ V where
  toFun u := (((u : ℤ) : ℂ)) • E 0 0 + E 1 1
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' u w := by
    ext v i; fin_cases i <;> simp [Units.val_mul, mul_assoc]

@[simp] theorem ρZ_apply0 (u : ℤˣ) (v : V) : ρZ u v 0 = ((u : ℤ) : ℂ) * v 0 := by
  simp [ρZ]

@[simp] theorem ρZ_apply1 (u : ℤˣ) (v : V) : ρZ u v 1 = v 1 := by
  simp [ρZ]

/-- `B° = ⊤`, written `T` -/
abbrev T : Submodule ℂ V := ⊤

instance : LieRingModule gl T := inferInstanceAs (LieRingModule gl (⊤ : LieSubmodule ℂ gl V))
instance : LieModule ℂ gl T := inferInstanceAs (LieModule ℂ gl (⊤ : LieSubmodule ℂ gl V))

@[simp] theorem coe_lie_T (f : gl) (w : T) : ((⁅f, w⁆ : T) : V) = f w := rfl

theorem hB0_Z : ∀ g ∈ (⊤ : Subgroup ℤˣ), ∀ b ∈ T, ρZ g b ∈ T := fun _ _ _ _ => trivial

instance : Nontrivial T := ⟨⟨0, ⟨Pi.single 0 1, trivial⟩, fun h => e0_ne_zero (congrArg Subtype.val h).symm⟩⟩

instance : IsSimpleOrder (LieSubmodule ℂ gl T) := by
  refine isSimpleOrder_of_transitive fun w hw w' => ?_
  have hw' : (w : V) ≠ 0 := fun h => hw (Subtype.ext h)
  obtain ⟨f, hf⟩ := transitive_V w hw' w'
  exact ⟨f, Subtype.ext (by simpa using hf)⟩

theorem hfin_Z : LocallyFiniteNil T (nilp P) :=
  locallyFiniteNil_of_sq fun x hx m => Subtype.ext (by simpa using nilp_sq hx m)

/-- `-1 ∈ L′ = ⊤ ⊓ ⊤`. -/
def mOne : ↥((⊤ : Subgroup ℤˣ) ⊓ ⊤) := ⟨-1, Subgroup.mem_inf.mpr ⟨trivial, trivial⟩⟩

theorem mem_fixed_Z {v : T}
    (hv : v ∈ fixedSub ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ) hB0_Z) : (v : V) 0 = 0 := by
  have h := congrArg (fun w : T => (w : V) 0) (hv mOne)
  simp [rhoRes, epsRes, mOne] at h
  linear_combination -h / 2

theorem hdiff_Z : fixedSub ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ) hB0_Z ≤ eigen (W := T) (nilp Q) 0 := by
  intro v hv x
  have hx : (x : gl) ∈ nilp Q := x.2
  apply Subtype.ext
  simp only [coe_lie_T, Pi.zero_apply, zero_smul, Submodule.coe_zero]
  exact hx.2 _ (by rw [mem_Q]; exact mem_fixed_Z hv)

theorem hcompact_Z : fixedSub ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ) hB0_Z ⊔
    Datum.coinvSpan (rhoRes ρZ ⊤ hB0_Z) (epsRes ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ)) = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  set a : T := ⟨Pi.single 1 ((w : V) 1), trivial⟩
  set e : T := ⟨Pi.single 0 1, trivial⟩
  have ha : a ∈ fixedSub ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ) hB0_Z := by
    intro l
    apply Subtype.ext
    ext i; fin_cases i <;> simp [a, rhoRes, epsRes]
  have hgen : rhoRes ρZ ⊤ hB0_Z mOne e - epsRes ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ) mOne • e ∈
      Datum.coinvSpan (rhoRes ρZ ⊤ hB0_Z) (epsRes ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ)) :=
    Submodule.subset_span ⟨mOne, e, rfl⟩
  have hw : w = a + (-((w : V) 0) / 2) •
      (rhoRes ρZ ⊤ hB0_Z mOne e - epsRes ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ) mOne • e) := by
    apply Subtype.ext
    ext i; fin_cases i
    · simp [a, e, rhoRes, epsRes, mOne]; ring
    · simp [a, e, rhoRes, epsRes, mOne]
  rw [hw]
  exact Submodule.add_mem_sup ha (Submodule.smul_mem _ _ hgen)

theorem hline_Z : Module.rank ℂ (T ⧸ nW (W := T) (nilp P)) ≤ 1 := by
  let φ : T →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp T.subtype
  have hle : nW (W := T) (nilp P) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, p, -, rfl⟩
    have := hx.1 (p : V)
    rw [mem_P] at this
    simp [φ, this]
  have hinj : Function.Injective ((nW (W := T) (nilp P)).liftQ φ hle) := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ hle fun w hw => ?_
    have hw : (w : V) 1 = 0 := hw
    have := lie_mem_nW (W := T) (𝔫 := nilp P) E01_mem ⟨Pi.single 1 ((w : V) 0), trivial⟩
    convert this using 1
    apply Subtype.ext
    ext i; fin_cases i <;> simp [hw]
  have := LinearMap.rank_le_of_injective _ hinj
  rwa [Module.rank_self] at this

theorem htop_Z : iSup (translate ρZ hB0_Z) = ⊤ := by
  refine eq_top_iff.mpr (le_trans ?_ (le_iSup _ (QuotientGroup.mk 1)))
  rw [translate_one]

/-- **Non-vacuity of Theorem N**: all hypotheses of `theoremN` hold for `ℤˣ` on `ℂ²` with the `𝔤𝔩₂`-data;
`Hom_L(B, ε)` is non-zero and of dimension `≤ 1`.

Joint satisfiability only, not an instance of the paper's situation: one coset (`K = K′`); `hcrit` is
discharged without using its premise (`η° = pr₁|_{B°} ≠ 0` directly), `hR` with `c = 1`; the `𝔤𝔩₂`-action on
`B°` is unrelated to `ℤˣ` (`hdiff` holds by coincidence, not by differentiation); only the case
`Hom_L(B, ε) ≠ 0` is exhibited. -/
theorem theoremN_witness :
    Module.rank ℂ (homL ρZ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ)) ≤ 1 ∧
      homL ρZ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ) ≠ ⊥ := by
  have hη : pr 1 ∈ homL ρZ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ) := by
    intro l v; simp
  have hN := theoremN (𝔩 := nilp Q) (𝔟 := stab P) (𝔫 := nilp P) hB0_Z
    ⟨@iSupIndep_subsingleton _ _ _ QuotientGroup.subsingleton_quotient_top _, htop_Z⟩
    (fun g => ⟨g, Subgroup.mem_top _, 1, Subgroup.mem_top _, (mul_one g).symm⟩)
    ⟨hsum_gl2⟩ hideal_gl2 ⟨inferInstance⟩ ⟨hfin_Z⟩ 0 ⟨hcompact_Z⟩ ⟨hdiff_Z⟩ ⟨hline_Z⟩
    (pr 1) ⟨hη⟩ ((pr 1).comp T.subtype)
    ⟨⟨1, one_ne_zero, fun b => by simp⟩⟩
    ⟨fun _ h => by
      have := LinearMap.congr_fun h ⟨Pi.single 1 1, trivial⟩
      simp at this⟩
  refine ⟨hN.1, hN.2.mp fun h => ?_⟩
  have := LinearMap.congr_fun h (Pi.single 1 1)
  simp at this

/-- Lemma P is not vacuous in the witness of Theorem N: `(B°)^{(L′,ε)} ∋ e₁ ≠ 0`. -/
theorem e1_mem_fixed_Z : (⟨Pi.single 1 1, trivial⟩ : T) ∈
    fixedSub ⊤ ⊤ (1 : (⊤ : Subgroup ℤˣ) →* ℂ) hB0_Z := by
  intro l
  apply Subtype.ext
  ext i; fin_cases i <;> simp [rhoRes, epsRes]

/-! ### Two cosets

`K = ⟨σ⟩ × ℤˣ` with `σ` a transposition, `K′ = 1 × ℤˣ`, `L = K`, `B = ℂ² ⊕ ℂ²` with `(σ, u)` acting by
`diag(u, 1)` and permuting the two summands, `B° = ℂ² ⊕ 0`, `ε = 1`, and the `𝔤𝔩₂`-data of `lemmaP_gl2` on `B°`.
All hypotheses of `theoremN` hold with two cosets, `L′ = ℤˣ ≠ 1`, `(B°)^{(L′,ε)} = ℂe₀₁ ≠ 0`, `𝔫B° ≠ 0`. -/

namespace TwoCosets

abbrev B2 := Fin 2 → V
abbrev G := Equiv.Perm (Fin 2) × ℤˣ

@[simp] theorem symm_one_apply (i : Fin 2) : (Equiv.symm (1 : Equiv.Perm (Fin 2))) i = i := rfl

/-- `(σ,u)·v = (i ↦ diag(u,1) v_{σ⁻¹ i})`. -/
def ρG : Representation ℂ G B2 where
  toFun g := LinearMap.pi fun i => (ρZ g.2 : V →ₗ[ℂ] V) ∘ₗ LinearMap.proj (g.1.symm i)
  map_one' := by
    ext v i j; simp
  map_mul' g h := by
    apply LinearMap.ext; intro v; funext i
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Prod.snd_mul,
      Prod.fst_mul, map_mul, Module.End.mul_apply]
    rfl

@[simp] theorem ρG_apply (g : G) (v : B2) (i : Fin 2) : ρG g v i = ρZ g.2 (v (g.1.symm i)) := rfl

/-- `K′ = 1 × ℤˣ`. -/
def K' : Subgroup G := (⊥ : Subgroup (Equiv.Perm (Fin 2))).prod ⊤

theorem mem_K' {g : G} : g ∈ K' ↔ g.1 = 1 := by simp [K', Subgroup.mem_prod]

/-- `B° = {v | v 1 = 0}` (first copy of `ℂ²`). -/
def B0 : Submodule ℂ B2 := LinearMap.ker (LinearMap.proj 1 : B2 →ₗ[ℂ] V)
def B1 : Submodule ℂ B2 := LinearMap.ker (LinearMap.proj 0 : B2 →ₗ[ℂ] V)
theorem mem_B0 {v : B2} : v ∈ B0 ↔ v 1 = 0 := by simp [B0]
theorem mem_B1 {v : B2} : v ∈ B1 ↔ v 0 = 0 := by simp [B1]

theorem hB0 : ∀ g ∈ K', ∀ b ∈ B0, ρG g b ∈ B0 := by
  intro g hg b hb
  rw [mem_K'] at hg; rw [mem_B0] at hb ⊢
  simp [hg, hb]

def sw : G := (Equiv.swap 0 1, 1)

theorem translate_sw : translate ρG hB0 (QuotientGroup.mk sw) = B1 := by
  rw [translate_mk]
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_B0] at hw
    rw [mem_B1]
    simp [sw, hw]
  · intro hv
    rw [mem_B1] at hv
    refine ⟨fun i => v (Equiv.swap 0 1 i), by rw [SetLike.mem_coe, mem_B0]; simpa using hv, ?_⟩
    funext i
    simp [sw]

theorem quot_cases (q : G ⧸ K') : q = QuotientGroup.mk 1 ∨ q = QuotientGroup.mk sw := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rcases perm2_cases g.1 with h | h
    · left; rw [QuotientGroup.eq, mem_K']; simp [h]
    · right; rw [QuotientGroup.eq, mem_K']; simp [h, sw]

theorem mk_one_ne_sw : (QuotientGroup.mk 1 : G ⧸ K') ≠ QuotientGroup.mk sw := by
  rw [Ne, QuotientGroup.eq, mem_K']
  simp [sw]

theorem hindep : iSupIndep (translate ρG hB0) := by
  rw [iSupIndep_pair mk_one_ne_sw quot_cases, translate_one, translate_sw, Submodule.disjoint_def]
  intro v h0 h1
  rw [mem_B0] at h0; rw [mem_B1] at h1
  funext i; fin_cases i <;> simp [h0, h1]

theorem htop : iSup (translate ρG hB0) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  have h0 : (Pi.single 0 (v 0) : B2) ∈ iSup (translate ρG hB0) :=
    Submodule.mem_iSup_of_mem (QuotientGroup.mk 1) (by rw [translate_one, mem_B0]; simp)
  have h1 : (Pi.single 1 (v 1) : B2) ∈ iSup (translate ρG hB0) :=
    Submodule.mem_iSup_of_mem (QuotientGroup.mk sw) (by rw [translate_sw, mem_B1]; simp)
  have : v = Pi.single 0 (v 0) + Pi.single 1 (v 1) := by funext i; fin_cases i <;> simp
  rw [this]
  exact Submodule.add_mem _ h0 h1

theorem hLK : ∀ g : G, ∃ l ∈ (⊤ : Subgroup G), ∃ k ∈ K', g = l * k :=
  fun g => ⟨g, Subgroup.mem_top _, 1, Subgroup.one_mem _, (mul_one g).symm⟩

/-! `𝔤𝔩₂` acting on `B°` through the first copy. -/
instance : LieRingModule gl B0 where
  bracket f b := ⟨fun i => f (b.1 i), by
    have := b.2; rw [mem_B0] at this ⊢; simp [this]⟩
  add_lie f g b := by apply Subtype.ext; funext i; simp
  lie_add f b c := by apply Subtype.ext; funext i; simp
  leibniz_lie f g b := by
    apply Subtype.ext; funext i
    simp [Ring.lie_def]

@[simp] theorem coe_lie (f : gl) (b : B0) (i : Fin 2) : ((⁅f, b⁆ : B0) : B2) i = f ((b : B2) i) := rfl

instance : LieModule ℂ gl B0 where
  smul_lie c f b := by apply Subtype.ext; funext i; simp
  lie_smul c f b := by apply Subtype.ext; funext i; simp

def e00 : B0 := ⟨Pi.single 0 (Pi.single 0 1), by rw [mem_B0]; simp⟩
def e01 : B0 := ⟨Pi.single 0 (Pi.single 1 1), by rw [mem_B0]; simp⟩

instance : Nontrivial B0 := ⟨⟨0, e01, fun h => by
  have := congrFun (congrFun (congrArg Subtype.val h) 0) 1; simp [e01] at this⟩⟩

theorem ext0 {v w : B0} (h : (v : B2) 0 = (w : B2) 0) : v = w := by
  apply Subtype.ext; funext i
  have hv := v.2; have hw := w.2; rw [mem_B0] at hv hw
  fin_cases i
  · exact h
  · simp [hv, hw]

instance : IsSimpleOrder (LieSubmodule ℂ gl B0) := by
  refine isSimpleOrder_of_transitive fun w hw w' => ?_
  have hw' : (w : B2) 0 ≠ 0 := fun h => hw (ext0 (by simpa using h))
  obtain ⟨f, hf⟩ := transitive_V _ hw' ((w' : B2) 0)
  exact ⟨f, ext0 (by simpa using hf)⟩

theorem hfin : LocallyFiniteNil B0 (nilp P) :=
  locallyFiniteNil_of_sq fun x hx m => ext0 (by simpa using nilp_sq hx _)

abbrev ε1 : (⊤ : Subgroup G) →* ℂ := 1

def mOne : ↥((⊤ : Subgroup G) ⊓ K') := ⟨(1, -1), Subgroup.mem_inf.mpr ⟨trivial, mem_K'.mpr rfl⟩⟩

theorem mem_fixed {v : B0} (hv : v ∈ fixedSub K' ⊤ ε1 hB0) : (v : B2) 0 0 = 0 := by
  have h := congrArg (fun w : B0 => (w : B2) 0 0) (hv mOne)
  simp [rhoRes, epsRes, mOne] at h
  linear_combination -h / 2

theorem hdiff : fixedSub K' ⊤ ε1 hB0 ≤ eigen (W := B0) (nilp Q) 0 := by
  intro v hv x
  have hx : (x : gl) ∈ nilp Q := x.2
  apply ext0
  simp only [coe_lie, Pi.zero_apply, zero_smul, Submodule.coe_zero]
  exact hx.2 _ (by rw [mem_Q]; exact mem_fixed hv)

theorem e01_fixed : e01 ∈ fixedSub K' ⊤ ε1 hB0 := by
  intro l
  have hl := mem_K'.mp (Subgroup.mem_inf.mp l.2).2
  apply ext0
  funext j; fin_cases j <;> simp [e01, rhoRes, epsRes, hl]

theorem hcompact : fixedSub K' ⊤ ε1 hB0 ⊔
    AutomorphicPeriods.InducedFunctionals.Datum.coinvSpan (rhoRes ρG ⊤ hB0) (epsRes K' ⊤ ε1) = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  have hgen : rhoRes ρG ⊤ hB0 mOne e00 - epsRes K' ⊤ ε1 mOne • e00 ∈
      AutomorphicPeriods.InducedFunctionals.Datum.coinvSpan (rhoRes ρG ⊤ hB0) (epsRes K' ⊤ ε1) :=
    Submodule.subset_span ⟨mOne, e00, rfl⟩
  have hw : w = ((w : B2) 0 1) • e01 + (-((w : B2) 0 0) / 2) •
      (rhoRes ρG ⊤ hB0 mOne e00 - epsRes K' ⊤ ε1 mOne • e00) := by
    apply ext0
    funext j; fin_cases j
    · simp [e00, e01, rhoRes, epsRes, mOne]; ring
    · simp [e00, e01, rhoRes, epsRes, mOne]
  rw [hw]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ e01_fixed) (Submodule.smul_mem _ _ hgen)

theorem e00_mem_nW : e00 ∈ nW (W := B0) (nilp P) := by
  have := lie_mem_nW (W := B0) (𝔫 := nilp P) E01_mem e01
  convert this using 1
  apply ext0; funext j; fin_cases j <;> simp [e00, e01]

theorem hline : Module.rank ℂ (B0 ⧸ nW (W := B0) (nilp P)) ≤ 1 := by
  let φ : B0 →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp ((LinearMap.proj 0).comp B0.subtype)
  have hle : nW (W := B0) (nilp P) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, p, -, rfl⟩
    have := hx.1 ((p : B2) 0)
    rw [mem_P] at this
    simp [φ, this]
  have hinj : Function.Injective ((nW (W := B0) (nilp P)).liftQ φ hle) := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ hle fun w hw => ?_
    have hw : (w : B2) 0 1 = 0 := hw
    have : w = ((w : B2) 0 0) • e00 := by
      apply ext0; funext j; fin_cases j <;> simp [e00, hw]
    rw [this]
    exact Submodule.smul_mem _ _ e00_mem_nW
  have := LinearMap.rank_le_of_injective _ hinj
  rwa [Module.rank_self] at this

/-- `η(v) = v₀₁ + v₁₁`. -/
def η : Dual ℂ B2 :=
  (LinearMap.proj 1 : V →ₗ[ℂ] ℂ) ∘ₗ (LinearMap.proj 0 : B2 →ₗ[ℂ] V) +
    (LinearMap.proj 1 : V →ₗ[ℂ] ℂ) ∘ₗ (LinearMap.proj 1 : B2 →ₗ[ℂ] V)

theorem hη : η ∈ homL ρG ⊤ ε1 := by
  intro l v
  rcases perm2_cases (l : G).1 with h | h <;> simp [η, h, add_comm]

/-- Two cosets, `B° ≠ 0`, `L′ = ℤˣ ≠ 1`, `(B°)^{(L′,ε)} = ℂe₀₁ ≠ 0`, `𝔫B° = ℂe₀₀ ≠ 0`: all hypotheses of `theoremN`. -/
theorem theoremN_two_cosets :
    Module.rank ℂ (homL ρG ⊤ ε1) ≤ 1 ∧ homL ρG ⊤ ε1 ≠ ⊥ ∧ (η ≠ 0) := by
  have hN := theoremN (𝔩 := nilp Q) (𝔟 := stab P) (𝔫 := nilp P) hB0 ⟨hindep, htop⟩ hLK
    ⟨hsum_gl2⟩ hideal_gl2 ⟨inferInstance⟩ ⟨hfin⟩ 0 ⟨hcompact⟩ ⟨hdiff⟩ ⟨hline⟩ η ⟨hη⟩
    (η.comp B0.subtype)
    ⟨⟨1, one_ne_zero, fun b => by simp⟩⟩
    ⟨fun _ h => by
      have := LinearMap.congr_fun h e01
      simp [η, e01] at this⟩
  have hne : η ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (Pi.single 0 (Pi.single 1 1))
    simp [η] at this
  exact ⟨hN.1, hN.2.mp hne, hne⟩

/-- The premise of `hcrit` holds here, so `hcrit` is not vacuous. -/
theorem hcrit_premise : ∃ v ∈ fixedSub K' ⊤ ε1 hB0, v ∉ nW (W := B0) (nilp P) := by
  refine ⟨e01, e01_fixed, fun h => ?_⟩
  have h2 : e01 ∈ eigen (W := B0) (nilp Q) 0 ⊓ nW (W := B0) (nilp P) :=
    Submodule.mem_inf.mpr ⟨hdiff e01_fixed, h⟩
  rw [lemmaP (W := B0) hsum_gl2 hideal_gl2 hfin 0, Submodule.mem_bot] at h2
  have := congrFun (congrFun (congrArg Subtype.val h2) 0) 1
  simp [e01] at this

/-- Two distinct cosets. -/
theorem two_cosets : ∃ a b : G ⧸ K', a ≠ b := ⟨_, _, mk_one_ne_sw⟩

end TwoCosets

end AutomorphicPeriods.InducedFunctionals.TheoremN.NonVacuity
