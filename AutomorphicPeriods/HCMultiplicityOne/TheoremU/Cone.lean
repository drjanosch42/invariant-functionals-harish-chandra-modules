module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremU.Farkas

/-!
# Corollary 7.2 of [MultOne] — the cone criterion for (LP′)

`X^*(T_𝒞)` is modelled by `ℤ^r` (a choice of basis of the character lattice), a weight by an element
`w : Fin r → ℤ`, a cocharacter by `φ : Fin r → ℤ` with pairing `⟨φ, w⟩ = ∑ φ_j w_j`; the multisets of weights
(`wt N_𝒞^*`, `wt Z_y`, `wt R_y`, `wt 𝔲_𝒞`) are finite families `ι → ℤ^r`, repeated weights being repeated
indices. Everything in the corollary beyond the identification of the weights (Theorem U (1), (2); see
`TheoremU/Core.lean`) is linear algebra over `ℚ`, and is proved here from `Farkas.lean`:

* `cone_i`: (i), first assertion: (a)–(d) of Definition 5.10 of [MultOne] are equivalent to positivity on
  `𝔄 = wt N^* ∪ wt Z`
  and non-negativity on `𝔅 = wt R ∪ wt 𝔲`;
* `cone_ii`: (ii): such a `φ` exists iff there is no non-trivial relation `∑ c_α α + ∑ d_β β = 0`,
  `c, d ∈ ℚ_{≥0}`, `c ≠ 0`;
* `cone_iii`: (iii): under (ii), (LP⁺) holds iff `ν_𝒞 ∉ cone(𝔄 ∪ 𝔅)`; here (M⁺) is the displayed strict inequality
  `⟨φ, wt 𝓛′_y⟩ < ⟨φ, wt det N^*⟩ + ⟨φ, wt det Z⟩` (`MPlus`), equivalent to `⟨φ, ν⟩ ≤ -1` by integrality
  (`mplus_iff`);
* `cone_iv`: (iv): (a)–(d) and (M) iff (ii) with `𝔅 ∪ {-wt 𝓛′_y}`.
The "only if" half of each statement is the pairing argument; the "if" half is Farkas' lemma, followed by
clearing denominators (`exists_int_scale`), as in the proof in [MultOne].
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremU

open Finset

/-- Weights, resp. cocharacters, in coordinates: `X^*(T) ≅ ℤ^r`. -/
abbrev Wt (r : ℕ) := Fin r → ℤ

/-- The pairing `⟨φ, w⟩`. -/
def pair {r : ℕ} (φ w : Wt r) : ℤ := ∑ j, φ j * w j

/-- A weight as a rational vector. -/
def wQ {r : ℕ} (w : Wt r) : Fin r → ℚ := fun j => (w j : ℚ)

theorem pair_add {r : ℕ} (φ ψ w : Wt r) : pair (φ + ψ) w = pair φ w + pair ψ w := by
  simp [pair, add_mul, Finset.sum_add_distrib]

theorem pair_nsmul {r : ℕ} (k : ℕ) (φ w : Wt r) : pair (k • φ) w = k * pair φ w := by
  simp [pair, Finset.mul_sum, mul_assoc]

theorem pair_neg {r : ℕ} (φ w : Wt r) : pair φ (-w) = - pair φ w := by
  simp [pair, Finset.sum_neg_distrib]

theorem pair_sub {r : ℕ} (φ v w : Wt r) : pair φ (v - w) = pair φ v - pair φ w := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

theorem cast_pair {r : ℕ} (φ w : Wt r) : ((pair φ w : ℤ) : ℚ) = dotp (wQ φ) (wQ w) := by
  simp [pair, dotp, wQ]

theorem dotp_sum {ι : Type*} [Fintype ι] {r : ℕ} (ϱ : ι → Fin r → ℚ) (v : Fin r → ℚ) :
    dotp (∑ i, ϱ i) v = ∑ i, dotp (ϱ i) v := by
  simp only [dotp, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem dotp_smul {r : ℕ} (c : ℚ) (ϱ v : Fin r → ℚ) : dotp (c • ϱ) v = c * dotp ϱ v := by
  simp [dotp, Finset.mul_sum, mul_assoc]

/-- Clearing denominators: a rational vector has a positive integral multiple. -/
theorem exists_int_scale {r : ℕ} (f : Fin r → ℚ) :
    ∃ (D : ℕ) (z : Wt r), 0 < D ∧ ∀ j, (z j : ℚ) = D * f j := by
  classical
  refine ⟨∏ j, (f j).den, fun j => (f j).num * ∏ i ∈ Finset.univ.erase j, ((f i).den : ℤ),
    Finset.prod_pos fun j _ => (f j).den_pos, fun j => ?_⟩
  have h := Finset.mul_prod_erase (Finset.univ : Finset (Fin r)) (fun i => ((f i).den : ℚ))
    (Finset.mem_univ j)
  push_cast
  rw [← h]
  have hn : ((f j).num : ℚ) = f j * (f j).den := (Rat.mul_den_eq_num (f j)).symm
  rw [hn]; ring

variable {r : ℕ}

/-! ### (i): (a)–(d) in terms of `𝔄` and `𝔅` -/

section CondI

variable {ιN ιZ ιR ιU : Type}

/-- Conditions (a)–(d) of Definition 5.10 of [MultOne] on the weights of `N_𝒞^*`, `Z_y`, `R_y`, `𝔲_𝒞`. -/
def LPabcd (wN : ιN → Wt r) (wZ : ιZ → Wt r) (wR : ιR → Wt r) (wU : ιU → Wt r) (φ : Wt r) : Prop :=
  (∀ i, 0 < pair φ (wN i)) ∧ (∀ i, 0 < pair φ (wZ i)) ∧ (∀ i, 0 ≤ pair φ (wR i)) ∧
    ∀ i, 0 ≤ pair φ (wU i)

/-- Strict positivity on `𝔄`, non-negativity on `𝔅`. -/
def CondAB {ιA ιB : Type} (A : ιA → Wt r) (B : ιB → Wt r) (φ : Wt r) : Prop :=
  (∀ α, 0 < pair φ (A α)) ∧ ∀ β, 0 ≤ pair φ (B β)

/-- Corollary 7.2 of [MultOne] (i), first assertion: (a)–(d) say `⟨φ, α⟩ > 0` on `𝔄 = wt N^* ∪ wt Z`
and `⟨φ, β⟩ ≥ 0` on `𝔅 = wt R ∪ wt 𝔲`. In print `𝔄_𝒞 = wt Ξ_y`; its identification with `wt N^* ∪ wt Z` is
Theorem U (2) and is built into the statement (data-encoding gap D-HCMultiplicityOne-45). Counterparts:
`cone_ii`, `cone_iii`, `cone_iv`. Theorem U (2) as `T_𝒞`-modules is an untracked [d] entry of the row. Trust: d*
(open gap D-HCMultiplicityOne-45). -/
theorem cone_i (wN : ιN → Wt r) (wZ : ιZ → Wt r) (wR : ιR → Wt r) (wU : ιU → Wt r) (φ : Wt r) :
    LPabcd wN wZ wR wU φ ↔ CondAB (Sum.elim wN wZ) (Sum.elim wR wU) φ := by
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨fun α => by rcases α with i | i <;> simp [a, b], fun β => by rcases β with i | i <;> simp [c, d]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => by simpa using h1 (Sum.inl i), fun i => by simpa using h1 (Sum.inr i),
      fun i => by simpa using h2 (Sum.inl i), fun i => by simpa using h2 (Sum.inr i)⟩

end CondI

/-! ### (ii), (iii), (iv) -/

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB]

/-- The generators `𝔄 ∪ 𝔅` as rational vectors. -/
def gens (A : ιA → Wt r) (B : ιB → Wt r) : ιA ⊕ ιB → Fin r → ℚ := Sum.elim (wQ ∘ A) (wQ ∘ B)

/-- No relation `∑ c_α α + ∑ d_β β = 0` with `c, d ∈ ℚ_{≥0}` and `c ≠ 0` (hypothesis (ii) of
Corollary 7.2 of [MultOne]). -/
def NoRel (A : ιA → Wt r) (B : ιB → Wt r) : Prop :=
  ¬ ∃ (c : ιA → ℚ) (d : ιB → ℚ), (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ d i) ∧ (∃ i, c i ≠ 0) ∧
    ∀ j, ∑ α, c α * (A α j : ℚ) + ∑ β, d β * (B β j : ℚ) = 0

/-- `ν ∈ cone(𝔄 ∪ 𝔅)` (over `ℚ`). -/
def InConeAB (A : ιA → Wt r) (B : ιB → Wt r) (ν : Wt r) : Prop := InCone (gens A B) (wQ ν)

omit [Fintype ιA] [Fintype ιB] in
theorem condAB_cast (A : ιA → Wt r) (B : ιB → Wt r) (φ : Wt r) (h : CondAB A B φ) :
    (∀ o, 0 ≤ dotp (wQ φ) (gens A B o)) := by
  intro o
  rcases o with α | β
  · have := h.1 α
    simp only [gens, Sum.elim_inl, Function.comp]
    rw [← cast_pair]; exact_mod_cast this.le
  · have := h.2 β
    simp only [gens, Sum.elim_inr, Function.comp]
    rw [← cast_pair]; exact_mod_cast this

/-- Corollary 7.2 of [MultOne] (ii). -/
theorem cone_ii (A : ιA → Wt r) (B : ιB → Wt r) :
    (∃ φ : Wt r, CondAB A B φ) ↔ NoRel A B := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ ⟨c, d, hc, hd, ⟨i0, hi0⟩, hrel⟩
    have h0 : ∑ α, c α * dotp (wQ φ) (wQ (A α)) + ∑ β, d β * dotp (wQ φ) (wQ (B β)) = 0 := by
      have : ∑ j, (wQ φ j) * (∑ α, c α * (A α j : ℚ) + ∑ β, d β * (B β j : ℚ)) = 0 := by
        simp [hrel]
      rw [← this]
      simp only [dotp, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by simp [wQ]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by simp [wQ]; ring
    have hA : ∀ α, 0 ≤ c α * dotp (wQ φ) (wQ (A α)) := fun α => by
      refine mul_nonneg (hc α) ?_
      rw [← cast_pair]; exact_mod_cast (hφ.1 α).le
    have hB : 0 ≤ ∑ β, d β * dotp (wQ φ) (wQ (B β)) := Finset.sum_nonneg fun β _ => by
      refine mul_nonneg (hd β) ?_
      rw [← cast_pair]; exact_mod_cast hφ.2 β
    have hpos : 0 < c i0 * dotp (wQ φ) (wQ (A i0)) := by
      refine mul_pos (lt_of_le_of_ne (hc i0) (Ne.symm hi0)) ?_
      rw [← cast_pair]; exact_mod_cast hφ.1 i0
    have : c i0 * dotp (wQ φ) (wQ (A i0)) ≤ ∑ α, c α * dotp (wQ φ) (wQ (A α)) :=
      Finset.single_le_sum (f := fun α => c α * dotp (wQ φ) (wQ (A α))) (fun α _ => hA α)
        (Finset.mem_univ i0)
    linarith
  · intro hno
    have hα : ∀ α, ∃ ϱ : Fin r → ℚ, (∀ o, 0 ≤ dotp ϱ (gens A B o)) ∧ 0 < dotp ϱ (wQ (A α)) := by
      intro α
      have hnc : ¬ InCone (gens A B) (-wQ (A α)) := by
        rintro ⟨c, hc, hb⟩
        apply hno
        refine ⟨fun α' => c (Sum.inl α') + (if α' = α then 1 else 0), fun β => c (Sum.inr β),
          fun α' => ?_, fun β => hc _, ⟨α, ?_⟩, fun j => ?_⟩
        · have := hc (Sum.inl α'); show 0 ≤ c (Sum.inl α') + if α' = α then 1 else 0
          split_ifs <;> linarith
        · have := hc (Sum.inl α); simp only [ite_true]; intro h; linarith
        · have := hb j
          simp only [Pi.neg_apply, Fintype.sum_sum_type, gens, Sum.elim_inl, Sum.elim_inr,
            Function.comp] at this
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true, wQ] at this ⊢
          linarith
      obtain ⟨ϱ, h1, h2⟩ := cone_farkas (gens A B) _ hnc
      refine ⟨ϱ, h1, ?_⟩
      have : dotp ϱ (-wQ (A α)) = - dotp ϱ (wQ (A α)) := by simp [dotp, Finset.sum_neg_distrib]
      linarith
    choose ϱ h1 h2 using hα
    obtain ⟨D, φ, hD, hφ⟩ := exists_int_scale (∑ α, ϱ α)
    have hcast : ∀ w : Wt r, ((pair φ w : ℤ) : ℚ) = D * dotp (∑ α, ϱ α) (wQ w) := by
      intro w
      rw [cast_pair]
      have : wQ φ = (D : ℚ) • (∑ α, ϱ α) := by
        funext j; simp [wQ, hφ]
      rw [this, dotp_smul]
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    refine ⟨φ, fun α => ?_, fun β => ?_⟩
    · have : (0 : ℚ) < (pair φ (A α) : ℚ) := by
        rw [hcast, dotp_sum]
        refine mul_pos hDq ?_
        have hle : dotp (ϱ α) (wQ (A α)) ≤ ∑ α', dotp (ϱ α') (wQ (A α)) :=
          Finset.single_le_sum (f := fun α' => dotp (ϱ α') (wQ (A α))) (fun α' _ => by
            have := h1 α' (Sum.inl α); simpa [gens] using this) (Finset.mem_univ α)
        linarith [h2 α]
      exact_mod_cast this
    · have : (0 : ℚ) ≤ (pair φ (B β) : ℚ) := by
        rw [hcast, dotp_sum]
        refine mul_nonneg hDq.le (Finset.sum_nonneg fun α' _ => ?_)
        have := h1 α' (Sum.inr β); simpa [gens] using this
      exact_mod_cast this

/-- (M⁺) of Lemma 5.12 of [MultOne], with `wL = wt 𝓛′_y`, `sN = wt det N_𝒞^*`, `sZ = wt det Z_y`.
-/
def MPlus (φ wL sN sZ : Wt r) : Prop := pair φ wL < pair φ sN + pair φ sZ

/-- `ν_𝒞 = wt 𝓛′_y - wt det N_𝒞^* - wt det Z_y`. -/
def nuC (wL sN sZ : Wt r) : Wt r := wL - sN - sZ

/-- (M⁺) says `⟨φ, ν_𝒞⟩ ≤ -1` (the pairings are integers). -/
theorem mplus_iff (φ wL sN sZ : Wt r) : MPlus φ wL sN sZ ↔ pair φ (nuC wL sN sZ) ≤ -1 := by
  simp only [MPlus, nuC, pair_sub]
  omega

/-- Corollary 7.2 of [MultOne] (iii): given (ii), (LP⁺) holds iff `ν_𝒞` is not in the cone spanned by
`𝔄 ∪ 𝔅`. Here
(LP⁺) is (a)–(d) (`CondAB`) together with (M⁺). -/
theorem cone_iii (A : ιA → Wt r) (B : ιB → Wt r) (hii : NoRel A B) (wL sN sZ : Wt r) :
    (∃ φ : Wt r, CondAB A B φ ∧ MPlus φ wL sN sZ) ↔ ¬ InConeAB A B (nuC wL sN sZ) := by
  classical
  set ν := nuC wL sN sZ with hν
  simp only [mplus_iff, ← hν]
  constructor
  · rintro ⟨φ, hφ, hM⟩
    apply not_mem_cone_of_functional (gens A B) (wQ ν) (wQ φ) (condAB_cast A B φ hφ)
    rw [← cast_pair]
    have : (pair φ ν : ℚ) ≤ -1 := by exact_mod_cast hM
    linarith
  · intro hν'
    obtain ⟨φ1, h1⟩ := (cone_ii A B).2 hii
    obtain ⟨ϱ, hϱ1, hϱ2⟩ := cone_farkas (gens A B) (wQ ν) hν'
    have hneg : 0 < -dotp ϱ (wQ ν) := by linarith
    obtain ⟨D, ϱZ, hD, hϱZ⟩ := exists_int_scale ((-dotp ϱ (wQ ν))⁻¹ • ϱ)
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    have hcast : ∀ w : Wt r, ((pair ϱZ w : ℤ) : ℚ) = D * ((-dotp ϱ (wQ ν))⁻¹ * dotp ϱ (wQ w)) := by
      intro w
      rw [cast_pair]
      have : wQ ϱZ = (D : ℚ) • ((-dotp ϱ (wQ ν))⁻¹ • ϱ) := by
        funext j; simp [wQ, hϱZ]
      rw [this, dotp_smul, dotp_smul]
    have hnn : ∀ w : Wt r, 0 ≤ dotp ϱ (wQ w) → 0 ≤ pair ϱZ w := by
      intro w hw
      have : (0 : ℚ) ≤ (pair ϱZ w : ℚ) := by
        rw [hcast]; exact mul_nonneg hDq.le (mul_nonneg (inv_nonneg.2 hneg.le) hw)
      exact_mod_cast this
    have hA : ∀ α, 0 ≤ pair ϱZ (A α) := fun α => hnn _ (by simpa [gens] using hϱ1 (Sum.inl α))
    have hB : ∀ β, 0 ≤ pair ϱZ (B β) := fun β => hnn _ (by simpa [gens] using hϱ1 (Sum.inr β))
    have hν1 : pair ϱZ ν ≤ -1 := by
      have : (pair ϱZ ν : ℚ) = -D := by
        rw [hcast]
        have hne : dotp ϱ (wQ ν) ≠ 0 := hϱ2.ne
        field_simp
      have h2 : (pair ϱZ ν : ℚ) ≤ -1 := by
        rw [this]; have : (1 : ℚ) ≤ D := by exact_mod_cast hD
        linarith
      exact_mod_cast h2
    refine ⟨φ1 + (max 0 (pair φ1 ν + 1)).toNat • ϱZ, ⟨fun α => ?_, fun β => ?_⟩, ?_⟩
    · rw [pair_add, pair_nsmul]
      have := h1.1 α
      have := hA α
      positivity
    · rw [pair_add, pair_nsmul]
      have := h1.2 β
      have := hB β
      positivity
    · rw [pair_add, pair_nsmul]
      have hk : (pair φ1 ν + 1) ≤ (max 0 (pair φ1 ν + 1)).toNat := by omega
      have hk0 : (0 : ℤ) ≤ ((max 0 (pair φ1 ν + 1)).toNat : ℤ) := by positivity
      nlinarith

/-- Corollary 7.2 of [MultOne] (iv): there is `φ` with (a)–(d) and (M) (`⟨φ, wt 𝓛′_y⟩ ≤ 0`) iff (ii)
holds with `𝔅`
replaced by `𝔅 ∪ {-wt 𝓛′_y}`. -/
theorem cone_iv (A : ιA → Wt r) (B : ιB → Wt r) (wL : Wt r) :
    (∃ φ : Wt r, CondAB A B φ ∧ pair φ wL ≤ 0) ↔
      NoRel A (Option.elim' (-wL) B : Option ιB → Wt r) := by
  rw [← cone_ii]
  constructor
  · rintro ⟨φ, ⟨h1, h2⟩, hM⟩
    refine ⟨φ, h1, fun o => ?_⟩
    cases o with
    | none => simp [pair_neg]; omega
    | some β => exact h2 β
  · rintro ⟨φ, h1, h2⟩
    refine ⟨φ, ⟨h1, fun β => h2 (some β)⟩, ?_⟩
    have := h2 none
    simp [pair_neg] at this
    omega

end AutomorphicPeriods.HCMultiplicityOne.TheoremU
