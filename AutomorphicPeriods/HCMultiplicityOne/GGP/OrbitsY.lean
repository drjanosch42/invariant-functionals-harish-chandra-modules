module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Orbits

/-!
# The `B_ς`-orbits on `Y = V₂⁺ / W'_{k₀}` ([MultOne], proof of
Corollary 8.30 of [MultOne])

Paper label: Corollary 8.30 of [MultOne], second
paragraph of the proof: `B_ς = T_p ⋉ U_ς` acts linearly on `Y`, with basis the images of the `v_i`, `i ∈ J`;
`1 + tE_{ij}` changes only the coordinate `y_i`, by `t y_j`, for `i ≺ j`. `𝖲(y)` is the set of `≺`-maximal elements
of the support of `y`.

Model. The image of `B_ς` in `GL(Y)` is a subgroup of the matrices `g` with `g_{ii} ≠ 0` and
`g_{ij} ≠ 0 ⇒ i ≺ j` (`InGrp`); the statements below hold for all such `g`, over any field `K` and any finite
partially ordered index set `ι` (`≺` = `<`). Formalized: invariance of `𝖲(y)` (`maxSupp_mulVec`), the normal form
`g y = 1_{𝖲(y)}` (`exists_normalForm`), so that the orbits are classified by antichains `𝖲` with representative
`1_𝖲` (`ind_sep`), and the stabilizer of `1_𝖲` (`stab_iff`: `t_i = 1` on `𝖲`, `Σ_{j ∈ 𝖲, i ≺ j} u_{ij} = 0` for
`i ∉ 𝖲`).

Not formalized: the reduction of flags of `V₁⁺` to the datum `(k₀, W'_•, [v])`, the Bruhat decomposition giving the
`ς`, the identification of the image of `B_ς` with all of `InGrp` (invariance and separation use only the inclusion
of the image in `InGrp`; the normal form uses the converse for the matrix built in `exists_normalForm`, a diagonal
matrix times commuting root elements `1 + tE_{i,j}`, `i ≺ j`, which is in the image, but this is not proved here),
connectedness of `S_𝒞⁺` and its maximal torus, and the dimension count
for openness (the combinatorial part of the latter is in `OrbitsOpen.lean`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP.OrbitY

open Classical

variable {K ι : Type*} [Field K] [Fintype ι] [PartialOrder ι]

/-- The matrices of `T_p ⋉ U_ς` acting on `Y`: nonzero diagonal, `g_{ij} ≠ 0 ⇒ i ≺ j`. -/
def InGrp (g : Matrix ι ι K) : Prop := (∀ i, g i i ≠ 0) ∧ ∀ i j, g i j ≠ 0 → i = j ∨ i < j

/-- `𝖲(y)`: the `≺`-maximal elements of the support of `y`. -/
def maxSupp (y : ι → K) : Set ι := {i | y i ≠ 0 ∧ ∀ j, y j ≠ 0 → ¬ i < j}

/-- The characteristic vector `1_𝖲`. -/
noncomputable def ind (S : Set ι) : ι → K := fun i => if i ∈ S then 1 else 0

theorem exists_max_above (y : ι → K) {j : ι} (hj : y j ≠ 0) : ∃ m ∈ maxSupp y, j ≤ m := by
  obtain ⟨m, hjm, hmax⟩ := Finset.exists_le_maximal (Finset.univ.filter (fun i => y i ≠ 0)) (a := j)
    (by simpa using hj)
  refine ⟨m, ⟨?_, ?_⟩, hjm⟩
  · have := hmax.prop; simpa using this
  · intro l hl hml
    have := hmax.le_of_ge (y := l) (by simpa using hl) hml.le
    exact absurd this (not_le_of_gt hml)

theorem mulVec_apply_ne {g : Matrix ι ι K} (hg : InGrp g) {y : ι → K} {i : ι}
    (h : (g.mulVec y) i ≠ 0) : ∃ j, y j ≠ 0 ∧ (i = j ∨ i < j) := by
  rw [Matrix.mulVec, dotProduct] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, right_ne_zero_of_mul hj, hg.2 i j (left_ne_zero_of_mul hj)⟩

theorem mulVec_max {g : Matrix ι ι K} (hg : InGrp g) {y : ι → K} {i : ι} (hi : i ∈ maxSupp y) :
    (g.mulVec y) i = g i i * y i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · intro j _ hji
    by_cases hgj : g i j = 0
    · simp [hgj]
    · rcases hg.2 i j hgj with h | h
      · exact absurd h.symm hji
      · have : y j = 0 := by
          by_contra hy; exact hi.2 j hy h
        simp [this]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Invariance of `𝖲(y)` under `T_p ⋉ U_ς`. -/
theorem maxSupp_mulVec {g : Matrix ι ι K} (hg : InGrp g) (y : ι → K) :
    maxSupp (g.mulVec y) = maxSupp y := by
  have sub : maxSupp y ⊆ maxSupp (g.mulVec y) := by
    intro i hi
    have hne : (g.mulVec y) i ≠ 0 := by
      rw [mulVec_max hg hi]; exact mul_ne_zero (hg.1 i) hi.1
    refine ⟨hne, ?_⟩
    intro j hj hij
    obtain ⟨l, hl, hjl⟩ := mulVec_apply_ne hg hj
    obtain ⟨m, hm, hlm⟩ := exists_max_above y hl
    have : i < m := by
      rcases hjl with rfl | h
      · exact lt_of_lt_of_le hij hlm
      · exact lt_of_lt_of_le (lt_trans hij h) hlm
    exact hi.2 m hm.1 this
  apply Set.Subset.antisymm _ sub
  intro i hi
  obtain ⟨j, hj, hij⟩ := mulVec_apply_ne hg hi.1
  -- `i` is maximal in `supp y`
  have hmaxi : ∀ l, y l ≠ 0 → ¬ i < l := by
    intro l hl hil
    obtain ⟨m, hm, hlm⟩ := exists_max_above y hl
    exact hi.2 m (sub hm).1 (lt_of_lt_of_le hil hlm)
  rcases hij with rfl | hlt
  · exact ⟨hj, hmaxi⟩
  · exact absurd hlt (hmaxi j hj)

/-- Normal form: `g y = 1_{𝖲(y)}` for some `g ∈ T_p ⋉ U_ς`. -/
theorem exists_normalForm (y : ι → K) :
    ∃ g : Matrix ι ι K, InGrp g ∧ g.mulVec y = ind (maxSupp y) := by
  set S := maxSupp y with hS
  have hex : ∀ i, y i ≠ 0 → i ∉ S → ∃ m, m ∈ S ∧ i < m := by
    intro i hi hiS
    obtain ⟨m, hm, him⟩ := exists_max_above y hi
    exact ⟨m, hm, lt_of_le_of_ne him (fun e => hiS (e ▸ hm))⟩
  let jf : ι → ι := fun i => if h : (y i ≠ 0 ∧ i ∉ S) then Classical.choose (hex i h.1 h.2) else i
  have hjf : ∀ i, y i ≠ 0 → i ∉ S → jf i ∈ S ∧ i < jf i := by
    intro i hi hiS
    have h : (y i ≠ 0 ∧ i ∉ S) := ⟨hi, hiS⟩
    have e : jf i = Classical.choose (hex i hi hiS) := by
      simp only [jf]; rw [dite_eq_left h]
    rw [e]
    exact Classical.choose_spec (hex i hi hiS)
  let g : Matrix ι ι K := fun i j =>
    (if j = i then (if i ∈ S then (y i)⁻¹ else 1) else 0)
    + (if (y i ≠ 0 ∧ i ∉ S) ∧ j = jf i then - y i / y (jf i) else 0)
  have hSsupp : ∀ i ∈ S, y i ≠ 0 := fun i hi => hi.1
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have hgii : g i i = (if i ∈ S then (y i)⁻¹ else 1)
        + (if (y i ≠ 0 ∧ i ∉ S) ∧ i = jf i then - y i / y (jf i) else 0) := by
      simp only [g, ite_true]
    have h0 : ¬ ((y i ≠ 0 ∧ i ∉ S) ∧ i = jf i) := by
      rintro ⟨hc, he⟩
      exact absurd he (ne_of_lt (hjf i hc.1 hc.2).2)
    rw [hgii, ite_eq_right h0, add_zero]
    by_cases hiS : i ∈ S
    · rw [ite_eq_left hiS]; exact inv_ne_zero (hSsupp i hiS)
    · rw [ite_eq_right hiS]; exact one_ne_zero
  · intro i j hij
    by_cases hji : j = i
    · exact Or.inl hji.symm
    · right
      have : (y i ≠ 0 ∧ i ∉ S) ∧ j = jf i := by
        by_contra hc
        simp [g, hji, hc] at hij
      rw [this.2]
      exact (hjf i this.1.1 this.1.2).2
  · funext i
    simp only [Matrix.mulVec, dotProduct, g, add_mul, Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hiS : i ∈ S
    · have hyi := hSsupp i hiS
      have hc : ¬ (y i ≠ 0 ∧ i ∉ S) := fun h => h.2 hiS
      simp [hiS, ind, inv_mul_cancel₀ hyi]
    · by_cases hyi : y i = 0
      · have hc : ¬ (y i ≠ 0 ∧ i ∉ S) := fun h => h.1 hyi
        simp [hiS, hyi, ind]
      · have hc : (y i ≠ 0 ∧ i ∉ S) := ⟨hyi, hiS⟩
        obtain ⟨hm, _⟩ := hjf i hyi hiS
        have hym := hSsupp _ hm
        simp [hiS, hc, ind, div_mul_cancel₀ _ hym]

-- binder kept: printed hypothesis
set_option linter.unusedSectionVars false in
theorem maxSupp_ind {S : Set ι} (hS : ∀ i ∈ S, ∀ j ∈ S, ¬ i < j) : maxSupp (ind (K := K) S) = S := by
  ext i
  constructor
  · rintro ⟨h1, _⟩
    by_contra hi
    simp [ind, hi] at h1
  · intro hi
    refine ⟨by simp [ind, hi], ?_⟩
    intro j hj hij
    have : j ∈ S := by by_contra hjS; simp [ind, hjS] at hj
    exact hS i hi j this hij

/-- Separation: `g 1_𝖲 = 1_{𝖲'}` for antichains `𝖲`, `𝖲'` forces `𝖲 = 𝖲'`. -/
theorem ind_sep {g : Matrix ι ι K} (hg : InGrp g) {S S' : Set ι} (hS : ∀ i ∈ S, ∀ j ∈ S, ¬ i < j)
    (hS' : ∀ i ∈ S', ∀ j ∈ S', ¬ i < j) (h : g.mulVec (ind S) = ind S') : S = S' := by
  have := maxSupp_mulVec hg (ind (K := K) S)
  rw [h, maxSupp_ind hS', maxSupp_ind hS] at this
  exact this.symm

/-- The stabilizer of `1_𝖲` (`𝖲` an antichain): `g_{ii} = 1` for `i ∈ 𝖲` and
`Σ_{j ∈ 𝖲, i ≺ j} g_{ij} = 0` for `i ∉ 𝖲`. -/
theorem stab_iff {g : Matrix ι ι K} (hg : InGrp g) {S : Set ι} (hS : ∀ i ∈ S, ∀ j ∈ S, ¬ i < j) :
    g.mulVec (ind S) = ind S ↔
      (∀ i ∈ S, g i i = 1) ∧ (∀ i, i ∉ S → ∑ j, (if j ∈ S ∧ i < j then g i j else 0) = 0) := by
  have key : ∀ i, (g.mulVec (ind S)) i = ∑ j, (if j ∈ S then g i j else 0) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, ind, mul_ite, mul_one, mul_zero]
  have hin : ∀ i ∈ S, ∑ j, (if j ∈ S then g i j else 0) = g i i := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      by_cases hj : j ∈ S
      · by_cases hgj : g i j = 0
        · simp [hgj]
        · rcases hg.2 i j hgj with h | h
          · exact absurd h.symm hji
          · exact absurd h (hS i hi j hj)
      · simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hout : ∀ i, i ∉ S → ∑ j, (if j ∈ S then g i j else 0) = ∑ j, (if j ∈ S ∧ i < j then g i j else 0) := by
    intro i hi
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S
    · by_cases hgj : g i j = 0
      · simp [hgj]
      · rcases hg.2 i j hgj with h | h
        · exact absurd (h ▸ hj) hi
        · simp [hj, h]
    · simp [hj]
  constructor
  · intro h
    constructor
    · intro i hi
      have := congrFun h i
      rw [key, hin i hi] at this
      simpa [ind, hi] using this
    · intro i hi
      have := congrFun h i
      rw [key, hout i hi] at this
      simpa [ind, hi] using this
  · rintro ⟨h1, h2⟩
    funext i
    rw [key]
    by_cases hi : i ∈ S
    · rw [hin i hi, h1 i hi]; simp [ind, hi]
    · rw [hout i hi, h2 i hi]; simp [ind, hi]

end AutomorphicPeriods.HCMultiplicityOne.GGP.OrbitY
