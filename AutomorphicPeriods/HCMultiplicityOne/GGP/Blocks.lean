module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Orbits

/-!
# Cardinalities of `𝒫_{r,s}`, `𝒩_{r,s}` (Proposition 8.31 of [MultOne] (i), dimension
count)

Paper labels: Proposition 8.31 of [MultOne].
The dimension identity `dim E_{r,s} = |𝒫_{r,s}| + ι_r = p + 1 - r - s + |𝒩_{r,s}|` of part (i) is proved here as a
statement about the finite sets `Pset`, `Nset` of the datum (`OrbitDatum`), for `r ≤ p + 1`, `s ≤ p`
(the range of `r(b)`, `s(b)`, `r*`, `s*`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

namespace OrbitDatum

variable {p : ℕ} (d : OrbitDatum p)

/-- `ς⁻¹` maps `{0,…,p-1}` bijectively onto `{0,…,p} ∖ {k₀}`. -/
theorem image_sinv : (Finset.range p).image d.sinv = (Finset.range (p + 1)).erase d.k0 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨d.sinv_ne i hi', by have := d.sinv_le i hi'; omega⟩
  · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_range.mpr (by have := d.k0_le; omega))]
    · simp
    · intro i hi j hj h
      exact d.sinv_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h

/-- `#{i < p : ς⁻¹(i) < r} + [k₀ < r] = r` for `r ≤ p + 1`. -/
theorem card_sinv_lt {r : ℕ} (hr : r ≤ p + 1) :
    ((Finset.range p).filter (fun i => d.sinv i < r)).card + (if d.k0 < r then 1 else 0) = r := by
  have himg : ((Finset.range p).filter (fun i => d.sinv i < r)).image d.sinv
      = (Finset.range r).erase d.k0 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨i, ⟨hi, hr'⟩, rfl⟩
      exact ⟨d.sinv_ne i hi, hr'⟩
    · rintro ⟨hne, hxr⟩
      have hx : x ∈ (Finset.range p).image d.sinv := by
        rw [d.image_sinv, Finset.mem_erase, Finset.mem_range]
        exact ⟨hne, by omega⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, ⟨Finset.mem_range.mp hi, hxr⟩, rfl⟩
  have hc : (((Finset.range p).filter (fun i => d.sinv i < r)).image d.sinv).card
      = ((Finset.range p).filter (fun i => d.sinv i < r)).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    exact d.sinv_inj i j hi.1 hj.1 h
  rw [← hc, himg]
  by_cases hk : d.k0 < r
  · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk)]; simp [hk]; omega
  · rw [Finset.erase_eq_of_notMem (by simpa using hk)]; simp [hk]

/-- **Proposition 8.31 of [MultOne] (i), dimension count**:
`|𝒫_{r,s}| + ι_r = p + 1 - r - s + |𝒩_{r,s}|`, in the additive form
`|𝒫_{r,s}| + ι_r + r + s = p + 1 + |𝒩_{r,s}|`, for `r ≤ p + 1`, `s ≤ p`.
Trust: a. -/
theorem card_Pset_add {r s : ℕ} (hr : r ≤ p + 1) (hs : s ≤ p) :
    (d.Pset r s).card + (if r ≤ d.k0 then 1 else 0) + r + s = p + 1 + (d.Nset r s).card := by
  set A := (Finset.range p).filter (fun i => i < s) with hA
  set B := (Finset.range p).filter (fun i => d.sinv i < r) with hB
  have hAc : A.card = s := by
    have : A = Finset.range s := by
      ext i; simp only [hA, Finset.mem_filter, Finset.mem_range]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [this]; simp
  have hBc : B.card + (if d.k0 < r then 1 else 0) = r := d.card_sinv_lt hr
  have hN : d.Nset r s = A ∩ B := by
    ext i; simp [Nset, hA, hB, Finset.mem_inter, Finset.mem_filter]; tauto
  have hP : d.Pset r s = Finset.range p \ (A ∪ B) := by
    ext i
    simp only [Pset, hA, hB, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩
  have hU : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hsub : A ∪ B ⊆ Finset.range p := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h <;> exact (Finset.mem_filter.mp h).1
  have hPc : (d.Pset r s).card = p - (A ∪ B).card := by
    rw [hP, Finset.card_sdiff_of_subset hsub]; simp
  have hle : (A ∪ B).card ≤ p := by
    have := Finset.card_le_card hsub; simpa using this
  rw [hN] at *
  by_cases hk : d.k0 < r
  · have : ¬ r ≤ d.k0 := by omega
    simp only [this, hk, ite_true, ite_false] at *
    omega
  · have : r ≤ d.k0 := by omega
    simp only [this, hk, ite_true, ite_false] at *
    omega

end OrbitDatum

end AutomorphicPeriods.HCMultiplicityOne.GGP
