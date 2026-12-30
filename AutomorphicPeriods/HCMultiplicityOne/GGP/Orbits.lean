module

public import Mathlib

/-!
# Combinatorics of the `B_p`-orbits on `Fl(V₁⁺)` and of Condition (LP′)

Paper labels: Corollary 8.30 of [MultOne],
Lemma 8.16 of [MultOne], Theorem 8.32 of [MultOne].

Only the combinatorial content is formalized: the datum `(k₀, ς, 𝖲)` of Theorem `ggporbits`, the order `≺`,
the sets `I₊, I₋`, the cocharacter `φ`, the sets `𝒫_{r,s}`, `𝒩_{r,s}`, and the separation/monotonicity part of
`ggplp`. The geometric parts (orbit classification, weights of `𝔲_𝒞⁺`, `N^{+,*}`, assembly of `φ_st`) are not
formalized.

Encoding. `ς : {0..p} ∖ {k₀} → {0..p-1}` bijective is encoded by `sinv i = ς⁻¹(i)` for `i < p`: an injective
map `{0..p-1} → {0..p}` with `k₀` not in the image (equivalent, by cardinality).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

/-- Datum `(k₀, ς, 𝖲)` of Corollary 8.30 of [MultOne], the triples of paragraph "Parameters" of
Section 8.2 of [MultOne] for `n = p`. `sinv i = ς⁻¹(i)`;
`S ⊆ J = {i : ς⁻¹(i) > k₀}`, an antichain
for `≺`. -/
structure OrbitDatum (p : ℕ) where
  k0 : ℕ
  sinv : ℕ → ℕ
  k0_le : k0 ≤ p
  sinv_le : ∀ i, i < p → sinv i ≤ p
  sinv_ne : ∀ i, i < p → sinv i ≠ k0
  sinv_inj : ∀ i j, i < p → j < p → sinv i = sinv j → i = j
  S : Finset ℕ
  S_sub : ∀ i ∈ S, i < p ∧ k0 < sinv i
  /-- antichain: `i ≺ j` is impossible inside `S`, where `i ≺ j :⇔ i < j ∧ ς⁻¹ i < ς⁻¹ j`. -/
  S_anti : ∀ i ∈ S, ∀ j ∈ S, ¬ (i < j ∧ sinv i < sinv j)

namespace OrbitDatum

variable {p : ℕ} (d : OrbitDatum p)

/-- `i ≺ j :⇔ i < j ∧ ς⁻¹(i) < ς⁻¹(j)`. -/
def prec (i j : ℕ) : Prop := i < j ∧ d.sinv i < d.sinv j

/-- `I_act = {0,…,p-1} ∖ 𝖲`. -/
def Iact : Finset ℕ := Finset.range p \ d.S

/-- `I₊ = {i ∈ I_act : ς⁻¹(i) < k₀ or i ≺ l for some l ∈ 𝖲}`. -/
noncomputable def Iplus : Finset ℕ := by
  classical
  exact d.Iact.filter (fun i => d.sinv i < d.k0 ∨ ∃ l ∈ d.S, d.prec i l)

/-- `I₋ = I_act ∖ I₊`. -/
noncomputable def Iminus : Finset ℕ := d.Iact \ d.Iplus

/-- `pos(i)` within `I₊` (rank from `0` in increasing order). -/
noncomputable def posPlus (i : ℕ) : ℕ := by
  classical
  exact (d.Iplus.filter (· < i)).card

/-- `pos(i)` within `I₋`. -/
noncomputable def posMinus (i : ℕ) : ℕ := by
  classical
  exact (d.Iminus.filter (· < i)).card

/-- The cocharacter `φ` of Lemma 8.16 of [MultOne]: `φ_i = 2^{|I₊|-1-pos i}` on `I₊`,
`-2^{pos i}` on `I₋`, `0` on `𝖲`
(and, by convention, `0` outside `{0,…,p-1}`). -/
noncomputable def phi (i : ℕ) : ℤ := by
  classical
  exact if i ∈ d.Iplus then (2 : ℤ) ^ (d.Iplus.card - 1 - d.posPlus i)
    else if i ∈ d.Iminus then -(2 : ℤ) ^ d.posMinus i else 0

/-! ### Membership and unfolding lemmas -/

theorem mem_Iact {i : ℕ} : i ∈ d.Iact ↔ i < p ∧ i ∉ d.S := by
  simp [Iact]

theorem mem_Iplus {i : ℕ} :
    i ∈ d.Iplus ↔ i ∈ d.Iact ∧ (d.sinv i < d.k0 ∨ ∃ l ∈ d.S, d.prec i l) := by
  simp [Iplus]

theorem mem_Iminus {i : ℕ} : i ∈ d.Iminus ↔ i ∈ d.Iact ∧ i ∉ d.Iplus := by
  simp [Iminus]

theorem posPlus_eq (i : ℕ) : d.posPlus i = (d.Iplus.filter (· < i)).card := by
  simp [posPlus]

theorem posMinus_eq (i : ℕ) : d.posMinus i = (d.Iminus.filter (· < i)).card := by
  simp [posMinus]

theorem phi_of_mem_Iplus {i : ℕ} (h : i ∈ d.Iplus) :
    d.phi i = (2 : ℤ) ^ (d.Iplus.card - 1 - d.posPlus i) := by
  simp [phi, h]

theorem phi_of_mem_Iminus {i : ℕ} (h : i ∈ d.Iminus) :
    d.phi i = -((2 : ℤ) ^ d.posMinus i) := by
  have h' : i ∉ d.Iplus := (mem_Iminus d |>.mp h).2
  simp [phi, h, h']

theorem phi_of_not_mem {i : ℕ} (h : i ∉ d.Iplus) (h' : i ∉ d.Iminus) : d.phi i = 0 := by
  simp [phi, h, h']

/-- Lemma 8.16 of [MultOne] (i)–(iv), as one conjunction.
(i) `I₊` is downward closed in `I_act` for `≺`, and `i ≺ j ⇒ φ_i > φ_j` (`i, j < p`);
(ii) `i ≺ j`, both in `I₊` ⇒ `φ_i ≥ 2 φ_j`; both in `I₋` ⇒ `φ_j ≤ 2 φ_i`;
(iii) `j ∈ I₊`, `ς⁻¹ j > k₀` ⇒ ∃ `l ∈ 𝖲`, `j ≺ l`;
(iv) `i ∈ I₋` ⇒ `ς⁻¹ i > k₀` and no `l ∈ 𝖲` with `i ≺ l`.
Trust: a. -/
theorem ggpphi :
    (∀ i j, d.prec i j → j ∈ d.Iplus → i ∈ d.Iact → i ∈ d.Iplus) ∧
    (∀ i j, i < p → j < p → d.prec i j → d.phi j < d.phi i) ∧
    (∀ i j, i ∈ d.Iplus → j ∈ d.Iplus → d.prec i j → 2 * d.phi j ≤ d.phi i) ∧
    (∀ i j, i ∈ d.Iminus → j ∈ d.Iminus → d.prec i j → d.phi j ≤ 2 * d.phi i) ∧
    (∀ j, j ∈ d.Iplus → d.k0 < d.sinv j → ∃ l ∈ d.S, d.prec j l) ∧
    (∀ i, i ∈ d.Iminus → d.k0 < d.sinv i ∧ ∀ l ∈ d.S, ¬ d.prec i l) := by
  -- the rank (card of the filter below `i`) is strictly increasing in `i` on any finset
  have rank_lt : ∀ {s : Finset ℕ} {i j : ℕ}, i ∈ s → i < j → (s.filter (· < i)).card < (s.filter (· < j)).card := by
    intro s i j hi hij
    have hsub : s.filter (· < i) ⊆ s.filter (· < j) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, lt_trans ha.2 hij⟩
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨i, Finset.mem_filter.mpr ⟨hi, hij⟩, ?_⟩)
    rw [Finset.mem_filter]
    exact fun h => (lt_irrefl i) h.2
  have rank_lt_card : ∀ {s : Finset ℕ} {k : ℕ}, k ∈ s → (s.filter (· < k)).card < s.card := by
    intro s k hk
    have hsub : s.filter (· < k) ⊆ s := fun a ha => (Finset.mem_filter.mp ha).1
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨k, hk, ?_⟩)
    rw [Finset.mem_filter]
    exact fun h => (lt_irrefl k) h.2
  have posPlus_lt : ∀ {i j : ℕ}, i ∈ d.Iplus → i < j → j ∈ d.Iplus → d.posPlus i < d.posPlus j :=
    fun hi hij hj => by rw [posPlus_eq d, posPlus_eq d]; exact rank_lt hi hij
  have posMinus_lt : ∀ {i j : ℕ}, i ∈ d.Iminus → i < j → j ∈ d.Iminus → d.posMinus i < d.posMinus j :=
    fun hi hij hj => by rw [posMinus_eq d, posMinus_eq d]; exact rank_lt hi hij
  have posPlus_lt_card : ∀ {k : ℕ}, k ∈ d.Iplus → d.posPlus k < d.Iplus.card :=
    fun hk => by rw [posPlus_eq d]; exact rank_lt_card hk
  have posMinus_lt_card : ∀ {k : ℕ}, k ∈ d.Iminus → d.posMinus k < d.Iminus.card :=
    fun hk => by rw [posMinus_eq d]; exact rank_lt_card hk
  -- (i), first part: downward closure of `I₊` in `I_act`
  have key1 : ∀ i j, d.prec i j → j ∈ d.Iplus → i ∈ d.Iact → i ∈ d.Iplus := by
    intro i j hprec hj hi
    obtain ⟨hij, hsv⟩ := hprec
    rw [mem_Iplus d]
    refine ⟨hi, ?_⟩
    rcases (mem_Iplus d |>.mp hj).2 with h | ⟨l, hl, hpre⟩
    · exact Or.inl (lt_trans hsv h)
    · obtain ⟨hjl, hsl⟩ := hpre
      exact Or.inr ⟨l, hl, ⟨lt_trans hij hjl, lt_trans hsv hsl⟩⟩
  -- (iv): elements of `I₋` lie above `k₀` and below no element of `𝖲`
  have key6 : ∀ i, i ∈ d.Iminus → d.k0 < d.sinv i ∧ ∀ l ∈ d.S, ¬ d.prec i l := by
    intro i hi
    obtain ⟨hiA, hiP⟩ := (mem_Iminus d).mp hi
    obtain ⟨hip, hiS⟩ := (mem_Iact d).mp hiA
    have hnot : ¬ (d.sinv i < d.k0 ∨ ∃ l ∈ d.S, d.prec i l) :=
      fun h => hiP ((mem_Iplus d).mpr ⟨hiA, h⟩)
    rw [not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hne := d.sinv_ne i hip
    refine ⟨by omega, ?_⟩
    intro l hl hpre
    exact h2 ⟨l, hl, hpre⟩
  -- trichotomy for `k < p`
  have htri : ∀ k, k < p → k ∈ d.Iplus ∨ k ∈ d.Iminus ∨ k ∈ d.S := by
    intro k hkp
    by_cases hkS : k ∈ d.S
    · exact Or.inr (Or.inr hkS)
    · have hkA : k ∈ d.Iact := (mem_Iact d).mpr ⟨hkp, hkS⟩
      by_cases hkP : k ∈ d.Iplus
      · exact Or.inl hkP
      · exact Or.inr (Or.inl ((mem_Iminus d).mpr ⟨hkA, hkP⟩))
  have hphiS : ∀ k, k < p → k ∈ d.S → d.phi k = 0 := by
    intro k hkp hkS
    apply phi_of_not_mem d
    · intro hk
      exact ((mem_Iact d).mp ((mem_Iplus d).mp hk).1).2 hkS
    · intro hk
      exact ((mem_Iact d).mp ((mem_Iminus d).mp hk).1).2 hkS
  -- (i), second part: `φ` strictly decreases along `≺`
  have key2 : ∀ i j, i < p → j < p → d.prec i j → d.phi j < d.phi i := by
    intro i j hip hjp hprec
    have hij := hprec.1
    have hsv := hprec.2
    rcases htri i hip with hiP | hiM | hiS
    · rw [phi_of_mem_Iplus d hiP]
      have h1 : (0:ℤ) < (2:ℤ) ^ (d.Iplus.card - 1 - d.posPlus i) := pow_pos (by norm_num) _
      rcases htri j hjp with hjP | hjM | hjS
      · rw [phi_of_mem_Iplus d hjP]
        refine pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2) ?_
        have h2 := posPlus_lt hiP hij hjP
        have h3 := posPlus_lt_card hjP
        have h4 := posPlus_lt_card hiP
        omega
      · rw [phi_of_mem_Iminus d hjM]
        have h2 : (0:ℤ) < (2:ℤ) ^ d.posMinus j := pow_pos (by norm_num) _
        omega
      · rw [hphiS j hjp hjS]
        exact h1
    · rw [phi_of_mem_Iminus d hiM]
      have h1 : (0:ℤ) < (2:ℤ) ^ d.posMinus i := pow_pos (by norm_num) _
      rcases htri j hjp with hjP | hjM | hjS
      · exact absurd (key1 i j hprec hjP ((mem_Iminus d).mp hiM).1) ((mem_Iminus d).mp hiM).2
      · rw [phi_of_mem_Iminus d hjM]
        have h2 := pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2) (posMinus_lt hiM hij hjM)
        omega
      · exact absurd hprec ((key6 i hiM).2 j hjS)
    · rw [hphiS i hip hiS]
      rcases htri j hjp with hjP | hjM | hjS
      · rcases (mem_Iplus d |>.mp hjP).2 with h | ⟨l, hlS, hpre⟩
        · obtain ⟨_, hki⟩ := d.S_sub i hiS
          omega
        · obtain ⟨hjl, hsl⟩ := hpre
          exact absurd ⟨lt_trans hij hjl, lt_trans hsv hsl⟩ (d.S_anti i hiS l hlS)
      · rw [phi_of_mem_Iminus d hjM]
        have h2 : (0:ℤ) < (2:ℤ) ^ d.posMinus j := pow_pos (by norm_num) _
        omega
      · exact absurd hprec (d.S_anti i hiS j hjS)
  -- (ii), first part
  have key3 : ∀ i j, i ∈ d.Iplus → j ∈ d.Iplus → d.prec i j → 2 * d.phi j ≤ d.phi i := by
    intro i j hi hj hprec
    obtain ⟨hij, _⟩ := hprec
    rw [phi_of_mem_Iplus d hi, phi_of_mem_Iplus d hj]
    have h2 := posPlus_lt hi hij hj
    have h3 := posPlus_lt_card hj
    have h4 := posPlus_lt_card hi
    have hpow : (2:ℤ) * (2:ℤ) ^ (d.Iplus.card - 1 - d.posPlus j)
        = (2:ℤ) ^ (d.Iplus.card - 1 - d.posPlus j + 1) := by
      rw [pow_succ]; ring
    rw [hpow]
    refine pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) ?_
    omega
  -- (ii), second part
  have key4 : ∀ i j, i ∈ d.Iminus → j ∈ d.Iminus → d.prec i j → d.phi j ≤ 2 * d.phi i := by
    intro i j hi hj hprec
    obtain ⟨hij, _⟩ := hprec
    rw [phi_of_mem_Iminus d hi, phi_of_mem_Iminus d hj]
    have h2 := posMinus_lt hi hij hj
    have hpow : (2:ℤ) * (-((2:ℤ) ^ d.posMinus i)) = -((2:ℤ) ^ (d.posMinus i + 1)) := by
      rw [pow_succ]; ring
    rw [hpow]
    have h3 := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (by omega : d.posMinus i + 1 ≤ d.posMinus j)
    omega
  -- (iii)
  have key5 : ∀ j, j ∈ d.Iplus → d.k0 < d.sinv j → ∃ l ∈ d.S, d.prec j l := by
    intro j hj hk
    rcases (mem_Iplus d |>.mp hj).2 with h | h'
    · omega
    · exact h'
  exact ⟨key1, key2, key3, key4, key5, key6⟩

/-- `𝒫_{r,s} = {i ≥ s : ς⁻¹(i) ≥ r}` (within `i < p`). -/
def Pset (r s : ℕ) : Finset ℕ := (Finset.range p).filter (fun i => s ≤ i ∧ r ≤ d.sinv i)

/-- `𝒩_{r,s} = {i < s : ς⁻¹(i) < r}`. -/
def Nset (r s : ℕ) : Finset ℕ := (Finset.range p).filter (fun i => i < s ∧ d.sinv i < r)

/-- `ι_r = 1 ⇔ r ≤ k₀`. -/
def iota (r : ℕ) : Prop := r ≤ d.k0

/-- Values entering `lb(r,s) = max(φ(𝒫_{r,s}) ∪ {0 if ι_r = 1})`, as a finite set of integers
(`max ∅ = -∞` is the empty case). -/
noncomputable def lbSet (r s : ℕ) : Finset ℤ := by
  classical
  exact (d.Pset r s).image d.phi ∪ (if d.iota r then {0} else ∅)

/-- Values entering `ub(r,s) = min(φ(𝒩_{r,s}) ∪ {0 if r > k₀ and 𝖲 ∩ 𝒫_{r,s} = ∅})`
(`min ∅ = +∞` is the empty case). -/
noncomputable def ubSet (r s : ℕ) : Finset ℤ := by
  classical
  exact (d.Nset r s).image d.phi ∪ (if d.k0 < r ∧ d.S ∩ d.Pset r s = ∅ then {0} else ∅)

/-! ### Membership lemmas for `𝒫`, `𝒩`, `lbSet`, `ubSet` -/

theorem mem_Pset {r s i : ℕ} : i ∈ d.Pset r s ↔ i < p ∧ s ≤ i ∧ r ≤ d.sinv i := by
  simp [Pset]

theorem mem_Nset {r s i : ℕ} : i ∈ d.Nset r s ↔ i < p ∧ i < s ∧ d.sinv i < r := by
  simp [Nset]

theorem mem_lbSet {r s : ℕ} {x : ℤ} :
    x ∈ d.lbSet r s ↔ (∃ j ∈ d.Pset r s, d.phi j = x) ∨ (r ≤ d.k0 ∧ x = 0) := by
  have key : x ∈ d.lbSet r s ↔ (∃ j ∈ d.Pset r s, d.phi j = x) ∨ (d.iota r ∧ x = 0) := by
    simp only [lbSet, Finset.mem_union, Finset.mem_image]
    by_cases h : d.iota r
    · rw [ite_eq_left h, Finset.mem_singleton]
      simp only [h, true_and]
    · rw [ite_eq_right h]
      simp only [Finset.notMem_empty, or_false, h, false_and]
  simpa only [iota] using key

theorem mem_ubSet {r s : ℕ} {y : ℤ} :
    y ∈ d.ubSet r s ↔
      (∃ i ∈ d.Nset r s, d.phi i = y) ∨ ((d.k0 < r ∧ d.S ∩ d.Pset r s = ∅) ∧ y = 0) := by
  simp only [ubSet, Finset.mem_union, Finset.mem_image]
  by_cases h : d.k0 < r ∧ d.S ∩ d.Pset r s = ∅
  · obtain ⟨hA, hB⟩ := h
    rw [ite_eq_left ⟨hA, hB⟩, Finset.mem_singleton]
    simp only [hA, hB, true_and]
  · rw [ite_eq_right h]
    simp only [Finset.notMem_empty, or_false, h, false_and]

/-- Separation `lb(r,s) < ub(r,s)` (extended sense; empty sides are `∓∞`),
Theorem 8.32 of [MultOne]. -/
theorem ggplp_separation (r s : ℕ) : ∀ x ∈ d.lbSet r s, ∀ y ∈ d.ubSet r s, x < y := by
  intro x hx y hy
  rw [mem_lbSet d] at hx
  rw [mem_ubSet d] at hy
  rcases hx with ⟨j, hjP, rfl⟩ | ⟨hrk, rfl⟩
  · rcases hy with ⟨i, hiN, rfl⟩ | ⟨⟨hk0, hSP⟩, rfl⟩
    · -- (a) `x = φ j`, `y = φ i` with `j ∈ 𝒫`, `i ∈ 𝒩`: `i ≺ j`
      obtain ⟨hjp, hsj, hrj⟩ := (mem_Pset d).mp hjP
      obtain ⟨hip, his, hri⟩ := (mem_Nset d).mp hiN
      exact (ggpphi d).2.1 i j hip hjp ⟨lt_of_lt_of_le his hsj, lt_of_lt_of_le hri hrj⟩
    · -- (c) `x = φ j` with `j ∈ 𝒫`, `y = 0` from `k₀ < r`, `𝖲 ∩ 𝒫 = ∅`: `j ∈ I₋`
      obtain ⟨hjp, hsj, hrj⟩ := (mem_Pset d).mp hjP
      have hjS : j ∉ d.S := by
        intro hjS
        have hmem : j ∈ d.S ∩ d.Pset r s := Finset.mem_inter.mpr ⟨hjS, hjP⟩
        rw [hSP] at hmem
        exact Finset.notMem_empty j hmem
      have hjA : j ∈ d.Iact := (mem_Iact d).mpr ⟨hjp, hjS⟩
      have hjP' : j ∉ d.Iplus := by
        intro hjpl
        obtain ⟨l, hlS, hpre⟩ := (ggpphi d).2.2.2.2.1 j hjpl (lt_of_lt_of_le hk0 hrj)
        obtain ⟨hjl, hsl⟩ := hpre
        obtain ⟨hlp, _⟩ := d.S_sub l hlS
        have hlP : l ∈ d.Pset r s :=
          (mem_Pset d).mpr ⟨hlp, le_trans hsj (le_of_lt hjl), le_trans hrj (le_of_lt hsl)⟩
        have hmem : l ∈ d.S ∩ d.Pset r s := Finset.mem_inter.mpr ⟨hlS, hlP⟩
        rw [hSP] at hmem
        exact Finset.notMem_empty l hmem
      have hjM : j ∈ d.Iminus := (mem_Iminus d).mpr ⟨hjA, hjP'⟩
      rw [phi_of_mem_Iminus d hjM]
      have h2 : (0:ℤ) < (2:ℤ) ^ d.posMinus j := pow_pos (by norm_num) _
      omega
  · rcases hy with ⟨i, hiN, rfl⟩ | ⟨⟨hk0, hSP⟩, rfl⟩
    · -- (b) `x = 0` from `r ≤ k₀`, `y = φ i` with `i ∈ 𝒩`: `i ∈ I₊`, `φ i > 0`
      obtain ⟨hip, his, hri⟩ := (mem_Nset d).mp hiN
      have hiS : i ∉ d.S := by
        intro hiS
        obtain ⟨_, hki⟩ := d.S_sub i hiS
        omega
      have hiA : i ∈ d.Iact := (mem_Iact d).mpr ⟨hip, hiS⟩
      have hiP : i ∈ d.Iplus := (mem_Iplus d).mpr ⟨hiA, Or.inl (lt_of_lt_of_le hri hrk)⟩
      rw [phi_of_mem_Iplus d hiP]
      exact pow_pos (by norm_num) _
    · -- (d) `x = 0 = y` would need `r ≤ k₀` and `k₀ < r`
      omega

/-- Monotonicity (Theorem 8.32 of [MultOne]) for `r ≤ r'`, `s ≤ s'`: `lb(r',s') ≤ lb(r,s)` and
`ub(r',s') ≤ ub(r,s)`,
stated elementwise. -/
theorem ggplp_monotone {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s') :
    (∀ x ∈ d.lbSet r' s', ∃ x' ∈ d.lbSet r s, x ≤ x') ∧
    (∀ y ∈ d.ubSet r s, ∃ y' ∈ d.ubSet r' s', y' ≤ y) := by
  constructor
  · intro x hx
    rw [mem_lbSet d] at hx
    refine ⟨x, ?_, le_refl x⟩
    rw [mem_lbSet d]
    rcases hx with ⟨j, hj, rfl⟩ | ⟨h0, rfl⟩
    · left
      refine ⟨j, ?_, rfl⟩
      rw [mem_Pset d] at hj ⊢
      obtain ⟨h1, h2, h3⟩ := hj
      exact ⟨h1, le_trans hs h2, le_trans hr h3⟩
    · right
      exact ⟨le_trans hr h0, rfl⟩
  · intro y hy
    rw [mem_ubSet d] at hy
    refine ⟨y, ?_, le_refl y⟩
    rw [mem_ubSet d]
    rcases hy with ⟨i, hi, rfl⟩ | ⟨⟨hk, hSP⟩, rfl⟩
    · left
      refine ⟨i, ?_, rfl⟩
      rw [mem_Nset d] at hi ⊢
      obtain ⟨h1, h2, h3⟩ := hi
      exact ⟨h1, lt_of_lt_of_le h2 hs, lt_of_lt_of_le h3 hr⟩
    · right
      refine ⟨⟨lt_of_lt_of_le hk hr, ?_⟩, rfl⟩
      have hsub : d.S ∩ d.Pset r' s' ⊆ d.S ∩ d.Pset r s := by
        intro l hl
        rw [Finset.mem_inter] at hl ⊢
        refine ⟨hl.1, ?_⟩
        rw [mem_Pset d] at hl ⊢
        obtain ⟨h1, h2, h3⟩ := hl.2
        exact ⟨h1, le_trans hs h2, le_trans hr h3⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      have hl' := hsub hl
      rw [hSP] at hl'
      exact Finset.notMem_empty l hl'

end OrbitDatum

end AutomorphicPeriods.HCMultiplicityOne.GGP

