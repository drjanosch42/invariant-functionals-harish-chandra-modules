module

public import AutomorphicPeriods.HCMultiplicityOne.OGGP.Defs

/-!
# Proposition 8.76 of [MultOne]: the combinatorial induction

Paper label: Proposition 8.76 of [MultOne], inductive claim.

The inductive claim of Proposition 8.76 of [MultOne] (proof cases (A), (B1), (B2) with
`j = 1` and `j ≥ 2`): `⟨φ(p), e_a⟩ ≥ 1` for `a ∈ 𝒫(p)`, and `𝒫(p) = ∅` at the open orbits. Here
`φ(p) = phiRS p` (the cocharacter of Theorem 8.10 of [MultOne]) and `𝒫(p) = Pset p`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.OGGP

open AutomorphicPeriods.HCMultiplicityOne.RS

/-- `phiRS p` is a cocharacter as in Theorem 8.10 of [MultOne] (it is the witness of
`RS.exists_goodPhi`, same induction). -/
theorem goodPhi_phiRS : ∀ {n : ℕ} (p : Rep n), GoodPhi p (phiRS p)
  | _, .pt => goodPhi_pt
  | _, .line α => goodPhi_line α
  | _, .A a pos p' => goodPhi_A a pos p' (phiRS p') (goodPhi_phiRS p')
  | _, .B1 s α σ ε => goodPhi_B1 s α σ ε
  | _, .B2 j ins hins pmid => goodPhi_B2 ins hins pmid (phiRS pmid) (goodPhi_phiRS pmid)

/-- **The inductive claim of Proposition 8.76 of [MultOne]**: `⟨φ(p), e_a⟩ ≥ 1` for every
`a ∈ 𝒫(p)` (`a ↔ f_{a+1}`), for every representative `p` of every size. -/
theorem phiRS_ge_one : ∀ {n : ℕ} (p : Rep n), ∀ a ∈ Pset p, 1 ≤ phiRS p a
  | _, .pt => fun a ha => ha.elim
  | _, .line _ => fun a ha => ha.elim
  | _, @Rep.A m a pos p' => by
    intro c hc
    simp only [Pset] at hc
    rcases hc with hc | ⟨b, hb, rfl⟩
    · cases pos
      · simp at hc
      · simp only [ite_true, Set.mem_singleton_iff] at hc
        subst hc
        simp only [phiRS, Pi.add_apply, psiA, extA_aA, Pi.single_eq_same, ite_true, add_zero]
        omega
    · have := phiRS_ge_one p' b hb
      simp only [phiRS]
      rw [phiA_sA a pos _ _ b]
      exact this
  | _, .B1 s _ σ ε => by
    intro c hc
    obtain ⟨k, hk, _⟩ := hc
    have hc' : (c : ℕ) < rk (2 * s + 3) := c.isLt
    simp only [rk] at hc'
    simp only [phiRS, phiB1]
    omega
  | _, @Rep.B2 m j ins hins pmid => by
    intro c hc
    simp only [Pset] at hc
    rcases hc with ⟨hcj, _⟩ | ⟨b, hb, rfl⟩
    · simp only [phiRS, Pi.add_apply, phiTop, ite_eq_left hcj, extB]
      rw [dite_eq_right (by omega)]
      omega
    · have := phiRS_ge_one pmid b hb
      simp only [phiRS]
      rw [phiB_sB _ _ b]
      exact this

/-- At the open orbits (Theorem 8.6 of [MultOne] (iii): case (B2) with `j = 1` at every
step) `𝒫(p) = ∅`
(Proposition 8.76 of [MultOne], last bullet of the proof). -/
theorem Pset_eq_empty_of_open : ∀ {n : ℕ} (p : Rep n), p.IsOpenType → Pset p = ∅
  | _, .pt, _ => rfl
  | _, .line _, _ => rfl
  | _, .A _ _ _, h => h.elim
  | _, .B1 _ _ _ _, h => h.elim
  | _, @Rep.B2 m j ins hins pmid, h => by
    obtain ⟨hj, hmid⟩ := h
    subst hj
    simp only [Pset, Pset_eq_empty_of_open pmid hmid, Set.image_empty, Set.union_empty]
    ext c
    simp

/-- `𝒫(p) ⊆ J`, `T_C = T_J` (the weights `e_a` of `Z_y` are weights of `T_C`). -/
theorem Pset_subset_TCcoords {n : ℕ} (p : Rep n) : Pset p ⊆ TCcoords p := by
  intro a ha
  rw [← (goodPhi_phiRS p).1]
  have := phiRS_ge_one p a ha
  show phiRS p a ≠ 0
  omega

end AutomorphicPeriods.HCMultiplicityOne.OGGP
