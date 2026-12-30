module

public import AutomorphicPeriods.HCMultiplicityOne.RS.LPCaseB2

/-!
# Theorem 8.10 of [MultOne]

Paper label: Theorem 8.10 of [MultOne].

Induction on the representatives: base cases `n = 0, 1` (`LPCases`), case (A)
(`LPGoodA`), (B1) (`LPCases`), (B2) including `j_tex = 1` (Lemma 8.9 of [MultOne], `LPCaseB2`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

/-- The conclusion of Theorem 8.10 of [MultOne] for every representative (support form of
`φ ∈ X_*(T_C)`). -/
theorem exists_goodPhi : ∀ {n : ℕ} (p : Rep n), ∃ φ, GoodPhi p φ
  | _, .pt => ⟨0, goodPhi_pt⟩
  | _, .line α => ⟨0, goodPhi_line α⟩
  | _, .A a pos p' => by
    obtain ⟨φ', h⟩ := exists_goodPhi p'
    exact ⟨_, goodPhi_A a pos p' φ' h⟩
  | _, .B1 s α σ ε => ⟨_, goodPhi_B1 s α σ ε⟩
  | _, .B2 j ins hins pmid => by
    obtain ⟨φ', h⟩ := exists_goodPhi pmid
    exact ⟨_, goodPhi_B2 ins hins pmid φ' h⟩

-- binder kept: printed hypothesis
set_option linter.unusedVariables false in
/-- **Theorem 8.10 of [MultOne]**, for `n ≥ 1` and every representative `p`
of Theorem 8.6 of [MultOne]:
* (i) if the orbit is open (`dim T_C = 0`, Theorem 8.6 of [MultOne] (iii)), then `Z(p) = 0`;
* (ii) otherwise there is `φ ∈ X_*(T_C)` whose non-zero coordinates in the basis `(e_a^∨)` are a
  signed permutation of `1, …, dim T_C`, with `⟨φ,β⟩ ≥ 1` on the `T_C`-weights of `N^*(p)`, `Z(p)`
  and `⟨φ,β⟩ ≥ 0` on those of `R(p)`, `𝔲_C(p)`.
Here `φ ∈ X_*(T_C)` is expressed as "`φ(z)` stabilizes the flag of `p` for all `z`", and
`dim T_C = #TCcoords p`. "Open" is encoded as `TCcoords p = ∅` and `X_*(T_C)`, `dim T_C` through
Theorem 8.6 of [MultOne] (i), (iii) (data-encoding gap D-HCMultiplicityOne-44).
Trust: d* ("open" as `TCcoords p = ∅` rests on the geometric part of Theorem 8.6 of [MultOne] (iii), an omitted
part (D-HCMultiplicityOne-47), recorded as an untracked [d] entry of the row; open gap D-HCMultiplicityOne-44). -/
theorem rslp {n : ℕ} (hn : 1 ≤ n) (p : Rep n) :
    (TCcoords p = ∅ → ∀ X ∈ Zsp p, X = 0) ∧
    (TCcoords p ≠ ∅ → ∃ φ : Fin (rk n) → ℤ,
      (∀ z : ℂˣ, Stabilizes p (cochar n φ z)) ∧
      {a | φ a ≠ 0} = TCcoords p ∧
      Set.BijOn (fun a => (φ a).natAbs) (TCcoords p) (Set.Icc 1 (Nat.card (TCcoords p))) ∧
      PairsGE φ (Nstar p) 1 ∧ PairsGE φ (Zsp p) 1 ∧
      PairsGE φ (Rsp p) 0 ∧ PairsGE φ (uC p) 0) := by
  obtain ⟨φ, h⟩ := exists_goodPhi p
  refine ⟨fun hT X hX => ?_, fun _ => ⟨φ, h.stab, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2⟩⟩
  have hφ : φ = 0 := by
    funext a
    by_contra hne
    have : a ∈ {a | φ a ≠ 0} := hne
    rw [h.1, hT] at this
    exact this
  ext x y
  by_contra hne
  have := h.2.2.2.1 X hX x y hne
  rw [hφ] at this
  simp [pair] at this

end AutomorphicPeriods.HCMultiplicityOne.RS
