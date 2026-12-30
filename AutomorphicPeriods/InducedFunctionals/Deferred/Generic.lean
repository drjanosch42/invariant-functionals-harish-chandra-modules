module

public import AutomorphicPeriods.InducedFunctionals.Datum
public import AutomorphicPeriods.InducedFunctionals.Route2.Cosets

/-!
# Results of [IndFunct] used as inputs of Corollary C: `η_s` and multiplicity one off `E`

Trust-(d) inputs of Corollary 6.7 of [IndFunct] and Corollary 6.8 of [IndFunct]: results
proved in [IndFunct], not yet formalized, each a `Prop` structure carried as a named explicit binder
(conventions §4 (d)). The families `Λ_s`, `η_s` are data (`Route2.JacquetFamily`,
`Route2.EtaFamily`). Tracking ids refer to `DEFERRED.md`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Deferred

open Datum Route2 Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ιh ιL : Type*}

/-- `η_s ∈ Hom_{𝔥,L}(V, ψ_s)` for every `s`, for the full group `L` and the character `ε` of `Λ_s`
(paragraph "Polynomiality" of Section 6.6 of [IndFunct]: "by construction").
Trust: d. Proof: Proposition 2.13 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Proposition 2.13 of [IndFunct] [d], sources: Knapp–Vogan 1995 (proof of Prop. 6.35,
(6.43), (6.44), p. 417; Theorem 6.55 (b)) [c] | Knapp–Vogan 1995,
proof of Prop. 6.35 [c].
Row value (`DEFERRED.md`): d/c. Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`corC_hypC`, `corCbottom`; bound at `corC`. Tracking: T-InducedFunctionals-03. -/
structure EtaEquivariant (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V) (dψ : ℂ → ιh → ℂ)
    (ε : ιL → ℂ) (η : ℂ → Module.Dual ℂ V) : Prop where
  mem : ∀ s, η s ∈ homHL ρh (dψ s) ρL ε

/-- Lemma 2.29 of [IndFunct], first assertion: `s ↦ η_s(v)` is a polynomial for every `v`.
Trust: d. Proof: Lemma 2.29 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Proposition 2.13 of [IndFunct] [d], sources: Knapp–Vogan 1995 (proof of Prop. 6.35,
(6.43), (6.44), p. 417; Theorem 6.55 (b)) [c] |
Proposition 2.16 of [IndFunct] [d], sources: Knapp–Vogan 1995 ((3.29),
p. 193; (3.31)) [c] |
(18) of [IndFunct] [d], sources: - | Knapp–Vogan 1995, proof of Prop. 6.35 [c].
Row value (`DEFERRED.md`): d/c. Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use: free at
`corC_hypC` (only `η 0` occurs), `corC`, `corCbottom` (positions). Tracking:
T-InducedFunctionals-04. -/
structure EtaFamilyPolynomial (η : ℂ → Module.Dual ℂ V) : Prop where
  poly : ∀ v : V, ∃ p : ℂ[X], ∀ s, η s v = p.eval s

/-- Corollary 6.3 of [IndFunct] (ii), used as `dim Hom_{𝔥,L}(V, ψ_s) ≤ 1` for `s ∉ E`, with `E`
the exceptional set of Theorem 6.1 of [IndFunct]: a finite union of cosets
`{s : q_i s + b_i ∈ ℤ}`, `q_i ≠ 0`.
Trust: d. Proof: Corollary 6.3 of [IndFunct], Theorem 6.1 of [IndFunct]. Rests on: no
`lean_decl` constant. Untracked: Theorem 6.1 of [IndFunct] [d] (its proof
uses the standard facts of Section 6.2 of [IndFunct]),
sources: Borel et al. 1987 (VI, Theorems 7.11, 7.13) [c]; Hayashi–Januszewski (preprint) (Theorem
3.7.21(3), Corollary 3.7.22, Lemma 3.7.10; Lemma 3.7.32(1)) [c]; Hotta–Takeuchi–Tanisaki 2008 (proof
of Theorem 3.2.3, p. 85; Proposition 1.4.3, p. 25; Proposition 1.7.1(i), p. 54) [c]; Kashiwara 1989
(4.2–4.6, pp. 81–83; 4.16, pp. 87–88; Theorem 4.8.1, p. 84; Theorem 4.9.2, p. 84, Proposition
4.15.1, p. 87) [c]; Mumford–Fogarty–Kirwan 1994 (Theorem 1.1, p. 27, Amplification 1.3, p. 30) [c] |
Lemma 6.2 of [IndFunct] [d] (its proof uses the standard facts of
Section 6.2 of [IndFunct]), sources: Mumford–Fogarty–Kirwan 1994
(Theorem 1.1, p. 27, Amplification 1.3, p. 30) [c]; Rinehart 1963 (Theorem 3.1, p. 198) [c] | (Orb),
(Tr_ν), (Re), (Op) for the Rankin–Selberg datum: Lemma 6.5 of [IndFunct] [d], sources: - |
Lemma 6.6 of [IndFunct] [d], sources: - | (18) of [IndFunct] [d], sources: - |
Corollary 3.10 of [IndFunct] [d], sources: Vogan–Zuckerman 1984 (Theorem 5.6, Proposition 6.3 (c)) [c] |
Theorem 3.4 of [IndFunct] [d] (through Corollary 3.10 of [IndFunct]), sources:
Hotta–Takeuchi–Tanisaki 2008 ((9.4.9); (11.1.4); Theorem 1.6.1; Theorem 1.4.10; (11.1.7), Remark
11.1.1; Definition 1.3.3, Lemma 1.3.4; Example 1.3.5, (1.3.2); Theorem 1.6.1 and its proof) [c];
Hartshorne 1977 (III, Remark 7.15) [c]; Jantzen 2003 (II.2.6, II.4.6, II.5.6; II.4.4 and the remark
following its proof) [c]; Lazarsfeld 2004 (Theorem 4.2.1) [c] (as in T-InducedFunctionals-17) |
(St1)–(St8) (Section 6.2 of [IndFunct]): Hotta–Takeuchi–Tanisaki 2008 (proof of Theorem
3.2.3, p. 85; Proposition 1.4.3, p. 25; Proposition 1.7.1(i), p. 54) [c]; Kashiwara 1989 (4.2–4.6,
pp. 81–83; 4.16, pp. 87–88; Theorem 4.8.1, p. 84; Theorem 4.9.2, p. 84, Proposition 4.15.1, p. 87)
[c]; Borel et al. 1987 (VI, Theorems 7.11, 7.13) [c]; Mumford–Fogarty–Kirwan 1994 (Theorem 1.1, p.
27, Amplification 1.3, p. 30) [c]; Rinehart 1963 (Theorem 3.1, p. 198) [c].
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-35: (Orb), (Tr_ν),
(Re), (Op), `H_{ℂ,x₀} = {1}` dropped). Q2 (`omitted hypothesis`, D-InducedFunctionals-13), per use:
free at `corC_hypC`, `corCbottom`, `isClosed_dense_of_multOneOffE`; bound at `corC`. Tracking:
T-InducedFunctionals-05. -/
structure MultOneOffE (ρh : ιh → Module.End ℂ V) (ρL : ιL → Module.End ℂ V) (dψ : ℂ → ιh → ℂ)
    (ε : ιL → ℂ) (E : Set ℂ) : Prop where
  /-- `E` is a finite union of cosets of the groups `(c m_y)⁻¹ℤ` -/
  cosets : ∃ (n : ℕ) (q b : Fin n → ℂ), (∀ i, q i ≠ 0) ∧ E = cosetUnion q b
  /-- `dim Hom_{𝔥,L}(V, ψ_s) ≤ 1` for `s ∉ E` -/
  rank_le_one : ∀ s ∉ E, Module.rank ℂ (homHL ρh (dψ s) ρL ε) ≤ 1

/-- Lemma 2.29 of [IndFunct], second assertion: the restriction of `η_s` to the bottom
layer `B` does not depend on `s`.
Trust: d. Proof: Lemma 2.29 of [IndFunct]. Rests on: no `lean_decl` constant.
Untracked: Proposition 2.13 of [IndFunct] [d], sources: Knapp–Vogan 1995 (proof of Prop. 6.35,
(6.43), (6.44), p. 417; Theorem 6.55 (b)) [c] |
Proposition 2.16 of [IndFunct] [d], sources: Knapp–Vogan 1995 ((3.29),
p. 193; (3.31)) [c] |
(18) of [IndFunct] [d], sources: - | Knapp–Vogan 1995, proof of Prop. 6.35 [c].
Row value (`DEFERRED.md`): d/c.
Tracking: T-InducedFunctionals-06. -/
structure EtaBottomConstant (η : ℂ → Module.Dual ℂ V) (B : Submodule ℂ V) : Prop where
  restrict_eq : ∀ s, ∀ b ∈ B, η s b = η 0 b

/-- `η_0|_B = η_{𝔩,0} ≠ 0`: Theorem 5.7 of [IndFunct] in the case `Hom_L(B, ε) ≠ 0`. The printed
hypothesis `Hom_L(B, ε) ≠ 0` of Corollary 6.8 of [IndFunct] is replaced by this consequence
(D-InducedFunctionals-03).
Trust: d. Proof: Theorem 5.7 of [IndFunct], Theorem 5.5 of [IndFunct]. Rests on: `TheoremN.theoremN_ii`
(formalized; Sun 2019, Lemma 3.6 is `TheoremN.lemmaP`, Knapp–Vogan Prop. 4.173 is
`Hyp.BorelBottWeilLine`, both carried by it), `Deferred.LCK`. Untracked: Lemma 4.2 of [IndFunct] [d],
sources: - (through Lemma 6.5 of [IndFunct] [d], sources: -;
(18) of [IndFunct] [d], sources: -) | Lemma 2.28 of [IndFunct] [d],
sources: Knapp–Vogan 1995 (Proposition 4.173; p. 183; Theorem 3.5 (b), (c); Theorem 3.1; Theorem 3.5
(a); Chapter I, Definitions 1.94, 1.115 and Lemma 1.113) [c] |
(18) of [IndFunct] [d], sources: - | Section 2.9.2 of [IndFunct] [d], sources:
Knapp–Vogan 1995 (Chapter I, Definitions 1.94, 1.115 and Lemma 1.113; p. 183; Theorem 3.5 (b), (c);
Theorem 3.1; Theorem 3.5 (a); Proposition 4.173) [c]; Vogan–Zuckerman 1984 (Theorem 5.6 (b), p. 75)
[c].
Row value (`DEFERRED.md`): d/c* (open `omitted hypothesis` D-InducedFunctionals-03: the case
hypothesis `Hom_L(B, ε) ≠ 0` dropped; D-InducedFunctionals-12: the standing (Coh1)–(Coh6) dropped).
Tracking: T-InducedFunctionals-07. -/
structure EtaBottomNonzero (η : ℂ → Module.Dual ℂ V) (B : Submodule ℂ V) : Prop where
  exists_ne_zero : ∃ b ∈ B, η 0 b ≠ 0

end AutomorphicPeriods.InducedFunctionals.Deferred
