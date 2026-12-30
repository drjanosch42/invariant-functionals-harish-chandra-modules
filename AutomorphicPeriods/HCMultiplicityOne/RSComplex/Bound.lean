module

public import AutomorphicPeriods.HCMultiplicityOne.RSComplex.Vectors
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Lemma 5.13 of [MultOne] for an arbitrary line bundle, and the
bound
`⟨φ′, ν_𝒞⟩ ≤ -dim T_𝒞` (Proposition 8.27 of [MultOne] (ii))

Paper labels: Lemma 5.13 of [MultOne] (generalized to a `G₀`-equivariant line bundle `𝓜`
with a `T_𝒞`-equivariant trivialization on the slice `Σ`; paragraph "Twists" for `𝓛 ⊗ ε′⁻¹`),
Proposition 8.27 of [MultOne], (i) and (ii); Lemma 5.12 of [MultOne] and the paragraph after
it (`ν_𝒞`, (M⁺) as `⟨φ, ν_𝒞⟩ ≤ -1`).

What is proved here, and what is a hypothesis. The geometric inputs, kept as
explicit hypotheses of the theorems, are (1) the existence of
a non-zero `T_𝒞`-semi-invariant polynomial `f` on the slice of the weight `-wt 𝓜_y` (the restriction of a non-zero
`G₀`-invariant section, `Γ(𝒳, 𝓜)^{G₀} ≠ 0`), (2) the identifications `N ≅ T𝒳`, `Z_y ≅ N_𝒞^*`, `R_y ≅ Lie S_𝒞` used to
express `ν_𝒞` through `wt det 𝔲_𝒞` and `wt det N_𝒞^*` (the definition `nuC`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RSComplex

open AutomorphicPeriods.HCMultiplicityOne.GGP

/-! ### Lemma 5.13 of [MultOne] (generalized) -/

section Lemma513

variable {ι K M : Type*} [Field K] [AddCommGroup M]

/-- **Lemma 5.13 of [MultOne], generalized, weight inequality.** Let `tw : ι → M` be
the weights of the coordinates
`t_l` of the slice `Σ` (the weights of `N_𝒞^*`), `φ` positive on them ((a)), and `m = wt 𝓜_y` the fibre weight of a
`G₀`-equivariant line bundle `𝓜` with a `T_𝒞`-equivariant trivialization on `Σ`. If the restriction `f` to `Σ` of a
non-zero invariant section is a non-zero polynomial, weighted homogeneous of weight `-m` (invariance under `T_𝒞`),
then `⟨φ, m⟩ ≤ 0`: a monomial `t^α` of `f` has weight `-m` and `⟨φ, wt t^α⟩ ≥ 0` by (a).
Source: Lemma 5.13 of [MultOne]. The passage from the printed hypothesis to `hf`, `h0` uses
Lemma 5.4 of [MultOne] (iii), an untracked [d] entry of the row. Trust: d* (open gap D-HCMultiplicityOne-40). -/
theorem lpmonotone_poly (tw : ι → M) (φ : M →+ ℤ) (ha : ∀ l, 0 < φ (tw l)) (m : M)
    {f : MvPolynomial ι K} (hf : MvPolynomial.IsWeightedHomogeneous tw f (-m)) (h0 : f ≠ 0) : φ m ≤ 0 := by
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hw := hf hα
  have e : φ (-m) = α.sum (fun l c => (c : ℤ) * φ (tw l)) := by
    rw [← hw, Finsupp.weight_apply, map_finsuppSum]
    simp [map_nsmul]
  have hnn : 0 ≤ α.sum (fun l c => (c : ℤ) * φ (tw l)) :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (Nat.cast_nonneg _) (ha l).le)
  rw [map_neg] at e
  linarith

/-- The twisted bundle `𝓜 ⊗ ε′⁻¹` has the fibre weight `m - ε′|_{T_𝒞}` (paragraph "Twists"): the lemma gives
`⟨φ, m⟩ ≤ ⟨φ, ε′|_{T_𝒞}⟩`.
Source: Lemma 5.13 of [MultOne]. -/
theorem lpmonotone_poly_twist (tw : ι → M) (φ : M →+ ℤ) (ha : ∀ l, 0 < φ (tw l)) (m ε : M)
    {f : MvPolynomial ι K} (hf : MvPolynomial.IsWeightedHomogeneous tw f (-(m - ε))) (h0 : f ≠ 0) :
    φ m ≤ φ ε := by
  have := lpmonotone_poly tw φ ha (m - ε) hf h0
  rw [map_sub] at this
  linarith

end Lemma513

/-! ### The weights of `N_𝒞^*` and `𝔲_𝒞`, and the bound -/

section RS

variable {p : ℕ} (d : OrbitDatum p) (K : Type*) [Field K]

/-- All weights that occur: `w a - w b`. -/
noncomputable def allW : Finset (Wt p) :=
  (Finset.univ : Finset (Option (Fin p) × Option (Fin p))).image (fun ab => wpos d ab.1 - wpos d ab.2)

theorem multN_eq_zero_of_not_mem {β : Wt p} (h : β ∉ allW d) : multN d K β = 0 := by
  unfold multN
  have : Nstar d K ⊓ Wsp d K β = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have : ∃ a b, x a b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (funext fun a => funext fun b => hcon a b)
    obtain ⟨a, b, hab⟩ := this
    apply h
    rw [← hx.2 a b hab]
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
  rw [this]; simp

theorem multU_eq_zero_of_not_mem {β : Wt p} (h : β ∉ allW d) : multU d K β = 0 := by
  have := multU_le_multN d K β
  rw [multN_eq_zero_of_not_mem d K h] at this
  omega

/-- `wt det N_𝒞^*`: the sum of the weights of `N^{+,*}_𝒞` with multiplicity. -/
noncomputable def wtDetN : Wt p := ∑ β ∈ allW d, multN d K β • β

/-- `wt det 𝔲_𝒞`. -/
noncomputable def wtDetU : Wt p := ∑ β ∈ allW d, multU d K β • β

/-- `ν_𝒞 = wt 𝓜_y + wt det 𝔲_𝒞 - wt det N_𝒞^*`, the formula of the proof of
Proposition 8.27 of [MultOne] (ii), obtained
from `ν_𝒞 = wt 𝓛′_y - wt det N_𝒞^* - wt det Z_y` by `Z_y ≅ N_𝒞^*`, `N ≅ T𝒳`, `T_y𝒳 ≅ 𝔤₀/Lie S_𝒞 ⊕ N_{𝒞,y}`, `det Ad`
trivial, so that `wt det N_y = - wt det 𝔲_𝒞 - wt det N_𝒞^*`, `𝓛′ = 𝓛 ⊗ det N⁻¹`. `L` is the fibre weight of
`𝓛 ⊗ ε′⁻¹` at `y`.
Source: Lemma 5.12 of [MultOne] (proof of (ii))`. -/
noncomputable def nuC (L : Wt p) : Wt p := L + wtDetU d K - wtDetN d K

/-- The dimension of `T_𝒞 = T_𝒞⁺ ≅ (ℂ^×)^{I_act}`. -/
def dimT : ℕ := d.Iact.card

/-- The orbit is not open: `|𝖲| < p` (an orbit is open iff `|𝖲| = p`,
Corollary 8.30 of [MultOne]). -/
def NonOpen : Prop := d.S.card < p

theorem card_Iact : d.Iact.card = p - d.S.card := by
  unfold OrbitDatum.Iact
  rw [Finset.card_sdiff_of_subset]
  · simp
  · intro i hi; exact Finset.mem_range.mpr (d.S_sub i hi).1

/-- `dim T_𝒞 ≥ 1` at a non-open orbit (Proposition 8.27 of [MultOne] (i)): `T_𝒞 = 1` forces
`|𝖲| = p`. -/
theorem one_le_dimT (h : NonOpen d) : 1 ≤ dimT d := by
  unfold dimT NonOpen at *
  rw [card_Iact]; omega

/-- If the orbit is not non-open, then `|𝖲| = p` and the datum is that of the open orbit
(`GGP.OrbitDatum.open_datum`). -/
theorem open_of_not_nonOpen (h : ¬ NonOpen d) :
    d.S = Finset.range p ∧ d.k0 = 0 ∧ ∀ i, i < p → d.sinv i = p - i := by
  apply OrbitDatum.open_datum
  have : d.S.card ≤ p := by
    calc d.S.card ≤ (Finset.range p).card := Finset.card_le_card (fun i hi => Finset.mem_range.mpr (d.S_sub i hi).1)
      _ = p := by simp
  unfold NonOpen at h; omega

theorem map_wtDet (φ : Wt p →+ ℤ) (m : Wt p → ℕ) :
    φ (∑ β ∈ allW d, m β • β) = ∑ β ∈ allW d, (m β : ℤ) * φ β := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [map_nsmul, nsmul_eq_mul]

/-- The dimension inequality `dim T_𝒞 + dim 𝔲_𝒞 ≤ dim N_𝒞^*` (the paper has equality, `dim N_𝒞^* = codim 𝒞 =
dim S_𝒞 = dim T_𝒞 + dim U_𝒞`, `dim 𝒳 = n² = dim G₀`; only `≤` is needed), as an inequality of weight
multiplicities. It is proved below (`dimCount`) from the explicit vectors of `Vectors.lean`. -/
def DimCount : Prop :=
  dimT d + ∑ β ∈ allW d, multU d K β ≤ ∑ β ∈ allW d, multN d K β

/-- **The dimension inequality**, Proposition 8.27 of [MultOne] (ii):
`dim T_𝒞 + Σ mult_𝔲 ≤ Σ mult_{N^{+,*}}`. For each
`i ∈ I_act` the weight `β_i = ±e_i` has `mult_𝔲(β_i) + 1 ≤ mult_{N^{+,*}}(β_i)` (`succ_le_betaOf`), the `β_i` are
pairwise distinct (`betaOf_injOn`), and `mult_𝔲 ≤ mult_{N^{+,*}}` everywhere. No hypothesis.
Source: Proposition 8.27 of [MultOne] (ii). -/
theorem dimCount : DimCount d K := by
  classical
  unfold DimCount dimT
  set T : Finset (Wt p) := (Finset.univ.filter (fun i : Fin p => (i : ℕ) ∈ d.Iact)).image (betaOf d) with hT
  have hTsub : T ⊆ allW d := by
    intro β hβ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hβ
    have hi' : (i : ℕ) ∈ d.Iact := (Finset.mem_filter.mp hi).2
    by_contra hnot
    have := succ_le_betaOf d K hi'
    rw [multN_eq_zero_of_not_mem d K hnot] at this
    omega
  have hcard : T.card = d.Iact.card := by
    rw [hT, Finset.card_image_of_injOn]
    · apply Finset.card_bij (fun (i : Fin p) _ => (i : ℕ))
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i _ j _ h; exact Fin.ext h
      · intro n hn
        have hnp := (OrbitDatum.mem_Iact d).mp hn
        exact ⟨⟨n, hnp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
    · intro i hi j hj h
      exact betaOf_injOn d (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h
  have h1 : ∑ β ∈ T, (1 : ℤ) ≤ ∑ β ∈ T, ((multN d K β : ℤ) - multU d K β) := by
    refine Finset.sum_le_sum (fun β hβ => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hβ
    have := succ_le_betaOf d K (Finset.mem_filter.mp hi).2
    omega
  have h2 : ∑ β ∈ T, ((multN d K β : ℤ) - multU d K β) ≤ ∑ β ∈ allW d, ((multN d K β : ℤ) - multU d K β) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun β _ _ => ?_)
    have := multU_le_multN d K β
    omega
  simp only [Finset.sum_sub_distrib] at h2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h1
  rw [Finset.sum_sub_distrib] at h1
  have : ((d.Iact.card + ∑ β ∈ allW d, multU d K β : ℕ) : ℤ) ≤ ((∑ β ∈ allW d, multN d K β : ℕ) : ℤ) := by
    push_cast at h2 ⊢
    linarith
  exact_mod_cast this

/-- **The margin** `⟨φ′, wt det N_𝒞^* - wt det 𝔲_𝒞⟩ ≥ dim T_𝒞` for every `φ′` satisfying (a) (positive on the weights
of `N_𝒞^*`); the content of "the quotient `N_𝒞^*/𝔲_𝒞` has dimension `dim T_𝒞`, its weights are weights of `N_𝒞^*`".
Proved from `dimCount`.
Source: Proposition 8.27 of [MultOne] (ii). -/
theorem margin (φ' : Wt p →+ ℤ)
    (ha : ∀ β ∈ allW d, 0 < multN d K β → 0 < φ' β) :
    (dimT d : ℤ) ≤ φ' (wtDetN d K) - φ' (wtDetU d K) := by
  unfold wtDetN wtDetU
  rw [map_wtDet, map_wtDet, ← Finset.sum_sub_distrib]
  have hd : (dimT d : ℤ) ≤ ∑ β ∈ allW d, ((multN d K β : ℤ) - multU d K β) := by
    rw [Finset.sum_sub_distrib]
    have := dimCount d K
    unfold DimCount at this
    have h2 : ((dimT d + ∑ β ∈ allW d, multU d K β : ℕ) : ℤ) ≤ ((∑ β ∈ allW d, multN d K β : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast at h2
    linarith
  refine le_trans hd (Finset.sum_le_sum (fun β hβ => ?_))
  have hle := multU_le_multN d K β
  by_cases h0 : multN d K β = 0
  · have : multU d K β = 0 := by omega
    simp [h0, this]
  · have h1 : 1 ≤ φ' β := ha β hβ (Nat.pos_of_ne_zero h0)
    have h2 : (0 : ℤ) ≤ (multN d K β : ℤ) - multU d K β := by
      have : (multU d K β : ℤ) ≤ multN d K β := by exact_mod_cast hle
      linarith
    nlinarith

/-- **Proposition 8.27 of [MultOne] (ii), the weight inequality**: at a non-open
orbit, under the dimension count, for
every `φ′` with (a) and every fibre weight `L` with `⟨φ′, L⟩ ≤ 0` (Lemma 5.13 of [MultOne], below),
`⟨φ′, ν_𝒞⟩ ≤ -dim T_𝒞 ≤ -1`.
Source: Proposition 8.27 of [MultOne] (ii). -/
theorem nu_bound (hnon : NonOpen d) (φ' : Wt p →+ ℤ)
    (ha : ∀ β ∈ allW d, 0 < multN d K β → 0 < φ' β) (L : Wt p) (hL : φ' L ≤ 0) :
    φ' (nuC d K L) ≤ -(dimT d : ℤ) ∧ φ' (nuC d K L) ≤ -1 := by
  have h := margin d K φ' ha
  have h1 := one_le_dimT d hnon
  unfold nuC
  rw [map_sub, map_add]
  have : (1 : ℤ) ≤ dimT d := by exact_mod_cast h1
  constructor <;> linarith

/-! ### The slice coordinates and the assembled statement -/

/-- The coordinates `t_l` of the slice `Σ ≅ N_{𝒞,y}`: one for each weight of `N_𝒞^*` with multiplicity. -/
abbrev SliceIdx : Type := (β : ↥(allW d)) × Fin (multN d K β.1)

/-- The weight of the coordinate `t_l`. -/
def sliceW (l : SliceIdx d K) : Wt p := l.1.1

theorem slice_pos_iff (φ' : Wt p →+ ℤ) :
    (∀ l : SliceIdx d K, 0 < φ' (sliceW d K l)) ↔ ∀ β ∈ allW d, 0 < multN d K β → 0 < φ' β := by
  constructor
  · intro h β hβ hm
    exact h ⟨⟨β, hβ⟩, ⟨0, hm⟩⟩
  · intro h l
    exact h l.1.1 l.1.2 (Fin.pos l.2)

/-- **Proposition 8.27 of [MultOne] (ii), assembled (weight level).** At a
non-open orbit of the complex
Rankin–Selberg setting `(GL_n, Fl_{n+1} × Fl_n)`, `n = p ≥ 1`, with the orbit datum `d`
(Corollary 8.30 of [MultOne]): let `f` be
the restriction to the slice `Σ` (coordinates of weights `wt N_𝒞^*`) of a non-zero `G₀`-invariant section of
`𝓛 ⊗ ε′⁻¹` (non-zero iff `dist = 0`, by (R1), (Br)), weighted homogeneous of weight `-L`. Then every `φ′` satisfying
(a) has `⟨φ′, ν_𝒞⟩ ≤ -dim T_𝒞`; in particular `φ = phiHom d` (positive on `N_𝒞^*` by the first assertion of
Theorem 8.32 of [MultOne]) satisfies (M⁺), `⟨φ, ν_𝒞⟩ ≤ -1`. Proved from the slice polynomial `f`.
Source: Proposition 8.27 of [MultOne] (ii). Theorem glblock and Corollary ggporbits, built into `NonOpen`,
`dimT`, `sliceW`, are untracked [d] entries of the row. Trust: d* (open gaps D-HCMultiplicityOne-40,
D-HCMultiplicityOne-41). -/
theorem prop_rscomplexlocal_ii (hnon : NonOpen d) (L : Wt p)
    {f : MvPolynomial (SliceIdx d K) K}
    (hf : MvPolynomial.IsWeightedHomogeneous (sliceW d K) f (-L)) (h0 : f ≠ 0) :
    (∀ φ' : Wt p →+ ℤ, (∀ l : SliceIdx d K, 0 < φ' (sliceW d K l)) →
      φ' (nuC d K L) ≤ -(dimT d : ℤ)) ∧
    phiHom d (nuC d K L) ≤ -1 := by
  have hphi : ∀ l : SliceIdx d K, 0 < phiHom d (sliceW d K l) :=
    fun l => multN_pos d K (Fin.pos l.2) |> fun h => by
      simpa [sliceW] using h
  refine ⟨fun φ' ha => ?_, ?_⟩
  · have hL := lpmonotone_poly (sliceW d K) φ' ha L hf h0
    exact (nu_bound d K hnon φ' ((slice_pos_iff d K φ').mp ha) L hL).1
  · have hL := lpmonotone_poly (sliceW d K) (phiHom d) hphi L hf h0
    exact (nu_bound d K hnon (phiHom d) ((slice_pos_iff d K _).mp hphi) L hL).2

/-! ### (G4) -/

/-- The weights of `R_y ≅ Lie S_𝒞 = 𝔱_𝒞 ⊕ 𝔲_𝒞`: `0` with multiplicity `dim T_𝒞` and those of `𝔲_𝒞`. -/
noncomputable def multR (β : Wt p) : ℕ := multU d K β + if β = 0 then dimT d else 0

/-- **(G4) for the Rankin–Selberg pair at a complex place** (Proposition 8.27 of [MultOne]
(i), (LP′)(a)–(d)): with
`Z_y ≅ N_𝒞^*` and `R_y ≅ Lie S_𝒞` as `T_𝒞`-modules (Theorem 7.1 of [MultOne], `√-1`; not
formalized), `φ` is positive on the
weights of `N_𝒞^*` ((a)), of `Z_y` ((b), the same weights), of `𝔲_𝒞` ((d)), and non-negative on those of `R_y`
((c)); `dim T_𝒞 ≥ 1` at a non-open orbit.
Source: Proposition 8.27 of [MultOne] (i). -/
theorem rsComplex_G4 :
    (∀ β, 0 < multN d K β → 0 < phiHom d β) ∧ (∀ β, 0 < multU d K β → 0 < phiHom d β) ∧
    (∀ β, 0 < multR d K β → 0 ≤ phiHom d β) ∧ (NonOpen d → 1 ≤ dimT d) := by
  refine ⟨fun β h => multN_pos d K h, fun β h => multU_pos d K h, fun β h => ?_, one_le_dimT d⟩
  unfold multR at h
  by_cases hβ : β = 0
  · subst hβ; simp
  · simp only [hβ, ↓reduceIte, add_zero] at h
    exact (multU_pos d K h).le

end RS

end AutomorphicPeriods.HCMultiplicityOne.RSComplex
