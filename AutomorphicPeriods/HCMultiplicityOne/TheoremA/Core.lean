module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremA.Assembly

/-!
# The graded criterion and Proposition 6.1 of [MultOne]

Paper labels: Lemma 4.1 of [MultOne] (i)–(iii), Proposition 6.1 of [MultOne], the algebraic parts
of Theorem 6.2 of [MultOne] (1), (3) and of Corollary 6.4 of [MultOne].

Abstraction. As in `TheoremA/MultOne.lean`, `V` is a complex vector space, the actions of `𝔥` and
`L` are families
`ρh`, `ρL` of operators and `ψ = (dψ, ε)`. New: `S ⊆ ιh` marks the operators of `𝔥 ∩ 𝔰`, and
`Fil : ℕ → Submodule ℂ V` is the filtration `Fil_0 = B ⊆ Fil_1 ⊆ …` of
Section 4.1 of [MultOne], subject to
(F1) `L`-stable, (F2) `(𝔥 ∩ 𝔰) Fil_{r-1} ⊆ Fil_r`, (F3) exhaustive (`GradedFiltration`). The coinvariant
quotient `Fil_r / (Fil_{r-1} + (𝔥∩𝔰) Fil_{r-1})` is not formed: `d_r(ε)` is `Module.rank` of the space `homGr r`
of functionals on `Fil_r` killing `Nsub r = Fil_{r-1} + (𝔥∩𝔰) Fil_{r-1}` and transforming by `ε` under `L`, which
is `Hom_L((gr V/(𝔥∩𝔰) gr V)_r, ε)` verbatim (a character-equivariant functional is a functional killing
`W_ε`). `d_r` is a `Cardinal`; no finiteness of `d_r` is assumed. The step "this has dimension `d_r(ε)` since `L`
is compact and the module locally finite" is thus not needed: only `dim Q ≤ dim Q*` (never used) is avoided by
working with `Q*`, i.e. with `Hom_{𝔥,L}(V, ψ)`, throughout.

Proof strategy. The paper bounds `dim Q_r/Q_{r-1}`; here the dual statement is used. `A r` is the space of
`φ ∈ Hom_{𝔥,L}(V, ψ)` vanishing on `Fil_{r-1}`; restriction to `Fil_r` maps `A r` into `homGr r` with kernel
`A (r+1)` (this is the paper's `Q_r/Q_{r-1}` estimate). So `rank (A r) ≤ rank (A (r+1)) + d_r`, and
`A r = A (r+1)` if `d_r = 0`; (F3) gives `A r = 0` along a tail of vanishing `d_r`.

Inputs. The numbers `d_r(ε)` (hypotheses `hd`, `hd0`) come from the localization (Koszul, (G1)–(G7)) and are
not derived here: in `prop_core`, `prop_core_homH` they are the printed hypotheses of
Proposition 6.1 of [MultOne] (class (i)); in the Theorem A rows they stand for (R1), (G1)–(G7)
(formalization gap
D-HCMultiplicityOne-03; the geometric derivation is `Localization.prop_core_of_geometry`). `G`,
`hdiff`, (An) as in `TheoremA/MultOne.lean`.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremA

open AutomorphicPeriods.InducedFunctionals AutomorphicPeriods.InducedFunctionals.Route2
    AutomorphicPeriods.InducedFunctionals.Datum
  Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ιh ιL : Type*} (ρh : ιh → Module.End ℂ V) (dψ : ιh → ℂ) (ρL : ιL → Module.End ℂ V) (ε : ιL → ℂ)
  (S : Set ιh) (Fil : ℕ → Submodule ℂ V)

/-- (F1)–(F3) of Section 4.1 of [MultOne], with the chain condition: `Fil_r` is
increasing, `L`-stable,
`(𝔥 ∩ 𝔰) Fil_r ⊆ Fil_{r+1}`, and `⋃ Fil_r = V`. The fields are the filtration with (F1)–(F3) as
assumed in Section 4.1 of [MultOne] (class (i)). -/
structure GradedFiltration : Prop where
  mono : Monotone Fil
  stable : ∀ r l, ∀ x ∈ Fil r, ρL l x ∈ Fil r
  step : ∀ r, ∀ i ∈ S, ∀ x ∈ Fil r, ρh i x ∈ Fil (r + 1)
  exhaustive : ⨆ r, Fil r = ⊤

/-- (R1) ((R1) in Section 5.6 of [MultOne], "Hodge realization"), the part expressible on the Lean
data: the filtration `Fil_r V = Fil_r ⊗ χ_V` of `V` of Section 6 of [MultOne], with (F1)–(F3)
(`filtration`), and `Fil_0 V = B` (`bottom`). Not expressed: the character `χ_V`, the `K`-stability
and `𝔰 Fil_{r-1} ⊆ Fil_r` for all of `𝔰` (only `L`-stability and the step for `S`, standing for
`𝔥 ∩ 𝔰`, as in (F1), (F2)), and the isomorphism `gr^{Fil}(V ⊗ χ_V^{-1}) ≅ Γ(𝒴, pr^*𝓛)` (no Lean
objects). The body is therefore weaker than the display of (R1); `filtration` is (F1)–(F3), which
the paragraph after Lemma 4.2 of [MultOne] derives from (R1)
(D-HCMultiplicityOne-18). Statement `def` of a named condition; a binder in which it occurs is class
(iii) (D-HCMultiplicityOne-18); trust `-`. -/
structure Realization (B : Submodule ℂ V) : Prop where
  filtration : GradedFiltration ρh ρL S Fil
  bottom : Fil 0 = B

/-- `Fil_{r-1}` with `Fil_{-1} = 0`. -/
def prevFil : ℕ → Submodule ℂ V
  | 0 => ⊥
  | r + 1 => Fil r

/-- `Fil_{r-1} + (𝔥 ∩ 𝔰) Fil_{r-1}`. -/
def Nsub (r : ℕ) : Submodule ℂ V :=
  prevFil Fil r ⊔ Submodule.span ℂ {y | ∃ i ∈ S, ∃ x ∈ prevFil Fil r, y = ρh i x}

/-- `Hom_L((gr V/(𝔥∩𝔰) gr V)_r, ε)`: functionals on `Fil_r` killing `Nsub r` and `ε`-equivariant for `L`
(`hF` is (F1)). `d_r(ε)` is its `Module.rank`. -/
def homGr (hF : ∀ r l, ∀ x ∈ Fil r, ρL l x ∈ Fil r) (r : ℕ) : Submodule ℂ (Module.Dual ℂ (Fil r)) :=
  (Submodule.comap (Fil r).subtype (Nsub ρh S Fil r)).dualAnnihilator ⊓
    charHom (fun l => (ρL l).restrict (hF r l)) ε

/-- `{φ ∈ Hom_{𝔥,L}(V, ψ) : φ|_{Fil_{r-1}} = 0}`. -/
def Aspace (r : ℕ) : Submodule ℂ (Module.Dual ℂ V) :=
  homHL ρh dψ ρL ε ⊓ (prevFil Fil r).dualAnnihilator

variable {ρh dψ ρL ε S Fil}

lemma Aspace_zero : Aspace ρh dψ ρL ε Fil 0 = homHL ρh dψ ρL ε := by
  simp [Aspace, prevFil]

lemma mem_Aspace {r : ℕ} {φ : Module.Dual ℂ V} :
    φ ∈ Aspace ρh dψ ρL ε Fil r ↔
      φ ∈ homHL ρh dψ ρL ε ∧ prevFil Fil r ≤ LinearMap.ker φ := by
  simp [Aspace, Submodule.mem_dualAnnihilator, IsConcreteLE.le_iff]

lemma prevFil_le (hfil : GradedFiltration ρh ρL S Fil) (r : ℕ) : prevFil Fil r ≤ Fil r := by
  cases r with
  | zero => exact bot_le
  | succ r => exact hfil.mono (Nat.le_succ r)

lemma Aspace_succ_le (hfil : GradedFiltration ρh ρL S Fil) (r : ℕ) :
    Aspace ρh dψ ρL ε Fil (r + 1) ≤ Aspace ρh dψ ρL ε Fil r := by
  intro φ hφ
  rw [mem_Aspace] at hφ ⊢
  exact ⟨hφ.1, le_trans (prevFil_le hfil r) hφ.2⟩

variable (ρh dψ ρL ε S Fil) in
/-- Restriction to `Fil_r`, `A r → Hom_L((gr V/(𝔥∩𝔰) gr V)_r, ε)`: the map behind
`dim Q_r/Q_{r-1} ≤ d_r(ε)` in the proof of Lemma 4.1 of [MultOne] (i). -/
def restrGr (hfil : GradedFiltration ρh ρL S Fil) (r : ℕ) :
    Aspace ρh dψ ρL ε Fil r →ₗ[ℂ] homGr ρh ρL ε S Fil hfil.stable r :=
  ((Fil r).subtype.dualMap).restrict (p := Aspace ρh dψ ρL ε Fil r) (q := homGr ρh ρL ε S Fil hfil.stable r) (by
    intro φ hφ
    rw [mem_Aspace] at hφ
    obtain ⟨hh, hk⟩ := hφ
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
      intro w hw
      have hw' : (w : V) ∈ Nsub ρh S Fil r := hw
      have : Nsub ρh S Fil r ≤ LinearMap.ker φ := by
        refine sup_le hk ?_
        refine Submodule.span_le.mpr ?_
        rintro y ⟨i, -, x, hx, rfl⟩
        have := hh (Sum.inl i) x
        have hx0 : φ x = 0 := hk hx
        simp only [Sum.elim_inl, hx0, mul_zero] at this
        simpa [LinearMap.mem_ker] using this
      simpa [LinearMap.dualMap_apply] using this hw'
    · intro l x
      have := hh (Sum.inr l) (x : V)
      simpa [LinearMap.dualMap_apply] using this)

lemma restrGr_ker_le (hfil : GradedFiltration ρh ρL S Fil) (r : ℕ)
    (φ : Aspace ρh dψ ρL ε Fil r) (h : restrGr ρh dψ ρL ε S Fil hfil r φ = 0) :
    (φ : Module.Dual ℂ V) ∈ Aspace ρh dψ ρL ε Fil (r + 1) := by
  have hφ := (mem_Aspace.mp φ.2)
  refine mem_Aspace.mpr ⟨hφ.1, fun x hx => ?_⟩
  have := congrArg (fun f : homGr ρh ρL ε S Fil hfil.stable r =>
    (f : Module.Dual ℂ (Fil r)) ⟨x, hx⟩) h
  simpa [restrGr, LinearMap.mem_ker] using this

/-- **One step of Lemma 4.1 of [MultOne] (i), dual form**: `dim A_r ≤ dim A_{r+1} + d_r(ε)`
(cardinals). Weaker than the paper's `dim Q_r/Q_{r-1} ≤ d_r` when `A_{r+1}` is infinite-dimensional
(additive form); the proof gives the sharp form (weaker conclusion, D-HCMultiplicityOne-24). `hfil` is
the printed hypothesis (F1)–(F3) (class (i)).
Trust: a. -/
theorem rank_Aspace_le (hfil : GradedFiltration ρh ρL S Fil) (r : ℕ) :
    Module.rank ℂ (Aspace ρh dψ ρL ε Fil r) ≤
      Module.rank ℂ (Aspace ρh dψ ρL ε Fil (r + 1)) +
        Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) := by
  set f := restrGr ρh dψ ρL ε S Fil hfil r
  rw [← LinearMap.rank_range_add_rank_ker f, add_comm]
  refine add_le_add ?_ (Submodule.rank_le _)
  let g : LinearMap.ker f →ₗ[ℂ] Aspace ρh dψ ρL ε Fil (r + 1) :=
    LinearMap.codRestrict _ ((Submodule.subtype _).comp (Submodule.subtype _))
      (fun v => restrGr_ker_le hfil r v.1 v.2)
  refine LinearMap.rank_le_of_injective g fun a b h => ?_
  have h2 := congrArg Subtype.val h
  simp only [g] at h2
  exact Subtype.ext (Subtype.ext h2)

/-- If `d_r(ε) = 0`, then `A_{r+1} = A_r`. -/
theorem Aspace_eq_of_rank_zero (hfil : GradedFiltration ρh ρL S Fil) (r : ℕ)
    (h0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0) :
    Aspace ρh dψ ρL ε Fil (r + 1) = Aspace ρh dψ ρL ε Fil r := by
  refine le_antisymm (Aspace_succ_le hfil r) fun φ hφ => ?_
  have hs : Subsingleton (homGr ρh ρL ε S Fil hfil.stable r) := rank_zero_iff.mp h0
  exact restrGr_ker_le hfil r ⟨φ, hφ⟩ (Subsingleton.elim _ _)


/-- **The chain argument** (Proposition 6.1 of [MultOne], proof, dual form). If `d_r(ε) = 0` for all
`r ≠ d₀`, then every
element of `Hom_{𝔥,L}(V, ψ)` vanishes on `Fil_{d₀-1}`, an element vanishing on `Fil_{d₀}` is zero, and
`dim Hom_{𝔥,L}(V, ψ) ≤ d_{d₀}(ε)` (cardinals). -/
theorem core_chain (hfil : GradedFiltration ρh ρL S Fil) (d0 : ℕ)
    (hd : ∀ r, r ≠ d0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0) :
    Aspace ρh dψ ρL ε Fil (d0 + 1) = ⊥ ∧ Aspace ρh dψ ρL ε Fil d0 = homHL ρh dψ ρL ε ∧
      Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable d0) := by
  have hbot : Aspace ρh dψ ρL ε Fil (d0 + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro φ hφ
    have hk : ∀ k, φ ∈ Aspace ρh dψ ρL ε Fil (d0 + 1 + k) := by
      intro k
      induction k with
      | zero => exact hφ
      | succ k ih =>
        have := Aspace_eq_of_rank_zero (dψ := dψ) hfil (d0 + 1 + k) (hd _ (by omega))
        rw [← Nat.add_assoc]
        exact this ▸ ih
    have hkill : ⨆ r, Fil r ≤ LinearMap.ker φ := by
      refine iSup_le fun r => ?_
      have h1 := (mem_Aspace.mp (hk r)).2
      rw [show d0 + 1 + r = (d0 + r) + 1 by omega] at h1
      exact (hfil.mono (by omega : r ≤ d0 + r)).trans h1
    rw [hfil.exhaustive] at hkill
    rw [Submodule.mem_bot]
    exact LinearMap.ker_eq_top.mp (top_le_iff.mp hkill)
  have hzero : ∀ j, j ≤ d0 → Aspace ρh dψ ρL ε Fil j = homHL ρh dψ ρL ε := by
    intro j
    induction j with
    | zero => intro _; exact Aspace_zero
    | succ j ih =>
      intro G
      rw [Aspace_eq_of_rank_zero (dψ := dψ) hfil j (hd _ (by omega))]
      exact ih (by omega)
  refine ⟨hbot, hzero d0 le_rfl, ?_⟩
  have h := rank_Aspace_le (dψ := dψ) (ε := ε) hfil d0
  rw [hbot, rank_bot, zero_add, hzero d0 le_rfl] at h
  exact h

lemma Nsub_zero : Nsub ρh S Fil 0 = ⊥ := by
  refine le_antisymm (sup_le bot_le (Submodule.span_le.mpr ?_)) bot_le
  rintro y ⟨i, -, x, hx, rfl⟩
  have : x = 0 := by simpa [prevFil] using hx
  simp [this]

/-- `d_0(ε) = dim Hom_L(Fil_0, ε)`: the bottom term of the graded criterion is `Hom_L(B, ε)`
(Section 4.1 of [MultOne], "so that `d_0(ε) = dim Hom_L(Fil_0 V, ε)`").
-/
theorem homGr_zero (hfil : GradedFiltration ρh ρL S Fil) :
    homGr ρh ρL ε S Fil hfil.stable 0 = homLB ε (Fil 0) (hfil.stable 0) := by
  refine le_antisymm inf_le_right fun φ hφ => ⟨?_, hφ⟩
  rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
  intro w hw
  have h0 : (w : V) ∈ Nsub ρh S Fil 0 := hw
  rw [Nsub_zero, Submodule.mem_bot] at h0
  have : w = 0 := Subtype.ext h0
  simp [this]

section Analytic

variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}

/-- `dim Hom_{𝔥,L}(V, ψ) ≤ 1` implies `dim Hom_H(V^∞, ψ) ≤ 1`, from density and the differentiation step
(restriction is an embedding; the two ranks live in different universes, so only `≤ 1` is stated).
Trust: a* (no input; `G` encodes `V^∞` (D-HCMultiplicityOne-02); open gap `hdiff`
(D-HCMultiplicityOne-01)). -/
theorem rank_homH_le_one_of_hdiff (G : CWGlobalization V Vinf)
    (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε)
    (h1 : Module.rank ℂ (homHL ρh dψ ρL ε) ≤ 1) : Module.rank ℂ (homH σ ψ) ≤ 1 := by
  let f : homH σ ψ →ₗ[ℂ] homHL ρh dψ ρL ε := (resInf G.j).restrict hdiff
  have hinj : Function.Injective f := fun a b h =>
    Subtype.ext (resInf_injective G.dense (congrArg Subtype.val h))
  have := LinearMap.lift_rank_le_of_injective f hinj
  have h2 : Cardinal.lift.{u_4} (Module.rank ℂ (homHL ρh dψ ρL ε)) ≤ 1 := by simpa using h1
  exact Cardinal.lift_le_one_iff.mp (this.trans h2)

/-- **Proposition 6.1 of [MultOne], the part on `Hom_H(V^∞, ψ)`** (i) second half, (iii) and (iv) last
vanishing:
under `d_r(ε) = 0` for `r ≠ d₀` and `d_{d₀}(ε) ≤ 1`: `dim Hom_H(V^∞, ψ) ≤ 1`; if `d₀ = 0`, every non-zero
`Λ ∈ Hom_H(V^∞, ψ)` is non-zero on `B = Fil_0` ((C4)); if `d₀ > 0`, every `Λ` vanishes on `B`.
`hfil`, `hd`, `hd0` are the printed hypotheses of Proposition 6.1 of [MultOne] (class
(i)). Trust: a* (no input; `G` encodes `V^∞` (D-HCMultiplicityOne-02); open gap `hdiff`
(D-HCMultiplicityOne-01)). -/
theorem prop_core_homH (hfil : GradedFiltration ρh ρL S Fil) (d0 : ℕ)
    (hd : ∀ r, r ≠ d0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable d0) ≤ 1)
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε) :
    Module.rank ℂ (homH σ ψ) ≤ 1 ∧
      (d0 = 0 → ∀ Λ ∈ homH σ ψ, Λ ≠ 0 → ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0) ∧
      (0 < d0 → ∀ Λ ∈ homH σ ψ, ∀ b ∈ Fil 0, Λ (G.j b) = 0) := by
  obtain ⟨hbot, hA, hrk⟩ := core_chain (dψ := dψ) hfil d0 hd
  have hV : Fil d0 ⊔ coinvSpan (Sum.elim ρh ρL) (Sum.elim dψ ε) = ⊤ := by
    refine (sup_coinvSpan_eq_top_iff _).mpr fun φ hφ hB => ?_
    have : φ ∈ Aspace ρh dψ ρL ε Fil (d0 + 1) := mem_Aspace.mpr ⟨hφ, hB⟩
    rw [hbot] at this
    exact Submodule.mem_bot ℂ |>.mp this
  refine ⟨rank_homH_le_one_of_hdiff (ρh := ρh) (dψ := dψ) (ρL := ρL) (ε := ε) G hdiff (hrk.trans
      hd0), ?_, ?_⟩
  · rintro rfl Λ hΛ hΛ0
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact resInf_ne_zero G.dense hΛ0 (eq_zero_of_restrict_eq_zero hV (hdiff Λ hΛ) fun b hb => by
        simpa using h b hb)
  · intro hpos Λ hΛ b hb
    have hφ := hdiff Λ hΛ
    have hker : prevFil Fil d0 ≤ LinearMap.ker (resInf G.j Λ) := by
      have : resInf G.j Λ ∈ Aspace ρh dψ ρL ε Fil d0 := hA ▸ hφ
      exact (mem_Aspace.mp this).2
    have hb' : b ∈ prevFil Fil d0 := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      exact hfil.mono (Nat.zero_le e) hb
    simpa using hker hb'

end Analytic

section PropCore

/-- **Proposition 6.1 of [MultOne], the algebraic part (no `V^∞`)**. Assume a filtration (F1)–(F3),
`d_r(ε) = 0` for
`r ≠ d₀` and `d_{d₀}(ε) ≤ 1` (`d_r(ε)` is `Module.rank` of `homGr`). Then
* (i) `dim Hom_{𝔥,L}(V, ψ) ≤ 1` (in fact `≤ d_{d₀}(ε)`);
* (ii) `V = Fil_{d₀} + W_ψ(V)`, and every element of `Hom_{𝔥,L}(V, ψ)` vanishes on `Fil_{d₀-1}`;
* (iii) if `d₀ = 0`: (C0) `d_r(ε) = 0` for `r ≥ 1` and `dim Hom_L(B, ε) ≤ 1`; (C1) `V = B + W_ψ(V)`, as the
  injectivity of `Hom_{𝔥,L}(V, ψ) → Hom_L(B, ε)`; (C2) `dim Hom_{𝔥,L}(V, ψ) ≤ dim Hom_L(B, ε)`;
  (C4) restriction to `B` is injective;
* (iv) if `d₀ > 0`: `Hom_L(B, ε) = 0`, every element vanishes on `B`, and `V = B + W_ψ(V)` iff
  `Hom_{𝔥,L}(V, ψ) = 0`.
Here `B = Fil_0`. This covers Lemma 4.1 of [MultOne] (ii)–(iii) only under `d_0(ε) ≤ 1` (no such
bound in the paper). The statements on `Hom_H(V^∞, ψ)` are `prop_core_homH`. Proved from `hd`,
`hd0`, which are the hypotheses of the proposition, class (i); `hfil` stands for (R1), of which it
is a consequence, gap D-HCMultiplicityOne-18.
Trust: a* (open gap `hfil`, D-HCMultiplicityOne-18). -/
theorem prop_core (hfil : GradedFiltration ρh ρL S Fil) (d0 : ℕ)
    (hd : ∀ r, r ≠ d0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable d0) ≤ 1) :
    Module.rank ℂ (homHL ρh dψ ρL ε) ≤ 1 ∧
    (Fil d0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧ ∀ φ ∈ homHL ρh dψ ρL ε, prevFil Fil d0 ≤ LinearMap.ker φ) ∧
    (d0 = 0 →
      ((∀ r, 1 ≤ r → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0) ∧
        Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ 1) ∧
      (Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ∧
        Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0))) ∧
      Module.rank ℂ (homHL ρh dψ ρL ε) ≤ Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
      (∀ φ ∈ homHL ρh dψ ρL ε, Fil 0 ≤ LinearMap.ker φ → φ = 0)) ∧
    (0 < d0 →
      homLB ε (Fil 0) (hfil.stable 0) = ⊥ ∧ (∀ φ ∈ homHL ρh dψ ρL ε, Fil 0 ≤ LinearMap.ker φ) ∧
      (Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ ↔ homHL ρh dψ ρL ε = ⊥)) := by
  obtain ⟨hbot, hA, hrk⟩ := core_chain (dψ := dψ) hfil d0 hd
  have hV : Fil d0 ⊔ Wpsi ρh dψ ρL ε = ⊤ := by
    refine (sup_coinvSpan_eq_top_iff _).mpr fun φ hφ hB => ?_
    have : φ ∈ Aspace ρh dψ ρL ε Fil (d0 + 1) := mem_Aspace.mpr ⟨hφ, hB⟩
    rw [hbot] at this
    exact (Submodule.mem_bot ℂ).mp this
  have hvan : ∀ φ ∈ homHL ρh dψ ρL ε, prevFil Fil d0 ≤ LinearMap.ker φ := fun φ hφ =>
    (mem_Aspace.mp (hA ▸ hφ : φ ∈ Aspace ρh dψ ρL ε Fil d0)).2
  refine ⟨hrk.trans hd0, ⟨hV, hvan⟩, ?_, ?_⟩
  · rintro rfl
    have hG := homGr_zero (ε := ε) hfil
    have hLB : Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ 1 := hG ▸ hd0
    have hV0 : Fil 0 ⊔ Wpsi ρh dψ ρL ε = ⊤ := hV
    refine ⟨⟨fun r hr => hd r (by omega), hLB⟩, ⟨hV0, resB_injective hV0⟩, ?_, ?_⟩
    · exact (hG ▸ hrk : _ ≤ Module.rank ℂ (homLB ε (Fil 0) (hfil.stable 0)))
    · intro φ hφ hB
      exact eq_zero_of_restrict_eq_zero hV0 hφ hB
  · intro hpos
    have hB : ∀ φ ∈ homHL ρh dψ ρL ε, Fil 0 ≤ LinearMap.ker φ := by
      intro φ hφ
      refine le_trans ?_ (hvan φ hφ)
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      exact hfil.mono (Nat.zero_le e)
    refine ⟨?_, hB, ?_⟩
    · have h0 := hd 0 (by omega)
      rw [homGr_zero (ε := ε) hfil] at h0
      have : Subsingleton (homLB ε (Fil 0) (hfil.stable 0)) := rank_zero_iff.mp h0
      exact (Submodule.eq_bot_iff _).mpr fun x hx => congrArg Subtype.val
        (Subsingleton.elim (⟨x, hx⟩ : homLB ε (Fil 0) (hfil.stable 0)) 0)
    · rw [sup_coinvSpan_eq_top_iff]
      constructor
      · intro h
        by_contra hne
        obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
        exact hx0 (h x hx (hB x hx))
      · intro h φ hφ _
        have hφ' : φ ∈ homHL ρh dψ ρL ε := hφ
        rw [h, Submodule.mem_bot] at hφ'
        exact hφ'

end PropCore

section Assembly

variable {Vinf : Type*} [AddCommGroup Vinf] [Module ℂ Vinf] [TopologicalSpace Vinf]
  {H : Type*} {σ : H → Vinf →L[ℂ] Vinf} {ψ : H → ℂ}

/-- **Theorem A (1)–(2) and Corollary 6.4 of [MultOne], algebraic core, from the graded criterion**
(case `d₀ = 0`).
The hypotheses `hV`, `hLB` of `theoremA_algebraic_core` are derived from (F1)–(F3), `d_r(ε) = 0` for
`r ≥ 1` and `d_0(ε) ≤ 1` (these numbers are the output of (G1)–(G7), resp. of the Hilbert series of (R4), and stay
hypotheses). Conclusions: (C1)–(C5) as in `theoremA_algebraic_core`. (An) is `hAn`
(statement `def`, class (i)); the numbers `hd`, `hd0` stand for the printed (R1), (G1)–(G7) (resp.
(R1), (R4) of Corollary 6.4 of [MultOne]). Trust: a* (no input; `G` encodes `V^∞`
(D-HCMultiplicityOne-02);
open gaps `hdiff` (D-HCMultiplicityOne-01), the numbers `hd`, `hd0` (D-HCMultiplicityOne-03), `hfil` and
`[FiniteDimensional ℂ (Fil 0)]` for (R1) (D-HCMultiplicityOne-18)). -/
theorem theoremA_of_graded_zero (hfil : GradedFiltration ρh ρL S Fil)
    (hd : ∀ r, r ≠ 0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) ≤ 1) [FiniteDimensional ℂ (Fil 0)]
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε)
    {Λ : Vinf →L[ℂ] ℂ} (hAn : An σ ψ Λ) :
    Function.Injective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
      finrank ℂ (homHL ρh dψ ρL ε) ≤ finrank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ∧
      homHL ρh dψ ρL ε = ℂ ∙ resInf G.j Λ ∧
      (∀ η ∈ homHL ρh dψ ρL ε, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      Function.Bijective (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : homHL ρh dψ ρL ε)) ∧
      Function.Bijective (resB ρh dψ ε (Fil 0) (hfil.stable 0)) ∧
      finrank ℂ (homHL ρh dψ ρL ε) = 1 ∧ finrank ℂ (homLB ε (Fil 0) (hfil.stable 0)) = 1 ∧
      ∃ b ∈ Fil 0, Λ (G.j b) ≠ 0 := by
  obtain ⟨hΛH, hΛ0⟩ := hAn
  obtain ⟨-, -, h3, -⟩ := prop_core (dψ := dψ) hfil 0 hd hd0
  obtain ⟨⟨-, hLB⟩, ⟨hV, -⟩, -, -⟩ := h3 rfl
  have hfin : FiniteDimensional ℂ (homLB ε (Fil 0) (hfil.stable 0)) := by
    unfold homLB; infer_instance
  have hLB' : finrank ℂ (homLB ε (Fil 0) (hfil.stable 0)) ≤ 1 := by
    rw [← Module.finrank_eq_rank] at hLB
    exact_mod_cast hLB
  exact theoremA_algebraic_core (hB := hfil.stable 0) hV hLB' G hdiff ⟨hΛH, hΛ0⟩

/-- **Theorem A (3), case `d₀ > 0`, under (An)** (Theorem 6.2 of [MultOne]): `dim Hom_{𝔥,L}(V, ψ) ≤ 1`,
and `Hom_{𝔥,L}(V, ψ) = ℂ·Λ|_V` with every element continuous (`c • Λ`); `Hom_L(B, ε) = 0`; `Λ` vanishes on
`B`; and `V ≠ B + W_ψ(V)`. (An) is `hAn` (class (i)); `hd`, `hd0` stand for the printed (R1),
(G1)–(G5), (G6_{d₀}), (G7). Trust: a* (no input; `G` encodes `V^∞` (D-HCMultiplicityOne-02); open
gaps `hdiff` (D-HCMultiplicityOne-01), the numbers `hd`, `hd0` (D-HCMultiplicityOne-03)). -/
theorem theoremA_of_graded_pos (hfil : GradedFiltration ρh ρL S Fil) (d0 : ℕ) (hpos : 0 < d0)
    (hd : ∀ r, r ≠ d0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable d0) ≤ 1)
    (G : CWGlobalization V Vinf) (hdiff : ∀ Λ ∈ homH σ ψ, resInf G.j Λ ∈ homHL ρh dψ ρL ε)
    {Λ : Vinf →L[ℂ] ℂ} (hAn : An σ ψ Λ) :
    homHL ρh dψ ρL ε = ℂ ∙ resInf G.j Λ ∧
      (∀ η ∈ homHL ρh dψ ρL ε, ∃ c : ℂ, c • Λ ∈ homH σ ψ ∧ η = resInf G.j (c • Λ)) ∧
      Function.Bijective (fun Λ' : homH σ ψ => (⟨resInf G.j Λ', hdiff _ Λ'.2⟩ : homHL ρh dψ ρL ε)) ∧
      homLB ε (Fil 0) (hfil.stable 0) = ⊥ ∧ (∀ b ∈ Fil 0, Λ (G.j b) = 0) ∧
      Fil 0 ⊔ Wpsi ρh dψ ρL ε ≠ ⊤ := by
  obtain ⟨hΛH, hΛ0⟩ := hAn
  obtain ⟨h1, -, -, h4⟩ := prop_core (dψ := dψ) hfil d0 hd hd0
  obtain ⟨hLB0, -, hiff⟩ := h4 hpos
  obtain ⟨h5, -, h7⟩ := prop_core_homH (dψ := dψ) (σ := σ) (ψ := ψ) hfil d0 hd hd0 G hdiff
  obtain ⟨hm1, hm2, hm3⟩ := multone G hdiff h1 ⟨hΛH, hΛ0⟩
  have hne : homHL ρh dψ ρL ε ≠ ⊥ := by
    intro hbot
    have hm := hdiff Λ hΛH
    rw [hbot, Submodule.mem_bot] at hm
    exact resInf_ne_zero G.dense hΛ0 hm
  exact ⟨hm1, hm2, hm3, hLB0, h7 hpos Λ hΛH, fun h => hne (hiff.mp h)⟩

/-- **Uniqueness of `d₀`** (Theorem 6.2 of [MultOne] (3), "if in addition (An) holds, then `d₀` is
unique"): if
`Hom_{𝔥,L}(V, ψ) ≠ 0`, the hypotheses of Proposition 6.1 of [MultOne] hold for at most one `d₀`. -/
theorem d0_unique (hfil : GradedFiltration ρh ρL S Fil) {d0 d0' : ℕ}
    (hd : ∀ r, r ≠ d0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd' : ∀ r, r ≠ d0' → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hne : homHL ρh dψ ρL ε ≠ ⊥) : d0 = d0' := by
  by_contra hne'
  have hall : ∀ r, r ≠ 0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0 := by
    intro r _
    by_cases h : r = d0
    · exact hd' r (h ▸ hne')
    · exact hd r h
  have h00 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable 0) = 0 := by
    by_cases h : 0 = d0
    · exact hd' 0 (h ▸ hne')
    · exact hd 0 h
  obtain ⟨-, -, hrk⟩ := core_chain (dψ := dψ) hfil 0 hall
  rw [h00, nonpos_iff_eq_zero, rank_zero_iff] at hrk
  exact hne ((Submodule.eq_bot_iff _).mpr fun x hx => congrArg Subtype.val
    (Subsingleton.elim (⟨x, hx⟩ : homHL ρh dψ ρL ε) 0))

/-- Under `Hom_{𝔥,L}(V, ψ) ≠ 0`: `d₀ = 0` iff `Hom_L(B, ε) ≠ 0` (Theorem 6.2 of [MultOne] (3)). -/
theorem d0_eq_zero_iff (hfil : GradedFiltration ρh ρL S Fil) {d0 : ℕ}
    (hd : ∀ r, r ≠ d0 → Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable r) = 0)
    (hd0 : Module.rank ℂ (homGr ρh ρL ε S Fil hfil.stable d0) ≤ 1)
    (hne : homHL ρh dψ ρL ε ≠ ⊥) : d0 = 0 ↔ homLB ε (Fil 0) (hfil.stable 0) ≠ ⊥ := by
  obtain ⟨-, -, h3, h4⟩ := prop_core (dψ := dψ) hfil d0 hd hd0
  constructor
  · intro h0
    subst h0
    obtain ⟨-, ⟨-, hinj⟩, -, -⟩ := h3 rfl
    intro hbot
    apply hne
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have hs : Subsingleton (homLB ε (Fil 0) (hfil.stable 0)) := Submodule.subsingleton_iff_eq_bot.mpr hbot
    have h : resB ρh dψ ε (Fil 0) (hfil.stable 0) ⟨x, hx⟩ = resB ρh dψ ε (Fil 0) (hfil.stable 0) 0 :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val (hinj h)
  · intro h
    by_contra hpos
    exact h (h4 (Nat.pos_of_ne_zero hpos)).1

end Assembly

end AutomorphicPeriods.HCMultiplicityOne.TheoremA
