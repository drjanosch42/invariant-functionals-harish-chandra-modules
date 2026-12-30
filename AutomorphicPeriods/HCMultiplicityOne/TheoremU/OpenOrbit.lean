module

public import AutomorphicPeriods.HCMultiplicityOne.TheoremU.Core

/-!
# The exact sequence `0 → R_y → F → N_y → Z_y^* → 0` and Corollary 7.3 of [MultOne]

* `finrank_Zy_add_sH`: `dim Z_y + dim 𝔰_{H'} = dim N_y + dim R_y` for the model `Zy` of `Z_y` by pairs in `𝔲`
  (so that the identification `(N_y)^* = (𝔲_π ∩ 𝔰') ⊕ (𝔲_σ ∩ 𝔰_{H'})` is *proved* to have the right dimension,
  not assumed): `Zy` is the orthogonal complement of `W + F(𝔰_{H'})` in `E = 𝔰' × 𝔰_{H'}` for the form
  `B ⊕ B`, and `N_y = E/W`.
* `cor_openorbitU`: the dimension identities of the corollary (first display, (i), (ii)). The inputs that are
  geometry and not linear algebra are named hypotheses: `hX` (`dim 𝒳 = dim 𝔩' - dim S_0`, "as `𝒳` has an open
  `G_0`-orbit with stabilizer `S_0`"), `hN` (`rk N = dim 𝒳_𝔤 - dim 𝒳`), `hS0` (`dim Lie S_0 = dim S_0`),
  `hNC` (`N_𝒞 = 0` at the open orbit), `hopen` ("`𝔥'_{y_0} = 0` means that `H'_ℂ y_0` is open in `𝒳_𝔤` with
  finite stabilizer": the orbit has dimension `dim 𝔥' - dim 𝔥'_{y_0}`).
Not formalized: (iii), the formula `dim S_0 = ½(dim 𝔰' - dim 𝔰_{H'} - a' - a_{H'})`, whose proof counts dimensions of
Borel subalgebras and Cartan subalgebras (`θ`-split ranks), and the table.
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremU

open Module

namespace UDatum

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (D : UDatum K V)

theorem ss_nondeg {x : V} (hx : x ∈ D.ss) (h0 : ∀ y ∈ D.ss, D.B x y = 0) : x = 0 := by
  refine D.B_nondeg x fun y => ?_
  rw [← D.plus_add_minus y, map_add, D.B_symm x (D.plusPart y), D.B_kk_ss (D.plusPart_mem y) hx,
    zero_add]
  exact h0 _ (D.minusPart_mem y)

/-- `E = 𝔰' × 𝔰_{H'}`. -/
abbrev E : Type _ := D.ss × D.sH

/-- The inclusions `E → 𝔤'`. -/
def jA : D.E →ₗ[K] V := D.ss.subtype ∘ₗ LinearMap.fst K D.ss D.sH
def jB : D.E →ₗ[K] V := D.sH.subtype ∘ₗ LinearMap.snd K D.ss D.sH

/-- The form `B ⊕ B` on `E`. -/
def C : D.E →ₗ[K] D.E →ₗ[K] K := D.B.compl₁₂ D.jA D.jA + D.B.compl₁₂ D.jB D.jB

theorem C_apply (x y : D.E) : D.C x y = D.B x.1 y.1 + D.B x.2 y.2 := rfl

theorem C_symm (x y : D.E) : D.C x y = D.C y x := by
  rw [C_apply, C_apply, D.B_symm x.1, D.B_symm (x.2 : V)]

theorem C_ker : LinearMap.ker D.C = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have h1 : (x.1 : V) = 0 := by
    refine D.ss_nondeg x.1.2 fun y hy => ?_
    have := LinearMap.congr_fun hx (⟨y, hy⟩, 0)
    simpa [C_apply] using this
  have h2 : (x.2 : V) = 0 := by
    refine D.sH_nondeg x.2.2 fun y hy => ?_
    have := LinearMap.congr_fun hx (0, ⟨y, hy⟩)
    simpa [C_apply] using this
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- `F` as a map `𝔰_{H'} → E`, `x ↦ (x, -x)`. -/
def Fe : D.sH →ₗ[K] D.E := LinearMap.prod (Submodule.inclusion (inf_le_right : D.sH ≤ D.ss)) (-LinearMap.id)

theorem Fe_injective : Function.Injective D.Fe := fun x y h => by
  have := congrArg Prod.snd h
  simpa [Fe] using this

/-- `ι : E → 𝔤' × 𝔤'`. -/
def iE : D.E →ₗ[K] V × V := D.jA.prod D.jB

theorem iE_injective : Function.Injective D.iE := fun x y h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

theorem Fq_eq : D.Fq = D.Wsub.mkQ ∘ₗ D.Fe := rfl

/-- `Z_y` is the orthogonal complement of `W + F(𝔰_{H'})` in `E` (for `B ⊕ B`). -/
theorem Zy_eq_map : D.Zy = (LinearMap.BilinForm.orthogonal D.C (D.Wsub ⊔ LinearMap.range D.Fe)).map D.iE := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨ha_u, ha_s⟩, ⟨hb_u, hb_s⟩, hF⟩
    have ha_u : a ∈ D.uπ := ha_u
    have hb_u : b ∈ D.uσ := hb_u
    refine Submodule.mem_map.2 ⟨(⟨a, ha_s⟩, ⟨b, hb_s⟩), (LinearMap.BilinForm.mem_orthogonal_iff).2 ?_, rfl⟩
    intro w hw
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add, LinearMap.add_apply]
    have e1 : D.C w1 (⟨a, ha_s⟩, ⟨b, hb_s⟩) = 0 := by
      obtain ⟨hp, hq⟩ := hw1
      rw [C_symm, C_apply]
      have hp' : (w1.1 : V) ∈ D.bπ := hp
      have hq' : (w1.2 : V) ∈ D.bσ := hq
      rw [(D.uπ_mem a).1 ha_u _ hp', ((D.uσ_mem b).1 hb_u).2 _ hq', add_zero]
    have e2 : D.C w2 (⟨a, ha_s⟩, ⟨b, hb_s⟩) = 0 := by
      obtain ⟨x, rfl⟩ := hw2
      rw [C_symm, C_apply]
      show D.B a ↑x + D.B b ↑(-x) = 0
      rw [Submodule.coe_neg, map_neg]
      have := hF x x.2
      linear_combination this
    rw [e1, e2, add_zero]
  · intro hp
    obtain ⟨e, he, hee⟩ := Submodule.mem_map.1 hp
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at he
    rw [← hee]
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := e
    show (a, b) ∈ D.Zy
    have hC : ∀ w ∈ D.Wsub ⊔ LinearMap.range D.Fe, D.B (w.1 : V) a + D.B (w.2 : V) b = 0 := by
      intro w hw
      have := he w hw
      rwa [C_apply] at this
    refine ⟨⟨?_, ha⟩, ⟨?_, hb⟩, fun x hx => ?_⟩
    · -- a ∈ 𝔲_π
      show a ∈ D.uπ
      rw [D.uπ_mem]
      intro y hy
      rw [← D.plus_add_minus y, map_add, D.B_symm a (D.plusPart y)]
      rw [D.B_symm a, D.B_kk_ss (D.plusPart_mem y) ha, zero_add]
      have hym : D.minusPart y ∈ D.bπ := D.minusPart_mem_of D.bπ_θ hy
      have := hC (⟨D.minusPart y, D.minusPart_mem y⟩, 0)
        (Submodule.mem_sup_left ⟨hym, zero_mem _⟩)
      simpa [D.B_symm a] using this
    · show b ∈ D.uσ
      rw [D.uσ_mem]
      refine ⟨hb.1, fun y hy => ?_⟩
      have hyh : y ∈ D.h := D.bσ_le hy
      rw [← D.plus_add_minus y, map_add, D.B_symm b (D.plusPart y)]
      rw [D.B_kk_ss (D.plusPart_mem y) hb.2, zero_add]
      have hym : D.minusPart y ∈ D.bσ := D.minusPart_mem_of D.bσ_θ hy
      have hmh : D.minusPart y ∈ D.sH := ⟨D.minusPart_mem_of D.h_θ hyh, D.minusPart_mem y⟩
      have := hC (0, ⟨D.minusPart y, hmh⟩) (Submodule.mem_sup_left ⟨zero_mem _, hym⟩)
      simpa [D.B_symm b] using this
    · have := hC (D.Fe ⟨x, hx⟩) (Submodule.mem_sup_right ⟨_, rfl⟩)
      change D.B x a + D.B ((-(⟨x, hx⟩ : D.sH) : D.sH) : V) b = 0 at this
      simp only [Submodule.coe_neg, map_neg, LinearMap.neg_apply] at this
      show D.B a x - D.B b x = 0
      rw [D.B_symm a, D.B_symm b]
      linear_combination this

variable [FiniteDimensional K V]

/-- `0 → R_y → F → N_y → Z_y^* → 0`: `dim Z_y + dim 𝔰_{H'} = dim N_y + dim R_y`. -/
theorem finrank_Zy_add_sH :
    finrank K D.Zy + finrank K D.sH = finrank K D.Ny + finrank K D.Ry := by
  set W := D.Wsub
  set R := LinearMap.range D.Fe
  have h1 : finrank K D.Zy = finrank K (LinearMap.BilinForm.orthogonal D.C (W ⊔ R)) := by
    rw [D.Zy_eq_map]
    exact (Submodule.equivMapOfInjective D.iE D.iE_injective _).finrank_eq.symm
  have h2 := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := D.C) (W ⊔ R)
  rw [D.C_ker, inf_bot_eq, finrank_bot, add_zero] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq W R
  have h4 : finrank K R = finrank K D.sH := by
    have := (LinearEquiv.ofInjective D.Fe D.Fe_injective).finrank_eq
    exact this.symm
  have h5 : finrank K (W ⊓ R : Submodule K D.E) = finrank K D.Ry := by
    have e1 : W ⊓ R = (LinearMap.ker D.Fq).map D.Fe := by
      rw [inf_comm]
      have : LinearMap.ker D.Fq = W.comap D.Fe := by
        rw [Fq_eq, LinearMap.ker_comp, Submodule.ker_mkQ]
      rw [this, Submodule.map_comap_eq]
    rw [e1]
    have e2 : finrank K ((LinearMap.ker D.Fq).map D.Fe) = finrank K (LinearMap.ker D.Fq) :=
      (Submodule.equivMapOfInjective D.Fe D.Fe_injective _).finrank_eq.symm
    have e3 : finrank K D.Ry = finrank K (LinearMap.ker D.Fq) := by
      unfold Ry
      exact (Submodule.equivMapOfInjective D.sH.subtype D.sH.injective_subtype _).finrank_eq.symm
    omega
  have h6 : finrank K D.Ny + finrank K W = finrank K D.E := Submodule.finrank_quotient_add_finrank W
  have h7 : finrank K D.E = finrank K D.ss + finrank K D.sH := Module.finrank_prod
  rw [h1]
  linarith

/-! ### Corollary 7.3 of [MultOne] -/

theorem finrank_h : finrank K D.h = finrank K D.l + finrank K D.sH := by
  have hdec : D.h = D.l ⊔ D.sH := by
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    rw [← D.plus_add_minus x]
    exact Submodule.add_mem_sup ⟨D.plusPart_mem_of D.h_θ hx, D.plusPart_mem x⟩
      ⟨D.minusPart_mem_of D.h_θ hx, D.minusPart_mem x⟩
  have hdis : D.l ⊓ D.sH = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have e1 := D.mem_kk.1 hx.1.2
    have e2 := D.mem_ss.1 hx.2.2
    rw [e1] at e2
    have : (2 : K) • x = 0 := by rw [two_smul]; nth_rewrite 1 [e2]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have := Submodule.finrank_sup_add_finrank_inf_eq D.l D.sH
  rw [hdis, finrank_bot, ← hdec] at this
  omega

/-- **Corollary 7.3 of [MultOne]**, at a point `y₀` of the open orbit, with `S_0 = dimS0`,
`dim 𝒳 = dimX`, `dim 𝒳_𝔤 = dimXg`, `rk N = dim N_y`.

`openFin` stands for the geometric statement of Corollary 7.3 of [MultOne] (ii), "the orbit
`H'_ℂ y₀` is open in `𝒳_𝔤`
with finite stabilizer"; it is not defined here, and `hopen : openFin ↔ 𝔥'_{y₀} = 0`
is the declared geometric input (orbit dimension `dim 𝔥' − dim 𝔥'_{y₀}`), assumed as stated. In the strongly tempered
case it is the paper's argument; no statement is weakened. `N_𝒞^*` and the conormal fibre are the paper's
identifications `(𝔨'/𝔨'∩𝔟_π)^* = 𝔲_π∩𝔨'`, `(𝔤'/𝔟_π)^* = 𝔲_π` (conventions, not bridged to duals in Lean); only
`Z_y` is proved to have the dual-model dimension (`Zy_eq_map`).

The binders `hX`, `hN`, `hS0`, `hNC` and `hopen` are steps of the printed proof (orbit dimension at
the open orbit with stabilizer `S_0`, `rk N = dim 𝒳_𝔤 - dim 𝒳`, `dim Lie S_0 = dim S_0`, `N_𝒞 = 0`
at the open orbit, and the characterization of an open orbit with finite stabilizer), not separately
stated results; the varieties and the groups are not in the Lean datum: class (iii), formalization
gap D-HCMultiplicityOne-06. (U0) is in the `UDatum` fields `B_symm`, `B_nondeg`, `θ_inv`, `h_nondeg`
(class (i)); the other fields and the instances `CharZero K`, `FiniteDimensional K V` are class (iii)
(D-HCMultiplicityOne-39). Trust: a* (no input; open gaps D-HCMultiplicityOne-06,
D-HCMultiplicityOne-39). -/
theorem cor_openorbitU (dimS0 dimX dimXg : ℕ)
    (hX : dimX + dimS0 = finrank K D.l) (hN : finrank K D.Ny + dimX = dimXg)
    (hS0 : finrank K D.LieS = dimS0) (hNC : D.NstarC = ⊥)
    (openFin : Prop) (hopen : openFin ↔ D.hy = ⊥) :
    -- first assertions
    D.hy ⊓ D.l = D.LieS ∧ D.hy ⊓ D.sH = D.Ry ∧ D.Xi ⊓ D.kk = ⊥ ∧
    -- `e = dim 𝔰_{H'} - rk N = (dim 𝔥' - dim 𝒳_𝔤) - dim S_0`, and `dim Z_y - dim R_y = -e`
    ((finrank K D.sH : ℤ) - finrank K D.Ny = ((finrank K D.h : ℤ) - dimXg) - dimS0) ∧
    ((finrank K D.Zy : ℤ) - finrank K D.Ry = -((finrank K D.sH : ℤ) - finrank K D.Ny)) ∧
    -- (i) strongly tempered: `dim 𝔥' = dim 𝒳_𝔤` gives `dim Z_y - dim R_y = dim S_0`
    (finrank K D.h = dimXg → (finrank K D.Zy : ℤ) - finrank K D.Ry = dimS0) ∧
    -- (ii)
    (finrank K D.h = dimXg →
      ((dimS0 = 0 ∧ D.Zy = ⊥) ↔ (dimS0 = 0 ∧ D.Ry = ⊥)) ∧
      ((dimS0 = 0 ∧ D.Ry = ⊥) ↔ openFin) ∧ (openFin → D.Zy = ⊥ ∧ D.Ry = ⊥)) := by
  have hth := D.thmU_one
  have hZR := D.finrank_Zy_add_sH
  have hh := D.finrank_h
  have hi : (finrank K D.Zy : ℤ) - finrank K D.Ry = -((finrank K D.sH : ℤ) - finrank K D.Ny) := by
    omega
  have he : (finrank K D.sH : ℤ) - finrank K D.Ny = ((finrank K D.h : ℤ) - dimXg) - dimS0 := by
    omega
  refine ⟨hth.2.1, hth.2.2.1, ?_, he, hi, fun hT => by omega, fun hT => ?_⟩
  · -- `Ξ ∩ 𝔨' = 0`: its image under `Φm` is `N_𝒞^* = 0`
    have := D.thmU_two_N
    rw [hNC] at this
    rw [eq_bot_iff]
    intro x hx
    have : D.Φm x ∈ (⊥ : Submodule K (V × V)) := by
      rw [← this]; exact ⟨x, hx, rfl⟩
    have h0 : D.Φm x = 0 := this
    have := D.Φm_injective (h0.trans (map_zero D.Φm).symm)
    simp [this]
  · have hdim : (finrank K D.Zy : ℤ) - finrank K D.Ry = dimS0 := by omega
    have hZ0 : D.Zy = ⊥ ↔ finrank K D.Zy = 0 := (Submodule.finrank_eq_zero).symm
    have hR0 : D.Ry = ⊥ ↔ finrank K D.Ry = 0 := (Submodule.finrank_eq_zero).symm
    have hL0 : D.LieS = ⊥ ↔ dimS0 = 0 := by
      rw [← hS0]; exact (Submodule.finrank_eq_zero).symm
    have hsplit : D.hy = ⊥ ↔ D.LieS = ⊥ ∧ D.Ry = ⊥ := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · rw [← hth.2.1, h]; simp
        · rw [← hth.2.2.1, h]; simp
      · rintro ⟨h1, h2⟩
        rw [hth.2.2.2.1, h1, h2]; simp
    refine ⟨?_, ?_, fun ho => ?_⟩
    · constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, hR0.2 ?_⟩
        rw [hZ0] at h2
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨h1, hZ0.2 ?_⟩
        rw [hR0] at h2
        omega
    · rw [hopen, hsplit, hL0]
    · have h1 := hsplit.1 (hopen.1 ho)
      have h2 := hR0.1 h1.2
      have h3 := hL0.1 h1.1
      refine ⟨hZ0.2 ?_, h1.2⟩
      omega

end UDatum

end AutomorphicPeriods.HCMultiplicityOne.TheoremU
