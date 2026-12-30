module

public import Mathlib

/-!
# Theorem 7.1 of [MultOne] — conormal fibre and stabilizer, `Ξ_y`

Theorem U is linear algebra for a `θ`-stable configuration in `𝔤'` and is formalized as such. The Lie
algebra structure enters the paper's proof only through the following facts, which are therefore fields of
`UDatum` and not proved here (each with its locator):

* (U0): a non-degenerate symmetric form `B` on `𝔤'`, `θ`-invariant, non-degenerate on `𝔥'`
  (`B_nondeg`, `θ_inv`, `h_nondeg`); `pr` is the orthogonal projection onto `𝔥'`, given by its three defining
  properties (`pr_mem`, `pr_id`, `pr_B`; it is unique, `pr_unique`);
* `𝔟_π`, `𝔟_σ` are `θ`-stable, `𝔟_σ ⊆ 𝔥'` (`bπ_θ`, `bσ_θ`, `bσ_le`), and `𝔲 = 𝔟^⊥` for a Borel subalgebra
  (`uπ_mem`, `uσ_mem`; "as `𝔟^⊥ = 𝔲` for every Borel subalgebra", proof of Theorem U (2)).

Notation: `kk = 𝔨'`, `ss = 𝔰'` (the `±1` eigenspaces of `θ`), `l = 𝔩' = 𝔥' ∩ 𝔨'`, `sH = 𝔰_{H'} = 𝔥' ∩ 𝔰'`,
`hy = 𝔥'_y = 𝔥' ∩ 𝔟_π ∩ 𝔟_σ`, `Xi = Ξ_y = {ξ ∈ 𝔲_π : pr ξ ∈ 𝔲_σ}`.

Models of the geometric objects (all `T_𝒞`-equivariant maps are induced by symmetries `g`, see `USymm`):
* `LieS = Lie S_𝒞` is *defined* as `𝔩' ∩ 𝔟_π ∩ 𝔟_σ`: this is the first line of the proof of (1) (the stabilizer of
  `y_π` in `𝔤'` is `𝔟_π`, and `G_0` acts through `L_ℂ` with Lie algebra `𝔩'` embedded diagonally);
* `Ny = N_y = 𝔰'/(𝔰' ∩ 𝔟_π) ⊕ 𝔰_{H'}/(𝔰_{H'} ∩ 𝔟_σ)` is the quotient `(ss × sH)/W`; `Fq : sH → Ny`,
  `x ↦ (x, -x)` is `F`, and `Ry = R_y = ker F` (Section 5.2 of [MultOne]);
* the dual spaces are identified with subspaces of `𝔲` by the form, as in the paper (`(𝔤'/𝔟_π)^* = 𝔲_π`):
  `NstarC = N_𝒞^*` is the annihilator of `T_y 𝒞 = {(x, x) : x ∈ 𝔩'}` in `T_y^* 𝒳 = (𝔲_π ∩ 𝔨') ⊕ (𝔲_σ ∩ 𝔩')`,
  `Zy = ker(N_y^* → F^*)` with `N_y^* = (𝔲_π ∩ 𝔰') ⊕ (𝔲_σ ∩ 𝔰_{H'})`, `Conormal` is the annihilator of the
  tangent space `{(x, x) : x ∈ 𝔥'}` of `H'_ℂ y` in `𝔲_π ⊕ 𝔲_σ`. (`OpenOrbit.lean` bridges the model of
  `Zy` to the dual of `Ny`.)
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.TheoremU

/-- The linear-algebra datum of Theorem U (see the module docstring for what each field stands for), in the
setting of Section 7.1 of [MultOne]: `B_symm`, `B_nondeg`, `θ_inv`, `h_nondeg` are (U0). -/
structure UDatum (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V] where
  B : V →ₗ[K] V →ₗ[K] K
  θ : V →ₗ[K] V
  h : Submodule K V
  pr : V →ₗ[K] V
  bπ : Submodule K V
  bσ : Submodule K V
  uπ : Submodule K V
  uσ : Submodule K V
  B_symm : ∀ x y, B x y = B y x
  B_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0
  θ_invol : ∀ x, θ (θ x) = x
  θ_inv : ∀ x y, B (θ x) (θ y) = B x y
  h_θ : ∀ x ∈ h, θ x ∈ h
  h_nondeg : ∀ x ∈ h, (∀ y ∈ h, B x y = 0) → x = 0
  pr_mem : ∀ x, pr x ∈ h
  pr_id : ∀ x ∈ h, pr x = x
  pr_B : ∀ x, ∀ y ∈ h, B (pr x) y = B x y
  bπ_θ : ∀ x ∈ bπ, θ x ∈ bπ
  bσ_θ : ∀ x ∈ bσ, θ x ∈ bσ
  bσ_le : bσ ≤ h
  uπ_mem : ∀ x, x ∈ uπ ↔ ∀ y ∈ bπ, B x y = 0
  uσ_mem : ∀ x, x ∈ uσ ↔ x ∈ h ∧ ∀ y ∈ bσ, B x y = 0

namespace UDatum

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (D : UDatum K V)

/-- `𝔨'`, the `+1`-eigenspace of `θ`. -/
def kk : Submodule K V := LinearMap.ker (D.θ - LinearMap.id)
/-- `𝔰'`, the `-1`-eigenspace of `θ`. -/
def ss : Submodule K V := LinearMap.ker (D.θ + LinearMap.id)
/-- `𝔩' = 𝔥' ∩ 𝔨'`. -/
def l : Submodule K V := D.h ⊓ D.kk
/-- `𝔰_{H'} = 𝔥' ∩ 𝔰'`. -/
def sH : Submodule K V := D.h ⊓ D.ss
/-- `𝔥'_y = 𝔥' ∩ 𝔟_π ∩ 𝔟_σ`. -/
def hy : Submodule K V := D.h ⊓ D.bπ ⊓ D.bσ
/-- `𝔩' ∩ 𝔟_π ∩ 𝔟_σ`, in the paper identified with the Lie algebra of `S_𝒞` (first line of the proof of
Theorem U (1)). -/
def LieS : Submodule K V := D.l ⊓ D.bπ ⊓ D.bσ
/-- `Ξ_y = {ξ ∈ 𝔲_π : pr ξ ∈ 𝔲_σ}`. -/
def Xi : Submodule K V := D.uπ ⊓ D.uσ.comap D.pr

theorem mem_kk {x : V} : x ∈ D.kk ↔ D.θ x = x := by simp [kk, sub_eq_zero]
theorem mem_ss {x : V} : x ∈ D.ss ↔ D.θ x = -x := by simp [ss, add_eq_zero_iff_eq_neg]

/-- `𝔨' ⊥ 𝔰'`. -/
theorem B_kk_ss {x y : V} (hx : x ∈ D.kk) (hy : y ∈ D.ss) : D.B x y = 0 := by
  have h1 := D.θ_inv x y
  rw [D.mem_kk.1 hx, D.mem_ss.1 hy] at h1
  simp only [map_neg] at h1
  have h2 : (2 : K) * D.B x y = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The `±`-parts of a vector. -/
def plusPart (x : V) : V := (2 : K)⁻¹ • (x + D.θ x)
def minusPart (x : V) : V := (2 : K)⁻¹ • (x - D.θ x)

theorem plusPart_mem (x : V) : D.plusPart x ∈ D.kk := by
  rw [mem_kk]; simp [plusPart, D.θ_invol, add_comm]
theorem minusPart_mem (x : V) : D.minusPart x ∈ D.ss := by
  rw [mem_ss]; simp [minusPart, D.θ_invol, ← smul_neg, neg_sub]
theorem plus_add_minus (x : V) : D.plusPart x + D.minusPart x = x := by
  simp only [plusPart, minusPart, ← smul_add]
  rw [show x + D.θ x + (x - D.θ x) = (2 : K) • x by rw [two_smul]; abel, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

theorem plusPart_mem_of {S : Submodule K V} (hS : ∀ x ∈ S, D.θ x ∈ S) {x : V} (hx : x ∈ S) :
    D.plusPart x ∈ S := Submodule.smul_mem _ _ (S.add_mem hx (hS x hx))
theorem minusPart_mem_of {S : Submodule K V} (hS : ∀ x ∈ S, D.θ x ∈ S) {x : V} (hx : x ∈ S) :
    D.minusPart x ∈ S := Submodule.smul_mem _ _ (S.sub_mem hx (hS x hx))

/-- `pr` is `θ`-equivariant. -/
theorem pr_θ (x : V) : D.θ (D.pr x) = D.pr (D.θ x) := by
  have key : ∀ a b : V, D.B (D.θ a) b = D.B a (D.θ b) := fun a b => by
    have := D.θ_inv a (D.θ b); rwa [D.θ_invol] at this
  have hd : D.θ (D.pr x) - D.pr (D.θ x) ∈ D.h :=
    D.h.sub_mem (D.h_θ _ (D.pr_mem x)) (D.pr_mem _)
  have := D.h_nondeg _ hd fun y hy => by
    have e : D.B (D.θ (D.pr x)) y = D.B (D.pr (D.θ x)) y :=
      calc D.B (D.θ (D.pr x)) y = D.B (D.pr x) (D.θ y) := key _ _
        _ = D.B x (D.θ y) := D.pr_B x (D.θ y) (D.h_θ y hy)
        _ = D.B (D.θ x) y := (key x y).symm
        _ = D.B (D.pr (D.θ x)) y := (D.pr_B (D.θ x) y hy).symm
    rw [map_sub, LinearMap.sub_apply, e, sub_self]
  exact sub_eq_zero.1 this

theorem pr_kk {x : V} (hx : x ∈ D.kk) : D.pr x ∈ D.l :=
  ⟨D.pr_mem x, D.mem_kk.2 (by rw [D.pr_θ, D.mem_kk.1 hx])⟩
theorem pr_ss {x : V} (hx : x ∈ D.ss) : D.pr x ∈ D.sH :=
  ⟨D.pr_mem x, D.mem_ss.2 (by rw [D.pr_θ, D.mem_ss.1 hx, map_neg])⟩

/-- `pr` is the unique map with its three properties. -/
theorem pr_unique (p : V →ₗ[K] V) (hm : ∀ x, p x ∈ D.h) (hB : ∀ x, ∀ y ∈ D.h, D.B (p x) y = D.B x y)
    (x : V) : p x = D.pr x :=
  sub_eq_zero.1 (D.h_nondeg _ (D.h.sub_mem (hm x) (D.pr_mem x)) fun y hy => by
    rw [map_sub, LinearMap.sub_apply, hB _ _ hy, D.pr_B _ _ hy, sub_self])

/-- (U0) restricted to `𝔩'`. -/
theorem l_nondeg {x : V} (hx : x ∈ D.l) (h0 : ∀ y ∈ D.l, D.B x y = 0) : x = 0 := by
  refine D.h_nondeg x hx.1 fun y hy => ?_
  rw [← D.plus_add_minus y, map_add, D.B_kk_ss hx.2 (D.minusPart_mem y), add_zero]
  exact h0 _ ⟨D.plusPart_mem_of D.h_θ hy, D.plusPart_mem y⟩

/-- (U0) restricted to `𝔰_{H'}`. -/
theorem sH_nondeg {x : V} (hx : x ∈ D.sH) (h0 : ∀ y ∈ D.sH, D.B x y = 0) : x = 0 := by
  refine D.h_nondeg x hx.1 fun y hy => ?_
  rw [← D.plus_add_minus y, map_add, D.B_symm x (D.plusPart y),
    D.B_kk_ss (D.plusPart_mem y) hx.2, zero_add]
  exact h0 _ ⟨D.minusPart_mem_of D.h_θ hy, D.minusPart_mem y⟩

/-! ### Theorem U -/

/-- The three maps `ξ ↦ (ξ, -pr ξ)`, `ξ ↦ (ξ, pr ξ)` into `𝔲_π ⊕ 𝔲_σ ⊆ 𝔤' × 𝔤'`. -/
def Φm : V →ₗ[K] V × V := LinearMap.prod LinearMap.id (-D.pr)
def Φp : V →ₗ[K] V × V := LinearMap.prod LinearMap.id D.pr

theorem Φm_injective : Function.Injective D.Φm := fun x y hxy => by
  simpa [Φm] using congrArg Prod.fst hxy
theorem Φp_injective : Function.Injective D.Φp := fun x y hxy => by
  simpa [Φp] using congrArg Prod.fst hxy

/-- `T_y^* 𝒳 = (𝔲_π ∩ 𝔨') ⊕ (𝔲_σ ∩ 𝔩')` and `N_𝒞^*`, its annihilator of `T_y 𝒞 = {(x,x) : x ∈ 𝔩'}`. -/
def NstarC : Submodule K (V × V) where
  carrier := {p | p.1 ∈ D.uπ ⊓ D.kk ∧ p.2 ∈ D.uσ ⊓ D.l ∧ ∀ x ∈ D.l, D.B p.1 x + D.B p.2 x = 0}
  add_mem' := by
    rintro p q ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    exact ⟨add_mem a1 b1, add_mem a2 b2, fun x hx => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      linear_combination a3 x hx + b3 x hx⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, fun x _ => by simp⟩
  smul_mem' := by
    rintro c p ⟨a1, a2, a3⟩
    exact ⟨Submodule.smul_mem _ c a1, Submodule.smul_mem _ c a2, fun x hx => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination c * a3 x hx⟩

/-- `Z_y = ker(N_y^* → F^*)` with `N_y^* = (𝔲_π ∩ 𝔰') ⊕ (𝔲_σ ∩ 𝔰_{H'})`: the pairs with
`⟨ξ₁, x⟩ - ⟨ξ₂, x⟩ = 0` for `x ∈ 𝔰_{H'}` (pairing with `F x = (x, -x)`). -/
def Zy : Submodule K (V × V) where
  carrier := {p | p.1 ∈ D.uπ ⊓ D.ss ∧ p.2 ∈ D.uσ ⊓ D.sH ∧ ∀ x ∈ D.sH, D.B p.1 x - D.B p.2 x = 0}
  add_mem' := by
    rintro p q ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    exact ⟨add_mem a1 b1, add_mem a2 b2, fun x hx => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      linear_combination a3 x hx + b3 x hx⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, fun x _ => by simp⟩
  smul_mem' := by
    rintro c p ⟨a1, a2, a3⟩
    exact ⟨Submodule.smul_mem _ c a1, Submodule.smul_mem _ c a2, fun x hx => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination c * a3 x hx⟩

/-- The conormal fibre `(T^*_{H'_ℂ y} 𝒳_𝔤)_y ⊆ 𝔲_π ⊕ 𝔲_σ`: the annihilator of `{(x, x) : x ∈ 𝔥'}`. -/
def Conormal : Submodule K (V × V) where
  carrier := {p | p.1 ∈ D.uπ ∧ p.2 ∈ D.uσ ∧ ∀ x ∈ D.h, D.B p.1 x + D.B p.2 x = 0}
  add_mem' := by
    rintro p q ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    exact ⟨add_mem a1 b1, add_mem a2 b2, fun x hx => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      linear_combination a3 x hx + b3 x hx⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, fun x _ => by simp⟩
  smul_mem' := by
    rintro c p ⟨a1, a2, a3⟩
    exact ⟨Submodule.smul_mem _ c a1, Submodule.smul_mem _ c a2, fun x hx => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination c * a3 x hx⟩

/-- `N_y = 𝔰'/(𝔰' ∩ 𝔟_π) ⊕ 𝔰_{H'}/(𝔰_{H'} ∩ 𝔟_σ)` as `(𝔰' × 𝔰_{H'}) / (𝔟_π ∩ 𝔰') × (𝔟_σ ∩ 𝔰_{H'})`. -/
def Wsub : Submodule K (D.ss × D.sH) :=
  (D.bπ.comap D.ss.subtype).prod (D.bσ.comap D.sH.subtype)

abbrev Ny : Type _ := (D.ss × D.sH) ⧸ D.Wsub

/-- `F : 𝔰_{H'} → N_y`, `x ↦ (x, -x)`. -/
def Fq : D.sH →ₗ[K] D.Ny :=
  D.Wsub.mkQ ∘ₗ LinearMap.prod (Submodule.inclusion (inf_le_right : D.sH ≤ D.ss)) (-LinearMap.id)

/-- `R_y = ker F ⊆ 𝔰_{H'}`, viewed in `𝔤'`. -/
def Ry : Submodule K V := (LinearMap.ker D.Fq).map D.sH.subtype

theorem mem_Ry {x : V} : x ∈ D.Ry ↔ x ∈ D.sH ∧ x ∈ D.bπ ∧ x ∈ D.bσ := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h0 : D.Fq z = 0 := hz
    simp only [Fq, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h0
    simp only [Wsub, Submodule.mem_prod, Submodule.mem_comap, LinearMap.prod_apply, Function.prod,
      Submodule.coe_subtype, LinearMap.neg_apply, LinearMap.id_apply] at h0
    refine ⟨z.2, h0.1, ?_⟩
    simpa using h0.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨x, h1⟩, ?_, rfl⟩
    show D.Fq ⟨x, h1⟩ = 0
    simp only [Fq, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    simp only [Wsub, Submodule.mem_prod, Submodule.mem_comap, LinearMap.prod_apply, Function.prod,
      Submodule.coe_subtype, LinearMap.neg_apply, LinearMap.id_apply]
    exact ⟨h2, by simpa using h3⟩

/-- **Theorem U** (Theorem 7.1 of [MultOne]), (1): `𝔥'_y` is `θ`-stable, `𝔥'_y ∩ 𝔩' = Lie S_𝒞` and
`𝔥'_y ∩ 𝔰_{H'} = R_y`;
in particular `𝔥'_y = Lie S_𝒞 ⊕ R_y`. `LieS` is defined by the first line of the printed proof
(data-encoding gap D-HCMultiplicityOne-39). Counterparts: `thmU_two_N`, `thmU_two_Z` ((2)), `thmU_three` ((3)),
`finrank_NstarC_add_Zy` (first assertion of "In particular", on dimensions only; omitted part,
D-HCMultiplicityOne-39). Trust: a* (open gap D-HCMultiplicityOne-39). -/
theorem thmU_one :
    (∀ x ∈ D.hy, D.θ x ∈ D.hy) ∧ D.hy ⊓ D.l = D.LieS ∧ D.hy ⊓ D.sH = D.Ry ∧
      D.hy = D.LieS ⊔ D.Ry ∧ Disjoint D.LieS D.Ry := by
  have hθ : ∀ x ∈ D.hy, D.θ x ∈ D.hy := fun x ⟨⟨hh, hp⟩, hs⟩ =>
    ⟨⟨D.h_θ x hh, D.bπ_θ x hp⟩, D.bσ_θ x hs⟩
  have hL : D.hy ⊓ D.l = D.LieS := by
    ext x
    simp only [hy, l, LieS, Submodule.mem_inf]
    tauto
  have hR : D.hy ⊓ D.sH = D.Ry := by
    ext x
    rw [mem_Ry]
    simp only [hy, sH, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩; exact ⟨⟨h1, h5⟩, h2, h3⟩
    · rintro ⟨⟨h1, h5⟩, h2, h3⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h1, h5⟩
  refine ⟨hθ, hL, hR, ?_, ?_⟩
  · rw [← hL, ← hR]
    ext x
    constructor
    · intro hx
      have h1 : D.plusPart x ∈ D.hy ⊓ D.l :=
        ⟨D.plusPart_mem_of hθ hx, D.plusPart_mem_of D.h_θ hx.1.1, D.plusPart_mem x⟩
      have h2 : D.minusPart x ∈ D.hy ⊓ D.sH :=
        ⟨D.minusPart_mem_of hθ hx, D.minusPart_mem_of D.h_θ hx.1.1, D.minusPart_mem x⟩
      rw [← D.plus_add_minus x]
      exact Submodule.add_mem_sup h1 h2
    · intro hx
      have hle : D.hy ⊓ D.l ⊔ D.hy ⊓ D.sH ≤ D.hy := sup_le inf_le_left inf_le_left
      exact hle hx
  · rw [Submodule.disjoint_def]
    intro x hl hr
    have h1 : x ∈ D.kk := hl.1.1.2
    have h2 : x ∈ D.ss := ((D.mem_Ry).1 hr).1.2
    have : D.θ x = x := D.mem_kk.1 h1
    have h3 := D.mem_ss.1 h2
    rw [this] at h3
    have : (2 : K) • x = 0 := by rw [two_smul]; nth_rewrite 1 [h3]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero


theorem Φm_apply (x : V) : D.Φm x = (x, -D.pr x) := rfl
theorem Φp_apply (x : V) : D.Φp x = (x, D.pr x) := rfl

theorem mem_Xi {x : V} : x ∈ D.Xi ↔ x ∈ D.uπ ∧ D.pr x ∈ D.uσ := Iff.rfl

/-- **Theorem U** (2), first half: `ξ ↦ (ξ, -pr ξ)` maps `Ξ_y ∩ 𝔨'` onto `N_𝒞^*`, injectively. -/
theorem thmU_two_N : (D.Xi ⊓ D.kk).map D.Φm = D.NstarC := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨ξ, ⟨hX, hk⟩, he⟩
    rw [Φm_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨⟨hX.1, hk⟩, ⟨neg_mem hX.2, neg_mem (D.pr_kk hk)⟩, fun x hx => ?_⟩
    simp only [map_neg, LinearMap.neg_apply, D.pr_B ξ x hx.1]; ring
  · rintro ⟨h1, ⟨h2u, h2l⟩, h3⟩
    have h1' : a ∈ D.uπ ⊓ D.kk := h1
    have hd : b + D.pr a = 0 := by
      refine D.l_nondeg (add_mem h2l (D.pr_kk h1'.2)) fun x hx => ?_
      rw [map_add, LinearMap.add_apply, D.pr_B a x hx.1]
      have := h3 x hx
      simp only at this
      linear_combination this
    have hb : b = -D.pr a := eq_neg_of_add_eq_zero_left hd
    refine ⟨a, ⟨⟨h1'.1, ?_⟩, h1'.2⟩, ?_⟩
    · have : D.pr a = -b := by rw [hb, neg_neg]
      show D.pr a ∈ D.uσ
      rw [this]; exact neg_mem h2u
    · rw [Φm_apply, hb]

/-- **Theorem U** (2), second half: `ξ ↦ (ξ, pr ξ)` maps `Ξ_y ∩ 𝔰'` onto `Z_y`, injectively. -/
theorem thmU_two_Z : (D.Xi ⊓ D.ss).map D.Φp = D.Zy := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨ξ, ⟨hX, hk⟩, he⟩
    rw [Φp_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨⟨hX.1, hk⟩, ⟨hX.2, D.pr_ss hk⟩, fun x hx => ?_⟩
    simp only [D.pr_B ξ x hx.1]; ring
  · rintro ⟨h1, ⟨h2u, h2l⟩, h3⟩
    have h1' : a ∈ D.uπ ⊓ D.ss := h1
    have hd : b - D.pr a = 0 := by
      refine D.sH_nondeg (sub_mem h2l (D.pr_ss h1'.2)) fun x hx => ?_
      rw [map_sub, LinearMap.sub_apply, D.pr_B a x hx.1]
      have := h3 x hx
      simp only at this
      linear_combination -this
    have hb : b = D.pr a := sub_eq_zero.1 hd
    refine ⟨a, ⟨⟨h1'.1, ?_⟩, h1'.2⟩, ?_⟩
    · show D.pr a ∈ D.uσ
      rw [← hb]; exact h2u
    · rw [Φp_apply, hb]

/-- **Theorem U** (3): `ξ ↦ (ξ, -pr ξ)` maps `Ξ_y` onto the conormal fibre, injectively. -/
theorem thmU_three : D.Xi.map D.Φm = D.Conormal := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨ξ, hX, he⟩
    rw [Φm_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨hX.1, neg_mem hX.2, fun x hx => ?_⟩
    simp only [map_neg, LinearMap.neg_apply, D.pr_B ξ x hx]; ring
  · rintro ⟨h1, h2, h3⟩
    have hd : b + D.pr a = 0 := by
      refine D.h_nondeg _ (add_mem ((D.uσ_mem b).1 h2).1 (D.pr_mem a)) fun x hx => ?_
      rw [map_add, LinearMap.add_apply, D.pr_B a x hx]
      have := h3 x hx
      simp only at this
      linear_combination this
    have hb : b = -D.pr a := eq_neg_of_add_eq_zero_left hd
    refine ⟨a, ⟨h1, ?_⟩, ?_⟩
    · have : D.pr a = -b := by rw [hb, neg_neg]
      show D.pr a ∈ D.uσ
      rw [this]; exact neg_mem h2
    · rw [Φm_apply, hb]

/-- `Ξ_y` is `θ`-stable, `Ξ_y = (Ξ_y ∩ 𝔨') ⊕ (Ξ_y ∩ 𝔰')`. -/
theorem Xi_decomp : D.Xi = D.Xi ⊓ D.kk ⊔ D.Xi ⊓ D.ss ∧ Disjoint (D.Xi ⊓ D.kk) (D.Xi ⊓ D.ss) := by
  have hθ : ∀ x ∈ D.Xi, D.θ x ∈ D.Xi := by
    intro x hx
    have huπ : ∀ x ∈ D.uπ, D.θ x ∈ D.uπ := fun x hx => by
      rw [D.uπ_mem] at hx ⊢
      intro y hy
      have := hx (D.θ y) (D.bπ_θ y hy)
      rwa [← D.θ_inv, D.θ_invol] at this
    have huσ : ∀ x ∈ D.uσ, D.θ x ∈ D.uσ := fun x hx => by
      rw [D.uσ_mem] at hx ⊢
      refine ⟨D.h_θ x hx.1, fun y hy => ?_⟩
      have := hx.2 (D.θ y) (D.bσ_θ y hy)
      rwa [← D.θ_inv, D.θ_invol] at this
    exact ⟨huπ x hx.1, by show D.pr (D.θ x) ∈ D.uσ; rw [← D.pr_θ]; exact huσ _ hx.2⟩
  refine ⟨le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left), ?_⟩
  · rw [← D.plus_add_minus x]
    exact Submodule.add_mem_sup ⟨D.plusPart_mem_of hθ hx, D.plusPart_mem x⟩
      ⟨D.minusPart_mem_of hθ hx, D.minusPart_mem x⟩
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    have e1 := D.mem_kk.1 h1.2
    have e2 := D.mem_ss.1 h2.2
    rw [e1] at e2
    have : (2 : K) • x = 0 := by rw [two_smul]; nth_rewrite 1 [e2]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- `N_𝒞^* ⊕ Z_y ≅ (T^*_{H'_ℂ y} 𝒳_𝔤)_y`, on dimensions (the `T_𝒞`-module statement is not formalized; the equivariance of the maps is
`USymm.Φm_equivariant`, `USymm.Φp_equivariant`). -/
theorem finrank_NstarC_add_Zy [FiniteDimensional K V] :
    Module.finrank K D.NstarC + Module.finrank K D.Zy = Module.finrank K D.Conormal := by
  have e1 := (Submodule.equivMapOfInjective D.Φm D.Φm_injective (D.Xi ⊓ D.kk)).finrank_eq
  have e2 := (Submodule.equivMapOfInjective D.Φp D.Φp_injective (D.Xi ⊓ D.ss)).finrank_eq
  have e3 := (Submodule.equivMapOfInjective D.Φm D.Φm_injective D.Xi).finrank_eq
  rw [D.thmU_two_N] at e1
  rw [D.thmU_two_Z] at e2
  rw [D.thmU_three] at e3
  have h := Submodule.finrank_sup_add_finrank_inf_eq (D.Xi ⊓ D.kk) (D.Xi ⊓ D.ss)
  rw [(D.Xi_decomp).2.eq_bot, ← (D.Xi_decomp).1] at h
  simp only [finrank_bot, add_zero] at h
  omega

/-- A symmetry of the datum: an automorphism of `𝔤'` preserving `B`, commuting with `θ`, and preserving
`𝔥'`, `𝔟_π`, `𝔟_σ`. The torus `T_𝒞` acts on `𝔤'` through such automorphisms (it fixes `y`, acts through
`L'_ℂ ⊆ K'_ℂ`, and preserves `𝔥'`, `𝔟_π`, `𝔟_σ`; [MultOne], §Setting). -/
structure USymm (D : UDatum K V) where
  g : V ≃ₗ[K] V
  g_B : ∀ x y, D.B (g x) (g y) = D.B x y
  g_θ : ∀ x, g (D.θ x) = D.θ (g x)
  g_h : ∀ x, g x ∈ D.h ↔ x ∈ D.h
  g_bπ : ∀ x, g x ∈ D.bπ ↔ x ∈ D.bπ
  g_bσ : ∀ x, g x ∈ D.bσ ↔ x ∈ D.bσ

namespace USymm

variable {D} (S : USymm D)

/-- `pr` is `S`-equivariant. -/
theorem g_pr (x : V) : S.g (D.pr x) = D.pr (S.g x) := by
  have hd : S.g (D.pr x) - D.pr (S.g x) ∈ D.h :=
    D.h.sub_mem ((S.g_h _).2 (D.pr_mem x)) (D.pr_mem _)
  refine sub_eq_zero.1 (D.h_nondeg _ hd fun y hy => ?_)
  have hy' : S.g.symm y ∈ D.h := (S.g_h _).1 (by simpa using hy)
  have e : D.B (S.g (D.pr x)) y = D.B (D.pr (S.g x)) y := by
    calc D.B (S.g (D.pr x)) y = D.B (S.g (D.pr x)) (S.g (S.g.symm y)) := by simp
      _ = D.B (D.pr x) (S.g.symm y) := S.g_B _ _
      _ = D.B x (S.g.symm y) := D.pr_B x _ hy'
      _ = D.B (S.g x) (S.g (S.g.symm y)) := (S.g_B _ _).symm
      _ = D.B (S.g x) y := by simp
      _ = D.B (D.pr (S.g x)) y := (D.pr_B _ _ hy).symm
  rw [map_sub, LinearMap.sub_apply, e, sub_self]

theorem kk_stable {x : V} (hx : x ∈ D.kk) : S.g x ∈ D.kk := by
  rw [D.mem_kk] at *; rw [← S.g_θ, hx]
theorem ss_stable {x : V} (hx : x ∈ D.ss) : S.g x ∈ D.ss := by
  rw [D.mem_ss] at *; rw [← S.g_θ, hx, map_neg]

theorem Xi_stable {x : V} (hx : x ∈ D.Xi) : S.g x ∈ D.Xi := by
  obtain ⟨h1, h2⟩ := hx
  have h1 : x ∈ D.uπ := h1
  refine ⟨?_, ?_⟩
  · show S.g x ∈ D.uπ
    rw [D.uπ_mem] at h1 ⊢
    intro y hy
    have := h1 (S.g.symm y) ((S.g_bπ _).1 (by simpa using hy))
    rw [← S.g_B, LinearEquiv.apply_symm_apply] at this
    exact this
  · show D.pr (S.g x) ∈ D.uσ
    rw [← S.g_pr]
    have h2' : D.pr x ∈ D.uσ := h2
    rw [D.uσ_mem] at h2' ⊢
    refine ⟨(S.g_h _).2 h2'.1, fun y hy => ?_⟩
    have := h2'.2 (S.g.symm y) ((S.g_bσ _).1 (by simpa using hy))
    rw [← S.g_B, LinearEquiv.apply_symm_apply] at this
    exact this

/-- The identifications `Φm`, `Φp` of Theorem U (2), (3) are `S`-equivariant, hence `T_𝒞`-equivariant. -/
theorem Φm_equivariant (x : V) : D.Φm (S.g x) = Prod.map S.g S.g (D.Φm x) := by
  simp [UDatum.Φm_apply, S.g_pr]
theorem Φp_equivariant (x : V) : D.Φp (S.g x) = Prod.map S.g S.g (D.Φp x) := by
  simp [UDatum.Φp_apply, S.g_pr]

end USymm

end UDatum

end AutomorphicPeriods.HCMultiplicityOne.TheoremU
