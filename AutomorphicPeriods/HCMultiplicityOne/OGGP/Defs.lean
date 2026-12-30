module

public import AutomorphicPeriods.HCMultiplicityOne.RS.LP

/-!
# Orthogonal GGP `SO(n,1) × SO(n−1,1)`: the data of Proposition 8.76 of [MultOne] on the RS encoding

Paper label: notation of Proposition 8.76 of [MultOne].

**Encoding.** Proposition 8.76 of [MultOne] works with the RS datum of size `m = n − 1`:
`V = U₁ = V_m ⊕ ℂe₀`, `V_m = U₂`,
`x′` the flag `V_•` of `V_m`, `p ∈ Q(V)` a representative of Theorem 8.6 of [MultOne]. This is
literally the
RS datum `RS.Vec m` of `RS/Datum.lean` (coordinate `0` = `e₀`, coordinates `1, …, m` = `b₁, …, b_m`),
with the representatives `RS.Rep m`. Throughout, the Lean index `n` of `RS.Rep n` is the RS size `m`
there, *not* the OGGP index `n = m + 1`.

* `Etop p` = `E_top(p)`, the maximal isotropic member `W_d = ⟨w₁, …, w_d⟩` of the flag of `p`
  (`= fullFlag p (dd n)`, `Etop_eq_fullFlag`);
* `Vr n` = `V_r = E_top(x′) = ⟨f₁, …, f_r⟩` (coordinates `1, …, r`), `r = ⌊m/2⌋`;
* `Vmr n` = `V_{m−r} = E_top(x′)^⟂ ∩ V_m` (coordinates `1, …, m − r`);
* `prV` = `pr : V → V_m` along `e₀`;
* `Zy p = {ξ ∈ E_top(p) : pr ξ ∈ V_r}`, `Ry p = V_m ∩ E_top(p)^⟂ ∩ V_{m−r}` (display
  after the notation paragraph, from Theorem 7.1 of [MultOne] (3));
* `Pset p ⊆ {0, …, r−1}` = `𝒫(p)` of Lemma 8.75 of [MultOne] (0-based: `a ↔ f_{a+1}`), defined by
  the recursion of Lemma 3;
* `phiRS p` = the cocharacter `φ(p)` constructed in the proof of Theorem 8.10 of [MultOne], made
  explicit: it is
  the witness of `RS.exists_goodPhi` (`RS/LP.lean`), case by case (`psiA + extA`, `phiB1`,
  `phiTop + extB`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.OGGP

open AutomorphicPeriods.HCMultiplicityOne.RS Matrix

/-- `φ(p)`, the cocharacter of the proof of Theorem 8.10 of [MultOne], as the explicit
witness of `RS.exists_goodPhi`: `0` for `n ≤ 1`; case (A) `(S+1)H + φ'`; case (B1)
`∑ (r+1−a) e_a^∨`; case (B2) `φ_top + φ_mid` (`S = dim T_{C'}`, resp. `dim T_{C_mid}`). -/
noncomputable def phiRS : {n : ℕ} → Rep n → Fin (rk n) → ℤ
  | _, .pt => 0
  | _, .line _ => 0
  | _, .A a pos p' => psiA a pos (Nat.card (TCcoords p')) + extA a (phiRS p')
  | _, .B1 s _ _ _ => phiB1 s
  | _, @Rep.B2 m j _ _ pmid => phiTop m j (Nat.card (TCcoords pmid)) + extB m j (phiRS pmid)

/-- `𝒫(p)` (Lemma 8.75 of [MultOne]), 0-based (`a ↔ f_{a+1}`), by the recursion of Lemma 3:
* `m ≤ 1`: `∅`;
* (A), `W₁ = ℂf_j`, `k = |j|`: `{k if j > 0} ∪ 𝒫(p′)` (transported by `sA`);
* (B1): `{a_i : ε_i = +1}` (`a_i = σ(i)+1`);
* (B2), `W₁ = ℂw_{jj}`: `{a < jj : ε_a = +1} ∪ 𝒫(p_mid)` (transported by `sB`). -/
def Pset : {n : ℕ} → Rep n → Set (Fin (rk n))
  | _, .pt => ∅
  | _, .line _ => ∅
  | _, @Rep.A m a pos p' => (if pos then {aA m a} else ∅) ∪ sA m a '' Pset p'
  | _, .B1 _ _ σ ε => {c | ∃ k, ((σ k : ℕ) = c) ∧ ε k = true}
  | _, @Rep.B2 m j ins _ pmid =>
      {c | ∃ h : (c : ℕ) < j, (ins ⟨c, h⟩).2 = true} ∪ sB m j '' Pset pmid

/-- `E_top(p) = W_d`, the maximal isotropic member of the flag of `p`. -/
noncomputable def Etop {n : ℕ} (p : Rep n) : Submodule ℂ (Vec n) :=
  Submodule.span ℂ {v | v ∈ flagVecs p}

/-- The coordinate subspace of vectors supported on coordinates `lo ≤ x ≤ hi`. -/
def coordSub (n lo hi : ℕ) : Submodule ℂ (Vec n) where
  carrier := {v | ∀ x : Fin (n + 1), v x ≠ 0 → lo ≤ (x : ℕ) ∧ (x : ℕ) ≤ hi}
  add_mem' := by
    intro u v hu hv x hx
    by_cases h : u x = 0
    · exact hv x (by simpa [h] using hx)
    · exact hu x h
  zero_mem' := by intro x hx; simp at hx
  smul_mem' := by
    intro c v hv x hx
    exact hv x (fun h => hx (by simp [h]))

/-- `V_r = E_top(x′) = ⟨f₁, …, f_r⟩`, `r = ⌊n/2⌋`. -/
def Vr (n : ℕ) : Submodule ℂ (Vec n) := coordSub n 1 (rk n)

/-- `V_{m−r} = ⟨b₁, …, b_{m−r}⟩ = E_top(x′)^⟂ ∩ V_m`. -/
def Vmr (n : ℕ) : Submodule ℂ (Vec n) := coordSub n 1 (n - rk n)

/-- `pr : V → V_m` along `e₀`. -/
def prV (n : ℕ) (v : Vec n) : Vec n := fun x => if (x : ℕ) = 0 then 0 else v x

/-- `Z_y = {ξ ∈ E_top(p) : pr ξ ∈ V_r}` (Proposition 8.76 of [MultOne], from Theorem 7.1 of [MultOne]
(3)). -/
noncomputable def Zy {n : ℕ} (p : Rep n) : Set (Vec n) := {ξ | ξ ∈ Etop p ∧ prV n ξ ∈ Vr n}

/-- `R_y = V_m ∩ E_top(p)^⟂ ∩ V_{m−r}` (Proposition 8.76 of [MultOne], from Theorem 7.1 of [MultOne]
(3)). -/
noncomputable def Ry {n : ℕ} (p : Rep n) : Set (Vec n) := {v | v ∈ Vmr n ∧ v ∈ orth n (Etop p)}

/-- The coordinate span `⟨f_{a+1} : a ∈ 𝒫(p)⟩`. -/
noncomputable def Pspan {n : ℕ} (p : Rep n) : Submodule ℂ (Vec n) :=
  Submodule.span ℂ ((fun a : Fin (rk n) => fvec n ((a : ℕ) + 1) true) '' Pset p)

/-- "`⟨φ, β⟩ ≥ c` for every `T_C`-weight `β` of the `T_C`-stable space `S ⊆ V`", in support form
(as `RS.PairsGE` for matrices): every non-zero coordinate `x` of every `ξ ∈ S` has
`⟨φ, wt x⟩ ≥ c`. -/
def VecPairsGE {n : ℕ} (φ : Fin (rk n) → ℤ) (S : Set (Vec n)) (c : ℤ) : Prop :=
  ∀ ξ ∈ S, ∀ x, ξ x ≠ 0 → c ≤ pair n φ x

lemma Etop_eq_fullFlag {n : ℕ} (p : Rep n) : Etop p = fullFlag p (dd n) := by
  unfold fullFlag Etop
  rw [ite_eq_left (le_refl (dd n)), ← flagVecs_length p, List.take_length]

end AutomorphicPeriods.HCMultiplicityOne.OGGP
