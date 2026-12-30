module

public import Mathlib
public import AutomorphicPeriods.Common.Instances

/-!
# The Rankin–Selberg datum of size `n` (Section 2.3 of [MultOne])

Definitions only (no `sorry`): the concrete coordinate model used for
Theorem 8.6 of [MultOne] and Theorem 8.10 of [MultOne].

**Coordinates.** `V = ℂ^{n+1}` with coordinate index `x : Fin (n+1)`: `x = 0` is `e₀`, `x = i`
(`1 ≤ i ≤ n`) is `bᵢ`, where
`(b₁,…,bₙ) = (f₁,…,f_r,[f₀],f_{-r},…,f_{-1})`, `r = ⌊n/2⌋`.
So `f_a = b_a` (coordinate `a`), `f_{-a} = b_{n+1-a}` (coordinate `n+1-a`), `f₀ = b_{r+1}`
(`n` odd). The form is `(e₀,e₀) = 1`, `(bᵢ,b_k) = δ_{i+k,n+1}`, `e₀ ⟂ bᵢ`.

**Matrices.** `X : Matrix (Fin (n+1)) (Fin (n+1)) ℂ` acts by `mulVec`; the entry `X x y` is the
coefficient of `E_{x,y}` (the endomorphism mapping the basis vector `y` to `x`).

**Torus.** `T_L ≅ (ℂˣ)^r` acts on `f_{±a}` by `t_a^{±1}`, trivially on `f₀`, `e₀`; the weight of a
coordinate is `wt n x : Fin r → ℤ` (`e_a`, `-e_a` or `0`), indices `a : Fin r` 0-based
(`a ↔ f_{a+1}`).

**Representatives.** `Rep n` encodes the flags `p` of Theorem 8.6 of [MultOne] by their
recursive
case data; `flagVecs p` lists vectors `w₁,…,w_d`, `d = ⌊(n+1)/2⌋`, with `W_k = ⟨w₁,…,w_k⟩` the
isotropic part of the flag of `p` (in global coordinates; sub-data are embedded by the explicit
isometric embeddings of Lemma 8.5 of [MultOne] (A), (B2)).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.RS

open Matrix Complex

/-- `r = ⌊n/2⌋`. -/
abbrev rk (n : ℕ) : ℕ := n / 2

/-- `d = ⌊(n+1)/2⌋ = ⌊dim V / 2⌋`, the length of an isotropic flag in `Q(V)`. -/
abbrev dd (n : ℕ) : ℕ := (n + 1) / 2

/-- Vectors of `V`, the datum of size `n`. -/
abbrev Vec (n : ℕ) := Fin (n + 1) → ℂ

/-- Endomorphisms of `V` in the coordinate basis `(e₀, b₁, …, bₙ)`. -/
abbrev Mat (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

/-- The coordinate vector with index `i` (as a natural number; `0` if out of range). -/
def coord (n i : ℕ) : Vec n := fun x => if (x : ℕ) = i then 1 else 0

/-- `e₀`. -/
def e0 (n : ℕ) : Vec n := coord n 0

/-- `f_{k}` for `pos = true`, `f_{-k}` for `pos = false`, `1 ≤ k ≤ r` (1-based `k`). -/
def fvec (n k : ℕ) (pos : Bool) : Vec n := coord n (if pos then k else n + 1 - k)

/-- `f₀ = b_{r+1}` (meaningful for `n` odd). -/
def f0 (n : ℕ) : Vec n := coord n (rk n + 1)

/-- Gram matrix of the form: `G 0 0 = 1`, `G i k = δ_{i+k,n+1}` for `i, k ≥ 1`. -/
def gram (n : ℕ) : Mat n := fun x y =>
  if (x : ℕ) = 0 ∧ (y : ℕ) = 0 then 1
  else if 1 ≤ (x : ℕ) ∧ 1 ≤ (y : ℕ) ∧ (x : ℕ) + (y : ℕ) = n + 1 then 1 else 0

/-- The symmetric bilinear form `( , )` on `V`. -/
def form (n : ℕ) (u v : Vec n) : ℂ := u ⬝ᵥ (gram n *ᵥ v)

/-- Orthogonal of a subspace for `( , )`. -/
def orth (n : ℕ) (W : Submodule ℂ (Vec n)) : Submodule ℂ (Vec n) where
  carrier := {v | ∀ w ∈ W, form n w v = 0}
  add_mem' := by
    intro a b ha hb w hw
    have h1 := ha w hw
    have h2 := hb w hw
    simp only [form] at h1 h2 ⊢
    rw [Matrix.mulVec_add, dotProduct_add, h1, h2, add_zero]
  zero_mem' := by intro w _; simp [form]
  smul_mem' := by
    intro c a ha w hw
    simp only [form, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at ha ⊢
    rw [ha w hw, mul_zero]

/-- The adjoint `X† = G Xᵀ G` (`G² = 1`). -/
def adj (n : ℕ) (X : Mat n) : Mat n := gram n * Xᵀ * gram n

/-! ### Weights -/

/-- `T_L`-weight of the coordinate `x`: `e_a` on `f_{a+1}`, `-e_a` on `f_{-(a+1)}`, `0` on `f₀`, `e₀`
(`a : Fin r` 0-based). -/
def wt (n : ℕ) (x : Fin (n + 1)) : Fin (rk n) → ℤ := fun a =>
  if (x : ℕ) = (a : ℕ) + 1 then 1 else if (x : ℕ) = n - (a : ℕ) then -1 else 0

/-- `⟨φ, wt x⟩` for a cocharacter `φ = ∑ φ_a e_a^∨ ∈ X_*(T_L) = ℤ^r`. -/
def pair (n : ℕ) (φ : Fin (rk n) → ℤ) (x : Fin (n + 1)) : ℤ := ∑ a, φ a * wt n x a

/-- The image `φ(z)` of `z ∈ ℂˣ` under the cocharacter `φ`, as a diagonal matrix. -/
noncomputable def cochar (n : ℕ) (φ : Fin (rk n) → ℤ) (z : ℂˣ) : Mat n :=
  Matrix.diagonal fun x => ((z ^ pair n φ x : ℂˣ) : ℂ)

/-- The element `t ∈ T_L = (ℂˣ)^r` as a diagonal matrix. -/
noncomputable def torusElt (n : ℕ) (t : Fin (rk n) → ℂˣ) : Mat n :=
  Matrix.diagonal fun x => ((∏ a, t a ^ wt n x a : ℂˣ) : ℂ)

/-! ### Representatives (Theorem 8.6 of [MultOne] -/

/-- Encoded representatives `p` of the `B_L`-orbits on `Q(V)` for the datum of size `n`.
* `pt`: `n = 0`, `Q(V)` a point.
* `line α`: `n = 1`, the line `ℂ(±i f₀ + e₀)` (`α = true ↔ +i`).
* `A a pos p'`: case (A), `n = m+2`, first line `ℂ f_j`, `j = ±(a+1)` (`pos ↔ +`), followed by a
  representative `p'` of the datum `V'` of size `m` (Lemma 8.5 of [MultOne] (A)).
* `B1 s α σ ε`: case (B1), `n = 2s+3` odd, `r = s+1`; first line `ℂ(α f₀ + e₀)`, `α = ±i`, then
  `⟨f_{ε₁a₁}⟩ ⊂ ⟨f_{ε₁a₁}, f_{ε₂a₂}⟩ ⊂ ⋯` with `a_k = σ(k)+1`.
* `B2 j ins hins pmid`: case (B2) with `j_tex = j+1`, `n = m + 2(j+1)`; first line `ℂ w_{j+1}`,
  then the iterated insertion `ins_{s₁,ε₁}(⋯ ins_{s_j,ε_j}(p_mid))`, `ins a = (s_{a+1}, ε_{a+1})`
  for `a : Fin j`, with `1 ≤ s_{a+1} ≤ ⌊dim U^{(a+1)}/2⌋ = j - a + ⌊(m+1)/2⌋`.
-/
inductive Rep : ℕ → Type
  | pt : Rep 0
  | line (α : Bool) : Rep 1
  | A {m : ℕ} (a : Fin (m / 2 + 1)) (pos : Bool) (p' : Rep m) : Rep (m + 2)
  | B1 (s : ℕ) (α : Bool) (σ : Equiv.Perm (Fin (s + 1))) (ε : Fin (s + 1) → Bool) :
      Rep (2 * s + 3)
  | B2 {m : ℕ} (j : ℕ) (ins : Fin j → ℕ × Bool)
      (hins : ∀ a : Fin j, 1 ≤ (ins a).1 ∧ (ins a).1 ≤ j - (a : ℕ) + (m + 1) / 2)
      (pmid : Rep m) : Rep (m + 2 * (j + 1))

/-- `±i`. -/
def sgnI (α : Bool) : ℂ := if α then I else -I

/-- Case (A) embedding `V' → V` (`n = m+2`, `k = |j|` 1-based): coordinates of `V'` go to those of
`V` with the positions `k`, `n+1-k` of `f_{±k}` deleted (Lemma 8.5 of [MultOne] (A)). -/
def skipA (m k q : ℕ) : ℕ :=
  if q = 0 then 0 else if q < k then q else if q ≤ m + 1 - k then q + 1 else q + 2

/-- The linear embedding of case (A), on coordinate vectors. -/
def embedA (m k : ℕ) (v : Vec m) : Vec (m + 2) :=
  fun x => ∑ q : Fin (m + 1), if (x : ℕ) = skipA m k q then v q else 0

attribute [local instance high] AutomorphicPeriods.Common.neZero_succ in
/-- Case (B2) embedding `V_mid → V` (`n = m + 2jj`): `e₀^mid ↦ ẽ_{jj} = e₀ - f_{jj}`,
`b^mid_q ↦ b_{jj+q}` (Lemma 8.5 of [MultOne] (B2)). -/
def embedB2 (m jj : ℕ) (v : Vec m) : Vec (m + 2 * jj) :=
  fun x => (if (x : ℕ) = 0 then v 0 else 0) - (if (x : ℕ) = jj then v 0 else 0) +
    ∑ q : Fin (m + 1), if (q : ℕ) ≠ 0 ∧ (x : ℕ) = jj + q then v q else 0

/-- `w_j = -½ f_j + e₀ + f_{-j}` (Lemma 8.3 of [MultOne] (B2)). -/
noncomputable def wvec (n j : ℕ) : Vec n :=
  (-(1 / 2 : ℂ)) • fvec n j true + e0 n + fvec n j false

/-- The vectors `w₁, …, w_d` spanning the isotropic flag of the representative. -/
noncomputable def flagVecs : {n : ℕ} → Rep n → List (Vec n)
  | _, .pt => []
  | _, .line α => [sgnI α • f0 1 + e0 1]
  | _, @Rep.A m a pos p' =>
      fvec (m + 2) ((a : ℕ) + 1) pos :: (flagVecs p').map (embedA m ((a : ℕ) + 1))
  | _, .B1 s α σ ε =>
      (sgnI α • f0 (2 * s + 3) + e0 (2 * s + 3)) ::
        List.ofFn (fun k : Fin (s + 1) => fvec (2 * s + 3) ((σ k : ℕ) + 1) (ε k))
  | _, @Rep.B2 m j ins _ pmid =>
      wvec (m + 2 * (j + 1)) (j + 1) ::
        (List.finRange j).foldr
          (fun a L => L.insertIdx ((ins a).1 - 1) (fvec (m + 2 * (j + 1)) ((a : ℕ) + 1) (ins a).2))
          ((flagVecs pmid).map (embedB2 m (j + 1)))

/-! ### The full self-dual flag and the four spaces -/

/-- The full self-dual flag `W₀ ⊂ W₁ ⊂ ⋯ ⊂ W_{n+1} = V` of `p`: `W_k = ⟨w₁,…,w_k⟩` for `k ≤ d`,
`W_k = W_{n+1-k}^⟂` for `k > d`. -/
noncomputable def fullFlag {n : ℕ} (p : Rep n) (k : ℕ) : Submodule ℂ (Vec n) :=
  if k ≤ dd n then Submodule.span ℂ {v | v ∈ (flagVecs p).take k}
  else orth n (Submodule.span ℂ {v | v ∈ (flagVecs p).take (n + 1 - k)})

/-- `𝔟_p`: endomorphisms preserving every `W_k`. -/
def bp {n : ℕ} (p : Rep n) : Set (Mat n) :=
  {X | ∀ k ≤ n + 1, ∀ v ∈ fullFlag p k, X *ᵥ v ∈ fullFlag p k}

/-- `𝔲_p`: endomorphisms with `X W_k ⊆ W_{k-1}`. -/
def up {n : ℕ} (p : Rep n) : Set (Mat n) :=
  {X | ∀ k, 1 ≤ k → k ≤ n + 1 → ∀ v ∈ fullFlag p k, X *ᵥ v ∈ fullFlag p (k - 1)}

/-- `𝔨_π = {X† = -X}`. -/
def kpi (n : ℕ) : Set (Mat n) := {X | adj n X = -X}

/-- `𝔭_{n+1} = {X† = X}`. -/
def pbig (n : ℕ) : Set (Mat n) := {X | adj n X = X}

/-- `𝔤𝔩(V_n)`: `X(V_n) ⊆ V_n` and `X e₀ = 0` (row and column `0` vanish). -/
def glVn (n : ℕ) : Set (Mat n) := {X | ∀ x, X x 0 = 0 ∧ X 0 x = 0}

/-- `𝔟_{x'}`: elements of `𝔤𝔩(V_n)` upper triangular in the basis `(bᵢ)`. -/
def bx (n : ℕ) : Set (Mat n) := {X | X ∈ glVn n ∧ ∀ x y : Fin (n + 1), y < x → X x y = 0}

/-- `𝔲_{x'}`: strictly upper triangular. -/
def ux (n : ℕ) : Set (Mat n) := {X | X ∈ glVn n ∧ ∀ x y : Fin (n + 1), y ≤ x → X x y = 0}

/-- `𝔩 = 𝔨_π ∩ 𝔤𝔩(V_n)`, `𝔭_n = 𝔭_{n+1} ∩ 𝔤𝔩(V_n)`, `𝔟_L = 𝔩 ∩ 𝔟_{x'}`, `𝔲_L = 𝔩 ∩ 𝔲_{x'}`. -/
def lL (n : ℕ) : Set (Mat n) := kpi n ∩ glVn n
def psmall (n : ℕ) : Set (Mat n) := pbig n ∩ glVn n
def bL (n : ℕ) : Set (Mat n) := lL n ∩ bx n
def uL (n : ℕ) : Set (Mat n) := lL n ∩ ux n

/-- Orthogonal for the trace form of `𝔤𝔩(V)`. -/
def trOrth (n : ℕ) (S : Set (Mat n)) : Set (Mat n) := {X | ∀ Y ∈ S, Matrix.trace (X * Y) = 0}

/-- `N^*(p) = (𝔲_p ∩ 𝔨_π) ∩ 𝔟_L^⟂`. -/
def Nstar {n : ℕ} (p : Rep n) : Set (Mat n) := up p ∩ kpi n ∩ trOrth n (bL n)

/-- `Z(p) = (𝔲_p ∩ 𝔭_{n+1}) ∩ (𝔭_n ∩ 𝔟_{x'})^⟂`. -/
def Zsp {n : ℕ} (p : Rep n) : Set (Mat n) := up p ∩ pbig n ∩ trOrth n (psmall n ∩ bx n)

/-- `R(p) = 𝔭_n ∩ 𝔟_{x'} ∩ 𝔟_p`. -/
def Rsp {n : ℕ} (p : Rep n) : Set (Mat n) := psmall n ∩ bx n ∩ bp p

/-- `𝔲_C(p) = 𝔲_L ∩ 𝔟_p`. -/
def uC {n : ℕ} (p : Rep n) : Set (Mat n) := uL n ∩ bp p

/-- A matrix `M` stabilizes the flag of `p`: `M W_k = W_k` for every `k` (we require `⊆`; for
invertible `M` this is equality by dimension). -/
def Stabilizes {n : ℕ} (p : Rep n) (M : Mat n) : Prop :=
  ∀ k ≤ n + 1, ∀ v ∈ fullFlag p k, M *ᵥ v ∈ fullFlag p k

/-- The coordinate directions of `T_C = T_L ∩ B_p`: those `a` with `e_a^∨(ℂˣ) ⊆ B_p`. By
Theorem 8.6 of [MultOne] (i) `T_C = T_J` is a coordinate subtorus, `J = TCcoords p`, so
`dim T_C = #J`. -/
def TCcoords {n : ℕ} (p : Rep n) : Set (Fin (rk n)) :=
  {a | ∀ z : ℂˣ, Stabilizes p (cochar n (Pi.single a 1) z)}

/-- "Every `T_C`-weight `β` of the `T_C`-stable space `S` satisfies `⟨φ,β⟩ ≥ c`", in the support
form used in the proof of Theorem 8.10 of [MultOne]: every `E_{x,y}`-component of every `X ∈ S`
has `⟨φ, wt x - wt y⟩ ≥ c`. (Equivalent to the weight form since `S` is `T_C`-stable and
`φ ∈ X_*(T_C)`.) -/
def PairsGE {n : ℕ} (φ : Fin (rk n) → ℤ) (S : Set (Mat n)) (c : ℤ) : Prop :=
  ∀ X ∈ S, ∀ x y, X x y ≠ 0 → c ≤ pair n φ x - pair n φ y

/-- The case-(B2)-with-`j = 1`-at-every-step representatives (Theorem 8.6 of [MultOne] (iii)).
-/
def Rep.IsOpenType : {n : ℕ} → Rep n → Prop
  | _, .pt => True
  | _, .line _ => True
  | _, .A _ _ _ => False
  | _, .B1 _ _ _ _ => False
  | _, @Rep.B2 _ j _ _ pmid => j = 0 ∧ pmid.IsOpenType

end AutomorphicPeriods.HCMultiplicityOne.RS
