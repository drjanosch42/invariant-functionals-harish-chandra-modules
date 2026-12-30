module

public import AutomorphicPeriods.InducedFunctionals.Weights.TraceSplit
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The `𝔰𝔩₂` core of Lemma 2.26 of [IndFunct]

Paper label: Lemma 2.26 of [IndFunct]. The proof there uses:
for an `𝔰𝔩₂`-triple `(E, H_α, F)` acting on the finite-dimensional space `𝔰`, "the map `(ad E)^j : 𝔰_{−j} → 𝔰_j` is
bijective for `j > 0`", hence for `U ⊆ 𝔰` stable under `ad H_α` and `ad E`,
`tr(ad H_α | U) = Σ_{j>0} j (dim U_j − dim U_{−j}) ≥ 0`.

Mathlib (v4.35 tree, `Mathlib/Algebra/Lie/Sl2.lean`) has primitive vectors and their strings but not complete
reducibility of finite-dimensional `𝔰𝔩₂`-modules, nor the injectivity of `E^j : M_{−j} → M_j` We
prove the **trace statement** directly, which is what the lemma asserts, without the weight-space decomposition:

**Theorem** (`trace_restrict_nat`). Let `k` be algebraically closed of characteristic `0`, `M` a finite-dimensional
`k`-vector space, `H, E, F ∈ End M` with `[H, E] = 2E`, `[H, F] = −2F`, `[E, F] = H` (`IsSl2Ops`), and `U ⊆ M` a
subspace stable under `H` and `E`. Then `tr(H|_U) ∈ ℕ`.

*Proof* (strong induction on `dim M`, different from the paper's route, same statement). If `M ≠ 0`, the kernel
recursion (`TraceSplit.lean`) forces `ker E ≠ 0`; an eigenvector `m` of `H` in `ker E` is primitive, of weight
`n ∈ ℕ`, and its string `S = span{m, Fm, …, Fⁿm}` is an `(H, E, F)`-stable subspace of dimension `n + 1` with
`S ∩ ker E = k m` (rank–nullity, as `E S ⊇ span{m, …, F^{n−1}m}`). For `X ⊆ S` stable under `H` and `E`,
`tr(H|_X) = d(n + 1 − d)`, `d = dim X ≤ n + 1` (`trace_sub_string`, induction on `d` by the kernel recursion). Then
`tr(H|_U) = tr(H|_{U ∩ S}) + tr(H̄|_{Ū})` with `Ū ⊆ M/S` (`trace_eq_add_of_exact`), and induction applies to `M/S`.

The operator form (`End M` instead of a `LieModule`) is chosen so that quotients `M/S` are handled by
`Submodule.mapQ`. It applies to `ad` of an `𝔰𝔩₂`-triple on any finite-dimensional Lie algebra (`RhoDominant.lean`).

No hypothesis beyond the statement, no `axiom`.
-/

@[expose] public section

namespace AutomorphicPeriods.InducedFunctionals.Weights

open Module LinearMap

variable {k : Type*} [Field k]

/-- **`𝔰𝔩₂`-triple of operators**: `[H, E] = 2E`, `[H, F] = −2F`, `[E, F] = H`, stated pointwise. -/
structure IsSl2Ops {M : Type*} [AddCommGroup M] [Module k M] (H E F : End k M) : Prop where
  hE : ∀ v, H (E v) = E (H v) + (2 : k) • E v
  hF : ∀ v, H (F v) = F (H v) - (2 : k) • F v
  hEF : ∀ v, E (F v) = F (E v) + H v

namespace IsSl2Ops

variable {M : Type*} [AddCommGroup M] [Module k M] {H E F : End k M} (t : IsSl2Ops H E F)
include t

/-- The induced operators on a quotient by an `(H, E, F)`-stable subspace form an `𝔰𝔩₂`-triple. -/
theorem mapQ (S : Submodule k M) (hH : S ≤ S.comap H) (hE : S ≤ S.comap E) (hF : S ≤ S.comap F) :
    IsSl2Ops (S.mapQ S H hH) (S.mapQ S E hE) (S.mapQ S F hF) where
  hE v := by
    induction v using Submodule.Quotient.induction_on with
    | H x => simp only [Submodule.mapQ_apply, t.hE x, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
  hF v := by
    induction v using Submodule.Quotient.induction_on with
    | H x => simp only [Submodule.mapQ_apply, t.hF x, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
  hEF v := by
    induction v using Submodule.Quotient.induction_on with
    | H x => simp only [Submodule.mapQ_apply, t.hEF x, Submodule.Quotient.mk_add]

variable {m : M} {μ : k}

/-- `H Fⁱm = (μ − 2i) Fⁱm` for `Hm = μm`. -/
theorem h_pow (hm : H m = μ • m) (i : ℕ) : H ((F ^ i) m) = (μ - 2 * i) • (F ^ i) m := by
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, t.hF, ih, map_smul, ← sub_smul]
    congr 1
    push_cast; ring

/-- `E F^{i+1}m = (i + 1)(μ − i) Fⁱm` for a primitive `m` (`Em = 0`, `Hm = μm`). -/
theorem e_pow_succ (hm : H m = μ • m) (he : E m = 0) (i : ℕ) :
    E ((F ^ (i + 1)) m) = (((i : k) + 1) * (μ - i)) • (F ^ i) m := by
  induction i with
  | zero => simp [t.hEF, he, hm]
  | succ i ih =>
    rw [pow_succ' F (i + 1), Module.End.mul_apply, t.hEF, ih, map_smul, t.h_pow hm (i + 1),
      ← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1
    push_cast; ring

/-- **Weights of primitive vectors are natural numbers**: for `m ≠ 0` primitive of weight `μ` there is `n ∈ ℕ`
with `μ = n`, `Fⁱm ≠ 0` for `i ≤ n` and `F^{n+1}m = 0` (cf. Mathlib `IsSl2Triple.HasPrimitiveVectorWith.exists_nat`,
there for `LieModule`s). -/
theorem exists_nat [FiniteDimensional k M] [CharZero k] (hm0 : m ≠ 0) (hm : H m = μ • m) (he : E m = 0) :
    ∃ n : ℕ, μ = n ∧ (F ^ (n + 1)) m = 0 ∧ ∀ i ≤ n, (F ^ i) m ≠ 0 := by
  classical
  have hex : ∃ i, (F ^ i) m = 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective (fun i : ℕ => μ - 2 * (i : k)) := by
      intro a b h
      have : (2 : k) * a = 2 * b := by simpa using h
      exact_mod_cast mul_left_cancel₀ two_ne_zero this
    have hli : LinearIndependent k (fun i : ℕ => (F ^ i) m) :=
      Module.End.eigenvectors_linearIndependent' H _ hinj _ fun i =>
        Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (t.h_pow hm i), hcon i⟩
    exact Module.Finite.not_linearIndependent_of_infinite _ hli
  have hj := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h; rw [h, pow_zero, Module.End.one_apply] at hj; exact hm0 hj
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hlt : ∀ i ≤ n, (F ^ i) m ≠ 0 := fun i hi => Nat.find_min hex (by omega)
  rw [hn] at hj
  refine ⟨n, ?_, hj, hlt⟩
  have h := t.e_pow_succ hm he n
  rw [hj, map_zero, eq_comm, smul_eq_zero] at h
  rcases h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (by exact_mod_cast Nat.succ_ne_zero n)
    · exact sub_eq_zero.mp h
  · exact absurd h (hlt n le_rfl)

end IsSl2Ops

section String

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- The string `span{m, Fm, …, Fⁿm}`. -/
def strSpan (F : End k M) (m : M) (n : ℕ) : Submodule k M :=
  Submodule.span k (Set.range fun i : Fin (n + 1) => (F ^ (i : ℕ)) m)

/-- Hypotheses on a string: `m` primitive of weight `n`, `Fⁱm ≠ 0` for `i ≤ n`, `F^{n+1}m = 0`. -/
structure IsString (H E F : End k M) (m : M) (n : ℕ) : Prop where
  sl2 : IsSl2Ops H E F
  hm : H m = (n : k) • m
  he : E m = 0
  hlast : (F ^ (n + 1)) m = 0
  hne : ∀ i ≤ n, (F ^ i) m ≠ 0

namespace IsString

variable {H E F : End k M} {m : M} {n : ℕ} (s : IsString H E F m n)
include s

omit s in
theorem mem_strSpan {i : ℕ} (hi : i ≤ n) : (F ^ i) m ∈ strSpan F m n :=
  Submodule.subset_span ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩

theorem h_stable : strSpan F m n ≤ (strSpan F m n).comap H := by
  rw [strSpan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, s.sl2.h_pow s.hm]
  exact Submodule.smul_mem _ _ (mem_strSpan (Nat.le_of_lt_succ i.2))

theorem e_stable : strSpan F m n ≤ (strSpan F m n).comap E := by
  rw [strSpan, Submodule.span_le]
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  cases i with
  | zero => simp [s.he]
  | succ i =>
    have hi' : i + 1 < n + 1 := hi
    rw [s.sl2.e_pow_succ s.hm s.he i]
    exact Submodule.smul_mem _ _ (mem_strSpan (by omega))

theorem f_stable : strSpan F m n ≤ (strSpan F m n).comap F := by
  rw [strSpan, Submodule.span_le]
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Module.End.mul_apply, ← pow_succ']
  change (F ^ (i + 1)) m ∈ _
  rcases Nat.lt_or_ge i n with h | h
  · exact mem_strSpan (by omega)
  · have : i = n := by omega
    subst this; rw [s.hlast]; exact Submodule.zero_mem _

variable [CharZero k]

theorem linearIndependent : LinearIndependent k (fun i : Fin (n + 1) => (F ^ (i : ℕ)) m) := by
  have hinj : Function.Injective (fun i : Fin (n + 1) => (n : k) - 2 * ((i : ℕ) : k)) := by
    intro a b h
    have : (2 : k) * (a : ℕ) = 2 * (b : ℕ) := by simpa using h
    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ two_ne_zero this)
  exact Module.End.eigenvectors_linearIndependent' H _ hinj _ fun i =>
    Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (s.sl2.h_pow s.hm i), s.hne i (Nat.le_of_lt_succ i.2)⟩

theorem finrank_strSpan : finrank k (strSpan F m n) = n + 1 := by
  rw [strSpan, finrank_span_eq_card s.linearIndependent, Fintype.card_fin]

variable [FiniteDimensional k M]

/-- `E S ⊇ span{m, …, F^{n−1}m}`, so `dim E S ≥ n`. -/
theorem le_finrank_map : n ≤ finrank k ((strSpan F m n).map E) := by
  have hli : LinearIndependent k (fun i : Fin n => (F ^ (i : ℕ)) m) :=
    s.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective n)
  have hle : Submodule.span k (Set.range fun i : Fin n => (F ^ (i : ℕ)) m) ≤ (strSpan F m n).map E := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hc : ((i : k) + 1) * ((n : k) - i) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i) ?_
      rw [sub_ne_zero]; exact_mod_cast (Nat.ne_of_lt hi).symm
    refine ⟨(((i : k) + 1) * ((n : k) - i))⁻¹ • (F ^ (i + 1)) m,
      Submodule.smul_mem _ _ (mem_strSpan (by omega)), ?_⟩
    simp only [map_smul, s.sl2.e_pow_succ s.hm s.he i, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at this

/-- `S ∩ ker E = k m`. -/
theorem inf_ker_eq : strSpan F m n ⊓ ker E = k ∙ m := by
  have hm0 : m ≠ 0 := by simpa using s.hne 0 (Nat.zero_le n)
  have hle : (k ∙ m) ≤ strSpan F m n ⊓ ker E := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_inf, mem_ker]
    exact ⟨by simpa using mem_strSpan (Nat.zero_le n), s.he⟩
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  have h := finrank_map_add_finrank_inf_ker E (strSpan F m n)
  rw [s.finrank_strSpan, finrank_span_singleton hm0] at *
  have := s.le_finrank_map
  omega

/-- On `S ∩ ker E` the operator `H` acts by `n`. -/
theorem h_on_inf_ker {x : M} (hx : x ∈ strSpan F m n ⊓ ker E) : H x = (n : k) • x := by
  rw [s.inf_ker_eq, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [map_smul, s.hm, smul_comm]

end IsString

end String

section Kernel

variable {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]

/-- The trace of an endomorphism of a zero space vanishes. -/
theorem trace_restrict_of_finrank_eq_zero (f : End k M) (X : Submodule k M) (hX : X ≤ X.comap f)
    (h0 : finrank k X = 0) : trace k X (f.restrict hX) = 0 := by
  rw [trace_restrict_eq_smul f 0 X hX (fun x hx => by
    rw [Submodule.finrank_eq_zero] at h0; subst h0
    rw [(Submodule.mem_bot k).mp hx, map_zero, smul_zero]), zero_mul]

variable [CharZero k]

/-- **`E` has a kernel on every non-zero `H`, `E`-stable subspace** (`[H, E] = 2E`, characteristic `0`): otherwise
`E X = X` and the kernel recursion gives `tr(H|_X) = tr(H|_X) − 2 dim X`. -/
theorem finrank_inf_ker_ne_zero (H E : End k M) (hHE : ∀ v, H (E v) = E (H v) + (2 : k) • E v)
    (X : Submodule k M) (hXH : X ≤ X.comap H) (hXE : X ≤ X.comap E) (hX : finrank k X ≠ 0) :
    finrank k ↥(X ⊓ ker E) ≠ 0 := by
  intro h0
  have hK := inf_ker_stable H E hHE X hXH
  have hR := map_stable H E hHE X hXH
  have hrn := finrank_map_add_finrank_inf_ker E X
  rw [h0, add_zero] at hrn
  have hmapX : X.map E = X :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.mpr hXE) hrn.ge
  have hrec := trace_restrict_eq_kernel_add H E hHE X hXH hK hR
  rw [trace_restrict_of_finrank_eq_zero H _ hK h0, trace_restrict_congr H hmapX hR hXH, hrn] at hrec
  have : (2 : k) * finrank k X = 0 := by linear_combination hrec
  rcases mul_eq_zero.mp this with h | h
  · exact two_ne_zero h
  · exact hX (by exact_mod_cast h)

/-- **Subspaces of a string.** For `X ⊆ S = span{m, …, Fⁿm}` stable under `H` and `E`, of dimension `d`:
`d ≤ n + 1` and `tr(H|_X) = d(n + 1 − d)`. -/
theorem trace_sub_string {H E F : End k M} {m : M} {n : ℕ} (s : IsString H E F m n) :
    ∀ d : ℕ, ∀ X : Submodule k M, X ≤ strSpan F m n → ∀ (hXH : X ≤ X.comap H), X ≤ X.comap E →
      finrank k X = d → trace k X (H.restrict hXH) = (d : k) * ((n : k) + 1 - d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro X hXS hXH hXE hd
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0; rw [trace_restrict_of_finrank_eq_zero H X hXH hd]; simp
  have hK := inf_ker_stable H E s.sl2.hE X hXH
  have hR := map_stable H E s.sl2.hE X hXH
  have hRE : X.map E ≤ (X.map E).comap E := by
    rintro _ ⟨x, hx, rfl⟩; exact Submodule.mem_map_of_mem (hXE hx)
  have hRS : X.map E ≤ strSpan F m n :=
    Submodule.map_le_iff_le_comap.mpr (hXS.trans s.e_stable)
  have hrn := finrank_map_add_finrank_inf_ker E X
  -- `X ∩ ker E ⊆ k m` has dimension `1`
  have hKle : X ⊓ ker E ≤ strSpan F m n ⊓ ker E := inf_le_inf_right _ hXS
  have hK1 : finrank k ↥(X ⊓ ker E) ≤ 1 := by
    have := Submodule.finrank_mono hKle
    rwa [s.inf_ker_eq, finrank_span_singleton (by simpa using s.hne 0 (Nat.zero_le n))] at this
  have hK0 := finrank_inf_ker_ne_zero H E s.sl2.hE X hXH hXE (by omega)
  have hK1' : finrank k ↥(X ⊓ ker E) = 1 := by omega
  have hdS : d ≤ n + 1 := by
    have := Submodule.finrank_mono hXS; rw [s.finrank_strSpan] at this; omega
  have hmap : finrank k ↥(X.map E) = d - 1 := by omega
  have hrec := trace_restrict_eq_kernel_add H E s.sl2.hE X hXH hK hR
  rw [trace_restrict_eq_smul H n _ hK (fun x hx => s.h_on_inf_ker (hKle hx)), hK1',
    ih (d - 1) (by omega) _ hRS hR hRE hmap, hmap] at hrec
  rw [hrec]
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

end Kernel

section Main

variable [IsAlgClosed k] [CharZero k]

/-- Induction step data: a primitive vector exists in a non-zero finite-dimensional `𝔰𝔩₂`-module. -/
theorem exists_primitive {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M] [Nontrivial M]
    {H E F : End k M} (t : IsSl2Ops H E F) : ∃ m : M, ∃ μ : k, m ≠ 0 ∧ H m = μ • m ∧ E m = 0 := by
  have hK := inf_ker_stable H E t.hE ⊤ (fun _ _ => trivial)
  have hne := finrank_inf_ker_ne_zero H E t.hE ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
    (by rw [finrank_top]; exact Module.finrank_pos.ne')
  have : Nontrivial ↥(⊤ ⊓ ker E) := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (H.restrict hK)
  obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
  obtain ⟨hy1, hy0⟩ := Module.End.hasEigenvector_iff.mp hy
  rw [Module.End.mem_eigenspace_iff] at hy1
  refine ⟨y, μ, fun h => hy0 (Subtype.ext h), ?_, ?_⟩
  · simpa using congrArg Subtype.val hy1
  · exact mem_ker.mp (Submodule.mem_inf.mp y.2).2

universe u

/-- **The trace of `H` on an `H`, `E`-stable subspace of a finite-dimensional `𝔰𝔩₂`-module is a natural number.**
Core of Lemma 2.26 of [IndFunct]. -/
theorem trace_restrict_nat_aux (N : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module k M] [FiniteDimensional k M],
    finrank k M = N → ∀ (H E F : End k M), IsSl2Ops H E F → ∀ (U : Submodule k M) (hUH : U ≤ U.comap H),
      U ≤ U.comap E → ∃ n : ℕ, trace k U (H.restrict hUH) = n := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro M _ _ _ hN H E F t U hUH hUE
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · refine ⟨0, ?_⟩
    rw [trace_restrict_of_finrank_eq_zero H U hUH (Nat.le_zero.mp
      ((Submodule.finrank_le U).trans (hN.trans h0).le)), Nat.cast_zero]
  have : Nontrivial M := Module.finrank_pos_iff.mp (hN ▸ hpos)
  obtain ⟨m, μ, hm0, hm, he⟩ := exists_primitive t
  obtain ⟨n, rfl, hlast, hne⟩ := t.exists_nat hm0 hm he
  have s : IsString H E F m n := ⟨t, hm, he, hlast, hne⟩
  set S := strSpan F m n
  have hSH := s.h_stable
  have hSE := s.e_stable
  have hSF := s.f_stable
  -- the quotient `M/S`
  have tq := t.mapQ S hSH hSE hSF
  have hlt : finrank k (M ⧸ S) < N := by
    have := S.finrank_quotient_add_finrank
    rw [s.finrank_strSpan] at this; omega
  set Ubar := U.map S.mkQ
  have hUbH : Ubar ≤ Ubar.comap (S.mapQ S H hSH) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨H x, hUH hx, rfl⟩
  have hUbE : Ubar ≤ Ubar.comap (S.mapQ S E hSE) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨E x, hUE hx, rfl⟩
  obtain ⟨n₁, hn₁⟩ := ih _ hlt (M ⧸ S) rfl _ _ _ tq Ubar hUbH hUbE
  -- the intersection `U ∩ S`
  have hIH : U ⊓ S ≤ (U ⊓ S).comap H := fun x hx =>
    Submodule.mem_inf.mpr ⟨hUH (Submodule.mem_inf.mp hx).1, hSH (Submodule.mem_inf.mp hx).2⟩
  have hIE : U ⊓ S ≤ (U ⊓ S).comap E := fun x hx =>
    Submodule.mem_inf.mpr ⟨hUE (Submodule.mem_inf.mp hx).1, hSE (Submodule.mem_inf.mp hx).2⟩
  have hI := trace_sub_string s _ (U ⊓ S) inf_le_right hIH hIE rfl
  have hdS : finrank k ↥(U ⊓ S) ≤ n + 1 := by
    have := Submodule.finrank_mono (inf_le_right : U ⊓ S ≤ S); rwa [s.finrank_strSpan] at this
  -- the short exact sequence `0 → U ∩ S → U → Ū → 0`
  have hsplit := trace_eq_add_of_exact (Submodule.inclusion (inf_le_left : U ⊓ S ≤ U))
    (S.mkQ.submoduleMap U) (Submodule.inclusion_injective _) (S.mkQ.submoduleMap_surjective U) ?_
    (H.restrict hIH) (H.restrict hUH) ((S.mapQ S H hSH).restrict hUbH) (fun _ => rfl) ?_
  · refine ⟨finrank k ↥(U ⊓ S) * (n + 1 - finrank k ↥(U ⊓ S)) + n₁, ?_⟩
    rw [hsplit, hI, hn₁]
    push_cast [Nat.cast_sub hdS]
    ring
  · ext x
    simp only [mem_range, mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      simpa [LinearMap.submoduleMap] using (Submodule.mem_inf.mp y.2).2
    · intro hx
      refine ⟨⟨x, Submodule.mem_inf.mpr ⟨x.2, ?_⟩⟩, rfl⟩
      have := congrArg Subtype.val hx
      simpa [LinearMap.submoduleMap] using this
  · intro v
    apply Subtype.ext
    simp [LinearMap.submoduleMap]

/-- **`tr(H|_U) ∈ ℕ`** for `U` stable under `H` and `E` in a finite-dimensional `𝔰𝔩₂`-module over an algebraically
closed field of characteristic `0`. -/
theorem trace_restrict_nat {M : Type u} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    {H E F : End k M} (t : IsSl2Ops H E F) (U : Submodule k M) (hUH : U ≤ U.comap H) (hUE : U ≤ U.comap E) :
    ∃ n : ℕ, trace k U (H.restrict hUH) = n :=
  trace_restrict_nat_aux _ M rfl H E F t U hUH hUE

end Main

end AutomorphicPeriods.InducedFunctionals.Weights
