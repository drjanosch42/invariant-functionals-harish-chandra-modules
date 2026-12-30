module

public import AutomorphicPeriods.HCMultiplicityOne.Witness.GGP.NonVacuityWords
public import AutomorphicPeriods.HCMultiplicityOne.Witness.GGP.NonVacuityOrbits
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Blocks
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Rho
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Bracket
public import AutomorphicPeriods.HCMultiplicityOne.GGP.KindB
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Monotone
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Assembly
public import AutomorphicPeriods.HCMultiplicityOne.GGP.PhiSt
public import AutomorphicPeriods.HCMultiplicityOne.GGP.OrbitsY
public import AutomorphicPeriods.HCMultiplicityOne.GGP.OrbitsOpen

/-!
# Non-vacuity of the hypothesis bundles (geometric GGP lemmas)

* `OrbitDatum`: `dOpen` (`p = 2`), `dMix` (`p = 3`), `openDatum p`.
* `HCOrder` with `IsGGP`, `PlusInterlacing`: `NV.ex1`–`NV.ex4` for `(p,q) = (1,1)` and, new here,
  `ex5` for `(p,q) = (1,2)`, `v⁺ w⁺ v⁺ v⁻ w⁻ v⁻ w⁻` with values `9/2, 4, 7/2, 3/2, 1, -1/2, -1`, which has a
  non-trivial `ϖ = (0 1)` so that `ggpkindb` has a non-trivial instance.
* Instances of `card_Pset_add`, `ggpsigmaplus`, `ggpcancel`, `ggpbracket`, `ggpmonotone`, `ggpkindb`,
  `ggpfirstkind`, `zeta_pairing`, `exists_normalForm` (over `ℚ`, `ι = Fin 2`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP.NV23

open Mark HCOrder AutomorphicPeriods.HCMultiplicityOne.GGP AutomorphicPeriods.HCMultiplicityOne.GGP.NV

def ms5 : List Mark := [vp, wp, vp, vm, wm, vm, wm]

theorem anti_aux7 (vs : List ℚ) (h : vs.Pairwise (· > ·)) (hl : vs.length = 7) :
    ∀ i j, i < j → j < 7 → vs.getD j 0 < vs.getD i 0 := by
  intro i j hij hj
  have := List.pairwise_iff_getElem.mp h i j (by omega) (by omega) hij
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < vs.length),
    List.getElem?_eq_getElem (by omega : j < vs.length)] using this

/-- `(p,q) = (1,2)`. -/
def ex5 : HCOrder 1 2 where
  mark := fun i => ms5.getD i vp
  val := fun i => ([9/2, 4, 7/2, 3/2, 1, -1/2, -1] : List ℚ).getD i 0
  anti := anti_aux7 _ (by norm_num [List.pairwise_cons]) rfl
  coset := by
    intro i hi
    have : i < 7 := hi
    interval_cases i
    · exact ⟨3, by norm_num [ms5]⟩
    · exact ⟨3, by norm_num [ms5]⟩
    · exact ⟨2, by norm_num [ms5]⟩
    · exact ⟨0, by norm_num [ms5]⟩
    · exact ⟨0, by norm_num [ms5]⟩
    · exact ⟨-2, by norm_num [ms5]⟩
    · exact ⟨-2, by norm_num [ms5]⟩
  nvp := by decide
  nvm := by decide
  nwp := by decide
  nwm := by decide

theorem ex5_ggp : ex5.IsGGP ∧ ex5.PlusInterlacing := by
  constructor
  · intro i hi
    have : i < 7 := hi
    interval_cases i <;> simp [ex5, ms5, Mark.inA, Mark.inB]
  · intro i hi
    have : i < 7 := hi
    interval_cases i <;> simp [ex5, ms5, HCOrder.cnt, Nat.count_succ, HCOrder.N]

/-- the non-trivial `ϖ = (0 1)` -/
def pi01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem pi01_ne : pi01 ≠ 1 := by
  intro h
  have := congrArg (fun f : Equiv.Perm (Fin 2) => f 0) h
  simp [pi01] at this

/-- `ggpkindb` has a non-trivial instance. -/
example : ∃ ρ : Fin 2 → ℤ, ex5.ConeB pi01 ρ ∧ ∑ b, (ρ b : ℚ) * ex5.nuB pi01 b ≤ -1 :=
  ex5.ggpkindb pi01 ex5_ggp.1 ex5_ggp.2 pi01_ne

/-! Instances of the orbit lemmas. -/

example {r s : ℕ} (hr : r ≤ 4) (hs : s ≤ 3) := dMix.card_Pset_add hr hs
example {r s : ℕ} (hr : r ≤ 4) (hs : s ≤ 3) := dMix.ggpsigmaplus hr hs
example (r s : ℕ) := dMix.ggpcancel r s
example {r s : ℕ} (hr : r ≤ 3) (hs : s ≤ 2) := dOpen.ggpsigmaplus hr hs

example {t : ℕ} (ht : t ≤ HCOrder.N 1 2) :=
  (OrbitDatum.openDatum 1).ggpbracket ex5 pi01 ex5_ggp.1 ex5_ggp.2 ht
example {t : ℕ} (ht : t ≤ HCOrder.N 1 1) :=
  (OrbitDatum.openDatum 1).ggpbracket ex1 1 ex1_ggp.1 ex1_ggp.2 ht
example := ex1.ggpmonotone ex1_ggp.1 ex1_ggp.2
example := ex3.ggpmonotone ex3_ggp.1 ex3_ggp.2
example := ex5.ggpmonotone ex5_ggp.1 ex5_ggp.2
example := (OrbitDatum.openDatum 1).ggpfirstkind ex5 pi01 ex5_ggp.1 ex5_ggp.2 (Nplus := 1) le_rfl
example := (OrbitDatum.openDatum 1).ggpfirstkind ex1 1 ex1_ggp.1 ex1_ggp.2 (Nplus := 1) le_rfl
example (q r s b : ℕ) (hb : b < q) := dMix.zeta_pairing q r s hb
example (q : ℕ) {i j : ℕ} (hi : i < 3) (hj : j < 3) (h : dMix.prec i j) := dMix.phiSt_uplus q hi hj h

/-- the orbit data `openDatum p` for `p = 5`, with the card formula. -/
example : (OrbitDatum.openDatum 5).S.card = 5 := OrbitDatum.openDatum_card 5
example := (OrbitDatum.openDatum 5).open_datum (OrbitDatum.openDatum_card 5)

/-- A non-trivial instance of the normal form: `y = (1, 1)` on `Fin 2` is in the orbit of `1_{{1}}`. -/
example : ∃ g : Matrix (Fin 2) (Fin 2) ℚ, OrbitY.InGrp g ∧
    g.mulVec (fun _ => (1 : ℚ)) = OrbitY.ind (OrbitY.maxSupp (fun _ : Fin 2 => (1 : ℚ))) :=
  OrbitY.exists_normalForm _

end AutomorphicPeriods.HCMultiplicityOne.GGP.NV23

namespace AutomorphicPeriods.HCMultiplicityOne.GGP.NV23

open HCOrder

/-! Audit addition: non-open data for `p = 1` (first kind), so that `ggpbracket` and `ggpfirstkind` are also
instantiated with `φ ≠ 0` (`I_act = {0}`), not only at the open datum `openDatum 1` (where `φ = 0`). -/

/-- `(k₀, ς⁻¹(0), 𝖲) = (1, 0, ∅)`: `0 ∈ I₊`, `φ₀ = 1`. -/
def dP23 : OrbitDatum 1 where
  k0 := 1
  sinv := fun _ => 0
  k0_le := le_rfl
  sinv_le := by intro i _; omega
  sinv_ne := by intro i _; omega
  sinv_inj := by intro i j hi hj _; omega
  S := ∅
  S_sub := by intro i hi; simp at hi
  S_anti := by intro i hi; simp at hi

/-- `(k₀, ς⁻¹(0), 𝖲) = (0, 1, ∅)`: `0 ∈ I₋`, `φ₀ = -1`. -/
def dM23 : OrbitDatum 1 where
  k0 := 0
  sinv := fun _ => 1
  k0_le := Nat.zero_le _
  sinv_le := by intro i _; omega
  sinv_ne := by intro i _; omega
  sinv_inj := by intro i j hi hj _; omega
  S := ∅
  S_sub := by intro i hi; simp at hi
  S_anti := by intro i hi; simp at hi

theorem d1p_phi : dP23.phi 0 = 1 := by
  have h : 0 ∈ dP23.Iplus := by
    rw [OrbitDatum.mem_Iplus, OrbitDatum.mem_Iact]
    exact ⟨⟨by decide, by simp [dP23]⟩, Or.inl (by simp [dP23])⟩
  rw [OrbitDatum.phi_of_mem_Iplus dP23 h]
  have hc : dP23.Iplus = {0} := by
    ext i; constructor
    · intro hi; have := ((OrbitDatum.mem_Iact dP23).mp ((OrbitDatum.mem_Iplus dP23).mp hi).1).1
      simp; omega
    · intro hi; simp at hi; subst hi; exact h
  simp [hc, OrbitDatum.posPlus]

theorem d1m_phi : dM23.phi 0 = -1 := by
  have hA : 0 ∈ dM23.Iact := by rw [OrbitDatum.mem_Iact]; exact ⟨by decide, by simp [dM23]⟩
  have hP : 0 ∉ dM23.Iplus := by
    intro h
    rcases ((OrbitDatum.mem_Iplus dM23).mp h).2 with h | ⟨l, hl, _⟩
    · simp [dM23] at h
    · simp [dM23] at hl
  have h : 0 ∈ dM23.Iminus := (OrbitDatum.mem_Iminus dM23).mpr ⟨hA, hP⟩
  rw [OrbitDatum.phi_of_mem_Iminus dM23 h]
  have hc : dM23.Iminus.filter (· < 0) = ∅ := by ext i; simp
  simp [OrbitDatum.posMinus]

example {t : ℕ} (ht : t ≤ HCOrder.N 1 2) := dP23.ggpbracket ex5 pi01 ex5_ggp.1 ex5_ggp.2 ht
example {t : ℕ} (ht : t ≤ HCOrder.N 1 2) := dM23.ggpbracket ex5 pi01 ex5_ggp.1 ex5_ggp.2 ht
example := dP23.ggpfirstkind ex5 pi01 ex5_ggp.1 ex5_ggp.2 (Nplus := 1) le_rfl
example := dM23.ggpfirstkind ex5 1 ex5_ggp.1 ex5_ggp.2 (Nplus := 1) le_rfl
example (r s : ℕ) := dP23.ggpcancel r s
example (r s : ℕ) := dM23.ggpcancel r s

end AutomorphicPeriods.HCMultiplicityOne.GGP.NV23
