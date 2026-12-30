module

public import Mathlib
public import AutomorphicPeriods.HCMultiplicityOne.GGP.Orbits

/-!
# Non-vacuity of `OrbitDatum`, `ggpphi`, `ggplp`

Two explicit data : the open orbit for `p = 2`
(`k₀ = 0`, `ς⁻¹(i) = 2 - i`, `𝖲 = {0,1}`) and a mixed datum for `p = 3`
(`k₀ = 1`, `ς⁻¹ = (0,3,2)`, `𝖲 = {1}`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

/-- `p = 2`, open orbit. -/
def dOpen : OrbitDatum 2 where
  k0 := 0
  sinv := fun i => 2 - i
  k0_le := by omega
  sinv_le := by intro i _; omega
  sinv_ne := by intro i hi; omega
  sinv_inj := by intro i j hi hj h; omega
  S := {0, 1}
  S_sub := by intro i hi; simp at hi; omega
  S_anti := by intro i hi j hj; simp at hi hj; omega

/-- `p = 3`, mixed datum. -/
def dMix : OrbitDatum 3 where
  k0 := 1
  sinv := fun i => if i = 0 then 0 else if i = 1 then 3 else 2
  k0_le := by omega
  sinv_le := by intro i _; split_ifs <;> omega
  sinv_ne := by intro i hi; split_ifs <;> omega
  sinv_inj := by intro i j hi hj h; split_ifs at h <;> omega
  S := {1}
  S_sub := by intro i hi; simp at hi; subst hi; simp
  S_anti := by intro i hi j hj; simp at hi hj; subst hi; subst hj; simp

example := OrbitDatum.ggpphi dOpen
example := OrbitDatum.ggpphi dMix
example (r s : ℕ) := OrbitDatum.ggplp_separation dOpen r s
example (r s : ℕ) := OrbitDatum.ggplp_separation dMix r s
example {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s') := OrbitDatum.ggplp_monotone dOpen hr hs
example {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s') := OrbitDatum.ggplp_monotone dMix hr hs

end AutomorphicPeriods.HCMultiplicityOne.GGP
