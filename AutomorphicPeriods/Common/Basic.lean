module

public import Mathlib

/-!
# AutomorphicPeriods.Common.Basic

Shared elementary infrastructure for all manuscript libraries. Smoke test of the toolchain.
-/

@[expose] public section

namespace AutomorphicPeriods

/-- Smoke test: Mathlib is importable and `decide`/`norm_num` work. -/
theorem smoke : (2 : ℤ) + 2 = 4 := by norm_num

end AutomorphicPeriods
