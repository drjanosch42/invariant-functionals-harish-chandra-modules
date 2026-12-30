module

public import AutomorphicPeriods.HCMultiplicityOne.GGP.Blattner

/-!
# Non-vacuity of the interlacing determinant (`GGP/Blattner.lean`), `k = 2`

Split off from `GGP/Blattner.lean` (LEAN_CONVENTIONS §6.3: witnesses in `Witness/`).
-/

@[expose] public section

namespace AutomorphicPeriods.HCMultiplicityOne.GGP

open Finset

namespace NVB

/-- `x = (5, 2)`, `y = (3, 1)`: `5 ≥ 3 > 2 ≥ 1`, interlacing; the determinant is `1`. -/
theorem ex_yes : Interlaces (![5, 2] : Fin 2 → ℤ) ![3, 1] ∧
    (blattnerMat (![5, 2] : Fin 2 → ℤ) ![3, 1]).det = 1 := by
  have hI : Interlaces (![5, 2] : Fin 2 → ℤ) ![3, 1] := by
    intro i
    fin_cases i
    · exact ⟨by decide, fun _ => (by norm_num : (2 : ℤ) < 3)⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
  refine ⟨hI, ?_⟩
  simp [blattnerMat, Matrix.det_fin_two]

/-- `x = (5, 2)`, `y = (4, 3)`: `2 ≱ 3`, not interlacing; the determinant is `0`. -/
theorem ex_no : ¬ Interlaces (![5, 2] : Fin 2 → ℤ) ![4, 3] ∧
    (blattnerMat (![5, 2] : Fin 2 → ℤ) ![4, 3]).det = 0 := by
  have hI : ¬ Interlaces (![5, 2] : Fin 2 → ℤ) ![4, 3] := by
    intro h
    have := (h 1).1
    simp at this
  refine ⟨hI, ?_⟩
  simp [blattnerMat, Matrix.det_fin_two]

end NVB

end AutomorphicPeriods.HCMultiplicityOne.GGP
