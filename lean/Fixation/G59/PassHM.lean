import Fixation.G59.Check
import Fixation.G59.TableHM
import Mathlib.Tactic.IntervalCases

/-!
The table for the lower bound of the fixation probability passes its check.
The kernel evaluates the check at all 42,240 states; this takes about half a minute.
-/

namespace Fixation.G59

theorem hm_ok : ∀ x0 < 2, ∀ x1 < 5, allFrom x0 x1
    (subAt (look hm0) (look hm1) (look hm2)) = true := by
  intro x0 h0 x1 h1
  interval_cases x0 <;> interval_cases x1 <;> decide +kernel

end Fixation.G59
