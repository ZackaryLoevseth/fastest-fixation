import Fixation.G59.Check
import Fixation.G59.TableUP
import Mathlib.Tactic.IntervalCases

/-!
The table for the upper bound of `E[T]` passes its check.  Its source is `1 = 1048576 / 2 ^ 20`.
The kernel evaluates the check at all 42,240 states; this takes about half a minute.
-/

namespace Fixation.G59

theorem up_ok : ∀ x0 < 2, ∀ x1 < 5, allFrom x0 x1
    (superAt' 1048576 (look up0) (look up1)) = true := by
  intro x0 h0 x1 h1
  interval_cases x0 <;> interval_cases x1 <;> decide +kernel

end Fixation.G59
