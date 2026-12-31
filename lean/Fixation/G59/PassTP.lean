import Fixation.G59.Check
import Fixation.G59.TableTP
import Fixation.G59.TableHP
import Mathlib.Tactic.IntervalCases

/-!
The table for the upper bound of `E[T; fixation]` passes its check.  Its source is the upper bound
of the fixation probability; `2048 = 2 ^ 31 / 2 ^ 20` is the ratio of the scales.
The kernel evaluates the check at all 42,240 states; this takes about half a minute.
-/

namespace Fixation.G59

theorem tp_ok : ∀ x0 < 2, ∀ x1 < 5, allFrom x0 x1
    (superAt 2048 (look tp0) (look tp1) (look tp2) (look hp0) (look hp1) (look hp2)) = true := by
  intro x0 h0 x1 h1
  interval_cases x0 <;> interval_cases x1 <;> decide +kernel

end Fixation.G59
