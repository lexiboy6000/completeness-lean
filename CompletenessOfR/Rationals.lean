import CompletenessOfR.Complete
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Instantiating `G = ℚ`: the real numbers

Mathlib already knows that `ℚ` is a dense ordered abelian group. The only
thing left to supply is assumption 5, the null sequence `(1/2)^n`. This is
the one place where the Archimedean property of `ℚ` is used.
-/

noncomputable section

namespace MyReal

instance : HasNullSeq ℚ where
  e n := (1 / 2) ^ n
  e_pos n := by positivity
  e_small := by
    sorry

/-- The real numbers, constructed as the completion of `ℚ`. -/
abbrev Reals : Type := Gbar ℚ

/-- `ℝ` is complete. -/
theorem reals_complete : IsComplete Reals := isComplete

end MyReal

end
