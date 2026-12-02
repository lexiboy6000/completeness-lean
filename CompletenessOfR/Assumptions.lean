import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.DenselyOrdered

/-!
# Minimal assumptions on the "rationals"

We build `ℝ` from `ℚ`, but the completeness argument only uses a few
properties of `ℚ`. In this formalization we replace `ℚ` by an arbitrary type
`G` satisfying exactly those properties:

1. `[AddCommGroup G]`        -- `G` is an abelian group
2. `[LinearOrder G]`         -- with a total order
3. `[IsOrderedAddMonoid G]`  -- compatibility: `a ≤ b → c + a ≤ c + b`
4. `[DenselyOrdered G]`      -- no smallest positive element (gives halving)
5. `[HasNullSeq G]`          -- a sequence of positives tending to `0`
                               (for `ℚ`: `e n = (1/2)^n`)

No multiplication, division, or Archimedean property is assumed.

## ZFC ↔ Lean dictionary

* sequences `ℕ → ℚ`                  ↔ the function type `ℕ → G`
* specification (keep Cauchy ones)    ↔ the subtype `{x : ℕ → G // IsCauchy x}`
* equivalence classes + replacement   ↔ `Quotient` of a `Setoid`
* "well defined"                      ↔ the proof obligation of `Quotient.lift`
* axiom of choice                     ↔ `Classical.choose`
* least `N_k`, `j_k` (well-ordering)  ↔ `Nat.find`
-/

namespace MyReal

/-- Assumption 5: a sequence of positive elements that tends to `0`.
For `ℚ` this is `e n = (1/2)^n`. -/
-- this is is a class of objects called "HasNullSeq", and we declare via..
-- HasNullSeq G for a G such that is additive commutative group with compatable order.
-- HasNullSeq G then gives me a new variable with this NullSeq property.
class HasNullSeq (G : Type*) [AddCommGroup G] [LinearOrder G] where
  e : ℕ → G
  e_pos : ∀ n, 0 < e n
  e_small : ∀ ε : G, 0 < ε → ∃ N, ∀ n ≥ N, e n < ε

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Halving. In a dense ordered group every `ε > 0` has an
`η > 0` with `η + η ≤ ε`. -/
theorem exists_half [DenselyOrdered G] {ε : G} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ η + η ≤ ε := by
    obtain ⟨δ, hδ0, hδε⟩ := exists_between hε
    by_cases one: δ + δ ≤ ε
    exact ⟨δ,hδ0,one⟩ --- := what?? oh completes case
    have two: ε ≤ δ + δ := by
      sorry
    have ε_min_δ_greater_zero : 0 < ε - δ := by
      exact sub_pos.mpr hδε
    have simplify : ε - δ + (ε - δ) = ε + ε - (δ + δ) := by
      sorry
    have bound : ε + ε - (δ + δ) ≤ ε + ε - ε := by
      exact sub_le_sub_left two (ε + ε)
    have cancel : ε + ε - ε = ε := by
      exact add_sub_cancel_right ε ε --can use abel here instead
    have final : ε - δ + (ε - δ) ≤ ε := by
      rw [simplify]
      rw[cancel] at bound
      exact bound
    exact ⟨ε - δ, ε_min_δ_greater_zero, final⟩


/-- Thirds, for the three-term triangle inequality. -/
theorem exists_third [DenselyOrdered G] {ε : G} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ η + η + η ≤ ε := by

    obtain ⟨δ,δ0,δδε⟩ := exists_half hε

    obtain ⟨η,η0,ηηδ⟩  := exists_half δ0


    have simplify: η + η ≤ δ → η + η + η + η ≤ δ + δ := by
      sorry
    have transitive {a b c : G}: a ≤ b → b ≤ c → a ≤ c := by
      sorry
    have exists_fourth: η + η + η + η ≤ ε := by
      exact transitive (simplify ηηδ) δδε

    have cancel_to_zero {a : G}: a + (-a) = 0 := by
     sorry

    have negative_less_zero {a : G}: 0 ≤ a → -a ≤ 0 := by
      sorry
    have add_inequality {a b : G} (c : G): a ≤ b → a + c ≤ b + c := by
      sorry


    have η0_bar: 0 < η -> 0 ≤ η := by
      sorry
    have mini: η + η + η ≤ η + η + η + η := by
      have h: -η ≤ 0 := negative_less_zero (η0_bar η0)
      have h2 : -η + (η + (η + η + η)) ≤ 0 + (η + (η + η + η)) :=
      add_inequality (η + (η + η + η)) h
      rw [neg_add_cancel_left, zero_add, add_comm η (η + η + η)] at h2
      exact h2

    have ηηηε : η + η + η ≤ ε := by
     exact transitive mini exists_fourth

    exact ⟨η, η0, ηηηε⟩




end MyReal
