# completeness-lean

A Lean 4 + Mathlib formalization of the construction of ℝ as the completion of ℚ and the proof that it is complete. The argument is done for any dense ordered abelian group `G` that has a null sequence. Setting `G = ℚ` gives the real numbers.

- `CompletenessOfR/Assumptions.lean`: the minimal assumptions on `G`
- `CompletenessOfR/Cauchy.lean`: Cauchy sequences and limits
- `CompletenessOfR/Completion.lean`: the completion `Gbar G`
- `CompletenessOfR/Complete.lean`: `Gbar G` is complete
- `CompletenessOfR/Rationals.lean`: the case `G = ℚ`

## Build

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```
