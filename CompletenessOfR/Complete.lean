import CompletenessOfR.Completion

/-!
# Completeness of `Gbar G`

The idea: approximate each `X n` by a point `ι (q n)` of `G`, with error
`ι (e n) → 0`. The `q n` form a Cauchy sequence in `G`, so they define a
point `L = [q]` of `Gbar G`, and `X n → L`.
-/

noncomputable section

namespace MyReal

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  [DenselyOrdered G]

/-- Every positive element of `Gbar G` lies above some positive `ι q`. -/
theorem exists_iota_lt {ε : Gbar G} (hε : 0 < ε) :
    ∃ q : G, 0 < q ∧ iota q < ε := by
  sorry

/-- Wiseness: to show `X n → L` in `Gbar G` it is
enough to test `ε` of the form `ι q`. -/
theorem tendsTo_of_iota {X : ℕ → Gbar G} {L : Gbar G}
    (h : ∀ q : G, 0 < q → ∃ N, ∀ n ≥ N, |X n - L| < iota q) :
    TendsTo X L := by
  sorry

/-- Formal limits are real limits: `ι (x n) → [x]`. -/
theorem tendsTo_iota_mk (x : CauchySeqs G) :
    TendsTo (fun n => iota (x.1 n)) (mk x) := by
  sorry

/-- Density: every `X` has points `ι q` arbitrarily close. -/
theorem exists_iota_near (X : Gbar G) {ε : Gbar G} (hε : 0 < ε) :
    ∃ q : G, |X - iota q| < ε := by
  sorry

/-- `ι (e n) → 0` in `Gbar G`. -/
theorem tendsTo_iota_e [HasNullSeq G] :
    TendsTo (fun n => (iota (HasNullSeq.e n) : Gbar G)) 0 := by
  sorry

/-- **Completeness**. -/
theorem isComplete [HasNullSeq G] : IsComplete (Gbar G) := by
  intro X hX
  -- Approximation: pick `q n : G` with `|X n - ι (q n)| < ι (e n)`.
  -- (`choose` is where the axiom of choice enters.)
  choose q hq using fun n => exists_iota_near (X n) (iota_pos (HasNullSeq.e_pos (G := G) n))
  -- Step 1: `q` is Cauchy in `G`.
  have hqC : IsCauchy q := by
    sorry
  -- The limit is the class of the approximating sequence.
  refine ⟨mk ⟨q, hqC⟩, ?_⟩
  -- Step 2: `X n → [q]`.
  sorry

end MyReal

end
