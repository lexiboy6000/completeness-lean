import CompletenessOfR.Assumptions

/-!
# Cauchy sequences and limits

The same definitions serve for `G` and later for its completion `Gbar G`,
because `Gbar G` is again an ordered abelian group: distances are `|x - y|`.
-/

namespace MyReal

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- A Cauchy sequence. -/
def IsCauchy (x : ℕ → G) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε

/-- `x n → L`. -/
def TendsTo (x : ℕ → G) (L : G) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |x n - L| < ε

/-- Every Cauchy sequence converges. -/
def IsComplete (G : Type*) [AddCommGroup G] [LinearOrder G] : Prop :=
  ∀ x : ℕ → G, IsCauchy x → ∃ L, TendsTo x L

/-- Constant sequences are Cauchy. -/

def isConstant (x : ℕ → G) : Prop := ∃ (a : G), ∀ n, x n = a

theorem isCauchy_const (a : G) (x: ℕ → G): isConstant x → IsCauchy x := by

  intro h
  obtain ⟨a, all_n_const⟩ :=  h

  unfold IsCauchy
  intro ε
  intro ε_greater_zero

  use 0             -- N = 0
  intro m
  intro m_greater_N -- N = 0 by use 0
  intro n
  intro n_greater_N

  rw[all_n_const n]
  rw[all_n_const m]

  have h_zero (c : G): |c - c| = 0 := by
    rw [sub_self]  -- Turns |c - c| into |0|
    rw [abs_zero]  -- Turns |0| into 0

  rw[h_zero a]

  exact ε_greater_zero




/-- Convergent ⇒ Cauchy. -/
theorem TendsTo.isCauchy [DenselyOrdered G] {x : ℕ → G} {L : G}
    (h : TendsTo x L) : IsCauchy x := by
  sorry

/-- Limits are unique. -/
theorem TendsTo.unique [DenselyOrdered G] {x : ℕ → G} {L L' : G}
    (h : TendsTo x L) (h' : TendsTo x L') : L = L' := by
  sorry

/-- If the terms are within `e n` of `y n`, where `e n → 0` and `y n → L`,
then `x n → L` too. -/
theorem TendsTo.of_close [DenselyOrdered G] {x y e : ℕ → G} {L : G}
    (hy : TendsTo y L) (he : TendsTo e 0) (hxy : ∀ n, |x n - y n| < e n) :
    TendsTo x L := by
  sorry

end MyReal
