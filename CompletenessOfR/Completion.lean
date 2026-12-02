import CompletenessOfR.Cauchy

/-!
# The completion `Gbar G`

For `G = ℚ`, `Gbar ℚ` is `ℝ`.
-/

noncomputable section

namespace MyReal

variable (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  [DenselyOrdered G]

/-! ## Step 1: the ambient space -/

/-- The set `S` of Cauchy sequences (specification). -/
abbrev CauchySeqs := {x : ℕ → G // IsCauchy x}

/-- `x ~ y ↔ x n - y n → 0`. -/
def Rel (x y : CauchySeqs G) : Prop :=
  TendsTo (fun n => x.1 n - y.1 n) 0

/-- `~` is an equivalence relation. -/
theorem rel_equivalence : Equivalence (Rel G) := by
  sorry

instance setoid : Setoid (CauchySeqs G) := ⟨Rel G, rel_equivalence G⟩

/-- The completion: equivalence classes of Cauchy sequences (replacement). -/
def Gbar : Type _ := Quotient (setoid G)

variable {G}

/-- The class `[x]` of a Cauchy sequence. -/
def mk (x : CauchySeqs G) : Gbar G := Quotient.mk _ x

/-! ## Step 3: arithmetic -/

theorem isCauchy_add {x y : ℕ → G} (hx : IsCauchy x) (hy : IsCauchy y) :
    IsCauchy (fun n => x n + y n) := by
  sorry

theorem isCauchy_neg {x : ℕ → G} (hx : IsCauchy x) :
    IsCauchy (fun n => -x n) := by
  sorry

theorem isCauchy_abs {x : ℕ → G} (hx : IsCauchy x) :
    IsCauchy (fun n => |x n|) := by
  sorry

instance : Zero (Gbar G) := ⟨mk ⟨fun _ => 0, isCauchy_const (0 : G) _ ⟨0, fun _ => rfl⟩⟩⟩

/-- `[x] + [y] := [x + y]`. The `sorry` is the well-definedness proof. -/
instance : Add (Gbar G) :=
  ⟨Quotient.map₂ (fun x y => ⟨fun n => x.1 n + y.1 n, isCauchy_add x.2 y.2⟩)
    (by sorry)⟩

/-- `-[x] := [-x]`. The `sorry` is the well-definedness proof. -/
instance : Neg (Gbar G) :=
  ⟨Quotient.map (fun x => ⟨fun n => -x.1 n, isCauchy_neg x.2⟩) (by sorry)⟩

theorem mk_add (x y : CauchySeqs G) :
    mk x + mk y = mk ⟨fun n => x.1 n + y.1 n, isCauchy_add x.2 y.2⟩ := rfl

theorem mk_neg (x : CauchySeqs G) :
    -mk x = mk ⟨fun n => -x.1 n, isCauchy_neg x.2⟩ := rfl

/-- The group laws hold term by term. -/
instance : AddCommGroup (Gbar G) where
  add_assoc := by sorry
  zero_add := by sorry
  add_zero := by sorry
  add_comm := by sorry
  neg_add_cancel := by sorry
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem mk_sub (x y : CauchySeqs G) :
    mk x - mk y = mk ⟨fun n => x.1 n - y.1 n,
      by simpa [sub_eq_add_neg] using isCauchy_add x.2 (isCauchy_neg y.2)⟩ := by
  sorry

/-! ## Step 3: the order -/

/-- A sequence is eventually `≥ δ` for some `δ > 0`. -/
def IsPos (x : ℕ → G) : Prop :=
  ∃ δ > 0, ∃ N, ∀ n ≥ N, δ ≤ x n

/-- Positivity of a class. The `sorry` is well-definedness. -/
def Pos : Gbar G → Prop :=
  Quotient.lift (fun x : CauchySeqs G => IsPos x.1) (by sorry)

theorem pos_mk (x : CauchySeqs G) : Pos (mk x) ↔ IsPos x.1 := Iff.rfl

/-- Trichotomy: at least one case holds. -/
theorem trichotomy (X : Gbar G) : X = 0 ∨ Pos X ∨ Pos (-X) := by
  sorry

/-- At most one of `Pos X`, `Pos (-X)`. -/
theorem not_pos_and_pos_neg (X : Gbar G) : ¬(Pos X ∧ Pos (-X)) := by
  sorry

theorem not_pos_zero : ¬ Pos (0 : Gbar G) := by
  sorry

theorem pos_add {X Y : Gbar G} (hX : Pos X) (hY : Pos Y) : Pos (X + Y) := by
  sorry

/-- `X ≤ Y ↔ X = Y ∨ Y - X > 0`. -/
instance : LinearOrder (Gbar G) where
  le X Y := X = Y ∨ Pos (Y - X)
  le_refl := by sorry
  le_trans := by sorry
  le_antisymm := by sorry
  le_total := by sorry
  toDecidableLE := Classical.decRel _

instance : IsOrderedAddMonoid (Gbar G) where
  add_le_add_left := by sorry

theorem zero_lt_iff_pos {X : Gbar G} : 0 < X ↔ Pos X := by
  sorry

/-- Eventual comparison. -/
theorem mk_le_mk_of_eventually {x y : CauchySeqs G}
    (h : ∃ N, ∀ n ≥ N, x.1 n ≤ y.1 n) : mk x ≤ mk y := by
  sorry

/-- `|[x]| = [|x|]`. -/
theorem abs_mk (x : CauchySeqs G) :
    |mk x| = mk ⟨fun n => |x.1 n|, isCauchy_abs x.2⟩ := by
  sorry

/-! ## The embedding `ι : G → Gbar G` -/

/-- `ι a` is the class of the constant sequence `(a, a, a, …)`. -/
def iota (a : G) : Gbar G := mk ⟨fun _ => a, isCauchy_const a _ ⟨a, fun _ => rfl⟩⟩

theorem iota_zero : iota (0 : G) = 0 := rfl

theorem iota_add (a b : G) : iota (a + b) = iota a + iota b := rfl

theorem iota_neg (a : G) : iota (-a) = -iota a := rfl

theorem iota_sub (a b : G) : iota (a - b) = iota a - iota b := by
  sorry

theorem iota_lt_iota {a b : G} : iota a < iota b ↔ a < b := by
  sorry

theorem iota_le_iota {a b : G} : iota a ≤ iota b ↔ a ≤ b := by
  sorry

theorem iota_pos {a : G} (ha : 0 < a) : 0 < (iota a : Gbar G) := by
  rw [← iota_zero]; exact iota_lt_iota.2 ha

/-- `ι` is an isometry: `|ι a - ι b| = ι |a - b|`. -/
theorem abs_iota_sub (a b : G) : |iota a - iota b| = iota |a - b| := by
  sorry

/-- `Gbar G` again satisfies assumption 4. -/
instance : DenselyOrdered (Gbar G) := by
  sorry

/-- `Gbar G` again satisfies assumption 5, using `ι ∘ e`. -/
instance [HasNullSeq G] : HasNullSeq (Gbar G) where
  e n := iota (HasNullSeq.e n)
  e_pos n := iota_pos (HasNullSeq.e_pos n)
  e_small := by sorry

end MyReal

end
