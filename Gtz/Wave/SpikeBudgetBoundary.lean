import Gtz.Wave.AtomShadowTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The spike budget boundary — the constant two is sharp

The landed budget law `Gtz.exists_deflated_pair_of_pivot_budget` takes a pivot of
positive shifted diagonal and the division-free budget
`W' * K_pp + 2 * scale pivot * (1 - P_pp) < K_pp`, and it supplies a strict deflated
pair.  This module shows that the constant two of that budget is SHARP.  The law holds
at two, and it fails at every constant below two.

**The boundary chart.**  Five planar rows sit on three lines of the plane, at 0, 60 and
120 degrees, with squared masses `1/3, 1/3, 1/3, 1/3` and `2/3`.  The PIVOT is slot `0`, at share
`1/2`.  The scales are `1/6` at the pivot, `1/12` at the four light planar slots and
`1/6` at the heavy planar slot, so the scale total is `2/3`.  At the pivot the spike trace
is `1/4` and the off-pivot mass is `1/2`, so `2 e + W' = 1` EXACTLY.  The chart sits on
the boundary of the law.

**The ten determinants.**  Eight of the ten triple determinants through the pivot are
EXACTLY ZERO, and the other two are `-1/72`.  The two negative ones are the two pairs of
parallel planar rows.  So no pair of the pivot satisfies the strict conclusion, although
every one of the five pair minors is positive.  The failure sits in the cross clause
alone, and at eight pairs it is an equality.

**The sharp constant.**  The budget quantity at a constant `c` is `1/6 + c/12`, and the
shifted diagonal of the pivot is `1/3`.  The strict budget holds at this chart exactly
when `c < 2`.  So one fixed chart refutes the law at EVERY constant below two at once,
and the landed law supplies the law at two.  No aggregate certificate can carry slack
anywhere on that boundary.

**The field.**  The chart needs `Q(sqrt 2, sqrt 3)`.  The Gram carries `sqrt 2` at the
cross entries of the fifth slot, and no chart of this family is rational.  The cause is
the mass of a single-row line, which is `2/3`, and which forces one spike coordinate of
square `1/3`.

**The tie reading.**  The same boundary point carries the uniform split ties of type C
and of type D.  At the pivot of share `13/18` at uniform weight `1/6` the shifted
diagonal is `5/9`, the spike trace is `1/12` and the off-pivot mass is `5/6`, so
`2 e + W' = 1` again.  The boundary of the law is attained at a landed extremal shape.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.budgetBoundaryFrame`, `Gtz.budgetBoundaryScale` — the boundary chart.
* `Gtz.budgetBoundaryFrame_frame`, `Gtz.budgetBoundaryScale_pos`,
  `Gtz.budgetBoundaryScale_sum` — the chart is a tight frame with positive scales of
  total `2/3`.
* `Gtz.budgetBoundaryFrame_gram_pivot`, `Gtz.budgetBoundaryFrame_shiftedDiag_pivot` —
  the pivot share is `1/2` and the pivot shifted diagonal is `1/3`.
* `Gtz.budgetBoundaryFrame_pairMinor_pos` — every pair minor of the pivot is positive.
* `Gtz.budgetBoundaryFrame_tripleDet_nonpos` — **THE TEN DETERMINANTS**: no triple
  determinant through the pivot is positive.
* `Gtz.AtomPivotBudgetClosed` — the budget law at a free constant.
* `Gtz.atomPivotBudgetClosed_two` — the landed law, read at the constant two.
* `Gtz.not_atomPivotBudgetClosed_of_lt_two` — **THE RESULT**: the law is false at
  every constant below two.
* `Gtz.budgetBoundaryFrame_budget_boundary` — the chart sits exactly on the boundary of
  the landed budget.
-/

namespace Gtz

open Matrix

/-! ## Layer 0 — the boundary chart -/

/-- The BUDGET BOUNDARY FRAME.  Five planar rows on three lines of the plane at 0, 60
and 120 degrees, with squared masses `1/3` four times and `2/3` once, and the pivot at slot `0`
of share `1/2`.  Slots `1` and `2` are parallel, and slots `3` and `4` are parallel.  The field is `Q(sqrt 2, sqrt 3)`. -/
noncomputable def budgetBoundaryFrame : Fin 6 → (Fin 3 → ℝ) :=
  ![![0, 0, Real.sqrt 2 / 2],
    ![Real.sqrt 3 / 3, 0, Real.sqrt 3 / 6],
    ![Real.sqrt 3 / 3, 0, Real.sqrt 3 / 6],
    ![Real.sqrt 3 / 6, 1 / 2, -(Real.sqrt 3) / 6],
    ![Real.sqrt 3 / 6, 1 / 2, -(Real.sqrt 3) / 6],
    ![-(Real.sqrt 3 * Real.sqrt 2) / 6, Real.sqrt 2 / 2, Real.sqrt 3 * Real.sqrt 2 / 6]]

/-- The BUDGET BOUNDARY SCALES.  The scale of a slot is proportional to the squared mass
of its planar row, at the factor `1/2 - e` with `e = 1/4` the spike trace.  The pivot
carries `1/6`, which puts the chart exactly on the boundary of the landed budget. -/
noncomputable def budgetBoundaryScale : Fin 6 → ℝ :=
  ![1/6, 1/12, 1/12, 1/12, 1/12, 1/6]

/-! ## Layer 1 — the chart is a datum of the class -/

/-- **THE BOUNDARY CHART IS A TIGHT FRAME.**  The frame residual is exactly zero. -/
theorem budgetBoundaryFrame_frame : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, (budgetBoundaryFrame slot ⬝ᵥ probe) * (budgetBoundaryFrame slot ⬝ᵥ direction))
      = probe ⬝ᵥ direction := by
  intro probe direction
  have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [budgetBoundaryFrame, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val, Fin.isValue]
  ring_nf
  simp only [e2, e3]
  ring

/-- Each boundary scale is positive. -/
theorem budgetBoundaryScale_pos : ∀ slot, 0 < budgetBoundaryScale slot := by
  intro slot
  fin_cases slot <;> norm_num [budgetBoundaryScale]

/-- The boundary scales total `2/3`, which is below one, so the chart is inside the
hypothesis class of the campaign. -/
theorem budgetBoundaryScale_sum : (∑ slot, budgetBoundaryScale slot) = 2 / 3 := by
  simp only [budgetBoundaryScale, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val, Fin.isValue]
  norm_num

/-- The pivot of the boundary chart carries share `1/2`. -/
theorem budgetBoundaryFrame_gram_pivot :
    atomGram budgetBoundaryFrame 0 0 = 1 / 2 := by
  have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [atomGram, budgetBoundaryFrame, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Fin.isValue]
  ring_nf
  simp only [e2]
  ring

/-- The shifted diagonal of the pivot of the boundary chart is `1/3`, which is
positive. -/
theorem budgetBoundaryFrame_shiftedDiag_pivot :
    atomShiftedDiag budgetBoundaryFrame budgetBoundaryScale 0 = 1 / 3 := by
  have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [atomShiftedDiag, atomGram, budgetBoundaryFrame, budgetBoundaryScale,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.isValue]
  ring_nf
  simp only [e2]
  ring

/-- **EVERY PAIR MINOR OF THE PIVOT IS POSITIVE.**  The five values are `5/72` four
times and `5/36` once.  So the boundary chart fails the conclusion of the budget law in
the cross clause alone, and not in the two diagonal clauses. -/
theorem budgetBoundaryFrame_pairMinor_pos (slot : Fin 6) (hslot : (0 : Fin 6) ≠ slot) :
    0 < atomPairMinor budgetBoundaryFrame budgetBoundaryScale 0 slot := by
  have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have f2 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e2]; norm_num
  fin_cases slot <;>
    first
      | exact absurd rfl hslot
      | (simp only [atomPairMinor, atomShiftedDiag, atomGram, budgetBoundaryFrame,
           budgetBoundaryScale, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
           Fin.isValue]
         norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
         try ring_nf
         try simp only [e2, e3, f2]
         try norm_num)

/-- **THE TEN DETERMINANTS.**  No triple determinant through the pivot of the boundary
chart is positive.  Eight of the ten are exactly zero, and the two that carry the
parallel planar pairs are `-1/72`. -/
theorem budgetBoundaryFrame_tripleDet_nonpos (slotOne slotTwo : Fin 6)
    (hone : (0 : Fin 6) ≠ slotOne) (htwo : (0 : Fin 6) ≠ slotTwo)
    (hne : slotOne ≠ slotTwo) :
    atomTripleDet budgetBoundaryFrame budgetBoundaryScale 0 slotOne slotTwo ≤ 0 := by
  have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have f2 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e2]; norm_num
  have f3 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e3]; norm_num
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hone
      | exact absurd rfl htwo
      | exact absurd rfl hne
      | (simp only [atomTripleDet, atomShiftedDiag, atomGram, budgetBoundaryFrame,
           budgetBoundaryScale, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
           Fin.isValue]
         norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
         try ring_nf
         try simp only [e2, e3, f2, f3]
         try norm_num)

/-! ## Layer 2 — the budget law at a free constant -/

/-- The BUDGET LAW AT A FREE CONSTANT.  A pivot of positive shifted diagonal whose
division-free budget holds at the constant `c` supplies a strict deflated pair off the
pivot.  At `c = 2` this is the landed `Gtz.exists_deflated_pair_of_pivot_budget`. -/
def AtomPivotBudgetClosed (c : ℝ) : Prop :=
  ∀ (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ) (pivot : Fin 6),
    (∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction) →
    (∀ slot, 0 ≤ scale slot) →
    0 < atomShiftedDiag atom scale pivot →
    ((∑ slot, scale slot) - scale pivot) * atomShiftedDiag atom scale pivot
        + c * scale pivot * (1 - atomGram atom pivot pivot)
      < atomShiftedDiag atom scale pivot →
    ∃ slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < atomPairMinor atom scale pivot slotOne
        ∧ 0 < atomPairMinor atom scale pivot slotTwo
        ∧ atomPivotCross atom scale pivot slotOne slotTwo ^ 2
            < atomPairMinor atom scale pivot slotOne
              * atomPairMinor atom scale pivot slotTwo

/-- **THE LAW HOLDS AT THE CONSTANT TWO.**  This is the landed engine
`Gtz.exists_deflated_pair_of_pivot_budget`, read at the free constant. -/
theorem atomPivotBudgetClosed_two : AtomPivotBudgetClosed 2 := by
  intro atom scale pivot hframe hscale hpivot hbudget
  exact exists_deflated_pair_of_pivot_budget hframe hscale hpivot hbudget

/-- **THE BOUNDARY CHART SITS ON THE BOUNDARY.**  At the constant two the budget
quantity equals the shifted diagonal of the pivot exactly, so the landed law is silent
at this chart, and no smaller constant is silent. -/
theorem budgetBoundaryFrame_budget_boundary :
    ((∑ slot, budgetBoundaryScale slot) - budgetBoundaryScale 0)
        * atomShiftedDiag budgetBoundaryFrame budgetBoundaryScale 0
      + 2 * budgetBoundaryScale 0 * (1 - atomGram budgetBoundaryFrame 0 0)
    = atomShiftedDiag budgetBoundaryFrame budgetBoundaryScale 0 := by
  rw [budgetBoundaryScale_sum, budgetBoundaryFrame_shiftedDiag_pivot,
    budgetBoundaryFrame_gram_pivot]
  norm_num [budgetBoundaryScale]

/-- **THE RESULT.  THE CONSTANT TWO IS SHARP.**  At every constant below two the budget
law is false.  One fixed chart carries every one of those refutations, because its
budget quantity at the constant `c` is `1/6 + c/12` against a shifted diagonal of `1/3`,
and the strict budget holds there exactly when `c < 2`.  Together with
`Gtz.atomPivotBudgetClosed_two` this pins the constant of the landed budget law. -/
theorem not_atomPivotBudgetClosed_of_lt_two {c : ℝ} (hc : c < 2) :
    ¬ AtomPivotBudgetClosed c := by
  intro hlaw
  have hscale : ∀ slot, 0 ≤ budgetBoundaryScale slot := fun slot =>
    (budgetBoundaryScale_pos slot).le
  have hpivot : 0 < atomShiftedDiag budgetBoundaryFrame budgetBoundaryScale 0 := by
    rw [budgetBoundaryFrame_shiftedDiag_pivot]; norm_num
  have hpivotScale : budgetBoundaryScale 0 = 1 / 6 := by
    norm_num [budgetBoundaryScale]
  have hbudget : ((∑ slot, budgetBoundaryScale slot) - budgetBoundaryScale 0)
        * atomShiftedDiag budgetBoundaryFrame budgetBoundaryScale 0
      + c * budgetBoundaryScale 0 * (1 - atomGram budgetBoundaryFrame 0 0)
    < atomShiftedDiag budgetBoundaryFrame budgetBoundaryScale 0 := by
    rw [budgetBoundaryScale_sum, budgetBoundaryFrame_shiftedDiag_pivot,
      budgetBoundaryFrame_gram_pivot, hpivotScale]
    linarith
  obtain ⟨slotOne, slotTwo, hone, htwo, hne, _, _, hcross⟩ :=
    hlaw budgetBoundaryFrame budgetBoundaryScale 0 budgetBoundaryFrame_frame hscale
      hpivot hbudget
  have hdodgson := atomTripleDet_deflate budgetBoundaryFrame budgetBoundaryScale 0
    slotOne slotTwo
  rw [budgetBoundaryFrame_shiftedDiag_pivot] at hdodgson
  have hdet := budgetBoundaryFrame_tripleDet_nonpos slotOne slotTwo hone htwo hne
  linarith [hdodgson, hdet, hcross]

end Gtz
