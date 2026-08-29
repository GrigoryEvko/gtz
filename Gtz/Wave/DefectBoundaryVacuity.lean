/-
# The all-triple refusal is contradictory at a classified boundary

The positive defect boundary of `SelectionDefectPositiveBoundary` asks for

```
  forall first second third : Fin 5,
    tripleGapDet (atom first) (atom second) (atom third) <= 0 .
```

The three labels are not distinct.  At one repeated label the Sylvester
polynomial collapses to `3 * leverageOf a - 1`, so the hypothesis forces
every leverage below `1/3`.  A tie shadow makes every leverage at least one.
The two statements cannot hold together.

This module proves the collapse, the leverage floor of a classified boundary,
and the contradiction.  The consequence is that the all-triple form of the
refusal must be restricted to distinct labels.  Only the six distinct triples
of the canonical pattern are used by the certificate.
-/
import Gtz.Wave.SelectionDefectShadowTie
import Gtz.Wave.SelectionDefectShadowDesign

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- **THE SYLVESTER POLYNOMIAL AT ONE REPEATED ATOM.**  Three copies of one
atom give `3 * leverageOf a - 1`. -/
theorem tripleGapDet_self_self_self (a : Fin 3 → ℝ) :
    tripleGapDet a a a = 3 * leverageOf a - 1 := by
  rw [tripleGapDet, leverageOf_eq_dotProduct]
  ring

/-- A heavy atom has a strictly positive triple gap determinant at three
copies of itself. -/
theorem tripleGapDet_self_pos_of_heavy {a : Fin 3 → ℝ}
    (hheavy : 1 ≤ leverageOf a) : 0 < tripleGapDet a a a := by
  rw [tripleGapDet_self_self_self]
  linarith

/-- The full leverage of a raw atom is at least the leverage of its plane
shadow. -/
theorem leverage_shadow_le_leverage (atom : Fin 5 → (Fin 3 → ℝ))
    (frame : AxisFrame) (label : Fin 5) :
    leverageOf (selectionRawShadow atom frame label) ≤ leverageOf (atom label) := by
  rw [leverageOf_eq_dotProduct, leverageOf_eq_dotProduct,
    frame.dotProduct_split (atom label) (atom label)]
  have hshadow : selectionRawShadow atom frame label
      ⬝ᵥ selectionRawShadow atom frame label
      = (atom label ⬝ᵥ frame.pOne) * (atom label ⬝ᵥ frame.pOne)
        + (atom label ⬝ᵥ frame.pTwo) * (atom label ⬝ᵥ frame.pTwo) := by
    simp [selectionRawShadow, dotProduct, Fin.sum_univ_two]
  rw [hshadow]
  nlinarith [mul_self_nonneg (atom label ⬝ᵥ frame.axis)]

/-- **THE CLASSIFIED BOUNDARY IS ALL-HEAVY.**  A tie shadow makes every raw
atom heavy. -/
theorem leverage_one_le_of_shadow_isTie
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (hshadowTie : IsTie (selectionDefectShadowDesign atom weight frame sigma
      hweightPos hweightSum hparseval))
    (label : Fin 5) : 1 ≤ leverageOf (atom label) := by
  have hshadowHeavy := heavy_of_isTie _ hshadowTie label
  exact le_trans hshadowHeavy (leverage_shadow_le_leverage atom frame label)

/-- **THE ALL-TRIPLE REFUSAL IS FALSE AT A CLASSIFIED BOUNDARY.**  The
hypothesis set of the positive defect boundary has no model: its refusal
clause contradicts the heaviness that its tie clause supplies. -/
theorem not_forall_tripleGapDet_nonpos_of_shadow_isTie
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (hshadowTie : IsTie (selectionDefectShadowDesign atom weight frame sigma
      hweightPos hweightSum hparseval)) :
    ¬ (∀ first second third : Fin 5,
        tripleGapDet (atom first) (atom second) (atom third) ≤ 0) := by
  intro hrefusal
  have hheavy := leverage_one_le_of_shadow_isTie atom weight frame sigma
    hweightPos hweightSum hparseval hshadowTie 0
  exact absurd (hrefusal 0 0 0) (not_le.mpr (tripleGapDet_self_pos_of_heavy hheavy))

/-- **THE REFUSAL IS FALSE AT EVERY HEAVY FAMILY.**  No tie, no design, and no
Parseval law is needed: one heavy atom refutes the all-triple form. -/
theorem not_forall_tripleGapDet_nonpos_of_heavy
    {atom : Fin 5 → (Fin 3 → ℝ)} {label : Fin 5}
    (hheavy : 1 ≤ leverageOf (atom label)) :
    ¬ (∀ first second third : Fin 5,
        tripleGapDet (atom first) (atom second) (atom third) ≤ 0) := fun hrefusal =>
  absurd (hrefusal label label label)
    (not_le.mpr (tripleGapDet_self_pos_of_heavy hheavy))

/-- The distinct-label form of the refusal, which the certificate actually
consumes.  Only the six triples of the canonical class pattern occur. -/
def DistinctTripleRefusal (atom : Fin 5 → (Fin 3 → ℝ)) : Prop :=
  ∀ first second third : Fin 5, first ≠ second → first ≠ third → second ≠ third →
    tripleGapDet (atom first) (atom second) (atom third) ≤ 0

/-- The all-triple form implies the distinct form.  The converse fails at a
heavy family, so the all-triple form is strictly stronger and empty. -/
theorem distinctTripleRefusal_of_forall
    {atom : Fin 5 → (Fin 3 → ℝ)}
    (hrefusal : ∀ first second third : Fin 5,
      tripleGapDet (atom first) (atom second) (atom third) ≤ 0) :
    DistinctTripleRefusal atom :=
  fun first second third _ _ _ => hrefusal first second third

end Gtz
