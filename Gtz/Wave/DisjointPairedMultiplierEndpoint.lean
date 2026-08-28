/-
# A deliberate paired-refusal multiplier and its exact endpoint marginals

The two directed mixed-refusal families need not carry equal coefficients in
an arbitrary Farkas certificate.  This module makes no such claim.  Instead it
chooses equal coefficients deliberately by pairing the two refusal
determinants on each inside/outside edge.

The first chosen mass is the natural outer product

  `(1 - t_inside) * t_outside`.

Its row and column marginals are exact.  Applying the abstract transportation
endpoint theorem to the *negative* paired determinant value returns a
cycle-free mass with the same marginals and a paired-refusal sum at least as
large as the dense natural mass.  Thus the remaining sign problem is finite on
supports of at most five edges.
-/
import Gtz.Wave.DisjointTransportationSixCycleDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Finset

/-- Negating the cost grid negates the total linear cost. -/
theorem transportationLinearCost_neg_right
    (mass value : Fin 3 → Fin 3 → ℝ) :
    transportationLinearCost mass (fun row col => -value row col)
      = -transportationLinearCost mass value := by
  simp only [transportationLinearCost]
  have hinner : ∀ row : Fin 3,
      (∑ col, mass row col * -value row col)
        = -(∑ col, mass row col * value row col) := by
    intro row
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun col _ => ?_
    ring
  rw [Finset.sum_congr rfl fun row _ => hinner row,
    Finset.sum_neg_distrib]

/-- **THE VALUE-NONDECREASING ENDPOINT.**  Apply the cost endpoint to `-value`. -/
theorem exists_valueNondecreasing_transportationEndpoint
    (mass value : Fin 3 → Fin 3 → ℝ)
    (hmass : ∀ row col, 0 ≤ mass row col) :
    ∃ endpoint : Fin 3 → Fin 3 → ℝ,
      (∀ row col, 0 ≤ endpoint row col)
        ∧ (∀ row, transportationRowMarginal endpoint row
            = transportationRowMarginal mass row)
        ∧ (∀ col, transportationColMarginal endpoint col
            = transportationColMarginal mass col)
        ∧ transportationLinearCost mass value ≤ transportationLinearCost endpoint value
        ∧ ¬ HasPositiveTransportationRectangle endpoint
        ∧ ¬ HasPositiveTransportationSixCycle endpoint
        ∧ positiveTransportationSupportCount endpoint ≤ 5 := by
  obtain ⟨endpoint, hendNonnegative, hendRows, hendCols, hendCost,
    hendRectangle, hendSixCycle, hendSupport⟩ :=
      exists_costNonincreasing_transportationEndpoint mass
        (fun row col => -value row col) hmass
  refine ⟨endpoint, hendNonnegative, hendRows, hendCols, ?_,
    hendRectangle, hendSixCycle, hendSupport⟩
  rw [transportationLinearCost_neg_right,
    transportationLinearCost_neg_right] at hendCost
  linarith

/-- An outer-product transportation mass. -/
noncomputable def outerTransportationMass
    (rowFactor colFactor : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun row col => rowFactor row * colFactor col

theorem outerTransportationMass_nonnegative
    {rowFactor colFactor : Fin 3 → ℝ}
    (hrow : ∀ row, 0 ≤ rowFactor row)
    (hcol : ∀ col, 0 ≤ colFactor col) :
    ∀ row col, 0 ≤ outerTransportationMass rowFactor colFactor row col := by
  intro row col
  exact mul_nonneg (hrow row) (hcol col)

/-- Exact row marginal of an outer mass. -/
theorem outerTransportationMass_rowMarginal
    (rowFactor colFactor : Fin 3 → ℝ) (row : Fin 3) :
    transportationRowMarginal (outerTransportationMass rowFactor colFactor) row
      = rowFactor row * ∑ col, colFactor col := by
  rw [transportationRowMarginal]
  simp only [outerTransportationMass, Finset.mul_sum]

/-- Exact column marginal of an outer mass. -/
theorem outerTransportationMass_colMarginal
    (rowFactor colFactor : Fin 3 → ℝ) (col : Fin 3) :
    transportationColMarginal (outerTransportationMass rowFactor colFactor) col
      = colFactor col * ∑ row, rowFactor row := by
  rw [transportationColMarginal]
  calc
    (∑ row, outerTransportationMass rowFactor colFactor row col)
        = ∑ row, rowFactor row * colFactor col := by rfl
    _
        = (∑ row, rowFactor row) * colFactor col := by rw [Finset.sum_mul]
    _ = colFactor col * ∑ row, rowFactor row := by ring

/-- The paired determinant value on the `3 x 3` inside/outside grid. -/
noncomputable def pairedSwapValueGrid
    (firstForm secondForm : Matrix (Fin 3) (Fin 3) ℝ)
    (added removed : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun inside outside => pairedSwapDetSum firstForm secondForm
    (added outside) (removed inside)

/-- The deliberate natural paired mass `(1-t_inside) t_outside`. -/
noncomputable def coWeightWeightTransportationMass
    (insideWeight outsideWeight : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  outerTransportationMass (fun inside => 1 - insideWeight inside) outsideWeight

theorem coWeightWeightTransportationMass_nonnegative
    {insideWeight outsideWeight : Fin 3 → ℝ}
    (hinside : ∀ inside, insideWeight inside ≤ 1)
    (houtside : ∀ outside, 0 ≤ outsideWeight outside) :
    ∀ inside outside,
      0 ≤ coWeightWeightTransportationMass insideWeight outsideWeight inside outside := by
  exact outerTransportationMass_nonnegative
    (fun inside => sub_nonneg.mpr (hinside inside)) houtside

/-- Exact inside-row marginal of the natural paired mass. -/
theorem coWeightWeightTransportationMass_rowMarginal
    (insideWeight outsideWeight : Fin 3 → ℝ) (inside : Fin 3) :
    transportationRowMarginal
        (coWeightWeightTransportationMass insideWeight outsideWeight) inside
      = (1 - insideWeight inside) * ∑ outside, outsideWeight outside := by
  exact outerTransportationMass_rowMarginal
    (fun index => 1 - insideWeight index) outsideWeight inside

/-- Exact outside-column marginal of the natural paired mass. -/
theorem coWeightWeightTransportationMass_colMarginal
    (insideWeight outsideWeight : Fin 3 → ℝ) (outside : Fin 3) :
    transportationColMarginal
        (coWeightWeightTransportationMass insideWeight outsideWeight) outside
      = outsideWeight outside * ∑ inside, (1 - insideWeight inside) := by
  exact outerTransportationMass_colMarginal
    (fun index => 1 - insideWeight index) outsideWeight outside

/-- **THE NATURAL PAIRED-REFUSAL ENDPOINT.**  The coefficients on the two
directed determinants are equal by construction, not inference.  The endpoint
keeps the explicit natural marginals and does not decrease their paired
determinant sum. -/
theorem exists_coWeightWeight_pairedSwapEndpoint
    (insideWeight outsideWeight : Fin 3 → ℝ)
    (hinside : ∀ inside, insideWeight inside ≤ 1)
    (houtside : ∀ outside, 0 ≤ outsideWeight outside)
    (firstForm secondForm : Matrix (Fin 3) (Fin 3) ℝ)
    (added removed : Fin 3 → Fin 3 → ℝ) :
    ∃ endpoint : Fin 3 → Fin 3 → ℝ,
      (∀ inside outside, 0 ≤ endpoint inside outside)
        ∧ (∀ inside, transportationRowMarginal endpoint inside
            = (1 - insideWeight inside) * ∑ outside, outsideWeight outside)
        ∧ (∀ outside, transportationColMarginal endpoint outside
            = outsideWeight outside * ∑ inside, (1 - insideWeight inside))
        ∧ transportationLinearCost
              (coWeightWeightTransportationMass insideWeight outsideWeight)
              (pairedSwapValueGrid firstForm secondForm added removed)
            ≤ transportationLinearCost endpoint
              (pairedSwapValueGrid firstForm secondForm added removed)
        ∧ ¬ HasPositiveTransportationRectangle endpoint
        ∧ ¬ HasPositiveTransportationSixCycle endpoint
        ∧ positiveTransportationSupportCount endpoint ≤ 5 := by
  obtain ⟨endpoint, hendNonnegative, hendRows, hendCols, hendValue,
    hendRectangle, hendSixCycle, hendSupport⟩ :=
      exists_valueNondecreasing_transportationEndpoint
        (coWeightWeightTransportationMass insideWeight outsideWeight)
        (pairedSwapValueGrid firstForm secondForm added removed)
        (coWeightWeightTransportationMass_nonnegative hinside houtside)
  refine ⟨endpoint, hendNonnegative, ?_, ?_, hendValue,
    hendRectangle, hendSixCycle, hendSupport⟩
  · intro inside
    rw [hendRows inside, coWeightWeightTransportationMass_rowMarginal]
  · intro outside
    rw [hendCols outside, coWeightWeightTransportationMass_colMarginal]

end Gtz
