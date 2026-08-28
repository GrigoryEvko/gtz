/-
# The chordless six-cycle as a global transportation descent

This is the six-cycle sibling of `Gtz/Wave/DisjointTransportationDescent.lean`.
The scalar move is lifted to all nine entries of a real `3 x 3` grid and proved
to preserve every marginal, keep nonnegativity, avoid increasing linear cost,
and strictly lower positive-support cardinality.
-/
import Gtz.Wave.DisjointTransportationDescent
import Gtz.Reduction.TwoVanishedBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 12000000

namespace Gtz

open Finset

/-- Replace the six supported entries of an arbitrarily labelled six-cycle. -/
def replaceTransportationSixCycle
    (mass : Fin 3 → Fin 3 → ℝ)
    (rowFirst rowSecond rowThird colFirst colSecond colThird : Fin 3)
    (next11 next12 next22 next23 next33 next31 : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun row col =>
    if row = rowFirst then
      if col = colFirst then next11
      else if col = colSecond then next12 else mass row col
    else if row = rowSecond then
      if col = colSecond then next22
      else if col = colThird then next23 else mass row col
    else if row = rowThird then
      if col = colThird then next33
      else if col = colFirst then next31 else mass row col
    else mass row col

/-- Nonnegativity of the global six-cycle replacement. -/
theorem replaceTransportationSixCycle_nonnegative
    {mass : Fin 3 → Fin 3 → ℝ} (hmass : ∀ row col, 0 ≤ mass row col)
    {rowFirst rowSecond rowThird colFirst colSecond colThird : Fin 3}
    (hr12 : rowFirst ≠ rowSecond) (hr13 : rowFirst ≠ rowThird)
    (hr23 : rowSecond ≠ rowThird)
    (hc12 : colFirst ≠ colSecond) (hc13 : colFirst ≠ colThird)
    (hc23 : colSecond ≠ colThird)
    {next11 next12 next22 next23 next33 next31 : ℝ}
    (hnext11 : 0 ≤ next11) (hnext12 : 0 ≤ next12)
    (hnext22 : 0 ≤ next22) (hnext23 : 0 ≤ next23)
    (hnext33 : 0 ≤ next33) (hnext31 : 0 ≤ next31) :
    ∀ row col, 0 ≤ replaceTransportationSixCycle mass
      rowFirst rowSecond rowThird colFirst colSecond colThird
      next11 next12 next22 next23 next33 next31 row col := by
  intro row col
  by_cases hr1 : row = rowFirst
  · subst row
    by_cases hc1 : col = colFirst
    · simp [replaceTransportationSixCycle, hc1, hnext11]
    · by_cases hc2 : col = colSecond
      · simp [replaceTransportationSixCycle, hc2, hc12.symm, hnext12]
      · simp [replaceTransportationSixCycle, hc1, hc2, hmass]
  · by_cases hr2 : row = rowSecond
    · subst row
      by_cases hc2 : col = colSecond
      · simp [replaceTransportationSixCycle, hr12.symm, hc2, hnext22]
      · by_cases hc3 : col = colThird
        · simp [replaceTransportationSixCycle, hr12.symm, hc3, hc23.symm, hnext23]
        · simp [replaceTransportationSixCycle, hr1, hc2, hc3, hmass]
    · by_cases hr3 : row = rowThird
      · subst row
        by_cases hc3 : col = colThird
        · simp [replaceTransportationSixCycle, hr13.symm, hr23.symm, hc3, hnext33]
        · by_cases hc1 : col = colFirst
          · simp [replaceTransportationSixCycle, hr13.symm, hr23.symm,
              hc1, hc13, hnext31]
          · simp [replaceTransportationSixCycle, hr1, hr2, hc3, hc1, hmass]
      · simp [replaceTransportationSixCycle, hr1, hr2, hr3, hmass]

/-- The three row marginals are preserved by the scalar six-cycle row laws. -/
theorem replaceTransportationSixCycle_rowMarginal
    (mass : Fin 3 → Fin 3 → ℝ)
    {rowFirst rowSecond rowThird colFirst colSecond colThird : Fin 3}
    (hr12 : rowFirst ≠ rowSecond) (hr13 : rowFirst ≠ rowThird)
    (hr23 : rowSecond ≠ rowThird)
    (hc12 : colFirst ≠ colSecond) (hc13 : colFirst ≠ colThird)
    (hc23 : colSecond ≠ colThird)
    {next11 next12 next22 next23 next33 next31 : ℝ}
    (hrowFirst : next11 + next12 = mass rowFirst colFirst + mass rowFirst colSecond)
    (hrowSecond : next22 + next23 = mass rowSecond colSecond + mass rowSecond colThird)
    (hrowThird : next33 + next31 = mass rowThird colThird + mass rowThird colFirst)
    (row : Fin 3) :
    transportationRowMarginal
        (replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31) row
      = transportationRowMarginal mass row := by
  have hcover : ∀ anyRow : Fin 3,
      anyRow = rowFirst ∨ anyRow = rowSecond ∨ anyRow = rowThird := by
    intro anyRow
    fin_cases rowFirst <;> fin_cases rowSecond <;> fin_cases rowThird <;>
      fin_cases anyRow <;> simp_all
  rcases hcover row with hfirst | hsecond | hthird
  · subst row
    rw [transportationRowMarginal, transportationRowMarginal]
    simp only [replaceTransportationSixCycle, if_pos]
    rw [sum_ite_two_fin_three (mass rowFirst) hc12]
    linarith
  · subst row
    rw [transportationRowMarginal, transportationRowMarginal]
    simp only [replaceTransportationSixCycle, if_neg hr12.symm, if_pos]
    rw [sum_ite_two_fin_three (mass rowSecond) hc23]
    linarith
  · subst row
    rw [transportationRowMarginal, transportationRowMarginal]
    simp only [replaceTransportationSixCycle, if_neg hr13.symm,
      if_neg hr23.symm, if_pos]
    rw [sum_ite_two_fin_three (mass rowThird) hc13.symm]
    linarith

/-- The three column marginals are preserved by the scalar six-cycle column laws. -/
theorem replaceTransportationSixCycle_colMarginal
    (mass : Fin 3 → Fin 3 → ℝ)
    {rowFirst rowSecond rowThird colFirst colSecond colThird : Fin 3}
    (hr12 : rowFirst ≠ rowSecond) (hr13 : rowFirst ≠ rowThird)
    (hr23 : rowSecond ≠ rowThird)
    (hc12 : colFirst ≠ colSecond) (hc13 : colFirst ≠ colThird)
    (hc23 : colSecond ≠ colThird)
    {next11 next12 next22 next23 next33 next31 : ℝ}
    (hcolFirst : next11 + next31 = mass rowFirst colFirst + mass rowThird colFirst)
    (hcolSecond : next12 + next22 = mass rowFirst colSecond + mass rowSecond colSecond)
    (hcolThird : next23 + next33 = mass rowSecond colThird + mass rowThird colThird)
    (col : Fin 3) :
    transportationColMarginal
        (replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31) col
      = transportationColMarginal mass col := by
  have hcover : ∀ anyCol : Fin 3,
      anyCol = colFirst ∨ anyCol = colSecond ∨ anyCol = colThird := by
    intro anyCol
    fin_cases colFirst <;> fin_cases colSecond <;> fin_cases colThird <;>
      fin_cases anyCol <;> simp_all
  rcases hcover col with hfirst | hsecond | hthird
  · subst col
    rw [transportationColMarginal, transportationColMarginal]
    have hfun : (fun row => replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31 row colFirst)
        = fun row => if row = rowFirst then next11
            else if row = rowThird then next31 else mass row colFirst := by
      funext row
      by_cases hr1 : row = rowFirst <;> by_cases hr2 : row = rowSecond <;>
        by_cases hr3 : row = rowThird <;>
        simp [replaceTransportationSixCycle, hr1, hr2, hr3,
          hr12, hr12.symm, hr13, hr13.symm, hr23, hr23.symm,
          hc12, hc12.symm, hc13, hc13.symm]
    rw [hfun, sum_ite_two_fin_three (fun row => mass row colFirst) hr13]
    linarith
  · subst col
    rw [transportationColMarginal, transportationColMarginal]
    have hfun : (fun row => replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31 row colSecond)
        = fun row => if row = rowFirst then next12
            else if row = rowSecond then next22 else mass row colSecond := by
      funext row
      by_cases hr1 : row = rowFirst <;> by_cases hr2 : row = rowSecond <;>
        by_cases hr3 : row = rowThird <;>
        simp [replaceTransportationSixCycle, hr1, hr2, hr3,
          hr12, hr12.symm, hr13, hr13.symm, hr23, hr23.symm,
          hc12, hc12.symm, hc23, hc23.symm]
    rw [hfun, sum_ite_two_fin_three (fun row => mass row colSecond) hr12]
    linarith
  · subst col
    rw [transportationColMarginal, transportationColMarginal]
    have hfun : (fun row => replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31 row colThird)
        = fun row => if row = rowSecond then next23
            else if row = rowThird then next33 else mass row colThird := by
      funext row
      by_cases hr1 : row = rowFirst <;> by_cases hr2 : row = rowSecond <;>
        by_cases hr3 : row = rowThird <;>
        simp [replaceTransportationSixCycle, hr1, hr2, hr3,
          hr12, hr12.symm, hr13, hr13.symm, hr23, hr23.symm,
          hc13, hc13.symm, hc23, hc23.symm]
    rw [hfun, sum_ite_two_fin_three (fun row => mass row colThird) hr23]
    linarith

/-- Exact total-cost change of a global six-cycle replacement. -/
theorem replaceTransportationSixCycle_linearCost
    (mass cost : Fin 3 → Fin 3 → ℝ)
    {rowFirst rowSecond rowThird colFirst colSecond colThird : Fin 3}
    (hr12 : rowFirst ≠ rowSecond) (hr13 : rowFirst ≠ rowThird)
    (hr23 : rowSecond ≠ rowThird)
    (hc12 : colFirst ≠ colSecond) (hc13 : colFirst ≠ colThird)
    (hc23 : colSecond ≠ colThird)
    (next11 next12 next22 next23 next33 next31 : ℝ) :
    transportationLinearCost
        (replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31) cost
      = transportationLinearCost mass cost
        - mass rowFirst colFirst * cost rowFirst colFirst
        - mass rowFirst colSecond * cost rowFirst colSecond
        - mass rowSecond colSecond * cost rowSecond colSecond
        - mass rowSecond colThird * cost rowSecond colThird
        - mass rowThird colThird * cost rowThird colThird
        - mass rowThird colFirst * cost rowThird colFirst
        + next11 * cost rowFirst colFirst + next12 * cost rowFirst colSecond
        + next22 * cost rowSecond colSecond + next23 * cost rowSecond colThird
        + next33 * cost rowThird colThird + next31 * cost rowThird colFirst := by
  have hrowFirst : (∑ col, replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31 rowFirst col
          * cost rowFirst col)
      = (∑ col, mass rowFirst col * cost rowFirst col)
        - mass rowFirst colFirst * cost rowFirst colFirst
        - mass rowFirst colSecond * cost rowFirst colSecond
        + next11 * cost rowFirst colFirst + next12 * cost rowFirst colSecond := by
    have hfun : (fun col => replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31 rowFirst col
          * cost rowFirst col)
        = fun col => if col = colFirst then next11 * cost rowFirst colFirst
            else if col = colSecond then next12 * cost rowFirst colSecond
            else mass rowFirst col * cost rowFirst col := by
      funext col
      by_cases hc1 : col = colFirst <;> by_cases hc2 : col = colSecond <;>
        simp [replaceTransportationSixCycle, hc1, hc2, hc12.symm]
    rw [hfun, sum_ite_two_fin_three
      (fun col => mass rowFirst col * cost rowFirst col) hc12]
  have hrowSecond : (∑ col, replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31 rowSecond col
          * cost rowSecond col)
      = (∑ col, mass rowSecond col * cost rowSecond col)
        - mass rowSecond colSecond * cost rowSecond colSecond
        - mass rowSecond colThird * cost rowSecond colThird
        + next22 * cost rowSecond colSecond + next23 * cost rowSecond colThird := by
    have hfun : (fun col => replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31 rowSecond col
          * cost rowSecond col)
        = fun col => if col = colSecond then next22 * cost rowSecond colSecond
            else if col = colThird then next23 * cost rowSecond colThird
            else mass rowSecond col * cost rowSecond col := by
      funext col
      by_cases hc2 : col = colSecond <;> by_cases hc3 : col = colThird <;>
        simp [replaceTransportationSixCycle, hr12.symm, hc2, hc3, hc23.symm]
    rw [hfun, sum_ite_two_fin_three
      (fun col => mass rowSecond col * cost rowSecond col) hc23]
  have hrowThird : (∑ col, replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31 rowThird col
          * cost rowThird col)
      = (∑ col, mass rowThird col * cost rowThird col)
        - mass rowThird colThird * cost rowThird colThird
        - mass rowThird colFirst * cost rowThird colFirst
        + next33 * cost rowThird colThird + next31 * cost rowThird colFirst := by
    have hfun : (fun col => replaceTransportationSixCycle mass rowFirst rowSecond rowThird
          colFirst colSecond colThird next11 next12 next22 next23 next33 next31 rowThird col
          * cost rowThird col)
        = fun col => if col = colThird then next33 * cost rowThird colThird
            else if col = colFirst then next31 * cost rowThird colFirst
            else mass rowThird col * cost rowThird col := by
      funext col
      by_cases hc3 : col = colThird <;> by_cases hc1 : col = colFirst <;>
        simp [replaceTransportationSixCycle, hr13.symm, hr23.symm,
          hc3, hc1, hc13]
    rw [hfun, sum_ite_two_fin_three
      (fun col => mass rowThird col * cost rowThird col) hc13.symm]
  have hcover : ∀ anyRow : Fin 3,
      anyRow = rowFirst ∨ anyRow = rowSecond ∨ anyRow = rowThird := by
    intro anyRow
    fin_cases rowFirst <;> fin_cases rowSecond <;> fin_cases rowThird <;>
      fin_cases anyRow <;> simp_all
  have hnextSum := sum_eq_add_add_of_coverFin3 hr12 hr13 hr23 hcover
    (fun row => ∑ col, replaceTransportationSixCycle mass rowFirst rowSecond rowThird
      colFirst colSecond colThird next11 next12 next22 next23 next33 next31 row col
        * cost row col)
  have holdSum := sum_eq_add_add_of_coverFin3 hr12 hr13 hr23 hcover
    (fun row => ∑ col, mass row col * cost row col)
  rw [transportationLinearCost, transportationLinearCost, hnextSum, holdSum,
    hrowFirst, hrowSecond, hrowThird]
  ring

/-- A six-cycle replacement cannot create a new positive support edge because
all six changed old edges were already positive. -/
theorem replaceTransportationSixCycle_positive_imp_old_positive
    {mass : Fin 3 → Fin 3 → ℝ}
    {rowFirst rowSecond rowThird colFirst colSecond colThird : Fin 3}
    (hr12 : rowFirst ≠ rowSecond) (hr13 : rowFirst ≠ rowThird)
    (hr23 : rowSecond ≠ rowThird)
    (hc12 : colFirst ≠ colSecond) (hc13 : colFirst ≠ colThird)
    (hc23 : colSecond ≠ colThird)
    (hold11 : 0 < mass rowFirst colFirst) (hold12 : 0 < mass rowFirst colSecond)
    (hold22 : 0 < mass rowSecond colSecond) (hold23 : 0 < mass rowSecond colThird)
    (hold33 : 0 < mass rowThird colThird) (hold31 : 0 < mass rowThird colFirst)
    {next11 next12 next22 next23 next33 next31 : ℝ} {row col : Fin 3}
    (hpositive : 0 < replaceTransportationSixCycle mass rowFirst rowSecond rowThird
      colFirst colSecond colThird next11 next12 next22 next23 next33 next31 row col) :
    0 < mass row col := by
  by_cases hr1 : row = rowFirst
  · subst row
    by_cases hc1 : col = colFirst
    · subst col; exact hold11
    · by_cases hc2 : col = colSecond
      · subst col; exact hold12
      · simpa [replaceTransportationSixCycle, hc1, hc2] using hpositive
  · by_cases hr2 : row = rowSecond
    · subst row
      by_cases hc2 : col = colSecond
      · subst col; exact hold22
      · by_cases hc3 : col = colThird
        · subst col; exact hold23
        · simpa [replaceTransportationSixCycle, hr12.symm, hc2, hc3] using hpositive
    · by_cases hr3 : row = rowThird
      · subst row
        by_cases hc3 : col = colThird
        · subst col; exact hold33
        · by_cases hc1 : col = colFirst
          · subst col; exact hold31
          · simpa [replaceTransportationSixCycle, hr13.symm, hr23.symm,
              hc3, hc1] using hpositive
      · simpa [replaceTransportationSixCycle, hr1, hr2, hr3] using hpositive

/-- A vanished new cycle entry supplies the strict support loss. -/
theorem exists_missing_positive_of_replaceTransportationSixCycle
    {mass : Fin 3 → Fin 3 → ℝ}
    {rowFirst rowSecond rowThird colFirst colSecond colThird : Fin 3}
    (hr12 : rowFirst ≠ rowSecond) (hr13 : rowFirst ≠ rowThird)
    (hr23 : rowSecond ≠ rowThird)
    (hc12 : colFirst ≠ colSecond) (hc13 : colFirst ≠ colThird)
    (hc23 : colSecond ≠ colThird)
    (hold11 : 0 < mass rowFirst colFirst) (hold12 : 0 < mass rowFirst colSecond)
    (hold22 : 0 < mass rowSecond colSecond) (hold23 : 0 < mass rowSecond colThird)
    (hold33 : 0 < mass rowThird colThird) (hold31 : 0 < mass rowThird colFirst)
    {next11 next12 next22 next23 next33 next31 : ℝ}
    (hzero : next11 = 0 ∨ next12 = 0 ∨ next22 = 0
      ∨ next23 = 0 ∨ next33 = 0 ∨ next31 = 0) :
    ∃ row col, 0 < mass row col ∧
      ¬ 0 < replaceTransportationSixCycle mass rowFirst rowSecond rowThird
        colFirst colSecond colThird next11 next12 next22 next23 next33 next31 row col := by
  rcases hzero with hzero | hzero | hzero | hzero | hzero | hzero
  · exact ⟨rowFirst, colFirst, hold11,
      by simp [replaceTransportationSixCycle, hzero]⟩
  · exact ⟨rowFirst, colSecond, hold12,
      by simp [replaceTransportationSixCycle, hzero, hc12.symm]⟩
  · exact ⟨rowSecond, colSecond, hold22,
      by simp [replaceTransportationSixCycle, hzero, hr12.symm]⟩
  · exact ⟨rowSecond, colThird, hold23,
      by simp [replaceTransportationSixCycle, hzero, hr12.symm, hc23.symm]⟩
  · exact ⟨rowThird, colThird, hold33,
      by simp [replaceTransportationSixCycle, hzero, hr13.symm, hr23.symm]⟩
  · exact ⟨rowThird, colFirst, hold31,
      by simp [replaceTransportationSixCycle, hzero, hr13.symm, hr23.symm, hc13]⟩

/-- **GLOBAL SIX-CYCLE DESCENT.** -/
theorem exists_transportationDescent_of_positiveSixCycle
    (mass cost : Fin 3 → Fin 3 → ℝ)
    (hmass : ∀ row col, 0 ≤ mass row col)
    (hsix : HasPositiveTransportationSixCycle mass) :
    ∃ next : Fin 3 → Fin 3 → ℝ, IsTransportationDescent mass cost next := by
  obtain ⟨rowFirst, rowSecond, rowThird, colFirst, colSecond, colThird,
    hr12, hr13, hr23, hc12, hc13, hc23,
    hold11, hold12, hold22, hold23, hold33, hold31⟩ := hsix
  obtain ⟨next11, next12, next22, next23, next33, next31,
    hnext11, hnext12, hnext22, hnext23, hnext33, hnext31,
    hrowFirst, hrowSecond, hrowThird, hcolFirst, hcolSecond, hcolThird,
    hzero, hcost⟩ := exists_nonincreasing_transportation_sixCycle_move
      hold11 hold12 hold22 hold23 hold33 hold31
      (cost rowFirst colFirst) (cost rowFirst colSecond)
      (cost rowSecond colSecond) (cost rowSecond colThird)
      (cost rowThird colThird) (cost rowThird colFirst)
  let next := replaceTransportationSixCycle mass rowFirst rowSecond rowThird
    colFirst colSecond colThird next11 next12 next22 next23 next33 next31
  refine ⟨next, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact replaceTransportationSixCycle_nonnegative hmass hr12 hr13 hr23 hc12 hc13 hc23
      hnext11 hnext12 hnext22 hnext23 hnext33 hnext31
  · exact replaceTransportationSixCycle_rowMarginal mass hr12 hr13 hr23 hc12 hc13 hc23
      hrowFirst hrowSecond hrowThird
  · exact replaceTransportationSixCycle_colMarginal mass hr12 hr13 hr23 hc12 hc13 hc23
      hcolFirst hcolSecond hcolThird
  · rw [replaceTransportationSixCycle_linearCost mass cost hr12 hr13 hr23 hc12 hc13 hc23]
    linarith
  · apply positiveTransportationSupportCount_lt_of_pointwise
    · intro row col hpositive
      exact replaceTransportationSixCycle_positive_imp_old_positive
        hr12 hr13 hr23 hc12 hc13 hc23 hold11 hold12 hold22 hold23 hold33 hold31 hpositive
    · exact exists_missing_positive_of_replaceTransportationSixCycle
        hr12 hr13 hr23 hc12 hc13 hc23 hold11 hold12 hold22 hold23 hold33 hold31 hzero

/-- **ONE GLOBAL DESCENT STEP ABOVE FIVE EDGES.**  The finite support theorem
selects the rectangle or six-cycle branch, and the corresponding global lift
strictly lowers support. -/
theorem exists_transportationDescent_of_six_le_supportCount
    (mass cost : Fin 3 → Fin 3 → ℝ)
    (hmass : ∀ row col, 0 ≤ mass row col)
    (hcount : 6 ≤ positiveTransportationSupportCount mass) :
    ∃ next : Fin 3 → Fin 3 → ℝ, IsTransportationDescent mass cost next := by
  rcases hasPositiveRectangle_or_hasPositiveSixCycle_of_six_le_supportCount
      mass hcount with hrectangle | hsix
  · exact exists_transportationDescent_of_positiveRectangle mass cost hmass hrectangle
  · exact exists_transportationDescent_of_positiveSixCycle mass cost hmass hsix

/-- **THE ABSTRACT `3 x 3` TRANSPORTATION ENDPOINT.**  Repeatedly apply the
strict support descent.  The recursion terminates on positive-support
cardinality and returns a nonnegative grid with the same six marginals, no
larger linear cost, no positive rectangle or six-cycle, and consequently at
most five positive entries. -/
theorem exists_costNonincreasing_transportationEndpoint
    (mass cost : Fin 3 → Fin 3 → ℝ)
    (hmass : ∀ row col, 0 ≤ mass row col) :
    ∃ endpoint : Fin 3 → Fin 3 → ℝ,
      (∀ row col, 0 ≤ endpoint row col)
        ∧ (∀ row, transportationRowMarginal endpoint row
            = transportationRowMarginal mass row)
        ∧ (∀ col, transportationColMarginal endpoint col
            = transportationColMarginal mass col)
        ∧ transportationLinearCost endpoint cost ≤ transportationLinearCost mass cost
        ∧ ¬ HasPositiveTransportationRectangle endpoint
        ∧ ¬ HasPositiveTransportationSixCycle endpoint
        ∧ positiveTransportationSupportCount endpoint ≤ 5 := by
  by_cases hrectangle : HasPositiveTransportationRectangle mass
  · obtain ⟨next, hstep⟩ :=
      exists_transportationDescent_of_positiveRectangle mass cost hmass hrectangle
    obtain ⟨endpoint, hendNonnegative, hendRows, hendCols, hendCost,
      hendRectangle, hendSixCycle, hendSupport⟩ :=
        exists_costNonincreasing_transportationEndpoint next cost hstep.nonnegative
    refine ⟨endpoint, hendNonnegative, ?_, ?_, ?_, hendRectangle, hendSixCycle, hendSupport⟩
    · intro row
      exact (hendRows row).trans (hstep.rowMarginal_eq row)
    · intro col
      exact (hendCols col).trans (hstep.colMarginal_eq col)
    · exact le_trans hendCost hstep.cost_le
  · by_cases hsixCycle : HasPositiveTransportationSixCycle mass
    · obtain ⟨next, hstep⟩ :=
        exists_transportationDescent_of_positiveSixCycle mass cost hmass hsixCycle
      obtain ⟨endpoint, hendNonnegative, hendRows, hendCols, hendCost,
        hendRectangle, hendSixCycle, hendSupport⟩ :=
          exists_costNonincreasing_transportationEndpoint next cost hstep.nonnegative
      refine ⟨endpoint, hendNonnegative, ?_, ?_, ?_,
        hendRectangle, hendSixCycle, hendSupport⟩
      · intro row
        exact (hendRows row).trans (hstep.rowMarginal_eq row)
      · intro col
        exact (hendCols col).trans (hstep.colMarginal_eq col)
      · exact le_trans hendCost hstep.cost_le
    · exact ⟨mass, hmass, fun _ => rfl, fun _ => rfl, le_rfl,
        hrectangle, hsixCycle,
        positiveTransportationSupportCount_le_five_of_no_cycles
          mass hrectangle hsixCycle⟩
termination_by positiveTransportationSupportCount mass
decreasing_by all_goals exact hstep.supportCount_lt

end Gtz
