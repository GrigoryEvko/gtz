/-
# Global support descent for the disjoint transportation grid

The endpoint and support modules provide local scalar moves and the finite
cycle dichotomy.  This module begins the global assembly: it packages row and
column marginals, linear cost, and positive-support cardinality, then lifts an
arbitrarily labelled rectangle move to a new `3 x 3` real grid.

The replacement is genuinely global: all nine entries are defined, all six
marginals are proved unchanged, the total cost does not increase, and the
positive support strictly shrinks.  The sibling lift for the chordless
six-cycle is the next finite step.
-/
import Gtz.Wave.DisjointTransportationSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 8000000

namespace Gtz

open Finset

/-- Row marginal of a `3 x 3` real grid. -/
noncomputable def transportationRowMarginal
    (mass : Fin 3 → Fin 3 → ℝ) (row : Fin 3) : ℝ :=
  ∑ col, mass row col

/-- Column marginal of a `3 x 3` real grid. -/
noncomputable def transportationColMarginal
    (mass : Fin 3 → Fin 3 → ℝ) (col : Fin 3) : ℝ :=
  ∑ row, mass row col

/-- Linear cost of a `3 x 3` mass grid. -/
noncomputable def transportationLinearCost
    (mass cost : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ row, ∑ col, mass row col * cost row col

/-- The complete invariant package of one endpoint-descent step. -/
structure IsTransportationDescent
    (mass cost next : Fin 3 → Fin 3 → ℝ) : Prop where
  nonnegative : ∀ row col, 0 ≤ next row col
  rowMarginal_eq : ∀ row,
    transportationRowMarginal next row = transportationRowMarginal mass row
  colMarginal_eq : ∀ col,
    transportationColMarginal next col = transportationColMarginal mass col
  cost_le : transportationLinearCost next cost ≤ transportationLinearCost mass cost
  supportCount_lt :
    positiveTransportationSupportCount next < positiveTransportationSupportCount mass

/-- Membership in the positive support is the underlying strict inequality. -/
theorem mem_transportationSupportEdges_positive_iff
    (mass : Fin 3 → Fin 3 → ℝ) (row col : Fin 3) :
    (row, col) ∈ transportationSupportEdges (positiveTransportationSupport mass)
      ↔ 0 < mass row col := by
  simp [transportationSupportEdges, positiveTransportationSupport]

/-- **POINTWISE SUPPORT LOSS STRICTLY LOWERS THE SUPPORT CARDINALITY.** -/
theorem positiveTransportationSupportCount_lt_of_pointwise
    {mass next : Fin 3 → Fin 3 → ℝ}
    (hsubset : ∀ row col, 0 < next row col → 0 < mass row col)
    (hmissing : ∃ row col, 0 < mass row col ∧ ¬ 0 < next row col) :
    positiveTransportationSupportCount next
      < positiveTransportationSupportCount mass := by
  let nextSupport := transportationSupportEdges (positiveTransportationSupport next)
  let oldSupport := transportationSupportEdges (positiveTransportationSupport mass)
  have hsub : nextSupport ⊆ oldSupport := by
    intro edge hedge
    rw [show edge = (edge.1, edge.2) from Prod.eta edge]
    rw [mem_transportationSupportEdges_positive_iff] at hedge ⊢
    exact hsubset edge.1 edge.2 hedge
  obtain ⟨row, col, hold, hnext⟩ := hmissing
  have hstrict : nextSupport ⊂ oldSupport :=
    (Finset.ssubset_iff_of_subset hsub).mpr ⟨(row, col),
      (mem_transportationSupportEdges_positive_iff mass row col).mpr hold,
      fun hmem => hnext ((mem_transportationSupportEdges_positive_iff next row col).mp hmem)⟩
  exact Finset.card_lt_card hstrict

/-- Replacing two distinct entries in a three-term sum. -/
theorem sum_ite_two_fin_three (value : Fin 3 → ℝ)
    {first second : Fin 3} (hne : first ≠ second) (nextFirst nextSecond : ℝ) :
    (∑ index, if index = first then nextFirst
        else if index = second then nextSecond else value index)
      = (∑ index, value index) - value first - value second
        + nextFirst + nextSecond := by
  fin_cases first <;> fin_cases second <;>
    simp_all [Fin.sum_univ_three] <;> ring

/-- Replace the four entries of an arbitrarily labelled rectangle. -/
def replaceTransportationRectangle
    (mass : Fin 3 → Fin 3 → ℝ)
    (rowFirst rowSecond colFirst colSecond : Fin 3)
    (next11 next12 next21 next22 : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun row col =>
    if row = rowFirst then
      if col = colFirst then next11
      else if col = colSecond then next12 else mass row col
    else if row = rowSecond then
      if col = colFirst then next21
      else if col = colSecond then next22 else mass row col
    else mass row col

/-- Nonnegativity of a rectangle replacement. -/
theorem replaceTransportationRectangle_nonnegative
    {mass : Fin 3 → Fin 3 → ℝ}
    (hmass : ∀ row col, 0 ≤ mass row col)
    {rowFirst rowSecond colFirst colSecond : Fin 3}
    (hrows : rowFirst ≠ rowSecond) (hcols : colFirst ≠ colSecond)
    {next11 next12 next21 next22 : ℝ}
    (hnext11 : 0 ≤ next11) (hnext12 : 0 ≤ next12)
    (hnext21 : 0 ≤ next21) (hnext22 : 0 ≤ next22) :
    ∀ row col, 0 ≤ replaceTransportationRectangle mass
      rowFirst rowSecond colFirst colSecond next11 next12 next21 next22 row col := by
  intro row col
  by_cases hrFirst : row = rowFirst
  · subst row
    by_cases hcFirst : col = colFirst
    · simp [replaceTransportationRectangle, hcFirst, hnext11]
    · by_cases hcSecond : col = colSecond
      · simp [replaceTransportationRectangle, hcFirst, hcSecond, hcols.symm, hnext12]
      · simp [replaceTransportationRectangle, hcFirst, hcSecond, hmass]
  · by_cases hrSecond : row = rowSecond
    · subst row
      by_cases hcFirst : col = colFirst
      · simp [replaceTransportationRectangle, hrFirst, hcFirst, hnext21]
      · by_cases hcSecond : col = colSecond
        · simp [replaceTransportationRectangle, hrFirst, hrows.symm,
            hcFirst, hcSecond, hcols.symm, hnext22]
        · simp [replaceTransportationRectangle, hrFirst, hcFirst, hcSecond, hmass]
    · simp [replaceTransportationRectangle, hrFirst, hrSecond, hmass]

/-- The two rectangle row marginals are preserved by the scalar row equations. -/
theorem replaceTransportationRectangle_rowMarginal
    (mass : Fin 3 → Fin 3 → ℝ)
    {rowFirst rowSecond colFirst colSecond : Fin 3}
    (hrows : rowFirst ≠ rowSecond) (hcols : colFirst ≠ colSecond)
    {next11 next12 next21 next22 : ℝ}
    (hrowFirst : next11 + next12 = mass rowFirst colFirst + mass rowFirst colSecond)
    (hrowSecond : next21 + next22 = mass rowSecond colFirst + mass rowSecond colSecond)
    (row : Fin 3) :
    transportationRowMarginal
        (replaceTransportationRectangle mass rowFirst rowSecond colFirst colSecond
          next11 next12 next21 next22) row
      = transportationRowMarginal mass row := by
  by_cases hfirst : row = rowFirst
  · subst row
    rw [transportationRowMarginal, transportationRowMarginal]
    simp only [replaceTransportationRectangle, if_pos]
    rw [sum_ite_two_fin_three (mass rowFirst) hcols]
    linarith
  · by_cases hsecond : row = rowSecond
    · subst row
      rw [transportationRowMarginal, transportationRowMarginal]
      simp only [replaceTransportationRectangle, if_neg hrows.symm, if_pos]
      rw [sum_ite_two_fin_three (mass rowSecond) hcols]
      linarith
    · simp [transportationRowMarginal, replaceTransportationRectangle, hfirst, hsecond]

/-- The two rectangle column marginals are preserved by the scalar column equations. -/
theorem replaceTransportationRectangle_colMarginal
    (mass : Fin 3 → Fin 3 → ℝ)
    {rowFirst rowSecond colFirst colSecond : Fin 3}
    (hrows : rowFirst ≠ rowSecond) (hcols : colFirst ≠ colSecond)
    {next11 next12 next21 next22 : ℝ}
    (hcolFirst : next11 + next21 = mass rowFirst colFirst + mass rowSecond colFirst)
    (hcolSecond : next12 + next22 = mass rowFirst colSecond + mass rowSecond colSecond)
    (col : Fin 3) :
    transportationColMarginal
        (replaceTransportationRectangle mass rowFirst rowSecond colFirst colSecond
          next11 next12 next21 next22) col
      = transportationColMarginal mass col := by
  by_cases hfirst : col = colFirst
  · subst col
    rw [transportationColMarginal, transportationColMarginal]
    have hfun : (fun row => replaceTransportationRectangle mass rowFirst rowSecond
          colFirst colSecond next11 next12 next21 next22 row colFirst)
        = fun row => if row = rowFirst then next11
            else if row = rowSecond then next21 else mass row colFirst := by
      funext row
      simp [replaceTransportationRectangle, hcols]
    rw [hfun, sum_ite_two_fin_three (fun row => mass row colFirst) hrows]
    linarith
  · by_cases hsecond : col = colSecond
    · subst col
      rw [transportationColMarginal, transportationColMarginal]
      have hfun : (fun row => replaceTransportationRectangle mass rowFirst rowSecond
            colFirst colSecond next11 next12 next21 next22 row colSecond)
          = fun row => if row = rowFirst then next12
              else if row = rowSecond then next22 else mass row colSecond := by
        funext row
        simp [replaceTransportationRectangle, hcols, hcols.symm, hrows]
      rw [hfun, sum_ite_two_fin_three (fun row => mass row colSecond) hrows]
      linarith
    · simp [transportationColMarginal, replaceTransportationRectangle, hfirst, hsecond]

/-- Exact total-cost change of a rectangle replacement. -/
theorem replaceTransportationRectangle_linearCost
    (mass cost : Fin 3 → Fin 3 → ℝ)
    {rowFirst rowSecond colFirst colSecond : Fin 3}
    (hrows : rowFirst ≠ rowSecond) (hcols : colFirst ≠ colSecond)
    (next11 next12 next21 next22 : ℝ) :
    transportationLinearCost
        (replaceTransportationRectangle mass rowFirst rowSecond colFirst colSecond
          next11 next12 next21 next22) cost
      = transportationLinearCost mass cost
        - mass rowFirst colFirst * cost rowFirst colFirst
        - mass rowFirst colSecond * cost rowFirst colSecond
        - mass rowSecond colFirst * cost rowSecond colFirst
        - mass rowSecond colSecond * cost rowSecond colSecond
        + next11 * cost rowFirst colFirst + next12 * cost rowFirst colSecond
        + next21 * cost rowSecond colFirst + next22 * cost rowSecond colSecond := by
  rw [transportationLinearCost, transportationLinearCost]
  have hrowFirst : (∑ col, replaceTransportationRectangle mass rowFirst rowSecond
          colFirst colSecond next11 next12 next21 next22 rowFirst col * cost rowFirst col)
      = (∑ col, mass rowFirst col * cost rowFirst col)
        - mass rowFirst colFirst * cost rowFirst colFirst
        - mass rowFirst colSecond * cost rowFirst colSecond
        + next11 * cost rowFirst colFirst + next12 * cost rowFirst colSecond := by
    have hfun : (fun col => replaceTransportationRectangle mass rowFirst rowSecond
          colFirst colSecond next11 next12 next21 next22 rowFirst col * cost rowFirst col)
        = fun col => if col = colFirst then next11 * cost rowFirst colFirst
            else if col = colSecond then next12 * cost rowFirst colSecond
            else mass rowFirst col * cost rowFirst col := by
      funext col
      by_cases hcf : col = colFirst <;> by_cases hcs : col = colSecond <;>
        simp [replaceTransportationRectangle, hcf, hcs, hcols.symm]
    rw [hfun, sum_ite_two_fin_three
      (fun col => mass rowFirst col * cost rowFirst col) hcols]
  have hrowSecond : (∑ col, replaceTransportationRectangle mass rowFirst rowSecond
          colFirst colSecond next11 next12 next21 next22 rowSecond col * cost rowSecond col)
      = (∑ col, mass rowSecond col * cost rowSecond col)
        - mass rowSecond colFirst * cost rowSecond colFirst
        - mass rowSecond colSecond * cost rowSecond colSecond
        + next21 * cost rowSecond colFirst + next22 * cost rowSecond colSecond := by
    have hfun : (fun col => replaceTransportationRectangle mass rowFirst rowSecond
          colFirst colSecond next11 next12 next21 next22 rowSecond col * cost rowSecond col)
        = fun col => if col = colFirst then next21 * cost rowSecond colFirst
            else if col = colSecond then next22 * cost rowSecond colSecond
            else mass rowSecond col * cost rowSecond col := by
      funext col
      by_cases hcf : col = colFirst <;> by_cases hcs : col = colSecond <;>
        simp [replaceTransportationRectangle, hrows, hrows.symm,
          hcf, hcs, hcols.symm]
    rw [hfun, sum_ite_two_fin_three
      (fun col => mass rowSecond col * cost rowSecond col) hcols]
  have hrowsOther : ∀ row, row ≠ rowFirst → row ≠ rowSecond →
      (∑ col, replaceTransportationRectangle mass rowFirst rowSecond
          colFirst colSecond next11 next12 next21 next22 row col * cost row col)
        = ∑ col, mass row col * cost row col := by
    intro row hfirst hsecond
    simp [replaceTransportationRectangle, hfirst, hsecond]
  have houter : (fun row => ∑ col, replaceTransportationRectangle mass rowFirst rowSecond
        colFirst colSecond next11 next12 next21 next22 row col * cost row col)
      = fun row => if row = rowFirst then
          (∑ col, mass rowFirst col * cost rowFirst col)
            - mass rowFirst colFirst * cost rowFirst colFirst
            - mass rowFirst colSecond * cost rowFirst colSecond
            + next11 * cost rowFirst colFirst + next12 * cost rowFirst colSecond
        else if row = rowSecond then
          (∑ col, mass rowSecond col * cost rowSecond col)
            - mass rowSecond colFirst * cost rowSecond colFirst
            - mass rowSecond colSecond * cost rowSecond colSecond
            + next21 * cost rowSecond colFirst + next22 * cost rowSecond colSecond
        else ∑ col, mass row col * cost row col := by
    funext row
    by_cases hfirst : row = rowFirst
    · subst row
      rw [if_pos rfl]
      exact hrowFirst
    · rw [if_neg hfirst]
      by_cases hsecond : row = rowSecond
      · subst row
        rw [if_pos rfl]
        exact hrowSecond
      · rw [if_neg hsecond]
        exact hrowsOther row hfirst hsecond
  rw [houter, sum_ite_two_fin_three
    (fun row => ∑ col, mass row col * cost row col) hrows]
  ring

/-- A rectangle replacement cannot create a new positive support edge when
the four replaced old edges were already positive. -/
theorem replaceTransportationRectangle_positive_imp_old_positive
    {mass : Fin 3 → Fin 3 → ℝ}
    {rowFirst rowSecond colFirst colSecond : Fin 3}
    (hold11 : 0 < mass rowFirst colFirst) (hold12 : 0 < mass rowFirst colSecond)
    (hold21 : 0 < mass rowSecond colFirst) (hold22 : 0 < mass rowSecond colSecond)
    (hrows : rowFirst ≠ rowSecond) (hcols : colFirst ≠ colSecond)
    {next11 next12 next21 next22 : ℝ} {row col : Fin 3}
    (hpositive : 0 < replaceTransportationRectangle mass rowFirst rowSecond
      colFirst colSecond next11 next12 next21 next22 row col) :
    0 < mass row col := by
  by_cases hrFirst : row = rowFirst
  · subst row
    by_cases hcFirst : col = colFirst
    · subst col; exact hold11
    · by_cases hcSecond : col = colSecond
      · subst col; exact hold12
      · simpa [replaceTransportationRectangle, hcFirst, hcSecond] using hpositive
  · by_cases hrSecond : row = rowSecond
    · subst row
      by_cases hcFirst : col = colFirst
      · subst col; exact hold21
      · by_cases hcSecond : col = colSecond
        · subst col; exact hold22
        · simpa [replaceTransportationRectangle, hrFirst, hcFirst, hcSecond] using hpositive
    · simpa [replaceTransportationRectangle, hrFirst, hrSecond] using hpositive

/-- If one new rectangle entry vanishes, an old positive support edge is lost. -/
theorem exists_missing_positive_of_replaceTransportationRectangle
    {mass : Fin 3 → Fin 3 → ℝ}
    {rowFirst rowSecond colFirst colSecond : Fin 3}
    (hold11 : 0 < mass rowFirst colFirst) (hold12 : 0 < mass rowFirst colSecond)
    (hold21 : 0 < mass rowSecond colFirst) (hold22 : 0 < mass rowSecond colSecond)
    (hrows : rowFirst ≠ rowSecond) (hcols : colFirst ≠ colSecond)
    {next11 next12 next21 next22 : ℝ}
    (hzero : next11 = 0 ∨ next12 = 0 ∨ next21 = 0 ∨ next22 = 0) :
    ∃ row col, 0 < mass row col ∧
      ¬ 0 < replaceTransportationRectangle mass rowFirst rowSecond
        colFirst colSecond next11 next12 next21 next22 row col := by
  rcases hzero with hzero | hzero | hzero | hzero
  · exact ⟨rowFirst, colFirst, hold11,
      by simp [replaceTransportationRectangle, hzero]⟩
  · exact ⟨rowFirst, colSecond, hold12,
      by simp [replaceTransportationRectangle, hzero, hcols.symm]⟩
  · exact ⟨rowSecond, colFirst, hold21,
      by simp [replaceTransportationRectangle, hzero, hrows.symm]⟩
  · exact ⟨rowSecond, colSecond, hold22,
      by simp [replaceTransportationRectangle, hzero, hrows.symm, hcols.symm]⟩

/-- **GLOBAL RECTANGLE DESCENT.**  Every positive supported rectangle admits a
global transportation step with strictly smaller support. -/
theorem exists_transportationDescent_of_positiveRectangle
    (mass cost : Fin 3 → Fin 3 → ℝ)
    (hmass : ∀ row col, 0 ≤ mass row col)
    (hrectangle : HasPositiveTransportationRectangle mass) :
    ∃ next : Fin 3 → Fin 3 → ℝ, IsTransportationDescent mass cost next := by
  obtain ⟨rowFirst, rowSecond, colFirst, colSecond, hrows, hcols,
    hold11, hold12, hold21, hold22⟩ := hrectangle
  obtain ⟨next11, next12, next21, next22,
    hnext11, hnext12, hnext21, hnext22,
    hrowFirst, hrowSecond, hcolFirst, hcolSecond, hzero, hcost⟩ :=
      exists_nonincreasing_transportation_fourCycle_move
        hold11 hold12 hold21 hold22
        (cost rowFirst colFirst) (cost rowFirst colSecond)
        (cost rowSecond colFirst) (cost rowSecond colSecond)
  let next := replaceTransportationRectangle mass rowFirst rowSecond colFirst colSecond
    next11 next12 next21 next22
  refine ⟨next, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact replaceTransportationRectangle_nonnegative hmass hrows hcols
      hnext11 hnext12 hnext21 hnext22
  · exact replaceTransportationRectangle_rowMarginal mass hrows hcols
      hrowFirst hrowSecond
  · exact replaceTransportationRectangle_colMarginal mass hrows hcols
      hcolFirst hcolSecond
  · rw [replaceTransportationRectangle_linearCost mass cost hrows hcols]
    linarith
  · apply positiveTransportationSupportCount_lt_of_pointwise
    · intro row col hpositive
      exact replaceTransportationRectangle_positive_imp_old_positive
        hold11 hold12 hold21 hold22 hrows hcols hpositive
    · exact exists_missing_positive_of_replaceTransportationRectangle
        hold11 hold12 hold21 hold22 hrows hcols hzero

end Gtz
