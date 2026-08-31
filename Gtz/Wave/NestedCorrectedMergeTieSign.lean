/-
# Tie signs after two corrected merges

The four original lifts of a final triple have nonpositive gap determinant at
a primitive six-point tie.  The exact two-merge congruence transports that
sign to the final corrected design plus both merge perturbations.  This module
is the semantic bridge between the six-point tie sign law and the four signed
first-order inequalities at the limiting `(4,3)` tie.
-/
import Gtz.Wave.NestedCorrectedMergeTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset Filter Topology

/-- **A NONPOSITIVE NESTED LIFT GIVES A NONPOSITIVE DOUBLE-CORRECTED
PACKAGE.**  This is pointwise and uses no tie, limit, or invertibility
hypothesis beyond the two corrected merges being defined. -/
theorem doubleCorrectedPackage_det_nonpos_of_nestedLift
    {size : ℕ} (design : WeightedDesign (size+2) 3)
    {firstKept firstDrop : Fin (size+2)} {firstKeptIndex : Fin (size+1)}
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstUnsat : arbitraryMergeReducedMass design firstKept firstDrop
      * leverageOf (design.atom firstKept-design.atom firstDrop) < 1)
    {secondKept secondDrop : Fin (size+1)} {secondKeptIndex : Fin size}
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondUnsat : arbitraryMergeReducedMass
      (correctedArbitraryMergedDesign design firstKept firstDrop
        firstKeptIndex hfirstIndex hfirstUnsat) secondKept secondDrop
      * leverageOf
        ((correctedArbitraryMergedDesign design firstKept firstDrop
            firstKeptIndex hfirstIndex hfirstUnsat).atom secondKept
          -(correctedArbitraryMergedDesign design firstKept firstDrop
            firstKeptIndex hfirstIndex hfirstUnsat).atom secondDrop) < 1)
    (firstChoice secondChoice : Bool) (selected : Finset (Fin size))
    (hsign : (subsetSum design
      (nestedMergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
        secondKept secondDrop secondKeptIndex hsecondIndex
        firstChoice secondChoice selected)-1).det ≤ 0) :
    let firstDesign := correctedArbitraryMergedDesign design firstKept firstDrop
      firstKeptIndex hfirstIndex hfirstUnsat
    let secondDesign := correctedArbitraryMergedDesign firstDesign
      secondKept secondDrop secondKeptIndex hsecondIndex hsecondUnsat
    let secondWhitener := arbitraryMergeWhitener firstDesign secondKept secondDrop
    ((subsetSum secondDesign selected-1)
        + mergeChoicePerturbation firstDesign secondKept secondDrop
            secondKeptIndex secondChoice selected
        + secondWhitenerᵀ
            * mergeChoicePerturbation design firstKept firstDrop
                firstKeptIndex firstChoice
                (mergeChoiceLift secondKept secondDrop secondKeptIndex
                  hsecondIndex secondChoice selected)
            * secondWhitener).det ≤ 0 := by
  dsimp only
  have hcongruent := det_transpose_mul_mul_nonpos
    ((arbitraryMergeWhitener design firstKept firstDrop) *
      arbitraryMergeWhitener
        (correctedArbitraryMergedDesign design firstKept firstDrop
          firstKeptIndex hfirstIndex hfirstUnsat)
        secondKept secondDrop)
    (subsetSum design
      (nestedMergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
        secondKept secondDrop secondKeptIndex hsecondIndex
        firstChoice secondChoice selected)-1) hsign
  rw [congruent_nestedMergeChoiceLift_gap_eq_doubleCorrected
    design hfirstIndex hfirstUnsat hsecondIndex hsecondUnsat
      firstChoice secondChoice selected] at hcongruent
  exact hcongruent

/-- **ALL FOUR DOUBLE-CORRECTED PACKAGES INHERIT THE TIE SIGN.** -/
theorem eventually_doubleCorrectedPackage_det_nonpos
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (boundary : WeightedDesign 6 3)
    (hatom : Tendsto (fun n => (design n).atom) atTop (nhds boundary.atom))
    {firstKept firstDrop : Fin 6} {firstKeptIndex : Fin 5}
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstEqual : boundary.atom firstKept = boundary.atom firstDrop)
    (hfirstUnsat : ∀ n, arbitraryMergeReducedMass (design n) firstKept firstDrop
      * leverageOf ((design n).atom firstKept-(design n).atom firstDrop) < 1)
    {secondKept secondDrop : Fin 5} {secondKeptIndex : Fin 4}
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondEqual :
      (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
        hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm)).atom secondKept
      = (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
        hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm)).atom secondDrop)
    (hsecondUnsat : ∀ n, arbitraryMergeReducedMass
      (correctedArbitraryMergedDesign (design n) firstKept firstDrop
        firstKeptIndex hfirstIndex (hfirstUnsat n)) secondKept secondDrop
      * leverageOf
        ((correctedArbitraryMergedDesign (design n) firstKept firstDrop
            firstKeptIndex hfirstIndex (hfirstUnsat n)).atom secondKept
          -(correctedArbitraryMergedDesign (design n) firstKept firstDrop
            firstKeptIndex hfirstIndex (hfirstUnsat n)).atom secondDrop) < 1)
    (hfinalTie : IsTie
      (mergedParallelDesign
        (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
          hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm))
        secondKept secondDrop 1 secondKeptIndex hsecondIndex
        (by simpa only [one_smul] using hsecondEqual.symm)))
    (selected : Finset (Fin 4)) (hcard : selected.card = 3)
    (firstChoice secondChoice : Bool) :
    ∀ᶠ n in atTop,
      let firstDesign := correctedArbitraryMergedDesign
        (design n) firstKept firstDrop firstKeptIndex hfirstIndex (hfirstUnsat n)
      let secondDesign := correctedArbitraryMergedDesign firstDesign
        secondKept secondDrop secondKeptIndex hsecondIndex (hsecondUnsat n)
      let secondWhitener := arbitraryMergeWhitener firstDesign secondKept secondDrop
      ((subsetSum secondDesign selected-1)
          + mergeChoicePerturbation firstDesign secondKept secondDrop
              secondKeptIndex secondChoice selected
          + secondWhitenerᵀ
              * mergeChoicePerturbation (design n) firstKept firstDrop
                  firstKeptIndex firstChoice
                  (mergeChoiceLift secondKept secondDrop secondKeptIndex
                    hsecondIndex secondChoice selected)
              * secondWhitener).det ≤ 0 := by
  have hsign := eventually_nestedMergeChoiceLift_gapDet_nonpos
    design htie hprimitive boundary hatom hfirstIndex hfirstEqual
      hsecondIndex hsecondEqual hfinalTie selected hcard firstChoice secondChoice
  filter_upwards [hsign] with n hsignN
  exact doubleCorrectedPackage_det_nonpos_of_nestedLift
    (design n) hfirstIndex (hfirstUnsat n) hsecondIndex (hsecondUnsat n)
      firstChoice secondChoice selected hsignN

end Gtz
