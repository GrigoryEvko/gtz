/-
# Literal perturbation families of an actual double corrected merge

The abstract four-choice capstone takes a final four-point path, the later
whitener, and two perturbation families indexed by both copy choices and the
excluded final label.  This module defines those objects literally from two
corrected merges and transports the already-landed primitive-tie package sign
to the definitions.
-/
import Gtz.Wave.FourThreeFourChoiceTraceKill

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

noncomputable def actualDoubleMergeFirstPath
    (design : ℕ → WeightedDesign 6 3)
    (firstKept firstDrop : Fin 6) (firstKeptIndex : Fin 5)
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstUnsat : ∀ n, arbitraryMergeReducedMass (design n) firstKept firstDrop
      * leverageOf ((design n).atom firstKept-(design n).atom firstDrop) < 1)
    (n : ℕ) : WeightedDesign 5 3 :=
  correctedArbitraryMergedDesign (design n) firstKept firstDrop
    firstKeptIndex hfirstIndex (hfirstUnsat n)

noncomputable def actualDoubleMergeMovingPath
    (design : ℕ → WeightedDesign 6 3)
    (firstKept firstDrop : Fin 6) (firstKeptIndex : Fin 5)
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstUnsat : ∀ n, arbitraryMergeReducedMass (design n) firstKept firstDrop
      * leverageOf ((design n).atom firstKept-(design n).atom firstDrop) < 1)
    (secondKept secondDrop : Fin 5) (secondKeptIndex : Fin 4)
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondUnsat : ∀ n, arbitraryMergeReducedMass
      (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat n) secondKept secondDrop
      * leverageOf
        ((actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
            hfirstIndex hfirstUnsat n).atom secondKept
          -(actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
            hfirstIndex hfirstUnsat n).atom secondDrop) < 1)
    (n : ℕ) : WeightedDesign 4 3 :=
  correctedArbitraryMergedDesign
    (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
      hfirstIndex hfirstUnsat n)
    secondKept secondDrop secondKeptIndex hsecondIndex (hsecondUnsat n)

noncomputable def actualDoubleMergeSecondWhitener
    (design : ℕ → WeightedDesign 6 3)
    (firstKept firstDrop : Fin 6) (firstKeptIndex : Fin 5)
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstUnsat : ∀ n, arbitraryMergeReducedMass (design n) firstKept firstDrop
      * leverageOf ((design n).atom firstKept-(design n).atom firstDrop) < 1)
    (secondKept secondDrop : Fin 5) (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  arbitraryMergeWhitener
    (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
      hfirstIndex hfirstUnsat n)
    secondKept secondDrop

noncomputable def actualDoubleMergeFirstPerturbation
    (design : ℕ → WeightedDesign 6 3)
    (firstKept firstDrop : Fin 6) (firstKeptIndex : Fin 5)
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstUnsat : ∀ n, arbitraryMergeReducedMass (design n) firstKept firstDrop
      * leverageOf ((design n).atom firstKept-(design n).atom firstDrop) < 1)
    (secondKept secondDrop : Fin 5) (secondKeptIndex : Fin 4)
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (firstChoice secondChoice : Bool) (excluded : Fin 4) (n : ℕ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  mergeChoicePerturbation (design n) firstKept firstDrop firstKeptIndex
    firstChoice
    (mergeChoiceLift secondKept secondDrop secondKeptIndex hsecondIndex
      secondChoice (fourThreeTotalTriple excluded))

noncomputable def actualDoubleMergeSecondPerturbation
    (design : ℕ → WeightedDesign 6 3)
    (firstKept firstDrop : Fin 6) (firstKeptIndex : Fin 5)
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstUnsat : ∀ n, arbitraryMergeReducedMass (design n) firstKept firstDrop
      * leverageOf ((design n).atom firstKept-(design n).atom firstDrop) < 1)
    (secondKept secondDrop : Fin 5) (secondKeptIndex : Fin 4)
    (firstChoice secondChoice : Bool) (excluded : Fin 4) (n : ℕ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  mergeChoicePerturbation
    (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
      hfirstIndex hfirstUnsat n)
    secondKept secondDrop secondKeptIndex secondChoice
    (fourThreeTotalTriple excluded)

/-- **THE LITERAL ACTUAL DOUBLE-MERGE PACKAGE IS EVENTUALLY NONPOSITIVE.** -/
theorem eventually_actualDoubleMerge_package_det_nonpos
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
      (actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
        hfirstIndex hfirstUnsat n) secondKept secondDrop
      * leverageOf
        ((actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
            hfirstIndex hfirstUnsat n).atom secondKept
          -(actualDoubleMergeFirstPath design firstKept firstDrop firstKeptIndex
            hfirstIndex hfirstUnsat n).atom secondDrop) < 1)
    (hfinalTie : IsTie
      (mergedParallelDesign
        (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
          hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm))
        secondKept secondDrop 1 secondKeptIndex hsecondIndex
        (by simpa only [one_smul] using hsecondEqual.symm)))
    (firstChoice secondChoice : Bool) (excluded : Fin 4) :
    ∀ᶠ n in atTop,
      ((subsetSum
          (actualDoubleMergeMovingPath design firstKept firstDrop firstKeptIndex
            hfirstIndex hfirstUnsat secondKept secondDrop secondKeptIndex
            hsecondIndex hsecondUnsat n)
          (fourThreeTotalTriple excluded)-1)
        + actualDoubleMergeSecondPerturbation design firstKept firstDrop
            firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop
            secondKeptIndex firstChoice secondChoice excluded n
        + (actualDoubleMergeSecondWhitener design firstKept firstDrop
              firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop n)ᵀ
            * actualDoubleMergeFirstPerturbation design firstKept firstDrop
                firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop
                secondKeptIndex hsecondIndex firstChoice secondChoice excluded n
            * actualDoubleMergeSecondWhitener design firstKept firstDrop
                firstKeptIndex hfirstIndex hfirstUnsat secondKept secondDrop n).det ≤ 0 := by
  have hsign := eventually_doubleCorrectedPackage_det_nonpos
    design htie hprimitive boundary hatom hfirstIndex hfirstEqual hfirstUnsat
      hsecondIndex hsecondEqual (by
        simpa only [actualDoubleMergeFirstPath] using hsecondUnsat)
      hfinalTie (fourThreeTotalTriple excluded)
      (fourThreeTotalTriple_card excluded) firstChoice secondChoice
  simpa only [actualDoubleMergeFirstPath, actualDoubleMergeMovingPath,
    actualDoubleMergeSecondWhitener, actualDoubleMergeFirstPerturbation,
    actualDoubleMergeSecondPerturbation] using hsign

end Gtz
