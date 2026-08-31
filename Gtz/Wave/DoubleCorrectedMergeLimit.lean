/-
# The double corrected merge and its equal-pair limit

First apply the primitive six-to-five corrected merge.  On a tail where a
second five-point pair is unsaturated, apply the generic corrected merge
again.  If both limiting pairs are equal, the resulting four-point path
converges coordinatewise to the ordinary double merge.
-/
import Gtz.Wave.CorrectedArbitraryMergeLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

noncomputable def primitiveTieDoubleCorrectedMergedDesign
    (design : WeightedDesign 6 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    {firstKept firstDrop : Fin 6} (hfirstDistinct : firstKept ≠ firstDrop)
    {firstKeptIndex : Fin 5}
    (hfirstKeptIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (secondKept secondDrop : Fin 5) (secondKeptIndex : Fin 4)
    (hsecondKeptIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondUnsat : arbitraryMergeReducedMass
      (primitiveTieCorrectedMergedDesign design htie hprimitive
        hfirstDistinct hfirstKeptIndex) secondKept secondDrop
      * leverageOf
        ((primitiveTieCorrectedMergedDesign design htie hprimitive
            hfirstDistinct hfirstKeptIndex).atom secondKept
          -(primitiveTieCorrectedMergedDesign design htie hprimitive
            hfirstDistinct hfirstKeptIndex).atom secondDrop) < 1) :
    WeightedDesign 4 3 :=
  correctedArbitraryMergedDesign
    (primitiveTieCorrectedMergedDesign design htie hprimitive
      hfirstDistinct hfirstKeptIndex)
    secondKept secondDrop secondKeptIndex hsecondKeptIndex hsecondUnsat

@[simp] theorem primitiveTieDoubleCorrectedMergedDesign_weight
    (design : WeightedDesign 6 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    {firstKept firstDrop : Fin 6} (hfirstDistinct : firstKept ≠ firstDrop)
    {firstKeptIndex : Fin 5}
    (hfirstKeptIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (secondKept secondDrop : Fin 5) (secondKeptIndex : Fin 4)
    (hsecondKeptIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondUnsat : arbitraryMergeReducedMass
      (primitiveTieCorrectedMergedDesign design htie hprimitive
        hfirstDistinct hfirstKeptIndex) secondKept secondDrop
      * leverageOf
        ((primitiveTieCorrectedMergedDesign design htie hprimitive
            hfirstDistinct hfirstKeptIndex).atom secondKept
          -(primitiveTieCorrectedMergedDesign design htie hprimitive
            hfirstDistinct hfirstKeptIndex).atom secondDrop) < 1)
    (index : Fin 4) :
    (primitiveTieDoubleCorrectedMergedDesign design htie hprimitive
      hfirstDistinct hfirstKeptIndex secondKept secondDrop secondKeptIndex
      hsecondKeptIndex hsecondUnsat).weight index
      = arbitraryMergedWeight
        (primitiveTieCorrectedMergedDesign design htie hprimitive
          hfirstDistinct hfirstKeptIndex).weight
        secondKept secondDrop secondKeptIndex index := rfl

@[simp] theorem primitiveTieDoubleCorrectedMergedDesign_atom
    (design : WeightedDesign 6 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    {firstKept firstDrop : Fin 6} (hfirstDistinct : firstKept ≠ firstDrop)
    {firstKeptIndex : Fin 5}
    (hfirstKeptIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (secondKept secondDrop : Fin 5) (secondKeptIndex : Fin 4)
    (hsecondKeptIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondUnsat : arbitraryMergeReducedMass
      (primitiveTieCorrectedMergedDesign design htie hprimitive
        hfirstDistinct hfirstKeptIndex) secondKept secondDrop
      * leverageOf
        ((primitiveTieCorrectedMergedDesign design htie hprimitive
            hfirstDistinct hfirstKeptIndex).atom secondKept
          -(primitiveTieCorrectedMergedDesign design htie hprimitive
            hfirstDistinct hfirstKeptIndex).atom secondDrop) < 1)
    (index : Fin 4) :
    (primitiveTieDoubleCorrectedMergedDesign design htie hprimitive
      hfirstDistinct hfirstKeptIndex secondKept secondDrop secondKeptIndex
      hsecondKeptIndex hsecondUnsat).atom index
      = (arbitraryMergeWhitener
          (primitiveTieCorrectedMergedDesign design htie hprimitive
            hfirstDistinct hfirstKeptIndex) secondKept secondDrop)ᵀ *ᵥ
        arbitraryMergedAtom
          (primitiveTieCorrectedMergedDesign design htie hprimitive
            hfirstDistinct hfirstKeptIndex).atom
          (primitiveTieCorrectedMergedDesign design htie hprimitive
            hfirstDistinct hfirstKeptIndex).weight
          secondKept secondDrop secondKeptIndex index := rfl

/-- **DOUBLE CORRECTED MERGES CONVERGE TO THE ORDINARY DOUBLE EQUAL-ATOM
MERGE.** -/
theorem primitiveTieDoubleCorrectedMergedDesign_tendsto
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (boundary : WeightedDesign 6 3)
    {firstKept firstDrop : Fin 6} (hfirstDistinct : firstKept ≠ firstDrop)
    {firstKeptIndex : Fin 5}
    (hfirstKeptIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hatom : Tendsto (fun n => (design n).atom) atTop (nhds boundary.atom))
    (hweight : Tendsto (fun n => (design n).weight) atTop (nhds boundary.weight))
    (hfirstEqual : boundary.atom firstKept = boundary.atom firstDrop)
    (secondKept secondDrop : Fin 5) (secondKeptIndex : Fin 4)
    (hsecondKeptIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondEqual :
      (mergedParallelDesign boundary firstKept firstDrop 1
        firstKeptIndex hfirstKeptIndex (by simpa using hfirstEqual.symm)).atom secondKept
      = (mergedParallelDesign boundary firstKept firstDrop 1
        firstKeptIndex hfirstKeptIndex (by simpa using hfirstEqual.symm)).atom secondDrop)
    (hsecondUnsat : ∀ n, arbitraryMergeReducedMass
      (primitiveTieCorrectedMergedDesign (design n) (htie n) (hprimitive n)
        hfirstDistinct hfirstKeptIndex) secondKept secondDrop
      * leverageOf
        ((primitiveTieCorrectedMergedDesign (design n) (htie n) (hprimitive n)
            hfirstDistinct hfirstKeptIndex).atom secondKept
          -(primitiveTieCorrectedMergedDesign (design n) (htie n) (hprimitive n)
            hfirstDistinct hfirstKeptIndex).atom secondDrop) < 1) :
    let firstLimit := mergedParallelDesign boundary firstKept firstDrop 1
      firstKeptIndex hfirstKeptIndex (by simpa using hfirstEqual.symm)
    (∀ index : Fin 4, Tendsto (fun n =>
      (primitiveTieDoubleCorrectedMergedDesign (design n) (htie n)
        (hprimitive n) hfirstDistinct hfirstKeptIndex secondKept secondDrop
        secondKeptIndex hsecondKeptIndex (hsecondUnsat n)).weight index)
      atTop (nhds (arbitraryMergedWeight firstLimit.weight
        secondKept secondDrop secondKeptIndex index)))
      ∧ (∀ index : Fin 4, Tendsto (fun n =>
        (primitiveTieDoubleCorrectedMergedDesign (design n) (htie n)
          (hprimitive n) hfirstDistinct hfirstKeptIndex secondKept secondDrop
          secondKeptIndex hsecondKeptIndex (hsecondUnsat n)).atom index)
        atTop (nhds (arbitraryMergedAtom firstLimit.atom firstLimit.weight
          secondKept secondDrop secondKeptIndex index))) := by
  let firstPath : ℕ → WeightedDesign 5 3 := fun n =>
    primitiveTieCorrectedMergedDesign (design n) (htie n) (hprimitive n)
      hfirstDistinct hfirstKeptIndex
  let firstLimit := mergedParallelDesign boundary firstKept firstDrop 1
    firstKeptIndex hfirstKeptIndex (by simpa using hfirstEqual.symm)
  have hfirstLimits := primitiveTieCorrectedMergedDesign_tendsto
    design htie hprimitive hfirstDistinct hfirstKeptIndex hatom hweight
    (boundary.weight_pos firstKept) (boundary.weight_pos firstDrop) hfirstEqual
  have hfirstWeight : Tendsto (fun n => (firstPath n).weight)
      atTop (nhds firstLimit.weight) := by
    apply tendsto_pi_nhds.mpr
    intro index
    have hraw := hfirstLimits.1 index
    rw [arbitraryMergedWeight_eq_mergedParallelDesign_weight
      boundary hfirstKeptIndex (by simpa using hfirstEqual.symm) index] at hraw
    simpa only [firstPath, firstLimit] using hraw
  have hfirstAtom : Tendsto (fun n => (firstPath n).atom)
      atTop (nhds firstLimit.atom) := by
    apply tendsto_pi_nhds.mpr
    intro index
    have hraw := hfirstLimits.2 index
    rw [arbitraryMergedAtom_eq_mergedParallelDesign_atom_of_atoms_eq
      boundary hfirstDistinct hfirstKeptIndex hfirstEqual index] at hraw
    simpa only [firstPath, firstLimit] using hraw
  have hgeneric := correctedArbitraryMergedDesign_tendsto
    firstPath hsecondKeptIndex (by simpa only [firstPath] using hsecondUnsat)
    hfirstAtom hfirstWeight (firstLimit.weight_pos secondKept)
    (firstLimit.weight_pos secondDrop) hsecondEqual
  simpa only [firstPath, firstLimit,
    primitiveTieDoubleCorrectedMergedDesign] using hgeneric

end Gtz
