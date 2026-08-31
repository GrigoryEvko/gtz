/-
# Tie signs on all four nested merge lifts

Every final three-subset has four original six-label lifts, one for each
choice of the two restored copies.  Two selected final labels lift injectively
and converge to a distinct pair of the final `(4,3)` tie.  Its pair minor is
strictly positive, so the primitive six-point tie sign law makes each lifted
gap determinant eventually nonpositive.
-/
import Gtz.Wave.NestedMergeLift

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset Filter Topology

/-- **ALL FOUR NESTED COPY LIFTS HAVE THE TIE SIGN.** -/
theorem eventually_nestedMergeChoiceLift_gapDet_nonpos
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (boundary : WeightedDesign 6 3)
    (hatom : Tendsto (fun n => (design n).atom) atTop (nhds boundary.atom))
    {firstKept firstDrop : Fin 6} {firstKeptIndex : Fin 5}
    (hfirstIndex : firstDrop.succAbove firstKeptIndex = firstKept)
    (hfirstEqual : boundary.atom firstKept = boundary.atom firstDrop)
    {secondKept secondDrop : Fin 5} {secondKeptIndex : Fin 4}
    (hsecondIndex : secondDrop.succAbove secondKeptIndex = secondKept)
    (hsecondEqual :
      (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
        hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm)).atom secondKept
      = (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
        hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm)).atom secondDrop)
    (hfinalTie : IsTie
      (mergedParallelDesign
        (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
          hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm))
        secondKept secondDrop 1 secondKeptIndex hsecondIndex
        (by simpa only [one_smul] using hsecondEqual.symm)))
    (selected : Finset (Fin 4)) (hcard : selected.card = 3)
    (firstChoice secondChoice : Bool) :
    ∀ᶠ n in atTop,
      (subsetSum (design n)
        (nestedMergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
          secondKept secondDrop secondKeptIndex hsecondIndex
          firstChoice secondChoice selected)-1).det ≤ 0 := by
  let finalDesign := mergedParallelDesign
    (mergedParallelDesign boundary firstKept firstDrop 1 firstKeptIndex
      hfirstIndex (by simpa only [one_smul] using hfirstEqual.symm))
    secondKept secondDrop 1 secondKeptIndex hsecondIndex
    (by simpa only [one_smul] using hsecondEqual.symm)
  let firstIndex := selected.orderEmbOfFin hcard 0
  let secondIndex := selected.orderEmbOfFin hcard 1
  have hfirstMem : firstIndex ∈ selected := selected.orderEmbOfFin_mem hcard 0
  have hsecondMem : secondIndex ∈ selected := selected.orderEmbOfFin_mem hcard 1
  have hindexDistinct : firstIndex ≠ secondIndex :=
    (selected.orderEmbOfFin hcard).injective.ne (by decide)
  let firstLabel := nestedMergeChoiceLabel firstKept firstDrop firstKeptIndex
    hfirstIndex secondKept secondDrop secondKeptIndex hsecondIndex
    firstChoice secondChoice firstIndex
  let secondLabel := nestedMergeChoiceLabel firstKept firstDrop firstKeptIndex
    hfirstIndex secondKept secondDrop secondKeptIndex hsecondIndex
    firstChoice secondChoice secondIndex
  have hlabelDistinct : firstLabel ≠ secondLabel :=
    (nestedMergeChoiceLabel_injective hfirstIndex hsecondIndex
      firstChoice secondChoice).ne hindexDistinct
  have hfirstLift : firstLabel ∈ nestedMergeChoiceLift
      firstKept firstDrop firstKeptIndex hfirstIndex
      secondKept secondDrop secondKeptIndex hsecondIndex
      firstChoice secondChoice selected :=
    nestedMergeChoiceLabel_mem_lift firstKept firstDrop firstKeptIndex
      hfirstIndex secondKept secondDrop secondKeptIndex hsecondIndex
      firstChoice secondChoice hfirstMem
  have hsecondLift : secondLabel ∈ nestedMergeChoiceLift
      firstKept firstDrop firstKeptIndex hfirstIndex
      secondKept secondDrop secondKeptIndex hsecondIndex
      firstChoice secondChoice selected :=
    nestedMergeChoiceLabel_mem_lift firstKept firstDrop firstKeptIndex
      hfirstIndex secondKept secondDrop secondKeptIndex hsecondIndex
      firstChoice secondChoice hsecondMem
  have hfirstBoundary : boundary.atom firstLabel = finalDesign.atom firstIndex := by
    exact atom_nestedMergeChoiceLabel_eq_doubleMerged boundary hfirstIndex
      hfirstEqual hsecondIndex hsecondEqual firstChoice secondChoice firstIndex
  have hsecondBoundary : boundary.atom secondLabel = finalDesign.atom secondIndex := by
    exact atom_nestedMergeChoiceLabel_eq_doubleMerged boundary hfirstIndex
      hfirstEqual hsecondIndex hsecondEqual firstChoice secondChoice secondIndex
  have hfirstLimit : Tendsto (fun n => (design n).atom firstLabel)
      atTop (nhds (finalDesign.atom firstIndex)) := by
    rw [← hfirstBoundary]
    exact hatom.apply_nhds firstLabel
  have hsecondLimit : Tendsto (fun n => (design n).atom secondLabel)
      atTop (nhds (finalDesign.atom secondIndex)) := by
    rw [← hsecondBoundary]
    exact hatom.apply_nhds secondLabel
  exact eventually_gapDet_nonpos_of_primitiveTies_cardThree_pairLimit
    design htie hprimitive
    (nestedMergeChoiceLift firstKept firstDrop firstKeptIndex hfirstIndex
      secondKept secondDrop secondKeptIndex hsecondIndex
      firstChoice secondChoice selected)
    (by rw [nestedMergeChoiceLift_card _ _ _ hfirstIndex _ _ _ hsecondIndex,
      hcard])
    hfirstLift hsecondLift hlabelDistinct hfirstLimit hsecondLimit
    (pairGapMinor_pos_of_isTie_fourThree finalDesign
      (by simpa only [finalDesign] using hfinalTie) hindexDistinct)

end Gtz
