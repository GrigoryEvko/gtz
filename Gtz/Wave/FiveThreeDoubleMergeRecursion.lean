/-
# The deeper-collision face descends exactly to a four-three tie

The simple equal-pair face is closed, so an equal-pair boundary approached by
primitive `(6,3)` ties carries a second surviving parallel relation.  Merge
the named pair and then the surviving pair.  The two exact tie-descent steps
land on a primitive total `(4,3)` tie.
-/
import Gtz.Wave.FiveThreeSimpleMergeBoundaryExclusion
import Gtz.Reduction.LineCountReduction
import Gtz.Ties.TotalTieCorankOne

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- **EVERY EQUAL-PAIR LIMIT LIES OVER A DOUBLE MERGE TO `(4,3)`.** -/
theorem exists_doubleMerged_fourThreeTie_of_equalPairBoundary_sequence
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (boundary : WeightedDesign 6 3) (hboundaryTie : IsTie boundary)
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hdesignAtom : Tendsto (fun n => (design n).atom)
      atTop (nhds boundary.atom))
    (hdesignWeight : Tendsto (fun n => (design n).weight)
      atTop (nhds boundary.weight))
    (hparallel : boundary.atom dropLabel =
      (1 : ℝ) • boundary.atom keptLabel) :
    ∃ firstMerged : WeightedDesign 5 3,
      ∃ secondMerged : WeightedDesign 4 3,
        IsTie firstMerged ∧ HasParallelPair firstMerged
          ∧ IsTie secondMerged ∧ IsPrimitiveDesign secondMerged := by
  let firstMerged := mergedParallelDesign boundary keptLabel dropLabel 1
    keptIndex hkeptIndex hparallel
  have hfirstTie : IsTie firstMerged :=
    isTie_mergedParallelDesign boundary
      (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num))
      hboundaryTie hdistinct hparallel keptIndex hkeptIndex
  obtain ⟨leftLabel, rightLabel, ratio, hleftRight,
      hleftSurvives, hrightSurvives, hsecondParallel⟩ :=
    exists_survivingCollision_of_equalPairBoundary_primitiveTie_sequence
      design htie hprimitive boundary hboundaryTie hdistinct hkeptIndex
      hdesignAtom hdesignWeight hparallel
  have hfirstParallel : HasParallelPair firstMerged := by
    exact hasParallelPair_mergedParallelDesign boundary keptIndex hkeptIndex
      hparallel hleftSurvives hrightSurvives hleftRight hsecondParallel
  obtain ⟨secondKept, secondDrop, secondRatio,
      hsecondDistinct, hparallelDown⟩ := hfirstParallel
  obtain ⟨secondKeptIndex, hsecondKeptIndex⟩ :=
    Fin.exists_succAbove_eq hsecondDistinct
  let secondMerged := mergedParallelDesign firstMerged secondKept secondDrop
    secondRatio secondKeptIndex hsecondKeptIndex hparallelDown
  have hsecondTie : IsTie secondMerged :=
    isTie_mergedParallelDesign firstMerged
      (gtzWeighted_of_le_five 4 3 (by norm_num) (by norm_num))
      hfirstTie hsecondDistinct hparallelDown secondKeptIndex hsecondKeptIndex
  have hsecondPrimitive : IsPrimitiveDesign secondMerged := by
    intro left right scalar hlr
    exact tieAtFourThree_isPrimitive secondMerged hsecondTie hlr scalar
  exact ⟨firstMerged, secondMerged, hfirstTie,
    ⟨secondKept, secondDrop, secondRatio, hsecondDistinct, hparallelDown⟩,
    hsecondTie, hsecondPrimitive⟩

end Gtz
