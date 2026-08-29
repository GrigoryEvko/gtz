/-
# Closing the qualitative raw merge face

The positive five-atom boundary certificate was formerly strict only when the
raw atoms stayed primitive.  If primitivity fails, merge one proportional
pair.  The raw moment and rank-two tie shadow survive exactly, and the triple
determinants at the merged atom are positive-weight barycenters of the two
old determinants.  The resulting four-atom object is therefore consumed by
`fourRawDefect_share_gt_half`.

Thus raw primitivity is no longer a hypothesis of the qualitative spike-face
share bound.
-/
import Gtz.Wave.SelectionFourRawDefect
import Gtz.Wave.SelectionDefectRawMergeRefusal
import Gtz.Wave.SelectionDefectPatternAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- **EVERY POSITIVE RAW DEFECT TIE FACE HAS SHARE ABOVE ONE HALF.** -/
theorem selectionDefect_share_gt_half_without_primitivity
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (hshadowTie : IsTie (selectionDefectShadowDesign atom weight frame sigma
      hweightPos hweightSum hparseval))
    (hrefusal : DistinctTripleRefusal atom) :
    1 / 2 < sigma := by
  by_cases hprimitive : ∀ (keptLabel dropLabel : Fin 5) (ratio : ℝ),
      keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel
  · exact selectionDefect_share_gt_half_by_classPattern atom weight frame sigma
      hweightPos hweightSum hparseval hprimitive hshadowTie hrefusal
  · push Not at hprimitive
    obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ := hprimitive
    obtain ⟨keptIndex, hkeptIndex, hpos, hsum, hmoment, hmergedTie⟩ :=
      exists_mergedRawDefect_shadow_isTie atom weight frame sigma
        hweightPos hweightSum hparseval hshadowTie hdistinct hparallel
    let mergedWeight := mergedRawWeight weight keptLabel dropLabel keptIndex
    let mergedAtom := mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex
    have hrefusalMerged : ∀ first second third : Fin 4,
        first ≠ second → first ≠ third → second ≠ third →
          tripleGapDet (mergedAtom first) (mergedAtom second) (mergedAtom third) ≤ 0 :=
      distinctTripleRefusal_mergedRawAtom atom weight hweightPos hkeptIndex
        hparallel hrefusal
    exact fourRawDefect_share_gt_half mergedAtom mergedWeight frame sigma
      hpos hsum hmoment hmergedTie hrefusalMerged

end Gtz
