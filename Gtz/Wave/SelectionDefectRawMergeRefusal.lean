/-
# Triple refusals survive an exact raw merge

The raw defect merge replaces two proportional atoms by their positive-weight
quadratic mean.  A triple gap determinant is affine in the rank-one matrix of
any one of its atoms.  Consequently the determinant at the merged atom is the
positive-weight barycenter of the determinants at the two original atoms.

This is the sign transport needed by the four-atom merge face: every distinct
triple refusal of the five raw atoms descends to every distinct triple refusal
of the four merged raw atoms.
-/
import Gtz.Wave.SelectionDefectRawMerge
import Gtz.Wave.DefectBoundaryVacuity
import Gtz.Wave.GapDetPositiveInadmissible
import Gtz.Wave.OffPairMomentProducer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- Scaling one atom changes the triple gap determinant affinely in the
squared scale. -/
theorem tripleGapDet_smul_first_affine
    (scale : ℝ) (first second third : Fin 3 → ℝ) :
    tripleGapDet (scale • first) second third
      = ((second ⬝ᵥ third)^2
          - (leverageOf second - 1)*(leverageOf third - 1))
        + scale^2 *
          (leverageOf first*(leverageOf second - 1)*(leverageOf third - 1)
            - leverageOf first*(second ⬝ᵥ third)^2
            - (leverageOf second - 1)*(first ⬝ᵥ third)^2
            - (leverageOf third - 1)*(first ⬝ᵥ second)^2
            + 2*(first ⬝ᵥ second)*(first ⬝ᵥ third)*(second ⬝ᵥ third)) := by
  simp only [tripleGapDet, leverageOf_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- **THE MERGED TRIPLE DETERMINANT IS A WEIGHTED BARYCENTER.** -/
theorem add_weight_mul_tripleGapDet_mergeScale
    {weightKept weightDrop ratio : ℝ}
    (hweightKept : 0 < weightKept) (hweightDrop : 0 < weightDrop)
    (atomKept second third : Fin 3 → ℝ) :
    (weightKept + weightDrop) *
        tripleGapDet
          (Real.sqrt (mergeScaleSq weightKept weightDrop ratio) • atomKept)
          second third
      = weightKept * tripleGapDet atomKept second third
        + weightDrop * tripleGapDet (ratio • atomKept) second third := by
  have hsumPos : 0 < weightKept + weightDrop :=
    add_pos hweightKept hweightDrop
  have hscaleNonneg : 0 ≤ mergeScaleSq weightKept weightDrop ratio := by
    rw [mergeScaleSq]
    exact div_nonneg (by nlinarith [sq_nonneg ratio]) hsumPos.le
  have hscaleIdentity : (weightKept + weightDrop)
      * mergeScaleSq weightKept weightDrop ratio
        = weightKept + weightDrop*ratio^2 := by
    rw [mergeScaleSq]
    field_simp [ne_of_gt hsumPos]
  let constant : ℝ := (second ⬝ᵥ third)^2
    - (leverageOf second - 1)*(leverageOf third - 1)
  let coefficient : ℝ :=
    leverageOf atomKept*(leverageOf second - 1)*(leverageOf third - 1)
      - leverageOf atomKept*(second ⬝ᵥ third)^2
      - (leverageOf second - 1)*(atomKept ⬝ᵥ third)^2
      - (leverageOf third - 1)*(atomKept ⬝ᵥ second)^2
      + 2*(atomKept ⬝ᵥ second)*(atomKept ⬝ᵥ third)*(second ⬝ᵥ third)
  have hformula : ∀ scale : ℝ,
      tripleGapDet (scale • atomKept) second third
        = constant + scale^2*coefficient := by
    intro scale
    exact tripleGapDet_smul_first_affine scale atomKept second third
  have hbase := hformula (1 : ℝ)
  simp only [one_smul, one_pow] at hbase
  rw [hformula, hbase, hformula, Real.sq_sqrt hscaleNonneg]
  linear_combination coefficient * hscaleIdentity

/-- A positive-weight barycenter of two refused triples is refused. -/
theorem tripleGapDet_mergeScale_nonpos
    {weightKept weightDrop ratio : ℝ}
    (hweightKept : 0 < weightKept) (hweightDrop : 0 < weightDrop)
    (atomKept second third : Fin 3 → ℝ)
    (hkept : tripleGapDet atomKept second third ≤ 0)
    (hdrop : tripleGapDet (ratio • atomKept) second third ≤ 0) :
    tripleGapDet
        (Real.sqrt (mergeScaleSq weightKept weightDrop ratio) • atomKept)
        second third ≤ 0 := by
  have hsumPos : 0 < weightKept + weightDrop :=
    add_pos hweightKept hweightDrop
  have hidentity := add_weight_mul_tripleGapDet_mergeScale
    (ratio := ratio) hweightKept hweightDrop atomKept second third
  have hright : weightKept * tripleGapDet atomKept second third
      + weightDrop * tripleGapDet (ratio • atomKept) second third ≤ 0 :=
    add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hweightKept.le hkept)
      (mul_nonpos_of_nonneg_of_nonpos hweightDrop.le hdrop)
  nlinarith

/-- The barycenter law in the notation of `mergedRawAtom`. -/
theorem tripleGapDet_mergedRawAtom_kept_nonpos
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    {keptLabel dropLabel : Fin 5} {ratio : ℝ} {keptIndex : Fin 4}
    (hparallel : atom dropLabel = ratio • atom keptLabel)
    (second third : Fin 3 → ℝ)
    (hkept : tripleGapDet (atom keptLabel) second third ≤ 0)
    (hdrop : tripleGapDet (atom dropLabel) second third ≤ 0) :
    tripleGapDet
        (mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex keptIndex)
        second third ≤ 0 := by
  rw [mergedRawAtom, Function.update_self]
  apply tripleGapDet_mergeScale_nonpos
    (hweightPos keptLabel) (hweightPos dropLabel) (atom keptLabel) second third hkept
  rwa [hparallel] at hdrop

/-- **DISTINCT TRIPLE REFUSALS SURVIVE THE RAW MERGE.** -/
theorem distinctTripleRefusal_mergedRawAtom
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    {keptLabel dropLabel : Fin 5} {ratio : ℝ} {keptIndex : Fin 4}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hparallel : atom dropLabel = ratio • atom keptLabel)
    (hrefusal : DistinctTripleRefusal atom) :
    ∀ first second third : Fin 4,
      first ≠ second → first ≠ third → second ≠ third →
        tripleGapDet
          (mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex first)
          (mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex second)
          (mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex third) ≤ 0 := by
  intro first second third hfirstSecond hfirstThird hsecondThird
  have hinjective : Function.Injective dropLabel.succAbove :=
    Fin.succAbove_right_injective
  have hsuccNeDrop : ∀ index : Fin 4, dropLabel.succAbove index ≠ dropLabel :=
    fun index => Fin.succAbove_ne dropLabel index
  by_cases hfirst : first = keptIndex
  · subst first
    have hsecond : second ≠ keptIndex := Ne.symm hfirstSecond
    have hthird : third ≠ keptIndex := Ne.symm hfirstThird
    have hsecondKept : dropLabel.succAbove second ≠ keptLabel := by
      rw [← hkeptIndex]
      exact fun h => hsecond (hinjective h)
    have hthirdKept : dropLabel.succAbove third ≠ keptLabel := by
      rw [← hkeptIndex]
      exact fun h => hthird (hinjective h)
    rw [mergedRawAtom, Function.update_self,
      Function.update_of_ne hsecond, Function.update_of_ne hthird]
    exact tripleGapDet_mergeScale_nonpos
      (hweightPos keptLabel) (hweightPos dropLabel) (atom keptLabel)
      (atom (dropLabel.succAbove second)) (atom (dropLabel.succAbove third))
      (hrefusal keptLabel (dropLabel.succAbove second) (dropLabel.succAbove third)
        hsecondKept.symm hthirdKept.symm (fun h => hsecondThird (hinjective h)))
      (by
        rw [← hparallel]
        exact hrefusal dropLabel (dropLabel.succAbove second) (dropLabel.succAbove third)
          (Ne.symm (hsuccNeDrop second)) (Ne.symm (hsuccNeDrop third))
          (fun h => hsecondThird (hinjective h)))
  · by_cases hsecond : second = keptIndex
    · subst second
      have hthird : third ≠ keptIndex := Ne.symm hsecondThird
      have hfirstKept : dropLabel.succAbove first ≠ keptLabel := by
        rw [← hkeptIndex]
        exact fun h => hfirst (hinjective h)
      have hthirdKept : dropLabel.succAbove third ≠ keptLabel := by
        rw [← hkeptIndex]
        exact fun h => hthird (hinjective h)
      rw [mergedRawAtom, Function.update_of_ne hfirst,
        Function.update_self, Function.update_of_ne hthird,
        tripleGapDet_swap_left]
      exact tripleGapDet_mergeScale_nonpos
        (hweightPos keptLabel) (hweightPos dropLabel) (atom keptLabel)
        (atom (dropLabel.succAbove first)) (atom (dropLabel.succAbove third))
        (hrefusal keptLabel (dropLabel.succAbove first) (dropLabel.succAbove third)
          hfirstKept.symm hthirdKept.symm (fun h => hfirstThird (hinjective h)))
        (by
          rw [← hparallel]
          exact hrefusal dropLabel (dropLabel.succAbove first) (dropLabel.succAbove third)
            (Ne.symm (hsuccNeDrop first)) (Ne.symm (hsuccNeDrop third))
            (fun h => hfirstThird (hinjective h)))
    · by_cases hthird : third = keptIndex
      · subst third
        have hfirstKept : dropLabel.succAbove first ≠ keptLabel := by
          rw [← hkeptIndex]
          exact fun h => hfirst (hinjective h)
        have hsecondKept : dropLabel.succAbove second ≠ keptLabel := by
          rw [← hkeptIndex]
          exact fun h => hsecond (hinjective h)
        rw [mergedRawAtom, Function.update_of_ne hfirst,
          Function.update_of_ne hsecond, Function.update_self,
          tripleGapDet_rotate]
        exact tripleGapDet_mergeScale_nonpos
          (hweightPos keptLabel) (hweightPos dropLabel) (atom keptLabel)
          (atom (dropLabel.succAbove first)) (atom (dropLabel.succAbove second))
          (hrefusal keptLabel (dropLabel.succAbove first) (dropLabel.succAbove second)
            hfirstKept.symm hsecondKept.symm (fun h => hfirstSecond (hinjective h)))
          (by
            rw [← hparallel]
            exact hrefusal dropLabel (dropLabel.succAbove first) (dropLabel.succAbove second)
              (Ne.symm (hsuccNeDrop first)) (Ne.symm (hsuccNeDrop second))
              (fun h => hfirstSecond (hinjective h)))
      · rw [mergedRawAtom, Function.update_of_ne hfirst,
          Function.update_of_ne hsecond, Function.update_of_ne hthird]
        exact hrefusal (dropLabel.succAbove first) (dropLabel.succAbove second)
          (dropLabel.succAbove third)
          (fun h => hfirstSecond (hinjective h))
          (fun h => hfirstThird (hinjective h))
          (fun h => hsecondThird (hinjective h))

end Gtz
