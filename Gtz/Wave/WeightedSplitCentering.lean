/-
# Unequal-weight centering of a split pair

The exact merge defect is already kernel as `mergeFrameDefect_eq`.  This
module extracts the vector-level identities needed by the first-order split
wedge.

For positive weights `leftWeight`, `rightWeight`, the merged atom is their
weighted mean.  The two centered atoms are positive opposite multiples of
the same difference:

```
  left  - mean =  rightWeight / total  • (left - right),
  right - mean = -leftWeight  / total  • (left - right).
```

Accordingly the two first-order atom-matrix variations have unequal positive
factors.  The weighted two-sided refusal theorem below shows that this does
not weaken the split obstruction: opposite refused germs still force the
common difference velocity to miss the named null probe.
-/
import Gtz.Reduction.BranchTransferConstants
import Gtz.Wave.RefusalFirstOrderLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- **THE ATOM MATRIX ALONG A RAY, AS A MATRIX IDENTITY.**  The linear term
is the symmetric line-pair form and the remainder is the nonnegative rank-one
quadratic term. -/
theorem atomMatrix_add_smul_expansion
    {k : ℕ} (base direction : Fin k → ℝ) (scale : ℝ) :
    atomMatrix (base + scale • direction) - atomMatrix base
      = scale • (Matrix.vecMulVec base direction
          + Matrix.vecMulVec direction base)
        + scale ^ 2 • atomMatrix direction := by
  ext row column
  simp only [atomMatrix, Matrix.vecMulVec_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The left atom's displacement from the weighted merged atom. -/
theorem sub_mergedAtom_eq_right_ratio_smul_sub
    {k : ℕ} {leftWeight rightWeight : ℝ}
    (leftAtom rightAtom : Fin k → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    leftAtom - mergedAtom leftWeight rightWeight leftAtom rightAtom
      = (rightWeight / (leftWeight + rightWeight)) •
          (leftAtom - rightAtom) := by
  have hsum : leftWeight + rightWeight ≠ 0 := by positivity
  funext coordinate
  simp only [mergedAtom, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hsum]
  ring

/-- The right atom's displacement from the weighted merged atom. -/
theorem sub_mergedAtom_eq_neg_left_ratio_smul_sub
    {k : ℕ} {leftWeight rightWeight : ℝ}
    (leftAtom rightAtom : Fin k → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    rightAtom - mergedAtom leftWeight rightWeight leftAtom rightAtom
      = -(leftWeight / (leftWeight + rightWeight)) •
          (leftAtom - rightAtom) := by
  have hsum : leftWeight + rightWeight ≠ 0 := by positivity
  funext coordinate
  simp only [mergedAtom, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, neg_mul]
  field_simp [hsum]
  ring

/-- The two centered displacements have weighted mean zero. -/
theorem add_weight_smul_sub_mergedAtom_eq_zero
    {k : ℕ} {leftWeight rightWeight : ℝ}
    (leftAtom rightAtom : Fin k → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    leftWeight •
        (leftAtom - mergedAtom leftWeight rightWeight leftAtom rightAtom)
      + rightWeight •
        (rightAtom - mergedAtom leftWeight rightWeight leftAtom rightAtom)
      = 0 := by
  rw [sub_mergedAtom_eq_right_ratio_smul_sub leftAtom rightAtom hleft hright,
    sub_mergedAtom_eq_neg_left_ratio_smul_sub leftAtom rightAtom hleft hright,
    smul_smul, smul_smul, ← add_smul]
  have hsum : leftWeight + rightWeight ≠ 0 := by positivity
  apply smul_eq_zero.mpr
  left
  field_simp [hsum]
  ring

/-- The left atom matrix about the weighted center: its first variation has
the right-weight ratio and its remainder is exactly quadratic in the pair
difference. -/
theorem atomMatrix_sub_mergedAtom_left_expansion
    {k : ℕ} {leftWeight rightWeight : ℝ}
    (leftAtom rightAtom : Fin k → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    atomMatrix leftAtom
        - atomMatrix (mergedAtom leftWeight rightWeight leftAtom rightAtom)
      = (rightWeight / (leftWeight + rightWeight)) •
          (Matrix.vecMulVec
              (mergedAtom leftWeight rightWeight leftAtom rightAtom)
              (leftAtom - rightAtom)
            + Matrix.vecMulVec (leftAtom - rightAtom)
              (mergedAtom leftWeight rightWeight leftAtom rightAtom))
        + (rightWeight / (leftWeight + rightWeight)) ^ 2 •
            atomMatrix (leftAtom - rightAtom) := by
  let center := mergedAtom leftWeight rightWeight leftAtom rightAtom
  let ratio := rightWeight / (leftWeight + rightWeight)
  have hleftShape : leftAtom = center + ratio • (leftAtom - rightAtom) := by
    dsimp only [center, ratio]
    rw [← sub_mergedAtom_eq_right_ratio_smul_sub leftAtom rightAtom hleft hright]
    abel
  change atomMatrix leftAtom - atomMatrix center
      = ratio • (Matrix.vecMulVec center (leftAtom - rightAtom)
          + Matrix.vecMulVec (leftAtom - rightAtom) center)
        + ratio ^ 2 • atomMatrix (leftAtom - rightAtom)
  calc
    atomMatrix leftAtom - atomMatrix center
        = atomMatrix (center + ratio • (leftAtom - rightAtom))
            - atomMatrix center :=
      congrArg (fun atom => atomMatrix atom - atomMatrix center) hleftShape
    _ = ratio • (Matrix.vecMulVec center (leftAtom - rightAtom)
          + Matrix.vecMulVec (leftAtom - rightAtom) center)
        + ratio ^ 2 • atomMatrix (leftAtom - rightAtom) :=
      atomMatrix_add_smul_expansion center (leftAtom - rightAtom) ratio

/-- The right atom matrix about the weighted center, with the opposite
first-order coefficient and the corresponding quadratic remainder. -/
theorem atomMatrix_sub_mergedAtom_right_expansion
    {k : ℕ} {leftWeight rightWeight : ℝ}
    (leftAtom rightAtom : Fin k → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight) :
    atomMatrix rightAtom
        - atomMatrix (mergedAtom leftWeight rightWeight leftAtom rightAtom)
      = (-(leftWeight / (leftWeight + rightWeight))) •
          (Matrix.vecMulVec
              (mergedAtom leftWeight rightWeight leftAtom rightAtom)
              (leftAtom - rightAtom)
            + Matrix.vecMulVec (leftAtom - rightAtom)
              (mergedAtom leftWeight rightWeight leftAtom rightAtom))
        + (-(leftWeight / (leftWeight + rightWeight))) ^ 2 •
            atomMatrix (leftAtom - rightAtom) := by
  let center := mergedAtom leftWeight rightWeight leftAtom rightAtom
  let ratio := -(leftWeight / (leftWeight + rightWeight))
  have hrightShape : rightAtom = center + ratio • (leftAtom - rightAtom) := by
    dsimp only [center, ratio]
    rw [← sub_mergedAtom_eq_neg_left_ratio_smul_sub leftAtom rightAtom hleft hright]
    abel
  change atomMatrix rightAtom - atomMatrix center
      = ratio • (Matrix.vecMulVec center (leftAtom - rightAtom)
          + Matrix.vecMulVec (leftAtom - rightAtom) center)
        + ratio ^ 2 • atomMatrix (leftAtom - rightAtom)
  calc
    atomMatrix rightAtom - atomMatrix center
        = atomMatrix (center + ratio • (leftAtom - rightAtom))
            - atomMatrix center :=
      congrArg (fun atom => atomMatrix atom - atomMatrix center) hrightShape
    _ = ratio • (Matrix.vecMulVec center (leftAtom - rightAtom)
          + Matrix.vecMulVec (leftAtom - rightAtom) center)
        + ratio ^ 2 • atomMatrix (leftAtom - rightAtom) :=
      atomMatrix_add_smul_expansion center (leftAtom - rightAtom) ratio

/-- After writing the pair difference as `scale • velocity` and dividing by
`scale`, the left atom-matrix displacement is its weighted first variation
plus an exact `scale`-linear remainder. -/
theorem inv_scale_smul_atomMatrix_sub_mergedAtom_left
    {k : ℕ} {leftWeight rightWeight scale : ℝ}
    (leftAtom rightAtom velocity : Fin k → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight)
    (hscale : scale ≠ 0)
    (hdifference : leftAtom - rightAtom = scale • velocity) :
    scale⁻¹ • (atomMatrix leftAtom
        - atomMatrix (mergedAtom leftWeight rightWeight leftAtom rightAtom))
      = (rightWeight / (leftWeight + rightWeight)) •
          (Matrix.vecMulVec
              (mergedAtom leftWeight rightWeight leftAtom rightAtom) velocity
            + Matrix.vecMulVec velocity
              (mergedAtom leftWeight rightWeight leftAtom rightAtom))
        + (scale * (rightWeight / (leftWeight + rightWeight)) ^ 2) •
            atomMatrix velocity := by
  rw [atomMatrix_sub_mergedAtom_left_expansion leftAtom rightAtom hleft hright,
    hdifference]
  ext row column
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    atomMatrix, Pi.smul_apply, smul_eq_mul]
  field_simp [hscale]

/-- The corresponding divided right displacement, with the opposite weighted
first variation and its exact `scale`-linear remainder. -/
theorem inv_scale_smul_atomMatrix_sub_mergedAtom_right
    {k : ℕ} {leftWeight rightWeight scale : ℝ}
    (leftAtom rightAtom velocity : Fin k → ℝ)
    (hleft : 0 < leftWeight) (hright : 0 < rightWeight)
    (hscale : scale ≠ 0)
    (hdifference : leftAtom - rightAtom = scale • velocity) :
    scale⁻¹ • (atomMatrix rightAtom
        - atomMatrix (mergedAtom leftWeight rightWeight leftAtom rightAtom))
      = (-(leftWeight / (leftWeight + rightWeight))) •
          (Matrix.vecMulVec
              (mergedAtom leftWeight rightWeight leftAtom rightAtom) velocity
            + Matrix.vecMulVec velocity
              (mergedAtom leftWeight rightWeight leftAtom rightAtom))
        + (scale * (-(leftWeight / (leftWeight + rightWeight))) ^ 2) •
            atomMatrix velocity := by
  rw [atomMatrix_sub_mergedAtom_right_expansion leftAtom rightAtom hleft hright,
    hdifference]
  ext row column
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    atomMatrix, Pi.smul_apply, smul_eq_mul]
  field_simp [hscale]

/-- **UNEQUAL POSITIVE TWO-SIDED REFUSAL STILL KILLS THE SPLIT READING.**
The two limiting first variations may be `plusFactor` and `-minusFactor`
times the same line-pair form.  Positivity of both factors is all that is
needed. -/
theorem velocity_dot_null_eq_zero_of_weightedTwoSided_refused_firstOrder
    {base : Matrix (Fin 3) (Fin 3) ℝ} (hbase : base.PosSemidef)
    {nullProbe atom velocity : Fin 3 → ℝ}
    (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hkernelLine : KernelIsLine base nullProbe)
    (hatomRead : atom ⬝ᵥ nullProbe ≠ 0)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    {plusDirection minusDirection : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hplusDirection : Tendsto plusDirection atTop
      (𝓝 (plusFactor • linePairForm atom velocity)))
    (hminusDirection : Tendsto minusDirection atTop
      (𝓝 ((-minusFactor) • linePairForm atom velocity)))
    (hplusSymm : ∀ n, (base + scale n • plusDirection n).IsHermitian)
    (hminusSymm : ∀ n, (base + scale n • minusDirection n).IsHermitian)
    (hplusRefused : ∀ n, ¬ (base + scale n • plusDirection n).PosDef)
    (hminusRefused : ∀ n, ¬ (base + scale n • minusDirection n).PosDef) :
    velocity ⬝ᵥ nullProbe = 0 := by
  have hplus := nullProbe_slope_nonpos_of_refused_firstOrder hbase hnullUnit
    hkernelLine hscalePos hscale hplusDirection hplusSymm hplusRefused
  have hminus := nullProbe_slope_nonpos_of_refused_firstOrder hbase hnullUnit
    hkernelLine hscalePos hscale hminusDirection hminusSymm hminusRefused
  have hform : nullProbe ⬝ᵥ
      (linePairForm atom velocity *ᵥ nullProbe)
      = 2 * ((atom ⬝ᵥ nullProbe) * (velocity ⬝ᵥ nullProbe)) :=
    quadForm_linePairForm atom velocity nullProbe
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hform] at hplus hminus
  have hproduct : (atom ⬝ᵥ nullProbe) * (velocity ⬝ᵥ nullProbe) = 0 := by
    nlinarith
  exact (mul_eq_zero.mp hproduct).resolve_left hatomRead

/-- **CANONICAL MERGE-WEIGHT SPECIALIZATION.**  The positive factors are the
two complementary weight ratios forced by centering at `mergedAtom`. -/
theorem velocity_dot_null_eq_zero_of_mergedWeight_refusals
    {base : Matrix (Fin 3) (Fin 3) ℝ} (hbase : base.PosSemidef)
    {nullProbe atom velocity : Fin 3 → ℝ}
    (hnullUnit : nullProbe ⬝ᵥ nullProbe = 1)
    (hkernelLine : KernelIsLine base nullProbe)
    (hatomRead : atom ⬝ᵥ nullProbe ≠ 0)
    {leftWeight rightWeight : ℝ}
    (hleftWeight : 0 < leftWeight) (hrightWeight : 0 < rightWeight)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (𝓝 0))
    {leftDirection rightDirection : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hleftDirection : Tendsto leftDirection atTop
      (𝓝 ((rightWeight / (leftWeight + rightWeight)) •
        linePairForm atom velocity)))
    (hrightDirection : Tendsto rightDirection atTop
      (𝓝 ((-(leftWeight / (leftWeight + rightWeight))) •
        linePairForm atom velocity)))
    (hleftSymm : ∀ n, (base + scale n • leftDirection n).IsHermitian)
    (hrightSymm : ∀ n, (base + scale n • rightDirection n).IsHermitian)
    (hleftRefused : ∀ n, ¬ (base + scale n • leftDirection n).PosDef)
    (hrightRefused : ∀ n, ¬ (base + scale n • rightDirection n).PosDef) :
    velocity ⬝ᵥ nullProbe = 0 := by
  have hsum : 0 < leftWeight + rightWeight := add_pos hleftWeight hrightWeight
  exact velocity_dot_null_eq_zero_of_weightedTwoSided_refused_firstOrder
    hbase hnullUnit hkernelLine hatomRead
      (div_pos hrightWeight hsum) (div_pos hleftWeight hsum)
      hscalePos hscale hleftDirection hrightDirection
      hleftSymm hrightSymm hleftRefused hrightRefused

end Gtz
