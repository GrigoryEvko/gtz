/-
# Scalar algebra for the first-order spike endpoint

This module lands the denominator-free algebra used by the planar spike
compactification.  It deliberately does not state the open endpoint-selection
inequality.  The proved pieces are:

* the planar refusal form is a norm plus twice a product of oriented areas;
* the lone-sign weighted concentration identity, with its nonnegative
  consequence;
* one column of the shadow circulation preserves its mass;
* the two pair-supported coordinate contributions cancel exactly;
* the circulation's coordinate-cost slope is the common cubic shadow product.

All statements are scalar or planar ring identities.  No compactness, LP
duality, or unproved selection rule enters this file.
-/
import Gtz.Planar.CertificateFrame
import Gtz.Reduction.PrincipalMinorsThree

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- **THE REFUSAL PRODUCT IDENTITY.**  The quadratic refusal form of an
inside plane vector against two outside plane vectors is its squared norm plus
twice the product of the two oriented shadow areas. -/
theorem planarRefusalForm_eq_norm_add_two_det_mul
    (inside outsideLeft outsideRight : Fin 2 → ℝ) :
    (1 + 2 * (outsideLeft ⬝ᵥ outsideRight)) * (inside ⬝ᵥ inside)
        - 2 * (inside ⬝ᵥ outsideLeft) * (inside ⬝ᵥ outsideRight)
      = (inside ⬝ᵥ inside)
        + 2 * planarDet inside outsideLeft * planarDet inside outsideRight := by
  simp only [dotProduct, Fin.sum_univ_two, planarDet]
  ring

/-- **THE CLEARED LONE-SIGN CONCENTRATION IDENTITY.**  If the two positive
shadow readings `leftRead`, `rightRead` balance the lone negative magnitude
`loneMagnitude` under weights summing to one, then the aggregate refusal
defect is a positive-coefficient combination of the two live refusal margins.

The displayed form is cleared of division by `loneMagnitude`; the open spike
face later divides by its strict positivity. -/
theorem cleared_loneSign_refusal_identity
    (leftWeight rightWeight loneWeight leftRead rightRead loneMagnitude normSq : ℝ)
    (hweight : leftWeight + rightWeight + loneWeight = 1)
    (hbalance : leftWeight * leftRead + rightWeight * rightRead
      = loneWeight * loneMagnitude) :
    loneMagnitude *
        (normSq - 2 * (leftWeight * leftRead ^ 2
          + rightWeight * rightRead ^ 2 + loneWeight * loneMagnitude ^ 2))
      = leftWeight * (loneMagnitude + leftRead)
          * (normSq - 2 * leftRead * loneMagnitude)
        + rightWeight * (loneMagnitude + rightRead)
          * (normSq - 2 * rightRead * loneMagnitude) := by
  linear_combination
    (-normSq + 2 * loneMagnitude ^ 2) * hbalance
      - normSq * loneMagnitude * hweight

/-- The nonnegative consequence of the cleared concentration identity.  This
is the scalar step yielding `sum p_d Delta_d^2 ≤ |s|^2 / 2` from the two live
refusal inequalities in one lone-sign chamber. -/
theorem weighted_shadow_sq_le_half_norm_of_loneSign
    (leftWeight rightWeight loneWeight leftRead rightRead loneMagnitude normSq : ℝ)
    (hweight : leftWeight + rightWeight + loneWeight = 1)
    (hbalance : leftWeight * leftRead + rightWeight * rightRead
      = loneWeight * loneMagnitude)
    (hleftWeight : 0 ≤ leftWeight) (hrightWeight : 0 ≤ rightWeight)
    (hloneMagnitude : 0 < loneMagnitude)
    (hleftRead : 0 ≤ leftRead) (hrightRead : 0 ≤ rightRead)
    (hleftRefusal : 0 ≤ normSq - 2 * leftRead * loneMagnitude)
    (hrightRefusal : 0 ≤ normSq - 2 * rightRead * loneMagnitude) :
    2 * (leftWeight * leftRead ^ 2 + rightWeight * rightRead ^ 2
      + loneWeight * loneMagnitude ^ 2) ≤ normSq := by
  have hid := cleared_loneSign_refusal_identity leftWeight rightWeight loneWeight
    leftRead rightRead loneMagnitude normSq hweight hbalance
  have hleftCoeff : 0 ≤ leftWeight * (loneMagnitude + leftRead) :=
    mul_nonneg hleftWeight (add_nonneg hloneMagnitude.le hleftRead)
  have hrightCoeff : 0 ≤ rightWeight * (loneMagnitude + rightRead) :=
    mul_nonneg hrightWeight (add_nonneg hloneMagnitude.le hrightRead)
  have hleftTerm : 0 ≤ leftWeight * (loneMagnitude + leftRead)
      * (normSq - 2 * leftRead * loneMagnitude) :=
    mul_nonneg hleftCoeff hleftRefusal
  have hrightTerm : 0 ≤ rightWeight * (loneMagnitude + rightRead)
      * (normSq - 2 * rightRead * loneMagnitude) :=
    mul_nonneg hrightCoeff hrightRefusal
  nlinarith

/-- One outside column of the shadow circulation has zero total mass. -/
theorem shadowCirculation_column_sum_zero
    (kernelFirst kernelSecond kernelThird
      shadowFirst shadowSecond shadowThird columnWeight : ℝ)
    (hkernel : kernelFirst * shadowFirst + kernelSecond * shadowSecond
      + kernelThird * shadowThird = 0) :
    (-kernelFirst * shadowFirst * columnWeight)
        + (-kernelSecond * shadowSecond * columnWeight)
        + (-kernelThird * shadowThird * columnWeight) = 0 := by
  linear_combination -columnWeight * hkernel

/-- **PAIR-LIFT BALANCE CANCELLATION.**  At one coordinate, the two
pair-supported lifts containing that coordinate cancel under the circulation.
This is the denominator form used by the endpoint coupling. -/
theorem shadowCirculation_pairLift_balance_zero
    (leftKernel rightKernel leftShadow rightShadow : ℝ)
    (hleftKernel : leftKernel ≠ 0) (hrightKernel : rightKernel ≠ 0) :
    (-leftKernel * leftShadow) * (rightShadow / leftKernel)
      + (-rightKernel * rightShadow) * (-leftShadow / rightKernel) = 0 := by
  field_simp
  ring

/-- **THE COMMON CUBIC COST SLOPE.**  The circulation's two contributions to
one coordinate have the sign of the same cubic shadow product.  Cyclically
permuting the labels gives the other two coordinate slopes, so all three move
with one sign when the kernel coordinates are positive. -/
theorem shadowCirculation_costSlope
    (ownKernel leftKernel rightKernel ownShadow leftShadow rightShadow : ℝ)
    (hleftKernel : leftKernel ≠ 0) (hrightKernel : rightKernel ≠ 0)
    (hkernel : ownKernel * ownShadow + leftKernel * leftShadow
      + rightKernel * rightShadow = 0) :
    (-leftKernel * leftShadow) * (rightShadow / leftKernel) ^ 2
        + (-rightKernel * rightShadow) * (-leftShadow / rightKernel) ^ 2
      = ownKernel * ownShadow * leftShadow * rightShadow
          / (leftKernel * rightKernel) := by
  field_simp
  linear_combination -leftShadow * rightShadow * hkernel

/-! ## The proportional-inside boundary -/

/-- **THE NESTED-PAIR MIXED COST, NONSTRICT FORM.**  On the face where two
normalized inside vectors are proportional with squared ratio `ratioSq`, the
constant mixture of the two nonsingular pairs has the same side cost
`sideMoment / (1 + ratioSq)` on both proportional slots and the third cost
`thirdMoment`.  If the two aggregate cone readings bound those costs by one,
every positive-weighted first-order cost is at most one. -/
theorem nestedPair_weighted_mixedCost_le_one
    (alphaLeft alphaRight alphaThird ratioSq sideMoment thirdMoment : ℝ)
    (hratio : 0 ≤ ratioSq)
    (halphaLeft : 0 ≤ alphaLeft) (halphaRight : 0 ≤ alphaRight)
    (halphaThird : 0 ≤ alphaThird)
    (halphaSum : alphaLeft + alphaRight + alphaThird = 1)
    (hside : sideMoment ≤ 1 + ratioSq) (hthird : thirdMoment ≤ 1) :
    (alphaLeft + alphaRight) * (sideMoment / (1 + ratioSq))
        + alphaThird * thirdMoment ≤ 1 := by
  have hden : 0 < 1 + ratioSq := by linarith
  have hsideRatio : sideMoment / (1 + ratioSq) ≤ 1 := by
    rw [div_le_iff₀ hden]
    linarith
  have hleftRight : 0 ≤ alphaLeft + alphaRight :=
    add_nonneg halphaLeft halphaRight
  have hsideTerm := mul_le_mul_of_nonneg_left hsideRatio hleftRight
  have hthirdTerm := mul_le_mul_of_nonneg_left hthird halphaThird
  nlinarith

/-- **THE NESTED FACE IS STRICT OFF THE DOUBLE-EQUALITY LOCUS.**  With all
three spike shares positive, strictness of either aggregate cone reading makes
the mixed first-order cost strictly below one.  Thus the proportional-inside
face reduces to the simultaneous equalities
`sideMoment = 1 + ratioSq` and `thirdMoment = 1`. -/
theorem nestedPair_weighted_mixedCost_lt_one
    (alphaLeft alphaRight alphaThird ratioSq sideMoment thirdMoment : ℝ)
    (hratio : 0 ≤ ratioSq)
    (halphaLeft : 0 < alphaLeft) (halphaRight : 0 < alphaRight)
    (halphaThird : 0 < alphaThird)
    (halphaSum : alphaLeft + alphaRight + alphaThird = 1)
    (hside : sideMoment ≤ 1 + ratioSq) (hthird : thirdMoment ≤ 1)
    (hstrict : sideMoment < 1 + ratioSq ∨ thirdMoment < 1) :
    (alphaLeft + alphaRight) * (sideMoment / (1 + ratioSq))
        + alphaThird * thirdMoment < 1 := by
  have hden : 0 < 1 + ratioSq := by linarith
  have hleftRight : 0 < alphaLeft + alphaRight := by linarith
  have hsideRatio : sideMoment / (1 + ratioSq) ≤ 1 := by
    rw [div_le_iff₀ hden]
    linarith
  rcases hstrict with hsideStrict | hthirdStrict
  · have hsideRatioStrict : sideMoment / (1 + ratioSq) < 1 := by
      rw [div_lt_iff₀ hden]
      linarith
    have hsideGap : 0 < (alphaLeft + alphaRight)
        * (1 - sideMoment / (1 + ratioSq)) :=
      mul_pos hleftRight (sub_pos.mpr hsideRatioStrict)
    have hthirdTerm := mul_le_mul_of_nonneg_left hthird halphaThird.le
    nlinarith
  · have hthirdGap : 0 < alphaThird * (1 - thirdMoment) :=
      mul_pos halphaThird (sub_pos.mpr hthirdStrict)
    have hsideTerm := mul_le_mul_of_nonneg_left hsideRatio hleftRight.le
    nlinarith

/-! ## The double-equality chart -/

/-- The outside triple gap in the canonical chart of the nested-pair
double-equality locus.  Here `R = 1 + rho^2`, the two centered coordinate rows
have levels `u` and `v`, and `denom = 4R - u^2 v^2` is the positive plane
metric determinant. -/
noncomputable def nestedPairOutsideGap (u v R : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let denom := 4 * R - u ^ 2 * v ^ 2
  !![2 * R / (u ^ 2 * denom), R / denom, (2 * R + v ^ 2) / denom;
     R / denom, 2 * R ^ 2 / (v ^ 2 * denom), R * (u ^ 2 + 2) / denom;
     (2 * R + v ^ 2) / denom, R * (u ^ 2 + 2) / denom,
       2 * (R * u ^ 2 + u ^ 2 * v ^ 2 + v ^ 2) / denom]

/-- The explicit null direction of the nested double-equality outside gap. -/
noncomputable def nestedPairOutsideKernel (u v R : ℝ) : Fin 3 → ℝ :=
  ![-u ^ 2, -(v ^ 2 / R), 1]

/-- **THE CANONICAL OUTSIDE GAP KILLS ITS EXPLICIT NULL DIRECTION.**  This is
the null probe that the disjoint-coexistence laws read on the nested boundary.
The three nonvanishing hypotheses are exactly the cancellable chart factors;
the identity remains valid when the common metric denominator vanishes. -/
theorem nestedPairOutsideGap_mulVec_kernel_eq_zero (u v R : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hR : R ≠ 0) :
    nestedPairOutsideGap u v R *ᵥ nestedPairOutsideKernel u v R = 0 := by
  funext index
  fin_cases index <;>
    simp [nestedPairOutsideGap, nestedPairOutsideKernel, Matrix.mulVec] <;>
    field_simp [hu, hv, hR] <;>
    ring

/-- The canonical null direction is nonzero, independently of the chart
parameters: its third coordinate is one. -/
theorem nestedPairOutsideKernel_ne_zero (u v R : ℝ) :
    nestedPairOutsideKernel u v R ≠ 0 := by
  intro hzero
  have hentry := congrFun hzero 2
  change (1 : ℝ) = 0 at hentry
  exact one_ne_zero hentry

/-- **THE NESTED DOUBLE EQUALITY LANDS ON THE OUTSIDE DOMINATOR FACE.**
The canonical outside gap has determinant zero identically.  Thus the only
branch not made strict by `nestedPair_weighted_mixedCost_lt_one` is not a new
interior residue: it lies on `det X_out = 0`. -/
theorem nestedPairOutsideGap_det_eq_zero (u v R : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (nestedPairOutsideGap u v R).det = 0 := by
  simp [nestedPairOutsideGap, Matrix.det_fin_three]
  field_simp
  ring

/-- The three outside pair minors on the nested double-equality chart are
strictly positive whenever the metric determinant and the scale `R` are
positive.  These are the exact three rational values obtained before the
outside triple determinant collapses to zero. -/
theorem nestedPair_doubleEquality_pairMinor_pos (u v R : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hR : 0 < R)
    (hdenom : 0 < 4 * R - u ^ 2 * v ^ 2) :
    0 < R ^ 2 / (u ^ 2 * v ^ 2 * (4 * R - u ^ 2 * v ^ 2))
      ∧ 0 < v ^ 2 / (u ^ 2 * (4 * R - u ^ 2 * v ^ 2))
      ∧ 0 < R ^ 2 * u ^ 2 / (v ^ 2 * (4 * R - u ^ 2 * v ^ 2)) := by
  have huSq : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hvSq : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hRSq : 0 < R ^ 2 := sq_pos_of_pos hR
  constructor
  · positivity
  constructor <;> positivity

/-- **THE CANONICAL OUTSIDE TRIPLE WEAKLY DOMINATES.**  Positivity of the
metric determinant makes the three diagonal entries and the three principal
pair minors nonnegative; the preceding determinant identity supplies the
seventh principal minor at zero.  This upgrades the double-equality chart from
a determinant statement to the positive-semidefinite conclusion used by the
disjoint-coexistence interface. -/
theorem nestedPairOutsideGap_posSemidef (u v R : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hR : 0 < R)
    (hdenom : 0 < 4 * R - u ^ 2 * v ^ 2) :
    (nestedPairOutsideGap u v R).PosSemidef := by
  have hpairs := nestedPair_doubleEquality_pairMinor_pos u v R hu hv hR hdenom
  refine posSemidef_three_of_principalMinors ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [nestedPairOutsideGap]
  · simp [nestedPairOutsideGap]
    positivity
  · simp [nestedPairOutsideGap]
    positivity
  · simp [nestedPairOutsideGap]
    positivity
  · change 0 ≤
      (2 * R / (u ^ 2 * (4 * R - u ^ 2 * v ^ 2)))
          * (2 * R ^ 2 / (v ^ 2 * (4 * R - u ^ 2 * v ^ 2)))
        - (R / (4 * R - u ^ 2 * v ^ 2)) ^ 2
    rw [show
      (2 * R / (u ^ 2 * (4 * R - u ^ 2 * v ^ 2)))
          * (2 * R ^ 2 / (v ^ 2 * (4 * R - u ^ 2 * v ^ 2)))
        - (R / (4 * R - u ^ 2 * v ^ 2)) ^ 2
        = R ^ 2 / (u ^ 2 * v ^ 2 * (4 * R - u ^ 2 * v ^ 2)) by
          field_simp [hu, hv, ne_of_gt hdenom]
          ring_nf
          rw [show -(R * u ^ 2 * v ^ 2 * 8) + R ^ 2 * 16 + u ^ 4 * v ^ 4
            = (4 * R - u ^ 2 * v ^ 2) ^ 2 by ring]
          field_simp [ne_of_gt hdenom]]
    exact hpairs.1.le
  · change 0 ≤
      (2 * R / (u ^ 2 * (4 * R - u ^ 2 * v ^ 2)))
          * (2 * (R * u ^ 2 + u ^ 2 * v ^ 2 + v ^ 2)
            / (4 * R - u ^ 2 * v ^ 2))
        - ((2 * R + v ^ 2) / (4 * R - u ^ 2 * v ^ 2)) ^ 2
    rw [show
      (2 * R / (u ^ 2 * (4 * R - u ^ 2 * v ^ 2)))
          * (2 * (R * u ^ 2 + u ^ 2 * v ^ 2 + v ^ 2)
            / (4 * R - u ^ 2 * v ^ 2))
        - ((2 * R + v ^ 2) / (4 * R - u ^ 2 * v ^ 2)) ^ 2
        = v ^ 2 / (u ^ 2 * (4 * R - u ^ 2 * v ^ 2)) by
          field_simp [hu, hv, ne_of_gt hdenom]
          ring_nf
          rw [show -(R * u ^ 2 * v ^ 2 * 8) + R ^ 2 * 16 + u ^ 4 * v ^ 4
            = (4 * R - u ^ 2 * v ^ 2) ^ 2 by ring]
          field_simp [ne_of_gt hdenom]]
    exact hpairs.2.1.le
  · change 0 ≤
      (2 * R ^ 2 / (v ^ 2 * (4 * R - u ^ 2 * v ^ 2)))
          * (2 * (R * u ^ 2 + u ^ 2 * v ^ 2 + v ^ 2)
            / (4 * R - u ^ 2 * v ^ 2))
        - (R * (u ^ 2 + 2) / (4 * R - u ^ 2 * v ^ 2)) ^ 2
    rw [show
      (2 * R ^ 2 / (v ^ 2 * (4 * R - u ^ 2 * v ^ 2)))
          * (2 * (R * u ^ 2 + u ^ 2 * v ^ 2 + v ^ 2)
            / (4 * R - u ^ 2 * v ^ 2))
        - (R * (u ^ 2 + 2) / (4 * R - u ^ 2 * v ^ 2)) ^ 2
        = R ^ 2 * u ^ 2 / (v ^ 2 * (4 * R - u ^ 2 * v ^ 2)) by
          field_simp [hu, hv, ne_of_gt hdenom]
          ring_nf
          rw [show -(u ^ 2 * R * v ^ 2 * 8) + u ^ 4 * v ^ 4 + R ^ 2 * 16
            = (4 * R - u ^ 2 * v ^ 2) ^ 2 by ring]
          field_simp [ne_of_gt hdenom]
          ring]
    exact hpairs.2.2.le
  · rw [nestedPairOutsideGap_det_eq_zero u v R hu hv]

end Gtz
