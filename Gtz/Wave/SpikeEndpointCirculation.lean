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

end Gtz
