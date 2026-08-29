/-
# The first finite-class correction at the deflation boundary

`FiniteDeflationZeroClassBoundary` proves that the limiting rho floor exceeds
the mixed-triple cap.  In the symmetric active chamber, write the second class
total as `delta^2`.  Direct expansion of the exact finite thresholds gives the
coefficient of `delta` as a product of positive geometric factors and

```
  4 A^2 e - A^2 - 4 A e - 2 A + 4,
```

where `A` is the surviving class total and `e = 1-t` is the surviving weight.
The apparently indefinite polynomial is exactly

```
  1 + 3 (A-1)^2 + 4 A (1-A) (1-e).
```

Thus the first finite-class correction strengthens the zero-class moat; it
cannot fund an escape.  This module lands that sign calculation.  The full
collar still needs the asymmetric and higher-order remainder.
-/
import Gtz.Wave.FiniteDeflationZeroClassBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

noncomputable def zeroClassSymmetricCorrectionNumerator
    (classTotal survivingWeight : ℝ) : ℝ :=
  4 * classTotal ^ 2 * survivingWeight - classTotal ^ 2
    - 4 * classTotal * survivingWeight - 2 * classTotal + 4

theorem zeroClassSymmetricCorrectionNumerator_eq_sum
    (classTotal survivingWeight : ℝ) :
    zeroClassSymmetricCorrectionNumerator classTotal survivingWeight
      = 1 + 3 * (classTotal - 1) ^ 2
        + 4 * classTotal * (1 - classTotal) * (1 - survivingWeight) := by
  rw [zeroClassSymmetricCorrectionNumerator]
  ring

theorem one_le_zeroClassSymmetricCorrectionNumerator
    {classTotal survivingWeight : ℝ}
    (hclassNonneg : 0 ≤ classTotal) (hclassLe : classTotal ≤ 1)
    (hweightLe : survivingWeight ≤ 1) :
    1 ≤ zeroClassSymmetricCorrectionNumerator classTotal survivingWeight := by
  rw [zeroClassSymmetricCorrectionNumerator_eq_sum]
  have hsquare : 0 ≤ (classTotal - 1) ^ 2 := sq_nonneg _
  have hproduct : 0 ≤ 4 * classTotal * (1 - classTotal)
      * (1 - survivingWeight) := by positivity
  nlinarith

theorem zeroClassSymmetricCorrectionNumerator_pos
    {classTotal survivingWeight : ℝ}
    (hclassNonneg : 0 ≤ classTotal) (hclassLe : classTotal ≤ 1)
    (hweightLe : survivingWeight ≤ 1) :
    0 < zeroClassSymmetricCorrectionNumerator classTotal survivingWeight := by
  linarith [one_le_zeroClassSymmetricCorrectionNumerator
    hclassNonneg hclassLe hweightLe]

/-- The exact first `sqrt(B)` coefficient of the selected rho-minus-cap gap in
the symmetric collar chamber.  `planeEnergy` is the squared horizontal
component of the inserted direction. -/
noncomputable def zeroClassSymmetricFirstCorrection
    (classTotal survivingWeight planeEnergy : ℝ) : ℝ :=
  (Real.sqrt ((2 - classTotal) / (1 - classTotal))
      * Real.sqrt (planeEnergy * (1 - planeEnergy))
      * zeroClassSymmetricCorrectionNumerator classTotal survivingWeight) /
    (2 * (1 - classTotal) * (1 - planeEnergy) ^ 2
      * (1 - classTotal * survivingWeight))

theorem zeroClassSymmetricFirstCorrection_pos
    {classTotal survivingWeight planeEnergy : ℝ}
    (hclassPos : 0 < classTotal) (hclassLt : classTotal < 1)
    (_hweightNonneg : 0 ≤ survivingWeight) (hweightLe : survivingWeight ≤ 1)
    (hplanePos : 0 < planeEnergy) (hplaneLt : planeEnergy < 1) :
    0 < zeroClassSymmetricFirstCorrection
      classTotal survivingWeight planeEnergy := by
  have hclassSlack : 0 < 1 - classTotal := by linarith
  have htwoSlack : 0 < 2 - classTotal := by linarith
  have hratio : 0 < (2 - classTotal) / (1 - classTotal) :=
    div_pos htwoSlack hclassSlack
  have hsqrtRatio : 0 < Real.sqrt ((2 - classTotal) / (1 - classTotal)) :=
    Real.sqrt_pos.2 hratio
  have hplaneSlack : 0 < 1 - planeEnergy := by linarith
  have hplaneProduct : 0 < planeEnergy * (1 - planeEnergy) :=
    mul_pos hplanePos hplaneSlack
  have hsqrtPlane : 0 < Real.sqrt (planeEnergy * (1 - planeEnergy)) :=
    Real.sqrt_pos.2 hplaneProduct
  have hnumerator : 0 < zeroClassSymmetricCorrectionNumerator
      classTotal survivingWeight :=
    zeroClassSymmetricCorrectionNumerator_pos hclassPos.le hclassLt.le hweightLe
  have hclassWeightLe : classTotal * survivingWeight ≤ classTotal :=
    by simpa using mul_le_mul_of_nonneg_left hweightLe hclassPos.le
  have hmetricSlack : 0 < 1 - classTotal * survivingWeight := by linarith
  have hplaneSq : 0 < (1 - planeEnergy) ^ 2 := sq_pos_of_pos hplaneSlack
  have hdenominator : 0 < 2 * (1 - classTotal) * (1 - planeEnergy) ^ 2
      * (1 - classTotal * survivingWeight) := by positivity
  rw [zeroClassSymmetricFirstCorrection]
  exact div_pos (mul_pos (mul_pos hsqrtRatio hsqrtPlane) hnumerator) hdenominator

end Gtz
