/-
# Semantic factor weld for the symmetric finite-deflation endpoint

The endpoint residual has the form `base + coefficient * sqrt radicand`.
After substituting `A=x/2`, `B=x*ratio/20`, its rational pieces have compact
numerators `symmetricLargeEndpointBasePolynomial` and
`symmetricLargeEndpointCoefficientPolynomial`.  Clearing the common positive
denominator from `coefficient^2 * radicand - base^2` leaves exactly the
already-certified power-basis core, up to the positive constant
`6553600000000`.
-/
import Gtz.Wave.FiniteDeflationSymmetricWeld

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

/-- The common collar denominator after `A=x/2`, `B=x*ratio/20`. -/
noncomputable def symmetricLargeEndpointDelta (x ratio : ℝ) : ℝ :=
  3 * ratio * x ^ 2 - 8 * ratio * x - 80 * x + 160

/-- The base numerator after removing the common factor `e*(e-1)`. -/
noncomputable def symmetricLargeEndpointBasePolynomial
    (x ratio e : ℝ) : ℝ :=
  (3 : ℝ) * x ^ 8 * ratio ^ 4 * e ^ 3
      - (6 : ℝ) * x ^ 8 * ratio ^ 4 * e ^ 2
      - (20 : ℝ) * x ^ 7 * ratio ^ 4 * e ^ 3
      + (22 : ℝ) * x ^ 7 * ratio ^ 4 * e ^ 2
      + (14 : ℝ) * x ^ 7 * ratio ^ 4 * e
      - (380 : ℝ) * x ^ 7 * ratio ^ 3 * e ^ 3
      + (520 : ℝ) * x ^ 7 * ratio ^ 3 * e ^ 2
      + (60 : ℝ) * x ^ 7 * ratio ^ 3 * e
      + (32 : ℝ) * x ^ 6 * ratio ^ 4 * e ^ 3
      + (32 : ℝ) * x ^ 6 * ratio ^ 4 * e ^ 2
      - (84 : ℝ) * x ^ 6 * ratio ^ 4 * e
      - (8 : ℝ) * x ^ 6 * ratio ^ 4
      + (2240 : ℝ) * x ^ 6 * ratio ^ 3 * e ^ 3
      - (1200 : ℝ) * x ^ 6 * ratio ^ 3 * e ^ 2
      - (1320 : ℝ) * x ^ 6 * ratio ^ 3 * e
      - (80 : ℝ) * x ^ 6 * ratio ^ 3
      + (12800 : ℝ) * x ^ 6 * ratio ^ 2 * e ^ 3
      - (10800 : ℝ) * x ^ 6 * ratio ^ 2 * e ^ 2
      - (6800 : ℝ) * x ^ 6 * ratio ^ 2 * e
      - (128 : ℝ) * x ^ 5 * ratio ^ 4 * e ^ 2
      + (80 : ℝ) * x ^ 5 * ratio ^ 4 * e
      + (64 : ℝ) * x ^ 5 * ratio ^ 4
      - (3200 : ℝ) * x ^ 5 * ratio ^ 3 * e ^ 3
      - (5440 : ℝ) * x ^ 5 * ratio ^ 3 * e ^ 2
      + (5600 : ℝ) * x ^ 5 * ratio ^ 3 * e
      + (880 : ℝ) * x ^ 5 * ratio ^ 3
      - (64000 : ℝ) * x ^ 5 * ratio ^ 2 * e ^ 3
      - (3200 : ℝ) * x ^ 5 * ratio ^ 2 * e ^ 2
      + (38400 : ℝ) * x ^ 5 * ratio ^ 2 * e
      + (9600 : ℝ) * x ^ 5 * ratio ^ 2
      - (128000 : ℝ) * x ^ 5 * ratio * e ^ 3
      - (64000 : ℝ) * x ^ 5 * ratio * e ^ 2
      + (248000 : ℝ) * x ^ 5 * ratio * e
      + (128 : ℝ) * x ^ 4 * ratio ^ 4 * e
      - (128 : ℝ) * x ^ 4 * ratio ^ 4
      + (12800 : ℝ) * x ^ 4 * ratio ^ 3 * e ^ 2
      - (1920 : ℝ) * x ^ 4 * ratio ^ 3 * e
      - (4160 : ℝ) * x ^ 4 * ratio ^ 3
      + (76800 : ℝ) * x ^ 4 * ratio ^ 2 * e ^ 3
      + (204800 : ℝ) * x ^ 4 * ratio ^ 2 * e ^ 2
      - (38400 : ℝ) * x ^ 4 * ratio ^ 2 * e
      - (38400 : ℝ) * x ^ 4 * ratio ^ 2
      + (512000 : ℝ) * x ^ 4 * ratio * e ^ 3
      + (896000 : ℝ) * x ^ 4 * ratio * e ^ 2
      - (416000 : ℝ) * x ^ 4 * ratio * e
      - (368000 : ℝ) * x ^ 4 * ratio
      + (2560000 : ℝ) * x ^ 4 * e ^ 2
      - (2880000 : ℝ) * x ^ 4 * e
      - (12800 : ℝ) * x ^ 3 * ratio ^ 3 * e
      + (7680 : ℝ) * x ^ 3 * ratio ^ 3
      - (307200 : ℝ) * x ^ 3 * ratio ^ 2 * e ^ 2
      - (153600 : ℝ) * x ^ 3 * ratio ^ 2 * e
      + (12800 : ℝ) * x ^ 3 * ratio ^ 2
      - (512000 : ℝ) * x ^ 3 * ratio * e ^ 3
      - (2560000 : ℝ) * x ^ 3 * ratio * e ^ 2
      - (2432000 : ℝ) * x ^ 3 * ratio * e
      + (960000 : ℝ) * x ^ 3 * ratio
      - (10240000 : ℝ) * x ^ 3 * e ^ 2
      + (1280000 : ℝ) * x ^ 3 * e
      + (4480000 : ℝ) * x ^ 3
      + (307200 : ℝ) * x ^ 2 * ratio ^ 2 * e
      + (2048000 : ℝ) * x ^ 2 * ratio * e ^ 2
      + (5120000 : ℝ) * x ^ 2 * ratio * e
      + (2048000 : ℝ) * x ^ 2 * ratio
      + (10240000 : ℝ) * x ^ 2 * e ^ 2
      + (30720000 : ℝ) * x ^ 2 * e
      - (10240000 : ℝ) * x ^ 2
      - (2048000 : ℝ) * x * ratio * e
      - (4096000 : ℝ) * x * ratio
      - (40960000 : ℝ) * x * e
      - (20480000 : ℝ) * x
      + (40960000 : ℝ)

/-- The radical-coefficient numerator after removing
`-2*e*(e-1)*(ratio*x-20)`. -/
noncomputable def symmetricLargeEndpointCoefficientPolynomial
    (x ratio e : ℝ) : ℝ :=
  (3 : ℝ) * x ^ 4 * ratio ^ 2 * e ^ 2
      - (1 : ℝ) * x ^ 4 * ratio ^ 2 * e
      - (8 : ℝ) * x ^ 3 * ratio ^ 2 * e ^ 2
      - (2 : ℝ) * x ^ 3 * ratio ^ 2 * e
      + (1 : ℝ) * x ^ 3 * ratio ^ 2
      - (80 : ℝ) * x ^ 3 * ratio * e ^ 2
      - (20 : ℝ) * x ^ 3 * ratio * e
      + (10 : ℝ) * x ^ 3 * ratio
      + (16 : ℝ) * x ^ 2 * ratio ^ 2 * e
      - (4 : ℝ) * x ^ 2 * ratio ^ 2
      + (160 : ℝ) * x ^ 2 * ratio * e ^ 2
      + (160 : ℝ) * x ^ 2 * ratio * e
      + (40 : ℝ) * x ^ 2 * ratio
      + (1600 : ℝ) * x ^ 2 * e
      - (400 : ℝ) * x ^ 2
      - (320 : ℝ) * x * ratio * e
      - (160 : ℝ) * x * ratio
      - (3200 : ℝ) * x * e
      - (1600 : ℝ) * x
      + (6400 : ℝ)

/-- The simplified rational base at the symmetric endpoint. -/
noncomputable def symmetricLargeEndpointBase (x ratio e : ℝ) : ℝ :=
  e * (e - 1) * symmetricLargeEndpointBasePolynomial x ratio e /
    (20 * ratio * x * (e*x-2)^2 * symmetricLargeEndpointDelta x ratio ^ 2)

/-- The positive-radical coefficient at the symmetric endpoint. -/
noncomputable def symmetricLargeEndpointCoefficient (x ratio e : ℝ) : ℝ :=
  (-2) * e * (e - 1) * (ratio*x-20) *
    symmetricLargeEndpointCoefficientPolynomial x ratio e /
    (5 * ratio * x * (e*x-2) * symmetricLargeEndpointDelta x ratio)

/-- The radicand at the symmetric endpoint. -/
noncomputable def symmetricLargeEndpointRadicand (x ratio : ℝ) : ℝ :=
  5 * (4-x) / symmetricLargeEndpointDelta x ratio

/-- **The semantic polynomial weld.**  This is the denominator-cleared
squared residual `coefficient^2 * radicand - base^2`, with the common
`e^2*(e-1)^2` factor removed. -/
theorem symmetricLargeEndpointClearedResidual_eq_core
    (x ratio e : ℝ) :
    320 * (4-x) * (e*x-2)^2 * symmetricLargeEndpointDelta x ratio *
          (ratio*x-20)^2 *
          symmetricLargeEndpointCoefficientPolynomial x ratio e ^ 2
        - symmetricLargeEndpointBasePolynomial x ratio e ^ 2
      = 6553600000000 * symmetricLargeEndpointCore x ratio e := by
  norm_num [symmetricLargeEndpointOuter0, symmetricLargeEndpointOuter1, symmetricLargeEndpointOuter2, symmetricLargeEndpointOuter3, symmetricLargeEndpointOuter4, symmetricLargeEndpointOuter5, symmetricLargeEndpointOuter6, symmetricLargeEndpointCore,
    symmetricLargeEndpointDelta,
    symmetricLargeEndpointBasePolynomial,
    symmetricLargeEndpointCoefficientPolynomial]
  ring

/-- The actual squared residual before clearing denominators. -/
noncomputable def symmetricLargeEndpointSquaredResidual
    (x ratio e : ℝ) : ℝ :=
  symmetricLargeEndpointCoefficient x ratio e ^ 2 *
      symmetricLargeEndpointRadicand x ratio
    - symmetricLargeEndpointBase x ratio e ^ 2

/-- The common denominator stays uniformly positive on the normalized cube. -/
theorem symmetricLargeEndpointDelta_pos
    {x ratio : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1) :
    0 < symmetricLargeEndpointDelta x ratio := by
  have hratioCompl : 0 <= 1-ratio := by linarith
  have hproductLe : ratio*x <= x := by
    nlinarith [mul_nonneg hratioCompl hxZero]
  have hpositiveTerm : 0 <= ratio*x^2 :=
    mul_nonneg hratioZero (sq_nonneg x)
  rw [symmetricLargeEndpointDelta]
  nlinarith

/-- On the normalized cube the other nonconstant denominator factor is
strictly negative, hence nonzero. -/
theorem symmetricLargeEndpointWeightFactor_neg
    {x e : ℝ} (hxZero : 0 <= x) (hxOne : x <= 1)
    (heZero : 0 <= e) (heOne : e <= 1) :
    e*x-2 < 0 := by
  have heCompl : 0 <= 1-e := by linarith
  have hproductLe : e*x <= x := by
    nlinarith [mul_nonneg heCompl hxZero]
  nlinarith

/-- Clearing only the manifest nonzero denominator factors turns the actual
squared residual into the certified core. -/
theorem symmetricLargeEndpointSquaredResidual_cleared
    {x ratio e : ℝ}
    (hx : x ≠ 0) (hratio : ratio ≠ 0)
    (hweight : e*x-2 ≠ 0)
    (hdelta : symmetricLargeEndpointDelta x ratio ≠ 0) :
    x^2 * ratio^2 * (e*x-2)^4 *
          symmetricLargeEndpointDelta x ratio ^ 4 *
          symmetricLargeEndpointSquaredResidual x ratio e
      = 16384000000 * e^2 * (e-1)^2 *
          symmetricLargeEndpointCore x ratio e := by
  have hweightComm : x*e-2 ≠ 0 := by
    simpa [mul_comm] using hweight
  have hratioX : ratio*x ≠ 0 := mul_ne_zero hratio hx
  calc
    _ = (e^2 * (e-1)^2 / 400) *
        (320 * (4-x) * (e*x-2)^2 *
            symmetricLargeEndpointDelta x ratio * (ratio*x-20)^2 *
            symmetricLargeEndpointCoefficientPolynomial x ratio e ^ 2
          - symmetricLargeEndpointBasePolynomial x ratio e ^ 2) := by
      rw [symmetricLargeEndpointSquaredResidual,
        symmetricLargeEndpointCoefficient,
        symmetricLargeEndpointRadicand,
        symmetricLargeEndpointBase]
      field_simp [hx, hratio, hratioX, hweight, hweightComm, hdelta]
      ring
    _ = 16384000000 * e^2 * (e-1)^2 *
          symmetricLargeEndpointCore x ratio e := by
      rw [symmetricLargeEndpointClearedResidual_eq_core]
      ring

/-- **Strict semantic residual on the symmetric collar.**  The squared
radical alternative in `base_add_mul_sqrt_pos_iff` holds throughout the
strict normalized cube. -/
theorem symmetricLargeEndpointSquaredResidual_pos
    {x ratio e : ℝ}
    (hxZero : 0 < x) (hxOne : x <= 1)
    (hratioZero : 0 < ratio) (hratioOne : ratio <= 1)
    (heZero : 0 < e) (heOne : e < 1) :
    0 < symmetricLargeEndpointSquaredResidual x ratio e := by
  have hxNonneg : 0 <= x := hxZero.le
  have hratioNonneg : 0 <= ratio := hratioZero.le
  have heNonneg : 0 <= e := heZero.le
  have heLe : e <= 1 := heOne.le
  have hdeltaPos := symmetricLargeEndpointDelta_pos
    hxNonneg hxOne hratioNonneg hratioOne
  have hweightNeg := symmetricLargeEndpointWeightFactor_neg
    hxNonneg hxOne heNonneg heLe
  have hcore := symmetricLargeEndpointCore_pos
    hxNonneg hxOne hratioNonneg hratioOne heNonneg heLe
  have hcleared := symmetricLargeEndpointSquaredResidual_cleared
    (ne_of_gt hxZero) (ne_of_gt hratioZero)
    (ne_of_lt hweightNeg) (ne_of_gt hdeltaPos)
  have hmultiplier :
      0 < x^2 * ratio^2 * (e*x-2)^4 *
        symmetricLargeEndpointDelta x ratio ^ 4 := by
    have hxSq : 0 < x^2 := sq_pos_of_pos hxZero
    have hratioSq : 0 < ratio^2 := sq_pos_of_pos hratioZero
    have hweightFourth : 0 < (e*x-2)^4 := by
      have hsq : 0 < ((e*x-2)^2)^2 :=
        sq_pos_of_ne_zero (pow_ne_zero 2 (ne_of_lt hweightNeg))
      convert hsq using 1 <;> ring
    have hdeltaFourth :
        0 < symmetricLargeEndpointDelta x ratio ^ 4 :=
      pow_pos hdeltaPos 4
    exact mul_pos (mul_pos (mul_pos hxSq hratioSq) hweightFourth)
      hdeltaFourth
  have hright :
      0 < 16384000000 * e^2 * (e-1)^2 *
        symmetricLargeEndpointCore x ratio e := by
    have heSub : e-1 ≠ 0 := by linarith
    positivity
  have hproduct :
      0 < (x^2 * ratio^2 * (e*x-2)^4 *
        symmetricLargeEndpointDelta x ratio ^ 4) *
          symmetricLargeEndpointSquaredResidual x ratio e := by
    rw [hcleared]
    exact hright
  rcases (mul_pos_iff.mp hproduct) with hboth | hboth
  · exact hboth.2
  · exact False.elim (not_lt_of_ge hmultiplier.le hboth.1)

end Gtz
