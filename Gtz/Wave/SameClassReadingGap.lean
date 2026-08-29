/-
# The reading gap of a parallel class

Two atoms of one parallel class have equal downstairs leverage `1 + e`.
Their upstairs pair minor, with the class law `1/T = 2e + 1`, reads

```
  e * (s_i - s_j)^2 - 2 s_i s_j >= 2e + 1 .
```

One square, `(s_i + s_j)^2 >= 0`, turns this into a UNIVERSAL reading
gap: `(s_i - s_j)^2 >= 2`.  The within-class variance of a two-atom
class is then at least `2 t_i t_j / T`.  This is the variance producer
of the sigma window at the spike face: the pair family feeds the
co-minor family exactly the spread the window needs, and the two open
families interlock.
-/
import Gtz.Wave.RankTwoClassPairMultiplier

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE READING GAP.**  The same-class pair law forces the two readings
apart by at least the square root of two. -/
theorem sameClassPair_reading_gap_sq_ge_two
    {excess readFirst readSecond : ℝ} (hexcess : 0 < excess)
    (hpair : 2 * excess + 1
      ≤ excess * (readFirst - readSecond) ^ 2 - 2 * (readFirst * readSecond)) :
    2 ≤ (readFirst - readSecond) ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hcross : -((readFirst - readSecond) ^ 2) / 4 ≤ readFirst * readSecond := by
    nlinarith [sq_nonneg (readFirst + readSecond)]
  nlinarith [mul_pos hexcess (by linarith : (0:ℝ)
    < 2 - (readFirst - readSecond) ^ 2), hcross]

/-- **THE VARIANCE FLOOR OF A TWO-ATOM CLASS.**  The weighted within-class
variance is at least `2 t_i t_j / T`. -/
theorem sameClassPair_variance_floor
    {excess readFirst readSecond weightFirst weightSecond total : ℝ}
    (hexcess : 0 < excess)
    (hwfirst : 0 < weightFirst) (hwsecond : 0 < weightSecond)
    (htotal : weightFirst + weightSecond = total)
    (hpair : 2 * excess + 1
      ≤ excess * (readFirst - readSecond) ^ 2 - 2 * (readFirst * readSecond)) :
    2 * weightFirst * weightSecond / total
      ≤ weightFirst * readFirst ^ 2 + weightSecond * readSecond ^ 2
        - (weightFirst * readFirst + weightSecond * readSecond) ^ 2 / total := by
  have hgap := sameClassPair_reading_gap_sq_ge_two hexcess hpair
  have htotalPos : 0 < total := by linarith
  have hrhs : weightFirst * readFirst ^ 2 + weightSecond * readSecond ^ 2
      - (weightFirst * readFirst + weightSecond * readSecond) ^ 2 / total
      = weightFirst * weightSecond * (readFirst - readSecond) ^ 2 / total := by
    rw [eq_div_iff (ne_of_gt htotalPos), sub_mul,
      div_mul_cancel₀ _ (ne_of_gt htotalPos)]
    linear_combination (weightFirst * readFirst ^ 2
      + weightSecond * readSecond ^ 2) * htotal.symm
  have hprod : 0 < weightFirst * weightSecond := mul_pos hwfirst hwsecond
  rw [hrhs, div_le_div_iff₀ htotalPos htotalPos]
  nlinarith [mul_nonneg (mul_nonneg hprod.le
    (by linarith : (0:ℝ) ≤ (readFirst - readSecond) ^ 2 - 2)) htotalPos.le]

/-- **THE QUANTIFIED READING GAP.**  A pair-minor excess of `delta`
widens the reading gap to `2 + delta / (e + 1/2)`.  This transports the
strictness of the pair family into the sigma window with an explicit
rate. -/
theorem sameClassPair_reading_gap_sq_ge_of_excess
    {excess readFirst readSecond slack : ℝ} (hexcess : 0 < excess)
    (hpair : 2 * excess + 1 + slack
      ≤ excess * (readFirst - readSecond) ^ 2 - 2 * (readFirst * readSecond)) :
    2 + slack / (excess + 1 / 2) ≤ (readFirst - readSecond) ^ 2 := by
  have hpos : (0:ℝ) < excess + 1 / 2 := by linarith
  have hform : 2 + slack / (excess + 1 / 2)
      = (2 * excess + 1 + slack) / (excess + 1 / 2) := by
    field_simp
  rw [hform, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (readFirst + readSecond), hpair]

end Gtz
