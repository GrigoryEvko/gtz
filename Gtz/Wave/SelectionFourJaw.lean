/-
# The four-atom jaw on the raw merge face

After two proportional raw atoms are merged, the rank-two tie shadow has
class pattern `(1,2,1)`.  In the canonical selection chart this is the
five-atom six-jaw with one paired-class contrast set to zero.  The remaining
doubled-class refusal and the two one-of-each refusals already force the axis
energy strictly below one half.

The strictness does not come from raw primitivity.  When the common moment
scale is nonzero, the non-strict six-jaw leaves an extra positive `k^2` term;
when it is zero, the doubled-class refusal and the positive class excess give
the strict denominator gap directly.
-/
import Gtz.Wave.SelectionSixJaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE FOUR-JAW AXIS-ENERGY BOUND.**  One doubled shadow class and two
singleton classes, with the four distinct-triple refusals, put the normalized
axis energy strictly below one half. -/
theorem fourJaw_axisEnergy_lt_half
    {a b g k dl r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hrzero : 0 ≤ r) (hrone : r ≤ 1)
    (hexcess : a ^ 2 + b ^ 2 + g ^ 2 + 1 = 4 * a ^ 2 * b ^ 2 * g ^ 2)
    (hbeta : stratumWDet a b k dl r ≤ 0)
    (hlineFirst : stratumLineDet a b g k ((1 - r) * dl) 0 ≤ 0)
    (hlineSecond : stratumLineDet a b g k (-r * dl) 0 ≤ 0) :
    k ^ 2 + (r * (1 - r) * dl ^ 2) / (2 * b ^ 2 + 1) < 1 / 2 := by
  have hden : (0 : ℝ) < 2 * b ^ 2 + 1 := by positivity
  rcases lt_trichotomy k 0 with hkneg | hkzero | hkpos
  · have hnegk : 0 < -k := neg_pos.mpr hkneg
    have hbetaNeg : stratumWDet a b (-k) (-dl) r ≤ 0 := by
      have hinvariant : stratumWDet a b (-k) (-dl) r
          = stratumWDet a b k dl r := by
        simp only [stratumWDet]
        ring
      rw [hinvariant]
      exact hbeta
    have hlineFirstNeg :
        stratumLineDet a b g (-k) ((1-r)*(-dl)) 0 ≤ 0 := by
      have hinvariant : stratumLineDet a b g (-k) ((1-r)*(-dl)) 0
          = stratumLineDet a b g k ((1-r)*dl) 0 := by
        simp only [stratumLineDet]
        ring
      rw [hinvariant]
      exact hlineFirst
    have hlineSecondNeg :
        stratumLineDet a b g (-k) (-r*(-dl)) 0 ≤ 0 := by
      have hinvariant : stratumLineDet a b g (-k) (-r*(-dl)) 0
          = stratumLineDet a b g k (-r*dl) 0 := by
        simp only [stratumLineDet]
        ring
      rw [hinvariant]
      exact hlineSecond
    have hmirrorNeg : stratumMirrorDet a g (-k) 0 0 ≤ 0 := by
      rw [stratumMirrorDet]
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
      have hinner : 0 < 8 * g ^ 2 * (-k) ^ 2 + (-k) ^ 2 + 1 := by positivity
      nlinarith [mul_pos ha2 hinner]
    have hclosed := stratum_sixJaw_selection_closed
      ha hb hg hnegk hrzero hrone (show 0 ≤ (0 : ℝ) by norm_num)
      (show (0 : ℝ) ≤ 1 by norm_num) hexcess hbetaNeg hmirrorNeg
      (by simpa using hlineFirstNeg) (by simpa using hlineFirstNeg)
      (by simpa using hlineSecondNeg) (by simpa using hlineSecondNeg)
    have hk2 : 0 < k ^ 2 := sq_pos_of_neg hkneg
    simp only [neg_sq, zero_mul, sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, zero_div, add_zero] at hclosed
    nlinarith
  · subst k
    have hbetaForm : stratumWDet a b 0 dl r
        = -a ^ 2 * (1 - 2 * r * (1-r) * dl ^ 2) := by
      rw [stratumWDet]
      ring
    rw [hbetaForm] at hbeta
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hvariance : 2 * r * (1-r) * dl ^ 2 ≤ 1 := by
      by_contra hnot
      push Not at hnot
      have hpositive : 0 < -a ^ 2 * (1 - 2 * r * (1-r) * dl ^ 2) :=
        mul_pos_of_neg_of_neg (neg_neg_of_pos ha2) (by linarith)
      linarith
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    norm_num
    rw [div_lt_iff₀ hden]
    nlinarith
  · have hmirror : stratumMirrorDet a g k 0 0 ≤ 0 := by
      rw [stratumMirrorDet]
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
      have hinner : 0 < 8 * g ^ 2 * k ^ 2 + k ^ 2 + 1 := by positivity
      nlinarith [mul_pos ha2 hinner]
    have hclosed := stratum_sixJaw_selection_closed
      ha hb hg hkpos hrzero hrone (show 0 ≤ (0 : ℝ) by norm_num)
      (show (0 : ℝ) ≤ 1 by norm_num) hexcess hbeta hmirror
      (by simpa using hlineFirst) (by simpa using hlineFirst)
      (by simpa using hlineSecond) (by simpa using hlineSecond)
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hkpos
    simp only [zero_mul, sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, zero_div, add_zero] at hclosed
    nlinarith

end Gtz
