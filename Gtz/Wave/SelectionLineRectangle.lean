/-
# The weighted rectangle of one-of-each refusal lines

In the `(alpha)(beta beta)(gamma gamma)` chart, the two beta deviations

```
  d1 = (1-r1) dl,   d2 = -r1 dl
```

have weighted mean zero, and similarly for the two gamma deviations.  Weight
the four one-of-each refusal lines by the product of the two internal class
splits.  Every linear and bilinear deviation term cancels.  What remains is
the sign of `3 k^2 - 1`.

This is the first global consequence of the four-line rectangle: every
feasible selection stratum satisfies `3 k^2 <= 1`.  In particular all factors
`1 - 3 k^2` used by the merge and tooth branches have the correct sign.
-/
import Gtz.Wave.SelectionMirrorReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE FOUR-LINE RECTANGLE CAPS THE AMPLITUDE.** -/
theorem stratum_lineRectangle_three_mul_k_sq_le_one
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (h11 : stratumLineDet a b g k ((1-r1)*dl) ((1-r3)*et) ≤ 0)
    (h12 : stratumLineDet a b g k ((1-r1)*dl) (-r3*et) ≤ 0)
    (h21 : stratumLineDet a b g k (-r1*dl) ((1-r3)*et) ≤ 0)
    (h22 : stratumLineDet a b g k (-r1*dl) (-r3*et) ≤ 0) :
    3 * k^2 ≤ 1 := by
  rw [stratumLineDet_symmetric_of_excessLaw hexcess] at h11 h12 h21 h22
  have hr1compl : 0 ≤ 1 - r1 := sub_nonneg.mpr hr1one
  have hr3compl : 0 ≤ 1 - r3 := sub_nonneg.mpr hr3one
  have hweight11 : 0 ≤ r1 * r3 := mul_nonneg hr1zero hr3zero
  have hweight12 : 0 ≤ r1 * (1-r3) := mul_nonneg hr1zero hr3compl
  have hweight21 : 0 ≤ (1-r1) * r3 := mul_nonneg hr1compl hr3zero
  have hweight22 : 0 ≤ (1-r1) * (1-r3) := mul_nonneg hr1compl hr3compl
  have hw11 := mul_nonpos_of_nonneg_of_nonpos hweight11 h11
  have hw12 := mul_nonpos_of_nonneg_of_nonpos hweight12 h12
  have hw21 := mul_nonpos_of_nonneg_of_nonpos hweight21 h21
  have hw22 := mul_nonpos_of_nonneg_of_nonpos hweight22 h22
  have hsum :
      r1*r3 * (4*a^2*b*g*(b*g*(3*k^2-1)
          - 2*k*(g*((1-r1)*dl) + b*((1-r3)*et))
          + ((1-r1)*dl)*((1-r3)*et)))
        + r1*(1-r3) * (4*a^2*b*g*(b*g*(3*k^2-1)
          - 2*k*(g*((1-r1)*dl) + b*(-r3*et))
          + ((1-r1)*dl)*(-r3*et)))
        + (1-r1)*r3 * (4*a^2*b*g*(b*g*(3*k^2-1)
          - 2*k*(g*(-r1*dl) + b*((1-r3)*et))
          + (-r1*dl)*((1-r3)*et)))
        + (1-r1)*(1-r3) * (4*a^2*b*g*(b*g*(3*k^2-1)
          - 2*k*(g*(-r1*dl) + b*(-r3*et))
          + (-r1*dl)*(-r3*et))) ≤ 0 := by
    nlinarith
  have hcollapse :
      r1*r3 * (4*a^2*b*g*(b*g*(3*k^2-1)
          - 2*k*(g*((1-r1)*dl) + b*((1-r3)*et))
          + ((1-r1)*dl)*((1-r3)*et)))
        + r1*(1-r3) * (4*a^2*b*g*(b*g*(3*k^2-1)
          - 2*k*(g*((1-r1)*dl) + b*(-r3*et))
          + ((1-r1)*dl)*(-r3*et)))
        + (1-r1)*r3 * (4*a^2*b*g*(b*g*(3*k^2-1)
          - 2*k*(g*(-r1*dl) + b*((1-r3)*et))
          + (-r1*dl)*((1-r3)*et)))
        + (1-r1)*(1-r3) * (4*a^2*b*g*(b*g*(3*k^2-1)
          - 2*k*(g*(-r1*dl) + b*(-r3*et))
          + (-r1*dl)*(-r3*et)))
      = 4*a^2*b^2*g^2*(3*k^2-1) := by ring
  rw [hcollapse] at hsum
  have hprefactor : 0 < 4*a^2*b^2*g^2 := by positivity
  nlinarith

/-- **THE UNWEIGHTED RECTANGLE IS A MOMENT-PRODUCT CAP.**  Summing the
four line refusals without split weights retains exactly the two unweighted
deviation sums `mb=(2r1-1)dl` and `mg=(2r3-1)et`. -/
theorem stratum_lineRectangle_momentProduct_cap
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (h11 : stratumLineDet a b g k ((1-r1)*dl) ((1-r3)*et) ≤ 0)
    (h12 : stratumLineDet a b g k ((1-r1)*dl) (-r3*et) ≤ 0)
    (h21 : stratumLineDet a b g k (-r1*dl) ((1-r3)*et) ≤ 0)
    (h22 : stratumLineDet a b g k (-r1*dl) (-r3*et) ≤ 0) :
    ((2*r1-1)*dl) * ((2*r3-1)*et)
        + 4*k*g*((2*r1-1)*dl) + 4*k*b*((2*r3-1)*et)
      ≤ 4*b*g*(1-3*k^2) := by
  rw [stratumLineDet_symmetric_of_excessLaw hexcess] at h11 h12 h21 h22
  have hsum :
      4*a^2*b*g*(
        ((2*r1-1)*dl) * ((2*r3-1)*et)
          + 4*k*g*((2*r1-1)*dl) + 4*k*b*((2*r3-1)*et)
          - 4*b*g*(1-3*k^2)) ≤ 0 := by
    nlinarith [h11, h12, h21, h22]
  have hprefactor : 0 < 4*a^2*b*g := by positivity
  nlinarith

/-- **A GAMMA-WEIGHTED LINE PAIR FLOORS ONE BETA DEVIATION.** -/
theorem stratum_linePair_beta_floor
    {a b g k d et r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hfirst : stratumLineDet a b g k d ((1-r3)*et) ≤ 0)
    (hsecond : stratumLineDet a b g k d (-r3*et) ≤ 0) :
    -(b*(1-3*k^2)) ≤ 2*k*d := by
  rw [stratumLineDet_symmetric_of_excessLaw hexcess] at hfirst hsecond
  have hr3compl : 0 ≤ 1-r3 := sub_nonneg.mpr hr3one
  have hwfirst := mul_nonpos_of_nonneg_of_nonpos hr3zero hfirst
  have hwsecond := mul_nonpos_of_nonneg_of_nonpos hr3compl hsecond
  have hsum : 4*a^2*b*g * (b*g*(3*k^2-1) - 2*k*g*d) ≤ 0 := by
    nlinarith
  have hprefactor : 0 < 4*a^2*b*g^2 := by positivity
  nlinarith

/-- **A BETA-WEIGHTED LINE PAIR FLOORS ONE GAMMA DEVIATION.** -/
theorem stratum_linePair_gamma_floor
    {a b g k de dl r1 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hfirst : stratumLineDet a b g k ((1-r1)*dl) de ≤ 0)
    (hsecond : stratumLineDet a b g k (-r1*dl) de ≤ 0) :
    -(g*(1-3*k^2)) ≤ 2*k*de := by
  rw [stratumLineDet_symmetric_of_excessLaw hexcess] at hfirst hsecond
  have hr1compl : 0 ≤ 1-r1 := sub_nonneg.mpr hr1one
  have hwfirst := mul_nonpos_of_nonneg_of_nonpos hr1zero hfirst
  have hwsecond := mul_nonpos_of_nonneg_of_nonpos hr1compl hsecond
  have hsum : 4*a^2*b*g * (b*g*(3*k^2-1) - 2*k*b*de) ≤ 0 := by
    nlinarith
  have hprefactor : 0 < 4*a^2*b^2*g := by positivity
  nlinarith

/-- **THE MERGE BRANCH DIRECTLY FROM W AND A LINE REFUSAL.**  After ordering
the beta contrast so `dl <= 0`, the W variance law supplies the product
equation of `stratum_merge_branch_bound`; the one-of-each refusal at the
merged gamma reading supplies its floor. -/
theorem stratum_merge_branch_bound_of_lineRefusal
    {a b g k dl r1 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hr1one : r1 ≤ 1) (hdl : dl ≤ 0)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hweak : stratumWDet a b k dl r1 = 0)
    (hrefusal : stratumLineDet a b g k ((1-r1)*dl) 0 ≤ 0) :
    3*k^2 + (k^2*(1+8*b^2)
        - 4*b*k*(((1-r1)*dl) + (-r1*dl)) + 1)/(2*b^2+1) ≤ 1 := by
  let d1 := (1-r1)*dl
  let d2 := -r1*dl
  have hd1 : d1 ≤ 0 := by
    dsimp only [d1]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1one) hdl
  have hfloor : -(b*(1-3*k^2)) ≤ 2*k*d1 := by
    exact stratum_linePair_beta_floor ha hb hg (show 0 ≤ (0:ℝ) by norm_num)
      (show (0:ℝ) ≤ 1 by norm_num) hexcess
      (by simpa [d1] using hrefusal) (by simpa [d1] using hrefusal)
  have hvariance := stratum_variance_law (ne_of_gt ha) hweak
  have hproduct : 2*(d1*d2)
      = -(k^2*(1+8*b^2) - 4*b*k*(d1+d2) + 1) := by
    dsimp only [d1, d2]
    nlinarith [hvariance]
  exact stratum_merge_branch_bound hb hk hd1 hfloor hproduct

end Gtz
