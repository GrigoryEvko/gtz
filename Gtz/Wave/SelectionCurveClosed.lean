/-
# The binding curve of the selection stratum is closed

Along the binding curve of the shifted chart — the mirror refusal tight
and the extreme line cap tight, so `v4 = b g (k^2+1) / u1` and
`v3 = -(k^2+1) / (2 v4)` — the certificate form has the exact
factorization

```
  F - 1 = (2bg-1)(2bg+1) (u1 - 2bk) (2k u1 - b(k^2+1))
            / ( b u1 (2b^2+1)(2g^2+1) ) .
```

The excess law forces `2bg > 1`.  On the feasible interval
`2kb <= u1 <= b(k^2+1)/(2k)` — the left end is the sign of the beta
deviation, the right end is the gamma straddle — exactly one factor is
nonpositive.  So `F <= 1` along the whole curve, with equality exactly
at the two endpoints, and the endpoints are the two split collapses.
-/
import Gtz.Wave.SelectionShiftedChart

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The certificate form along the binding curve, as a function of the
shifted extreme deviation `u1`. -/
noncomputable def stratumCurveForm (b g k u1 : ℝ) : ℝ :=
  3*k^2
    + 2 * (((k^2+1)/2 + 2*k*b*(u1 - (k^2+1)/2/u1) - 4*k^2*b^2)
        / (2*b^2+1))
    + 2 * ((2*k*g*(b*g*(k^2+1)/u1 - u1/(2*b*g)) - 4*k^2*g^2 + (k^2+1)/2)
        / (2*g^2+1))

/-- **THE CURVE FACTORIZATION.** -/
theorem stratumCurveForm_sub_one_factor {b g k u1 : ℝ}
    (hb : b ≠ 0) (hg : g ≠ 0) (hu : u1 ≠ 0) :
    stratumCurveForm b g k u1 - 1
      = (2*b*g - 1) * (2*b*g + 1) * (u1 - 2*b*k) * (2*k*u1 - b*(k^2+1))
        / (b * u1 * (2*b^2+1) * (2*g^2+1)) := by
  rw [stratumCurveForm]
  have hb2 : (2*b^2+1 : ℝ) ≠ 0 := by positivity
  have hg2 : (2*g^2+1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **THE CURVE IS CLOSED.**  On the feasible interval the certificate
form stays below one. -/
theorem stratumCurveForm_le_one {b g k u1 : ℝ}
    (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hbg : 1 < 2*b*g)
    (hlow : 2*k*b ≤ u1) (hhigh : 2*k*u1 ≤ b*(k^2+1)) :
    stratumCurveForm b g k u1 ≤ 1 := by
  have hu : u1 ≠ 0 := by
    have : (0:ℝ) < u1 := lt_of_lt_of_le (by positivity) hlow
    exact ne_of_gt this
  have hupos : (0:ℝ) < u1 := lt_of_lt_of_le (by positivity) hlow
  have hfac := stratumCurveForm_sub_one_factor (k := k)
    (ne_of_gt hb) (ne_of_gt hg) hu
  have hnum : (2*b*g - 1) * (2*b*g + 1) * (u1 - 2*b*k)
      * (2*k*u1 - b*(k^2+1)) ≤ 0 := by
    have h1 : (0:ℝ) ≤ 2*b*g - 1 := by linarith
    have h2 : (0:ℝ) < 2*b*g + 1 := by positivity
    have h3 : (0:ℝ) ≤ u1 - 2*b*k := by linarith
    have h4 : 2*k*u1 - b*(k^2+1) ≤ 0 := by linarith
    have h123 : (0:ℝ) ≤ (2*b*g - 1) * (2*b*g + 1) * (u1 - 2*b*k) :=
      mul_nonneg (mul_nonneg h1 h2.le) h3
    exact mul_nonpos_of_nonneg_of_nonpos h123 h4
  have hden : (0:ℝ) < b * u1 * (2*b^2+1) * (2*g^2+1) := by positivity
  have hquot : (2*b*g - 1) * (2*b*g + 1) * (u1 - 2*b*k)
      * (2*k*u1 - b*(k^2+1)) / (b * u1 * (2*b^2+1) * (2*g^2+1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hden.le
  linarith [hfac, hquot]

end Gtz
