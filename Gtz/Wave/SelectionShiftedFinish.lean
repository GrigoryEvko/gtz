/-
# Finishing the shifted selection stratum

Let `c=(1+k^2)/2`.  On the shifted chart the beta roots have product `-c`.
Write the positive root as `x`; the other is `-c/x`, and their weighted mean
is `2kb`.  Hence `2kb <= x`.  The four line product caps bound both gamma
roots by

```
  M = b g (1+k^2) / x,
```

so their positive mean `2kg` gives `2kx <= b(1+k^2)`.

The mirror product floor and `(M-v1)(M-v2)>=0` give the sharp gamma variance
cap.  Adding it to the exact beta variance leaves one factorization:

```
  F - 1 =
    (4b^2g^2-1)(x-2bk)(2kx-b(1+k^2))
      / (b x (2b^2+1)(2g^2+1)).
```

Every denominator is positive, the excess law gives `4b^2g^2>1`, and the
last two factors have opposite signs.  This closes the scalar
positive-variance branch.
-/
import Gtz.Wave.SelectionLineRectangle
import Gtz.Wave.SelectionShiftedChart

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The exact beta variance after parametrizing its shifted roots by the
positive root `x`. -/
noncomputable def stratumShiftedBetaVariance (b k x : ℝ) : ℝ :=
  (x - 2*b*k) * (4*b*k*x + k^2 + 1) / (2*x*(2*b^2+1))

/-- The maximal gamma variance allowed by the line ceiling and mirror product
floor. -/
noncomputable def stratumShiftedGammaVarianceCap (b g k x : ℝ) : ℝ :=
  -((4*b*g^2*k + x) * (-b*k^2 - b + 2*k*x))
    / (2*b*x*(2*g^2+1))

/-- The two-root variance formula in the beta shifted chart. -/
theorem stratum_shifted_beta_variance_formula
    {b k x : ℝ} (hx : x ≠ 0) :
    (2*k*b * (x - (k^2+1)/(2*x)) + (k^2+1)/2 - (2*k*b)^2)
        / (2*b^2+1)
      = stratumShiftedBetaVariance b k x := by
  rw [stratumShiftedBetaVariance]
  field_simp [hx]
  ring

/-- A weighted two-root variance depends only on the root sum and product. -/
theorem weighted_twoPoint_variance_eq_mean_mul_sum_sub_product
    {weight first second mean : ℝ}
    (hmean : weight*first + (1-weight)*second = mean) :
    weight*first^2 + (1-weight)*second^2 - mean^2
      = mean*(first+second) - first*second - mean^2 := by
  have hsecondMoment : weight*first^2 + (1-weight)*second^2
      = (weight*first + (1-weight)*second)*(first+second) - first*second := by
    ring
  rw [hsecondMoment, hmean]

/-- The beta variance is the closed function of its positive shifted root. -/
theorem stratum_shifted_beta_variance_of_positive_root
    {b k x y weight : ℝ}
    (hx : 0 < x)
    (hmean : weight*x + (1-weight)*y = 2*k*b)
    (hproduct : x*y = -(k^2+1)/2) :
    (weight*x^2 + (1-weight)*y^2 - (2*k*b)^2)/(2*b^2+1)
      = stratumShiftedBetaVariance b k x := by
  have hvariance := weighted_twoPoint_variance_eq_mean_mul_sum_sub_product hmean
  have hy : y = -(k^2+1)/(2*x) := by
    rw [eq_div_iff (ne_of_gt (by positivity : (0:ℝ) < 2*x))]
    nlinarith [hproduct]
  rw [hvariance, hproduct, hy]
  convert stratum_shifted_beta_variance_formula
    (b := b) (k := k) (x := x) (ne_of_gt hx) using 1
  ring

/-- **THE SHARP GAMMA VARIANCE CAP.**  Both shifted gamma roots lie below
`M`, their product is at least `-c`, and their mean is `2kg`. -/
theorem stratum_shifted_gamma_variance_le_cap
    {b g k x v1 v2 gammaVariance : ℝ}
    (hb : 0 < b) (hg : 0 < g) (hk : 0 < k) (hx : 0 < x)
    (hupper : 2*k*x ≤ b*(1+k^2))
    (hv1 : v1 ≤ b*g*(1+k^2)/x)
    (hv2 : v2 ≤ b*g*(1+k^2)/x)
    (hproduct : -(k^2+1)/2 ≤ v1*v2)
    (hvariance : gammaVariance
      = (2*k*g*(v1+v2) - v1*v2 - (2*k*g)^2)/(2*g^2+1)) :
    gammaVariance ≤ stratumShiftedGammaVarianceCap b g k x := by
  let c : ℝ := (k^2+1)/2
  let mean : ℝ := 2*k*g
  let ceiling : ℝ := b*g*(1+k^2)/x
  have hc : 0 < c := by dsimp only [c]; positivity
  have hmean : 0 < mean := by dsimp only [mean]; positivity
  have hceiling : 0 < ceiling := by dsimp only [ceiling]; positivity
  have hmeanLe : mean ≤ ceiling := by
    dsimp only [mean, ceiling]
    rw [le_div_iff₀ hx]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (mul_le_mul_of_nonneg_right hupper hg.le)
  have hbox : 0 ≤ (ceiling-v1)*(ceiling-v2) :=
    mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr hv2)
  have hsum : v1+v2 ≤ ceiling + (v1*v2)/ceiling := by
    have hmul : (v1+v2)*ceiling ≤ ceiling^2 + v1*v2 := by
      nlinarith [hbox]
    calc
      v1+v2 ≤ (ceiling^2 + v1*v2)/ceiling :=
        (le_div_iff₀ hceiling).2 hmul
      _ = ceiling + (v1*v2)/ceiling := by field_simp [ne_of_gt hceiling]
  have hcoef : mean/ceiling - 1 ≤ 0 := by
    have hdiv : mean/ceiling ≤ 1 := (div_le_one hceiling).2 hmeanLe
    linarith
  have hproductC : -c ≤ v1*v2 := by
    dsimp only [c]
    nlinarith [hproduct]
  have hproductUse : (mean/ceiling - 1)*(v1*v2)
      ≤ (mean/ceiling - 1)*(-c) :=
    mul_le_mul_of_nonpos_left hproductC hcoef
  have hcore : mean*(v1+v2) - v1*v2
      ≤ mean*(ceiling-c/ceiling) + c := by
    have hmeanSum := mul_le_mul_of_nonneg_left hsum hmean.le
    calc
      mean*(v1+v2) - v1*v2
          ≤ mean*(ceiling+(v1*v2)/ceiling) - v1*v2 := by linarith
      _ = mean*ceiling + (mean/ceiling-1)*(v1*v2) := by ring
      _ ≤ mean*ceiling + (mean/ceiling-1)*(-c) :=
        by simpa [add_comm] using add_le_add_right hproductUse (mean*ceiling)
      _ = mean*(ceiling-c/ceiling) + c := by ring
  have hraw : mean*(v1+v2) - v1*v2 - mean^2
      ≤ mean*(ceiling-c/ceiling) + c - mean^2 := by linarith
  have hdenom : 0 < 2*g^2+1 := by positivity
  rw [hvariance]
  have hidentity :
      (2*g^2+1) * stratumShiftedGammaVarianceCap b g k x
        = mean*(ceiling-c/ceiling) + c - mean^2 := by
    dsimp only [mean, ceiling, c]
    rw [stratumShiftedGammaVarianceCap]
    field_simp [ne_of_gt hb, ne_of_gt hx]
    ring
  apply (div_le_iff₀ hdenom).2
  calc
    2*k*g*(v1+v2) - v1*v2 - (2*k*g)^2
        = mean*(v1+v2) - v1*v2 - mean^2 := by rfl
    _ ≤ mean*(ceiling-c/ceiling) + c - mean^2 := hraw
    _ = stratumShiftedGammaVarianceCap b g k x * (2*g^2+1) := by
      rw [← hidentity]
      ring

/-- **THE SHIFTED FACTORIZATION CLOSES THE CERTIFICATE.** -/
theorem stratum_shifted_selection_finish
    {b g k x betaVariance gammaVariance : ℝ}
    (hb : 0 < b) (hg : 0 < g) (hx : 0 < x)
    (hcross : 1 < 4*b^2*g^2)
    (hlower : 2*b*k ≤ x)
    (hupper : 2*k*x ≤ b*(1+k^2))
    (hbeta : betaVariance = stratumShiftedBetaVariance b k x)
    (hgamma : gammaVariance ≤ stratumShiftedGammaVarianceCap b g k x) :
    3*k^2 + 2*betaVariance + 2*gammaVariance ≤ 1 := by
  have hbden : 0 < 2*b^2+1 := by positivity
  have hgden : 0 < 2*g^2+1 := by positivity
  have hdenom : 0 < b*x*(2*b^2+1)*(2*g^2+1) := by positivity
  have hfactor :
      3*k^2 + 2*stratumShiftedBetaVariance b k x
          + 2*stratumShiftedGammaVarianceCap b g k x - 1
        = ((4*b^2*g^2-1)*(x-2*b*k)*(2*k*x-b*(1+k^2)))
            / (b*x*(2*b^2+1)*(2*g^2+1)) := by
    rw [stratumShiftedBetaVariance, stratumShiftedGammaVarianceCap]
    field_simp [ne_of_gt hb, ne_of_gt hx, ne_of_gt hbden, ne_of_gt hgden]
    ring
  have hnumerator :
      (4*b^2*g^2-1)*(x-2*b*k)*(2*k*x-b*(1+k^2)) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr hcross.le) (sub_nonneg.mpr hlower))
      (sub_nonpos.mpr hupper)
  have hcaps : 3*k^2 + 2*stratumShiftedBetaVariance b k x
      + 2*stratumShiftedGammaVarianceCap b g k x ≤ 1 := by
    rw [← sub_nonpos]
    rw [hfactor]
    exact div_nonpos_of_nonpos_of_nonneg hnumerator hdenom.le
  rw [hbeta]
  nlinarith

/-- **THE ORIENTED SHIFTED STRATUM IS CLOSED.**  Choose the positive beta
root `x`; its partner `y` is negative.  The weighted beta mean puts `x` above
`2kb`.  The two line caps at `x`, together with the weighted gamma mean, put
it below `b(1+k^2)/(2k)`.  The sharp variance cap and factorization finish. -/
theorem stratum_shifted_selection_finish_oriented
    {a b g k x y v1 v2 r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : y < 0)
    (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hbetaMean : r1*x + (1-r1)*y = 2*k*b)
    (hgammaMean : r3*v1 + (1-r3)*v2 = 2*k*g)
    (hbetaProduct : x*y = -(k^2+1)/2)
    (hgammaProduct : -(k^2+1)/2 ≤ v1*v2)
    (hlineFirst : x*v1 ≤ b*g*(1+k^2))
    (hlineSecond : x*v2 ≤ b*g*(1+k^2)) :
    3*k^2
        + 2*((r1*x^2 + (1-r1)*y^2 - (2*k*b)^2)/(2*b^2+1))
        + 2*((r3*v1^2 + (1-r3)*v2^2 - (2*k*g)^2)/(2*g^2+1))
      ≤ 1 := by
  have hcross : 1 < 4*b^2*g^2 := by
    have hrelation : a^2*(4*b^2*g^2-1) = b^2+g^2+1 := by
      nlinarith [hexcess]
    have ha2 : 0 < a^2 := sq_pos_of_pos ha
    have hrhs : 0 < b^2+g^2+1 := by positivity
    by_contra hnot
    push Not at hnot
    have hleft : a^2*(4*b^2*g^2-1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha2.le (sub_nonpos.mpr hnot)
    nlinarith
  have hyLeX : y ≤ x := by linarith
  have hbetaConvex : 0 ≤ (1-r1)*(x-y) :=
    mul_nonneg (sub_nonneg.mpr hr1one) (sub_nonneg.mpr hyLeX)
  have hlower : 2*b*k ≤ x := by
    nlinarith [hbetaMean, hbetaConvex]
  let ceiling : ℝ := b*g*(1+k^2)/x
  have hceiling : 0 < ceiling := by dsimp only [ceiling]; positivity
  have hv1 : v1 ≤ ceiling := by
    dsimp only [ceiling]
    exact (le_div_iff₀ hx).2 (by simpa [mul_comm] using hlineFirst)
  have hv2 : v2 ≤ ceiling := by
    dsimp only [ceiling]
    exact (le_div_iff₀ hx).2 (by simpa [mul_comm] using hlineSecond)
  have hr3compl : 0 ≤ 1-r3 := sub_nonneg.mpr hr3one
  have hgammaConvex : 0 ≤ r3*(ceiling-v1) + (1-r3)*(ceiling-v2) :=
    add_nonneg
      (mul_nonneg hr3zero (sub_nonneg.mpr hv1))
      (mul_nonneg hr3compl (sub_nonneg.mpr hv2))
  have hmeanCeiling : 2*k*g ≤ ceiling := by
    nlinarith [hgammaMean, hgammaConvex]
  have hupperScaled : g*(2*k*x) ≤ g*(b*(1+k^2)) := by
    dsimp only [ceiling] at hmeanCeiling
    have hcleared := (le_div_iff₀ hx).1 hmeanCeiling
    simpa [mul_assoc, mul_comm, mul_left_comm] using hcleared
  have hupper : 2*k*x ≤ b*(1+k^2) := by
    by_contra hnot
    push Not at hnot
    have hpositive : 0 < g*(2*k*x - b*(1+k^2)) :=
      mul_pos hg (sub_pos.mpr hnot)
    nlinarith [hupperScaled]
  let betaVariance : ℝ :=
    (r1*x^2 + (1-r1)*y^2 - (2*k*b)^2)/(2*b^2+1)
  let gammaVariance : ℝ :=
    (r3*v1^2 + (1-r3)*v2^2 - (2*k*g)^2)/(2*g^2+1)
  have hbeta : betaVariance = stratumShiftedBetaVariance b k x := by
    dsimp only [betaVariance]
    exact stratum_shifted_beta_variance_of_positive_root hx hbetaMean hbetaProduct
  have hgammaVarianceForm : gammaVariance
      = (2*k*g*(v1+v2) - v1*v2 - (2*k*g)^2)/(2*g^2+1) := by
    dsimp only [gammaVariance]
    rw [weighted_twoPoint_variance_eq_mean_mul_sum_sub_product hgammaMean]
  have hgamma : gammaVariance ≤ stratumShiftedGammaVarianceCap b g k x :=
    stratum_shifted_gamma_variance_le_cap hb hg hk hx hupper hv1 hv2
      hgammaProduct hgammaVarianceForm
  have hfinish := stratum_shifted_selection_finish hb hg hx hcross hlower hupper
    hbeta hgamma
  exact hfinish

/-- **THE COMPLETE SHIFTED SCALAR STRATUM.**  The beta product is negative,
so exactly one beta root is positive.  The two sign cases differ only by
swapping the beta labels and replacing `r1` by `1-r1`. -/
theorem stratum_shifted_selection_finish_symmetric
    {a b g k u1 u2 v1 v2 r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hbetaMean : r1*u1 + (1-r1)*u2 = 2*k*b)
    (hgammaMean : r3*v1 + (1-r3)*v2 = 2*k*g)
    (hbetaProduct : u1*u2 = -(k^2+1)/2)
    (hgammaProduct : -(k^2+1)/2 ≤ v1*v2)
    (h11 : u1*v1 ≤ b*g*(1+k^2))
    (h12 : u1*v2 ≤ b*g*(1+k^2))
    (h21 : u2*v1 ≤ b*g*(1+k^2))
    (h22 : u2*v2 ≤ b*g*(1+k^2)) :
    3*k^2
        + 2*((r1*u1^2 + (1-r1)*u2^2 - (2*k*b)^2)/(2*b^2+1))
        + 2*((r3*v1^2 + (1-r3)*v2^2 - (2*k*g)^2)/(2*g^2+1))
      ≤ 1 := by
  have hc : 0 < (k^2+1)/2 := by positivity
  have hproductNeg : u1*u2 < 0 := by rw [hbetaProduct]; linarith
  rcases (mul_neg_iff.mp hproductNeg) with hsign | hsign
  · rcases hsign with ⟨hu1pos, hu2neg⟩
    exact stratum_shifted_selection_finish_oriented ha hb hg hk hu1pos hu2neg
      hr1one hr3zero hr3one hexcess hbetaMean hgammaMean hbetaProduct
      hgammaProduct h11 h12
  · rcases hsign with ⟨hu1neg, hu2pos⟩
    have hweightSwap : 1-r1 ≤ 1 := by linarith
    have hmeanSwap : (1-r1)*u2 + (1-(1-r1))*u1 = 2*k*b := by
      nlinarith [hbetaMean]
    have hproductSwap : u2*u1 = -(k^2+1)/2 := by
      nlinarith [hbetaProduct]
    have hswapped := stratum_shifted_selection_finish_oriented
      ha hb hg hk hu2pos hu1neg hweightSwap hr3zero hr3one hexcess
      hmeanSwap hgammaMean hproductSwap hgammaProduct h21 h22
    convert hswapped using 1
    ring

/-- One actual one-of-each refusal is exactly one shifted product cap. -/
theorem stratum_line_refusal_product_cap
    {a b g k d de : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hrefusal : stratumLineDet a b g k d de ≤ 0) :
    (2*k*b-d)*(2*k*g-de) ≤ b*g*(1+k^2) := by
  rw [stratumLineDet_symmetric_of_excessLaw hexcess] at hrefusal
  have hprefactor : 0 < 4*a^2*b*g := by positivity
  have hcore : b*g*(3*k^2-1) - 2*k*(g*d+b*de) + d*de ≤ 0 := by
    by_contra hpositive
    push Not at hpositive
    nlinarith [mul_pos hprefactor hpositive]
  have hform := stratum_line_product_form b g k d de
  nlinarith [hform, hcore]

/-- **THE COMPLETE SCALAR SELECTION STRATUM.**  W-weakness, the mirror
refusal, and the four one-of-each refusals imply the certificate form `F<=1`
on the entire `(alpha)(beta beta)(gamma gamma)` chart. -/
theorem stratum_selection_closed
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hweak : stratumWDet a b k dl r1 = 0)
    (hmirror : stratumMirrorDet a g k et r3 ≤ 0)
    (h11 : stratumLineDet a b g k ((1-r1)*dl) ((1-r3)*et) ≤ 0)
    (h12 : stratumLineDet a b g k ((1-r1)*dl) (-r3*et) ≤ 0)
    (h21 : stratumLineDet a b g k (-r1*dl) ((1-r3)*et) ≤ 0)
    (h22 : stratumLineDet a b g k (-r1*dl) (-r3*et) ≤ 0) :
    3*k^2 + 2*((r1*(1-r1)*dl^2)/(2*b^2+1))
        + 2*((r3*(1-r3)*et^2)/(2*g^2+1)) ≤ 1 := by
  let d1 : ℝ := (1-r1)*dl
  let d2 : ℝ := -r1*dl
  let de1 : ℝ := (1-r3)*et
  let de2 : ℝ := -r3*et
  let u1 : ℝ := 2*k*b-d1
  let u2 : ℝ := 2*k*b-d2
  let v1 : ℝ := 2*k*g-de1
  let v2 : ℝ := 2*k*g-de2
  have hbetaMean : r1*u1 + (1-r1)*u2 = 2*k*b := by
    dsimp only [u1, u2, d1, d2]
    ring
  have hgammaMean : r3*v1 + (1-r3)*v2 = 2*k*g := by
    dsimp only [v1, v2, de1, de2]
    ring
  have hvariance := stratum_variance_law (ne_of_gt ha) hweak
  have hdeviationProduct : 2*(d1*d2)
      = -(k^2*(1+8*b^2) - 4*b*k*(d1+d2) + 1) := by
    dsimp only [d1, d2]
    nlinarith [hvariance]
  have hbetaProduct : u1*u2 = -(k^2+1)/2 := by
    exact stratum_variance_shifted hdeviationProduct
  have hgammaProduct : -(k^2+1)/2 ≤ v1*v2 := by
    dsimp only [v1, v2, de1, de2]
    simpa [neg_mul] using stratum_mirror_shifted (ne_of_gt ha) hmirror
  have hcap11 : u1*v1 ≤ b*g*(1+k^2) := by
    dsimp only [u1, v1, d1, de1]
    exact stratum_line_refusal_product_cap ha hb hg hexcess h11
  have hcap12 : u1*v2 ≤ b*g*(1+k^2) := by
    dsimp only [u1, v2, d1, de2]
    exact stratum_line_refusal_product_cap ha hb hg hexcess h12
  have hcap21 : u2*v1 ≤ b*g*(1+k^2) := by
    dsimp only [u2, v1, d2, de1]
    exact stratum_line_refusal_product_cap ha hb hg hexcess h21
  have hcap22 : u2*v2 ≤ b*g*(1+k^2) := by
    dsimp only [u2, v2, d2, de2]
    exact stratum_line_refusal_product_cap ha hb hg hexcess h22
  have hfinish := stratum_shifted_selection_finish_symmetric
    ha hb hg hk hr1zero hr1one hr3zero hr3one hexcess
      hbetaMean hgammaMean hbetaProduct hgammaProduct
      hcap11 hcap12 hcap21 hcap22
  have hbetaVariance :
      r1*u1^2 + (1-r1)*u2^2 - (2*k*b)^2 = r1*(1-r1)*dl^2 := by
    dsimp only [u1, u2, d1, d2]
    ring
  have hgammaVariance :
      r3*v1^2 + (1-r3)*v2^2 - (2*k*g)^2 = r3*(1-r3)*et^2 := by
    dsimp only [v1, v2, de1, de2]
    ring
  rw [hbetaVariance, hgammaVariance] at hfinish
  exact hfinish

end Gtz
