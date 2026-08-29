/-
# The incidence-free six-jaw selection theorem

The first closed selection stratum used one doubled-class determinant as an
equality.  The equality is unnecessary.  Refusal of the two doubled-class
triples gives the two shifted product floors

```
  -(1+k^2)/2 <= u₁u₂,   -(1+k^2)/2 <= v₁v₂,
```

and the four one-of-each refusals give `uᵢvⱼ <= bg(1+k²)`.  Choose the larger
beta root `x`.  Its positive weighted mean makes `x>0` and `2bk<=x`; the two
cross caps put both gamma roots below `bg(1+k²)/x`, hence
`2kx<=b(1+k²)`.  Each product floor caps the corresponding two-point
variance.  The already-landed shifted factorization then gives the complete
certificate bound.

Consequently no weak-triple incidence split is needed: the six determinant
refusals alone close the scalar classified boundary chart.
-/
import Gtz.Wave.SelectionStratumSemantic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- A two-point variance with positive larger root is bounded by the sharp
product-floor cap used in the shifted selection theorem. -/
theorem stratum_shifted_variance_le_positive_root_cap
    {b k x y weight : ℝ}
    (hb : 0 < b) (hx : 0 < x)
    (_hweightZero : 0 ≤ weight) (hweightOne : weight ≤ 1)
    (hyx : y ≤ x)
    (hmean : weight*x + (1-weight)*y = 2*k*b)
    (hproduct : -(k^2+1)/2 ≤ x*y) :
    (weight*x^2 + (1-weight)*y^2 - (2*k*b)^2)/(2*b^2+1)
      ≤ stratumShiftedBetaVariance b k x := by
  have hdenom : 0 < 2*b^2+1 := by positivity
  have hweightCompl : 0 ≤ 1-weight := sub_nonneg.mpr hweightOne
  have hmeanLe : 2*k*b ≤ x := by
    have hconvex : 0 ≤ (1-weight)*(x-y) :=
      mul_nonneg hweightCompl (sub_nonneg.mpr hyx)
    nlinarith [hmean, hconvex]
  have hrootFloor : -(k^2+1)/(2*x) ≤ y := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*x)).2
    nlinarith [hproduct]
  have hrootSumRaw : 0 ≤ y - (-(k^2+1)/(2*x)) :=
    sub_nonneg.mpr hrootFloor
  have hrootSum : 0 ≤ y+(k^2+1)/(2*x) := by
    convert hrootSumRaw using 1 <;> ring
  have hfactor :
      0 ≤ (x-2*k*b) * (y+(k^2+1)/(2*x)) :=
    mul_nonneg (sub_nonneg.mpr hmeanLe) hrootSum
  have hvariance :=
    weighted_twoPoint_variance_eq_mean_mul_sum_sub_product hmean
  have hcore :
      weight*x^2 + (1-weight)*y^2 - (2*k*b)^2
        ≤ (x-2*k*b) * (2*k*b+(k^2+1)/(2*x)) := by
    rw [hvariance]
    nlinarith [hfactor]
  have hcap :
      stratumShiftedBetaVariance b k x * (2*b^2+1)
        = (x-2*k*b) * (2*k*b+(k^2+1)/(2*x)) := by
    rw [stratumShiftedBetaVariance]
    field_simp [ne_of_gt hx]
    ring
  apply (div_le_iff₀ hdenom).2
  rw [hcap]
  exact hcore

/-- The shifted selection finish when BOTH class products are only floored.
The chosen beta root `x` is the larger one, so its two cross caps control the
entire gamma class. -/
theorem stratum_shifted_selection_finish_of_product_floors_oriented
    {a b g k x y v1 v2 r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hyx : y ≤ x)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hbetaMean : r1*x + (1-r1)*y = 2*k*b)
    (hgammaMean : r3*v1 + (1-r3)*v2 = 2*k*g)
    (hbetaProduct : -(k^2+1)/2 ≤ x*y)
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
  have hr1compl : 0 ≤ 1-r1 := sub_nonneg.mpr hr1one
  have hbetaConvex : 0 ≤ (1-r1)*(x-y) :=
    mul_nonneg hr1compl (sub_nonneg.mpr hyx)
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
    have hpositive : 0 < g*(2*k*x-b*(1+k^2)) :=
      mul_pos hg (sub_pos.mpr hnot)
    nlinarith [hupperScaled]
  let betaVariance : ℝ :=
    (r1*x^2 + (1-r1)*y^2 - (2*k*b)^2)/(2*b^2+1)
  let gammaVariance : ℝ :=
    (r3*v1^2 + (1-r3)*v2^2 - (2*k*g)^2)/(2*g^2+1)
  have hbeta : betaVariance ≤ stratumShiftedBetaVariance b k x := by
    dsimp only [betaVariance]
    exact stratum_shifted_variance_le_positive_root_cap hb hx hr1zero hr1one
      hyx hbetaMean hbetaProduct
  have hgammaVarianceForm : gammaVariance
      = (2*k*g*(v1+v2) - v1*v2 - (2*k*g)^2)/(2*g^2+1) := by
    dsimp only [gammaVariance]
    rw [weighted_twoPoint_variance_eq_mean_mul_sum_sub_product hgammaMean]
  have hgamma : gammaVariance ≤ stratumShiftedGammaVarianceCap b g k x :=
    stratum_shifted_gamma_variance_le_cap hb hg hk hx hupper hv1 hv2
      hgammaProduct hgammaVarianceForm
  have hfinish :
      3*k^2 + 2*stratumShiftedBetaVariance b k x
          + 2*gammaVariance ≤ 1 :=
    stratum_shifted_selection_finish hb hg hx hcross hlower hupper rfl hgamma
  dsimp only [betaVariance, gammaVariance] at hbeta ⊢
  nlinarith

/-- **THE INCIDENCE-FREE SHIFTED SIX-JAW THEOREM.**  Choose the larger beta
root.  Its positive weighted mean makes it a positive root, and its row of the
line rectangle controls both gamma roots. -/
theorem stratum_shifted_selection_finish_of_product_floors
    {a b g k u1 u2 v1 v2 r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hbetaMean : r1*u1 + (1-r1)*u2 = 2*k*b)
    (hgammaMean : r3*v1 + (1-r3)*v2 = 2*k*g)
    (hbetaProduct : -(k^2+1)/2 ≤ u1*u2)
    (hgammaProduct : -(k^2+1)/2 ≤ v1*v2)
    (h11 : u1*v1 ≤ b*g*(1+k^2))
    (h12 : u1*v2 ≤ b*g*(1+k^2))
    (h21 : u2*v1 ≤ b*g*(1+k^2))
    (h22 : u2*v2 ≤ b*g*(1+k^2)) :
    3*k^2
        + 2*((r1*u1^2 + (1-r1)*u2^2 - (2*k*b)^2)/(2*b^2+1))
        + 2*((r3*v1^2 + (1-r3)*v2^2 - (2*k*g)^2)/(2*g^2+1))
      ≤ 1 := by
  by_cases horder : u2 ≤ u1
  · have hu1 : 0 < u1 := by
      have hmeanPos : 0 < 2*k*b := by positivity
      by_contra hnot
      push Not at hnot
      have hu2 : u2 ≤ 0 := le_trans horder hnot
      have hr1compl : 0 ≤ 1-r1 := sub_nonneg.mpr hr1one
      have hmeanNonpos : r1*u1 + (1-r1)*u2 ≤ 0 :=
        add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hr1zero hnot)
          (mul_nonpos_of_nonneg_of_nonpos hr1compl hu2)
      nlinarith [hbetaMean]
    exact stratum_shifted_selection_finish_of_product_floors_oriented
      ha hb hg hk hu1 horder hr1zero hr1one hr3zero hr3one hexcess
      hbetaMean hgammaMean hbetaProduct hgammaProduct h11 h12
  · have hlt : u1 < u2 := lt_of_not_ge horder
    have hu2 : 0 < u2 := by
      have hmeanPos : 0 < 2*k*b := by positivity
      by_contra hnot
      push Not at hnot
      have hu1 : u1 ≤ 0 := le_trans hlt.le hnot
      have hr1compl : 0 ≤ 1-r1 := sub_nonneg.mpr hr1one
      have hmeanNonpos : r1*u1 + (1-r1)*u2 ≤ 0 :=
        add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hr1zero hu1)
          (mul_nonpos_of_nonneg_of_nonpos hr1compl hnot)
      nlinarith [hbetaMean]
    have hweightZero : 0 ≤ 1-r1 := sub_nonneg.mpr hr1one
    have hweightOne : 1-r1 ≤ 1 := by linarith
    have hmeanSwap : (1-r1)*u2 + (1-(1-r1))*u1 = 2*k*b := by
      nlinarith [hbetaMean]
    have hproductSwap : -(k^2+1)/2 ≤ u2*u1 := by
      nlinarith [hbetaProduct]
    have hfinish := stratum_shifted_selection_finish_of_product_floors_oriented
      ha hb hg hk hu2 hlt.le hweightZero hweightOne hr3zero hr3one hexcess
      hmeanSwap hgammaMean hproductSwap hgammaProduct h21 h22
    convert hfinish using 1 <;> ring

/-- **THE SIX REFUSALS CLOSE THE CLASSIFIED SCALAR CHART WITHOUT NAMING A
WEAK TRIPLE.** -/
theorem stratum_sixJaw_selection_closed
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hbeta : stratumWDet a b k dl r1 ≤ 0)
    (hgamma : stratumMirrorDet a g k et r3 ≤ 0)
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
  have hbetaMirror : stratumMirrorDet a b k dl r1 ≤ 0 := by
    simpa [stratumMirrorDet, stratumWDet] using hbeta
  have hbetaProduct : -(k^2+1)/2 ≤ u1*u2 := by
    dsimp only [u1, u2, d1, d2]
    simpa [neg_mul] using
      stratum_mirror_shifted (a := a) (g := b) (k := k) (et := dl) (r3 := r1)
        (ne_of_gt ha) hbetaMirror
  have hgammaProduct : -(k^2+1)/2 ≤ v1*v2 := by
    dsimp only [v1, v2, de1, de2]
    simpa [neg_mul] using stratum_mirror_shifted (ne_of_gt ha) hgamma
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
  have hfinish := stratum_shifted_selection_finish_of_product_floors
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

/-- **THE SIX ACTUAL CHART DETERMINANTS CLOSE THE CERTIFICATE WITHOUT A WEAK
TRIPLE CHOICE.**  This is the incidence-free semantic consumer. -/
theorem selectionStratum_sixJaw_certificate_le_one
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hbeta : selectionStratumTripleDet a b g k dl et r1 r3 0 1 2 ≤ 0)
    (hgamma : selectionStratumTripleDet a b g k dl et r1 r3 0 3 4 ≤ 0)
    (h11 : selectionStratumTripleDet a b g k dl et r1 r3 0 1 3 ≤ 0)
    (h12 : selectionStratumTripleDet a b g k dl et r1 r3 0 1 4 ≤ 0)
    (h21 : selectionStratumTripleDet a b g k dl et r1 r3 0 2 3 ≤ 0)
    (h22 : selectionStratumTripleDet a b g k dl et r1 r3 0 2 4 ≤ 0) :
    3*k^2 + 2*((r1*(1-r1)*dl^2)/(2*b^2+1))
        + 2*((r3*(1-r3)*et^2)/(2*g^2+1)) ≤ 1 := by
  rw [selectionStratumTripleDet_zero_one_two] at hbeta
  rw [selectionStratumTripleDet_zero_three_four] at hgamma
  rw [selectionStratumTripleDet_zero_one_three _ _ _ _ _ _ _ _ hexcess] at h11
  rw [selectionStratumTripleDet_zero_one_four _ _ _ _ _ _ _ _ hexcess] at h12
  rw [selectionStratumTripleDet_zero_two_three _ _ _ _ _ _ _ _ hexcess] at h21
  rw [selectionStratumTripleDet_zero_two_four _ _ _ _ _ _ _ _ hexcess] at h22
  exact stratum_sixJaw_selection_closed ha hb hg hk hr1zero hr1one
    hr3zero hr3one hexcess hbeta hgamma h11 h12 h21 h22

end Gtz
