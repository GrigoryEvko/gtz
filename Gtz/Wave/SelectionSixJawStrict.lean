/-
# Strictness of the six-jaw certificate away from collapse

The non-strict six-jaw theorem is sharp only when one paired class collapses:
either its two readings merge, or an internal class weight vanishes.  With
strict internal splits and nonzero contrasts, the larger beta root lies
strictly above its mean and the distinct gamma roots have mean strictly below
their common line ceiling.  Both endpoint factors are then strict, so the
product certificate is strictly below one.

This module isolates the equality locus needed by the finite-weight wedge.  It
does not claim that the boundary extraction or the exclusion of zero-weight
faces is already complete.
-/
import Gtz.Wave.SelectionCostBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-- The shifted endpoint factorization is strict in the open root interval. -/
theorem stratum_shifted_selection_finish_strict
    {b g k x betaVariance gammaVariance : ℝ}
    (hb : 0 < b) (hg : 0 < g) (hx : 0 < x)
    (hcross : 1 < 4*b^2*g^2)
    (hlower : 2*b*k < x)
    (hupper : 2*k*x < b*(1+k^2))
    (hbeta : betaVariance ≤ stratumShiftedBetaVariance b k x)
    (hgamma : gammaVariance ≤ stratumShiftedGammaVarianceCap b g k x) :
    3*k^2 + 2*betaVariance + 2*gammaVariance < 1 := by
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
      (4*b^2*g^2-1)*(x-2*b*k)*(2*k*x-b*(1+k^2)) < 0 := by
    exact mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr hcross) (sub_pos.mpr hlower))
      (sub_neg.mpr hupper)
  have hcaps : 3*k^2 + 2*stratumShiftedBetaVariance b k x
      + 2*stratumShiftedGammaVarianceCap b g k x < 1 := by
    rw [← sub_neg]
    rw [hfactor]
    exact div_neg_of_neg_of_pos hnumerator hdenom
  nlinarith

/-- Strictness with a chosen maximal beta root and distinct roots in both
paired classes. -/
theorem stratum_shifted_selection_finish_of_product_floors_oriented_strict
    {a b g k x y v1 v2 r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hyx : y ≤ x) (hxy : x ≠ y) (hvne : v1 ≠ v2)
    (hr1zero : 0 < r1) (hr1one : r1 < 1)
    (hr3zero : 0 < r3) (hr3one : r3 < 1)
    (hexcess : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hbetaMean : r1*x+(1-r1)*y = 2*k*b)
    (hgammaMean : r3*v1+(1-r3)*v2 = 2*k*g)
    (hbetaProduct : -(k^2+1)/2 ≤ x*y)
    (hgammaProduct : -(k^2+1)/2 ≤ v1*v2)
    (hlineFirst : x*v1 ≤ b*g*(1+k^2))
    (hlineSecond : x*v2 ≤ b*g*(1+k^2)) :
    3*k^2
        + 2*((r1*x^2+(1-r1)*y^2-(2*k*b)^2)/(2*b^2+1))
        + 2*((r3*v1^2+(1-r3)*v2^2-(2*k*g)^2)/(2*g^2+1))
      < 1 := by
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
  have hylt : y < x := lt_of_le_of_ne hyx (Ne.symm hxy)
  have hr1compl : 0 < 1-r1 := sub_pos.mpr hr1one
  have hbetaConvex : 0 < (1-r1)*(x-y) :=
    mul_pos hr1compl (sub_pos.mpr hylt)
  have hlower : 2*b*k < x := by
    nlinarith [hbetaMean, hbetaConvex]
  let ceiling : ℝ := b*g*(1+k^2)/x
  have hceiling : 0 < ceiling := by dsimp only [ceiling]; positivity
  have hv1 : v1 ≤ ceiling := by
    dsimp only [ceiling]
    exact (le_div_iff₀ hx).2 (by simpa [mul_comm] using hlineFirst)
  have hv2 : v2 ≤ ceiling := by
    dsimp only [ceiling]
    exact (le_div_iff₀ hx).2 (by simpa [mul_comm] using hlineSecond)
  have hr3compl : 0 < 1-r3 := sub_pos.mpr hr3one
  have hgammaConvex : 0 < r3*(ceiling-v1)+(1-r3)*(ceiling-v2) := by
    by_cases heq : v1 = ceiling
    · have hne2 : v2 ≠ ceiling := by
        intro hv2eq
        exact hvne (heq.trans hv2eq.symm)
      have hv2lt : v2 < ceiling := lt_of_le_of_ne hv2 hne2
      have hfirstZero : r3*(ceiling-v1) = 0 := by rw [heq, sub_self, mul_zero]
      rw [hfirstZero, zero_add]
      exact mul_pos hr3compl (sub_pos.mpr hv2lt)
    · have hv1lt : v1 < ceiling := lt_of_le_of_ne hv1 heq
      exact add_pos_of_pos_of_nonneg
        (mul_pos hr3zero (sub_pos.mpr hv1lt))
        (mul_nonneg hr3compl.le (sub_nonneg.mpr hv2))
  have hmeanCeiling : 2*k*g < ceiling := by
    nlinarith [hgammaMean, hgammaConvex]
  have hupperScaled : g*(2*k*x) < g*(b*(1+k^2)) := by
    dsimp only [ceiling] at hmeanCeiling
    have hcleared := (lt_div_iff₀ hx).1 hmeanCeiling
    simpa [mul_assoc, mul_comm, mul_left_comm] using hcleared
  have hupper : 2*k*x < b*(1+k^2) := by
    by_contra hnot
    push Not at hnot
    have hnonneg : 0 ≤ g*(2*k*x-b*(1+k^2)) :=
      mul_nonneg hg.le (sub_nonneg.mpr hnot)
    nlinarith [hupperScaled]
  let betaVariance : ℝ :=
    (r1*x^2+(1-r1)*y^2-(2*k*b)^2)/(2*b^2+1)
  let gammaVariance : ℝ :=
    (r3*v1^2+(1-r3)*v2^2-(2*k*g)^2)/(2*g^2+1)
  have hbeta : betaVariance ≤ stratumShiftedBetaVariance b k x := by
    dsimp only [betaVariance]
    exact stratum_shifted_variance_le_positive_root_cap hb hx hr1zero.le
      hr1one.le hyx hbetaMean hbetaProduct
  have hgammaVarianceForm : gammaVariance
      = (2*k*g*(v1+v2)-v1*v2-(2*k*g)^2)/(2*g^2+1) := by
    dsimp only [gammaVariance]
    rw [weighted_twoPoint_variance_eq_mean_mul_sum_sub_product hgammaMean]
  have hgamma : gammaVariance ≤ stratumShiftedGammaVarianceCap b g k x :=
    stratum_shifted_gamma_variance_le_cap hb hg hk hx hupper.le hv1 hv2
      hgammaProduct hgammaVarianceForm
  exact stratum_shifted_selection_finish_strict hb hg hx hcross hlower hupper
    hbeta hgamma

/-- The strict shifted theorem without choosing which beta root is maximal. -/
theorem stratum_shifted_selection_finish_of_product_floors_strict
    {a b g k u1 u2 v1 v2 r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (huNe : u1 ≠ u2) (hvNe : v1 ≠ v2)
    (hr1zero : 0 < r1) (hr1one : r1 < 1)
    (hr3zero : 0 < r3) (hr3one : r3 < 1)
    (hexcess : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hbetaMean : r1*u1+(1-r1)*u2 = 2*k*b)
    (hgammaMean : r3*v1+(1-r3)*v2 = 2*k*g)
    (hbetaProduct : -(k^2+1)/2 ≤ u1*u2)
    (hgammaProduct : -(k^2+1)/2 ≤ v1*v2)
    (h11 : u1*v1 ≤ b*g*(1+k^2))
    (h12 : u1*v2 ≤ b*g*(1+k^2))
    (h21 : u2*v1 ≤ b*g*(1+k^2))
    (h22 : u2*v2 ≤ b*g*(1+k^2)) :
    3*k^2
        + 2*((r1*u1^2+(1-r1)*u2^2-(2*k*b)^2)/(2*b^2+1))
        + 2*((r3*v1^2+(1-r3)*v2^2-(2*k*g)^2)/(2*g^2+1))
      < 1 := by
  by_cases horder : u2 ≤ u1
  · have hu1 : 0 < u1 := by
      have hmeanPos : 0 < 2*k*b := by positivity
      by_contra hnot
      push Not at hnot
      have hu2 : u2 ≤ 0 := le_trans horder hnot
      have hmeanNonpos : r1*u1+(1-r1)*u2 ≤ 0 :=
        add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hr1zero.le hnot)
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1one.le) hu2)
      nlinarith [hbetaMean]
    exact stratum_shifted_selection_finish_of_product_floors_oriented_strict
      ha hb hg hk hu1 horder huNe hvNe hr1zero hr1one hr3zero hr3one
      hexcess hbetaMean hgammaMean hbetaProduct hgammaProduct h11 h12
  · have hlt : u1 < u2 := lt_of_not_ge horder
    have hu2 : 0 < u2 := by
      have hmeanPos : 0 < 2*k*b := by positivity
      by_contra hnot
      push Not at hnot
      have hu1 : u1 ≤ 0 := le_trans hlt.le hnot
      have hmeanNonpos : r1*u1+(1-r1)*u2 ≤ 0 :=
        add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hr1zero.le hu1)
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1one.le) hnot)
      nlinarith [hbetaMean]
    have hmeanSwap : (1-r1)*u2+(1-(1-r1))*u1 = 2*k*b := by
      nlinarith [hbetaMean]
    have hproductSwap : -(k^2+1)/2 ≤ u2*u1 := by
      nlinarith [hbetaProduct]
    have hfinish :=
      stratum_shifted_selection_finish_of_product_floors_oriented_strict
        ha hb hg hk hu2 hlt.le huNe.symm hvNe (sub_pos.mpr hr1one)
        (by linarith) hr3zero hr3one hexcess hmeanSwap hgammaMean
        hproductSwap hgammaProduct h21 h22
    convert hfinish using 1 <;> ring

/-- **THE SIX-JAW CHART IS STRICT AWAY FROM THE TWO MERGE FACES.** -/
theorem stratum_sixJaw_selection_strict
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hdl : dl ≠ 0) (het : et ≠ 0)
    (hr1zero : 0 < r1) (hr1one : r1 < 1)
    (hr3zero : 0 < r3) (hr3one : r3 < 1)
    (hexcess : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hbeta : stratumWDet a b k dl r1 ≤ 0)
    (hgamma : stratumMirrorDet a g k et r3 ≤ 0)
    (h11 : stratumLineDet a b g k ((1-r1)*dl) ((1-r3)*et) ≤ 0)
    (h12 : stratumLineDet a b g k ((1-r1)*dl) (-r3*et) ≤ 0)
    (h21 : stratumLineDet a b g k (-r1*dl) ((1-r3)*et) ≤ 0)
    (h22 : stratumLineDet a b g k (-r1*dl) (-r3*et) ≤ 0) :
    3*k^2 + 2*((r1*(1-r1)*dl^2)/(2*b^2+1))
        + 2*((r3*(1-r3)*et^2)/(2*g^2+1)) < 1 := by
  let d1 : ℝ := (1-r1)*dl
  let d2 : ℝ := -r1*dl
  let de1 : ℝ := (1-r3)*et
  let de2 : ℝ := -r3*et
  let u1 : ℝ := 2*k*b-d1
  let u2 : ℝ := 2*k*b-d2
  let v1 : ℝ := 2*k*g-de1
  let v2 : ℝ := 2*k*g-de2
  have huNe : u1 ≠ u2 := by
    intro heq
    apply hdl
    dsimp only [u1, u2, d1, d2] at heq
    linarith
  have hvNe : v1 ≠ v2 := by
    intro heq
    apply het
    dsimp only [v1, v2, de1, de2] at heq
    linarith
  have hbetaMean : r1*u1+(1-r1)*u2 = 2*k*b := by
    dsimp only [u1, u2, d1, d2]
    ring
  have hgammaMean : r3*v1+(1-r3)*v2 = 2*k*g := by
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
  have hfinish := stratum_shifted_selection_finish_of_product_floors_strict
    ha hb hg hk huNe hvNe hr1zero hr1one hr3zero hr3one hexcess
      hbetaMean hgammaMean hbetaProduct hgammaProduct
      hcap11 hcap12 hcap21 hcap22
  have hbetaVariance :
      r1*u1^2+(1-r1)*u2^2-(2*k*b)^2 = r1*(1-r1)*dl^2 := by
    dsimp only [u1, u2, d1, d2]
    ring
  have hgammaVariance :
      r3*v1^2+(1-r3)*v2^2-(2*k*g)^2 = r3*(1-r3)*et^2 := by
    dsimp only [v1, v2, de1, de2]
    ring
  rw [hbetaVariance, hgammaVariance] at hfinish
  exact hfinish

/-- Semantic strict consumer for the six actual Gram-chart determinants. -/
theorem selectionStratum_sixJaw_certificate_lt_one
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hdl : dl ≠ 0) (het : et ≠ 0)
    (hr1zero : 0 < r1) (hr1one : r1 < 1)
    (hr3zero : 0 < r3) (hr3one : r3 < 1)
    (hexcess : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hbeta : selectionStratumTripleDet a b g k dl et r1 r3 0 1 2 ≤ 0)
    (hgamma : selectionStratumTripleDet a b g k dl et r1 r3 0 3 4 ≤ 0)
    (h11 : selectionStratumTripleDet a b g k dl et r1 r3 0 1 3 ≤ 0)
    (h12 : selectionStratumTripleDet a b g k dl et r1 r3 0 1 4 ≤ 0)
    (h21 : selectionStratumTripleDet a b g k dl et r1 r3 0 2 3 ≤ 0)
    (h22 : selectionStratumTripleDet a b g k dl et r1 r3 0 2 4 ≤ 0) :
    3*k^2 + 2*((r1*(1-r1)*dl^2)/(2*b^2+1))
        + 2*((r3*(1-r3)*et^2)/(2*g^2+1)) < 1 := by
  rw [selectionStratumTripleDet_zero_one_two] at hbeta
  rw [selectionStratumTripleDet_zero_three_four] at hgamma
  rw [selectionStratumTripleDet_zero_one_three _ _ _ _ _ _ _ _ hexcess] at h11
  rw [selectionStratumTripleDet_zero_one_four _ _ _ _ _ _ _ _ hexcess] at h12
  rw [selectionStratumTripleDet_zero_two_three _ _ _ _ _ _ _ _ hexcess] at h21
  rw [selectionStratumTripleDet_zero_two_four _ _ _ _ _ _ _ _ hexcess] at h22
  exact stratum_sixJaw_selection_strict ha hb hg hk hdl het
    hr1zero hr1one hr3zero hr3one hexcess hbeta hgamma h11 h12 h21 h22

/-- **AWAY FROM MERGES, THE PRODUCT AMPLITUDE MARGIN IS STRICT.** -/
theorem selectionStratum_sixJaw_amplitude_lt_margin
    {a b g k dl et r1 r3
      firstWeight secondWeight thirdWeight firstMoment amplitude sigma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hdl : dl ≠ 0) (het : et ≠ 0)
    (hfirstWeight : 0 < firstWeight)
    (hr1zero : 0 < r1) (hr1one : r1 < 1)
    (hr3zero : 0 < r3) (hr3one : r3 < 1)
    (hexcess : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hbeta : selectionStratumTripleDet a b g k dl et r1 r3 0 1 2 ≤ 0)
    (hgamma : selectionStratumTripleDet a b g k dl et r1 r3 0 3 4 ≤ 0)
    (h11 : selectionStratumTripleDet a b g k dl et r1 r3 0 1 3 ≤ 0)
    (h12 : selectionStratumTripleDet a b g k dl et r1 r3 0 1 4 ≤ 0)
    (h21 : selectionStratumTripleDet a b g k dl et r1 r3 0 2 3 ≤ 0)
    (h22 : selectionStratumTripleDet a b g k dl et r1 r3 0 2 4 ≤ 0)
    (hfirstClass : (2*a^2+1)*firstWeight = 1)
    (hsecondClass : (2*b^2+1)*secondWeight = 1)
    (hthirdClass : (2*g^2+1)*thirdWeight = 1)
    (hweightSum : firstWeight+secondWeight+thirdWeight = 1)
    (hfirstMoment : firstMoment = firstWeight*k*a)
    (hamplitude : firstMoment^2
      = amplitude*firstWeight*(1-firstWeight))
    (hsigma : sigma = 1 - (
      firstWeight*(k*a)^2
        + r1*secondWeight*(-(k*b)+(1-r1)*dl)^2
        + (1-r1)*secondWeight*(-(k*b)-r1*dl)^2
        + r3*thirdWeight*(-(k*g)+(1-r3)*et)^2
        + (1-r3)*thirdWeight*(-(k*g)-r3*et)^2)) :
    amplitude < sigma - 1/2 := by
  have hcertificate := selectionStratum_sixJaw_certificate_lt_one
    ha hb hg hk hdl het hr1zero hr1one hr3zero hr3one hexcess
      hbeta hgamma h11 h12 h21 h22
  have hamp := selectionMomentAmplitude_eq_half_k_sq hfirstWeight ha
    hfirstClass hfirstMoment hamplitude
  have henergy := selectionStratum_axisEnergy_eq hfirstClass hsecondClass
    hthirdClass hweightSum (k := k) (dl := dl) (et := et) (r1 := r1) (r3 := r3)
  have hsecondDenom : 0 < 2*b^2+1 := by positivity
  have hthirdDenom : 0 < 2*g^2+1 := by positivity
  have hsecondWeightEq : secondWeight = 1/(2*b^2+1) := by
    rw [eq_div_iff (ne_of_gt hsecondDenom)]
    nlinarith [hsecondClass]
  have hthirdWeightEq : thirdWeight = 1/(2*g^2+1) := by
    rw [eq_div_iff (ne_of_gt hthirdDenom)]
    nlinarith [hthirdClass]
  rw [hsecondWeightEq, hthirdWeightEq] at henergy
  rw [hamp, hsigma, hsecondWeightEq, hthirdWeightEq, henergy]
  have hbetaReassoc :
      1/(2*b^2+1)*r1*(1-r1)*dl^2
        = (r1*(1-r1)*dl^2)/(2*b^2+1) := by ring
  have hgammaReassoc :
      1/(2*g^2+1)*r3*(1-r3)*et^2
        = (r3*(1-r3)*et^2)/(2*g^2+1) := by ring
  rw [hbetaReassoc, hgammaReassoc]
  linarith [hcertificate]

end Gtz
