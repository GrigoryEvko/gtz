/-
# The amplitude is at most half the mass

The product-multiplier pairing at the spike face collapses to one
amplitude, quadratic in the scaled class read-sums.  This module bounds
that amplitude by half the total reading mass, with three ingredients:

- one arithmetic-geometric step for each class pair,
- the class collapse `mu_AB * a_AB^2 * (1 - T_A) = T_A * T_C`, which
  follows from the unit-null reading law and the closed form of the
  multiplier,
- the per-class sum `mu_AB a^2 + mu_AC a^2 = T_A` — the marginal law.

With the Cauchy-Schwarz floors `T_A x_A^2 <= m_A` the amplitude is at
most `(m_1 + m_2 + m_3) / 2`.  At the spike face the total mass is
`1 - sigma`, so the pairing is strictly positive whenever
`sigma > 2/3`.  The window `1/2 < sigma <= 2/3` stays with the jaw.
-/
import Gtz.Wave.RankTwoClassPairMultiplier

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-- The class collapse: the multiplier times the squared unit-null reading,
cleared of its denominators. -/
theorem rankTwoClassPairMultiplier_mul_readingSq
    {tfirst tsecond areading : ℝ} (tthird : ℝ)
    (hfirstLt : tfirst < 1) (hsecondLt : tsecond < 1)
    (hread : areading ^ 2 * rankTwoClassPairDenom tfirst tsecond
      = tfirst * (1 - tsecond)) :
    rankTwoClassPairMultiplier tfirst tsecond tthird * areading ^ 2
        * (1 - tfirst)
      = tfirst * tthird := by
  have hfirstNe : (1 : ℝ) - tfirst ≠ 0 := ne_of_gt (by linarith)
  have hsecondNe : (1 : ℝ) - tsecond ≠ 0 := ne_of_gt (by linarith)
  have hD : ((1 : ℝ) - tfirst) * (1 - tsecond) ≠ 0 :=
    mul_ne_zero hfirstNe hsecondNe
  rw [rankTwoClassPairMultiplier, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff hD]
  linear_combination tthird * (1 - tfirst) * hread

/-- **THE AMPLITUDE IS AT MOST HALF THE MASS.**  Scalar core of the
open-stratum bound: the multiplier-weighted sum of the three cross
products of scaled read-sums is at most half the total reading mass. -/
theorem classAmplitude_le_half_mass
    {tfirst tsecond tthird : ℝ}
    {afirstsecond bfirstsecond afirstthird bfirstthird asecondthird
      bsecondthird xfirst xsecond xthird mfirst msecond mthird : ℝ}
    (hfirst : 0 < tfirst) (hsecond : 0 < tsecond) (hthird : 0 < tthird)
    (hsum : tfirst + tsecond + tthird = 1)
    (hr12a : afirstsecond ^ 2 * rankTwoClassPairDenom tfirst tsecond
      = tfirst * (1 - tsecond))
    (hr12b : bfirstsecond ^ 2 * rankTwoClassPairDenom tsecond tfirst
      = tsecond * (1 - tfirst))
    (hr13a : afirstthird ^ 2 * rankTwoClassPairDenom tfirst tthird
      = tfirst * (1 - tthird))
    (hr13b : bfirstthird ^ 2 * rankTwoClassPairDenom tthird tfirst
      = tthird * (1 - tfirst))
    (hr23a : asecondthird ^ 2 * rankTwoClassPairDenom tsecond tthird
      = tsecond * (1 - tthird))
    (hr23b : bsecondthird ^ 2 * rankTwoClassPairDenom tthird tsecond
      = tthird * (1 - tsecond))
    (hm1 : tfirst * xfirst ^ 2 ≤ mfirst)
    (hm2 : tsecond * xsecond ^ 2 ≤ msecond)
    (hm3 : tthird * xthird ^ 2 ≤ mthird) :
    rankTwoClassPairMultiplier tfirst tsecond tthird
        * (afirstsecond * bfirstsecond) * (xfirst * xsecond)
      + rankTwoClassPairMultiplier tfirst tthird tsecond
        * (afirstthird * bfirstthird) * (xfirst * xthird)
      + rankTwoClassPairMultiplier tsecond tthird tfirst
        * (asecondthird * bsecondthird) * (xsecond * xthird)
      ≤ (mfirst + msecond + mthird) / 2 := by
  have hfirstLt : tfirst < 1 := by linarith
  have hsecondLt : tsecond < 1 := by linarith
  have hthirdLt : tthird < 1 := by linarith
  have hmu12 := rankTwoClassPairMultiplier_pos hfirst hsecond hthird hsum
  have hmu13 := rankTwoClassPairMultiplier_pos hfirst hthird hsecond
    (by linarith)
  have hmu23 := rankTwoClassPairMultiplier_pos hsecond hthird hfirst
    (by linarith)
  -- the six collapses
  have h12a := rankTwoClassPairMultiplier_mul_readingSq tthird
    hfirstLt hsecondLt hr12a
  have h12b := rankTwoClassPairMultiplier_mul_readingSq tthird
    hsecondLt hfirstLt hr12b
  have h13a := rankTwoClassPairMultiplier_mul_readingSq tsecond
    hfirstLt hthirdLt hr13a
  have h13b := rankTwoClassPairMultiplier_mul_readingSq tsecond
    hthirdLt hfirstLt hr13b
  have h23a := rankTwoClassPairMultiplier_mul_readingSq tfirst
    hsecondLt hthirdLt hr23a
  have h23b := rankTwoClassPairMultiplier_mul_readingSq tfirst
    hthirdLt hsecondLt hr23b
  -- transport the swapped-argument multipliers to the stated ones
  rw [rankTwoClassPairMultiplier_comm tsecond tfirst tthird] at h12b
  rw [rankTwoClassPairMultiplier_comm tthird tfirst tsecond] at h13b
  rw [rankTwoClassPairMultiplier_comm tthird tsecond tfirst] at h23b
  -- the per-class marginal sums, cleared of `(1 - T_A)`
  have hone : (0:ℝ) < 1 - tfirst := by linarith
  have htwo : (0:ℝ) < 1 - tsecond := by linarith
  have hthree : (0:ℝ) < 1 - tthird := by linarith
  have hclass1 : rankTwoClassPairMultiplier tfirst tsecond tthird
        * afirstsecond ^ 2
      + rankTwoClassPairMultiplier tfirst tthird tsecond
        * afirstthird ^ 2 = tfirst := by
    have hcombined : (rankTwoClassPairMultiplier tfirst tsecond tthird
          * afirstsecond ^ 2
        + rankTwoClassPairMultiplier tfirst tthird tsecond
          * afirstthird ^ 2) * (1 - tfirst)
        = tfirst * (1 - tfirst) := by
      have hTsum : tfirst * tthird + tfirst * tsecond
          = tfirst * (1 - tfirst) := by linear_combination tfirst * hsum
      calc (rankTwoClassPairMultiplier tfirst tsecond tthird
            * afirstsecond ^ 2
          + rankTwoClassPairMultiplier tfirst tthird tsecond
            * afirstthird ^ 2) * (1 - tfirst)
          = rankTwoClassPairMultiplier tfirst tsecond tthird
              * afirstsecond ^ 2 * (1 - tfirst)
            + rankTwoClassPairMultiplier tfirst tthird tsecond
              * afirstthird ^ 2 * (1 - tfirst) := by ring
        _ = tfirst * tthird + tfirst * tsecond := by rw [h12a, h13a]
        _ = tfirst * (1 - tfirst) := hTsum
    exact mul_right_cancel₀ (ne_of_gt hone) hcombined
  have hclass2 : rankTwoClassPairMultiplier tfirst tsecond tthird
        * bfirstsecond ^ 2
      + rankTwoClassPairMultiplier tsecond tthird tfirst
        * asecondthird ^ 2 = tsecond := by
    have hcombined : (rankTwoClassPairMultiplier tfirst tsecond tthird
          * bfirstsecond ^ 2
        + rankTwoClassPairMultiplier tsecond tthird tfirst
          * asecondthird ^ 2) * (1 - tsecond)
        = tsecond * (1 - tsecond) := by
      have hTsum : tsecond * tthird + tsecond * tfirst
          = tsecond * (1 - tsecond) := by linear_combination tsecond * hsum
      calc (rankTwoClassPairMultiplier tfirst tsecond tthird
            * bfirstsecond ^ 2
          + rankTwoClassPairMultiplier tsecond tthird tfirst
            * asecondthird ^ 2) * (1 - tsecond)
          = rankTwoClassPairMultiplier tfirst tsecond tthird
              * bfirstsecond ^ 2 * (1 - tsecond)
            + rankTwoClassPairMultiplier tsecond tthird tfirst
              * asecondthird ^ 2 * (1 - tsecond) := by ring
        _ = tsecond * tthird + tsecond * tfirst := by rw [h12b, h23a]
        _ = tsecond * (1 - tsecond) := hTsum
    exact mul_right_cancel₀ (ne_of_gt htwo) hcombined
  have hclass3 : rankTwoClassPairMultiplier tfirst tthird tsecond
        * bfirstthird ^ 2
      + rankTwoClassPairMultiplier tsecond tthird tfirst
        * bsecondthird ^ 2 = tthird := by
    have hcombined : (rankTwoClassPairMultiplier tfirst tthird tsecond
          * bfirstthird ^ 2
        + rankTwoClassPairMultiplier tsecond tthird tfirst
          * bsecondthird ^ 2) * (1 - tthird)
        = tthird * (1 - tthird) := by
      have hTsum : tthird * tsecond + tthird * tfirst
          = tthird * (1 - tthird) := by linear_combination tthird * hsum
      calc (rankTwoClassPairMultiplier tfirst tthird tsecond
            * bfirstthird ^ 2
          + rankTwoClassPairMultiplier tsecond tthird tfirst
            * bsecondthird ^ 2) * (1 - tthird)
          = rankTwoClassPairMultiplier tfirst tthird tsecond
              * bfirstthird ^ 2 * (1 - tthird)
            + rankTwoClassPairMultiplier tsecond tthird tfirst
              * bsecondthird ^ 2 * (1 - tthird) := by ring
        _ = tthird * tsecond + tthird * tfirst := by rw [h13b, h23b]
        _ = tthird * (1 - tthird) := hTsum
    exact mul_right_cancel₀ (ne_of_gt hthree) hcombined
  -- one arithmetic-geometric step for each block
  have hAM12 : rankTwoClassPairMultiplier tfirst tsecond tthird
        * (afirstsecond * bfirstsecond) * (xfirst * xsecond)
      ≤ (rankTwoClassPairMultiplier tfirst tsecond tthird
          * (afirstsecond * xfirst) ^ 2
        + rankTwoClassPairMultiplier tfirst tsecond tthird
          * (bfirstsecond * xsecond) ^ 2) / 2 := by
    nlinarith [mul_nonneg hmu12.le
      (sq_nonneg (afirstsecond * xfirst - bfirstsecond * xsecond))]
  have hAM13 : rankTwoClassPairMultiplier tfirst tthird tsecond
        * (afirstthird * bfirstthird) * (xfirst * xthird)
      ≤ (rankTwoClassPairMultiplier tfirst tthird tsecond
          * (afirstthird * xfirst) ^ 2
        + rankTwoClassPairMultiplier tfirst tthird tsecond
          * (bfirstthird * xthird) ^ 2) / 2 := by
    nlinarith [mul_nonneg hmu13.le
      (sq_nonneg (afirstthird * xfirst - bfirstthird * xthird))]
  have hAM23 : rankTwoClassPairMultiplier tsecond tthird tfirst
        * (asecondthird * bsecondthird) * (xsecond * xthird)
      ≤ (rankTwoClassPairMultiplier tsecond tthird tfirst
          * (asecondthird * xsecond) ^ 2
        + rankTwoClassPairMultiplier tsecond tthird tfirst
          * (bsecondthird * xthird) ^ 2) / 2 := by
    nlinarith [mul_nonneg hmu23.le
      (sq_nonneg (asecondthird * xsecond - bsecondthird * xthird))]
  -- assemble: group by class, apply the marginal sums and the floors
  have hgroup : (rankTwoClassPairMultiplier tfirst tsecond tthird
        * (afirstsecond * xfirst) ^ 2
      + rankTwoClassPairMultiplier tfirst tsecond tthird
        * (bfirstsecond * xsecond) ^ 2) / 2
      + (rankTwoClassPairMultiplier tfirst tthird tsecond
          * (afirstthird * xfirst) ^ 2
        + rankTwoClassPairMultiplier tfirst tthird tsecond
          * (bfirstthird * xthird) ^ 2) / 2
      + (rankTwoClassPairMultiplier tsecond tthird tfirst
          * (asecondthird * xsecond) ^ 2
        + rankTwoClassPairMultiplier tsecond tthird tfirst
          * (bsecondthird * xthird) ^ 2) / 2
      = (tfirst * xfirst ^ 2 + tsecond * xsecond ^ 2
          + tthird * xthird ^ 2) / 2 := by
    linear_combination (xfirst ^ 2 / 2) * hclass1
      + (xsecond ^ 2 / 2) * hclass2 + (xthird ^ 2 / 2) * hclass3
  linarith [hAM12, hAM13, hAM23, hgroup, hm1, hm2, hm3]

/-- **THE SHARP RAY-SQUARE FORM.**  The masses of the half-mass bound can
sit at their Cauchy-Schwarz floors: the amplitude is at most half the
weighted sum of the squared scaled read-sums. -/
theorem classAmplitude_le_half_raySq
    {tfirst tsecond tthird : ℝ}
    {afirstsecond bfirstsecond afirstthird bfirstthird asecondthird
      bsecondthird xfirst xsecond xthird : ℝ}
    (hfirst : 0 < tfirst) (hsecond : 0 < tsecond) (hthird : 0 < tthird)
    (hsum : tfirst + tsecond + tthird = 1)
    (hr12a : afirstsecond ^ 2 * rankTwoClassPairDenom tfirst tsecond
      = tfirst * (1 - tsecond))
    (hr12b : bfirstsecond ^ 2 * rankTwoClassPairDenom tsecond tfirst
      = tsecond * (1 - tfirst))
    (hr13a : afirstthird ^ 2 * rankTwoClassPairDenom tfirst tthird
      = tfirst * (1 - tthird))
    (hr13b : bfirstthird ^ 2 * rankTwoClassPairDenom tthird tfirst
      = tthird * (1 - tfirst))
    (hr23a : asecondthird ^ 2 * rankTwoClassPairDenom tsecond tthird
      = tsecond * (1 - tthird))
    (hr23b : bsecondthird ^ 2 * rankTwoClassPairDenom tthird tsecond
      = tthird * (1 - tsecond)) :
    rankTwoClassPairMultiplier tfirst tsecond tthird
        * (afirstsecond * bfirstsecond) * (xfirst * xsecond)
      + rankTwoClassPairMultiplier tfirst tthird tsecond
        * (afirstthird * bfirstthird) * (xfirst * xthird)
      + rankTwoClassPairMultiplier tsecond tthird tfirst
        * (asecondthird * bsecondthird) * (xsecond * xthird)
      ≤ (tfirst * xfirst ^ 2 + tsecond * xsecond ^ 2
          + tthird * xthird ^ 2) / 2 :=
  classAmplitude_le_half_mass hfirst hsecond hthird hsum
    hr12a hr12b hr13a hr13b hr23a hr23b (le_refl _) (le_refl _) (le_refl _)

/-- **THE WINDOW CONSUMER.**  If the weighted ray-square sum stays below
`2 sigma - 1`, the amplitude stays below the margin `sigma - 1/2`. -/
theorem classAmplitude_lt_margin_of_window
    {tfirst tsecond tthird sigma : ℝ}
    {afirstsecond bfirstsecond afirstthird bfirstthird asecondthird
      bsecondthird xfirst xsecond xthird : ℝ}
    (hfirst : 0 < tfirst) (hsecond : 0 < tsecond) (hthird : 0 < tthird)
    (hsum : tfirst + tsecond + tthird = 1)
    (hr12a : afirstsecond ^ 2 * rankTwoClassPairDenom tfirst tsecond
      = tfirst * (1 - tsecond))
    (hr12b : bfirstsecond ^ 2 * rankTwoClassPairDenom tsecond tfirst
      = tsecond * (1 - tfirst))
    (hr13a : afirstthird ^ 2 * rankTwoClassPairDenom tfirst tthird
      = tfirst * (1 - tthird))
    (hr13b : bfirstthird ^ 2 * rankTwoClassPairDenom tthird tfirst
      = tthird * (1 - tfirst))
    (hr23a : asecondthird ^ 2 * rankTwoClassPairDenom tsecond tthird
      = tsecond * (1 - tthird))
    (hr23b : bsecondthird ^ 2 * rankTwoClassPairDenom tthird tsecond
      = tthird * (1 - tsecond))
    (hwindow : tfirst * xfirst ^ 2 + tsecond * xsecond ^ 2
        + tthird * xthird ^ 2 < 2 * sigma - 1) :
    rankTwoClassPairMultiplier tfirst tsecond tthird
        * (afirstsecond * bfirstsecond) * (xfirst * xsecond)
      + rankTwoClassPairMultiplier tfirst tthird tsecond
        * (afirstthird * bfirstthird) * (xfirst * xthird)
      + rankTwoClassPairMultiplier tsecond tthird tfirst
        * (asecondthird * bsecondthird) * (xsecond * xthird)
      < sigma - 1 / 2 := by
  have h := classAmplitude_le_half_raySq hfirst hsecond hthird hsum
    hr12a hr12b hr13a hr13b hr23a hr23b
    (xfirst := xfirst) (xsecond := xsecond) (xthird := xthird)
  linarith

end Gtz
