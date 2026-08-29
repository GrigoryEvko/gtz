/-
# Axis-sign symmetry of the selection jaw

Reversing the defect axis negates all five axis readings.  In chart
coordinates this is `(k, dl, et) -> (-k, -dl, -et)`.  Full excesses,
pairings, and triple gap determinants are unchanged.  Consequently the strict
six-jaw theorem needs only `k != 0`, not a preselected positive axis.
-/
import Gtz.Wave.SelectionDefectShadowDesign

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- All five chart readings negate under simultaneous axis reversal. -/
theorem selectionStratumReading_neg_axis
    (a b g k dl et r1 r3 : ℝ) (label : Fin 5) :
    selectionStratumReading a b g (-k) (-dl) (-et) r1 r3 label
      = -selectionStratumReading a b g k dl et r1 r3 label := by
  fin_cases label <;> simp [selectionStratumReading] <;> ring

/-- Full leverage excess is axis-sign invariant. -/
theorem selectionStratumFullExcess_neg_axis
    (a b g k dl et r1 r3 : ℝ) (label : Fin 5) :
    selectionStratumFullExcess a b g (-k) (-dl) (-et) r1 r3 label
      = selectionStratumFullExcess a b g k dl et r1 r3 label := by
  rw [selectionStratumFullExcess, selectionStratumFullExcess,
    selectionStratumReading_neg_axis]
  ring

/-- Full pairings are axis-sign invariant. -/
theorem selectionStratumFullPairing_neg_axis
    (a b g k dl et r1 r3 : ℝ) (left right : Fin 5) :
    selectionStratumFullPairing a b g (-k) (-dl) (-et) r1 r3 left right
      = selectionStratumFullPairing a b g k dl et r1 r3 left right := by
  rw [selectionStratumFullPairing, selectionStratumFullPairing,
    selectionStratumReading_neg_axis, selectionStratumReading_neg_axis]
  ring

/-- Every semantic triple determinant is axis-sign invariant. -/
theorem selectionStratumTripleDet_neg_axis
    (a b g k dl et r1 r3 : ℝ) (first second third : Fin 5) :
    selectionStratumTripleDet a b g (-k) (-dl) (-et) r1 r3 first second third
      = selectionStratumTripleDet a b g k dl et r1 r3 first second third := by
  rw [selectionStratumTripleDet, selectionStratumTripleDet,
    selectionStratumFullExcess_neg_axis,
    selectionStratumFullExcess_neg_axis,
    selectionStratumFullExcess_neg_axis,
    selectionStratumFullPairing_neg_axis,
    selectionStratumFullPairing_neg_axis,
    selectionStratumFullPairing_neg_axis]

/-- **THE STRICT SIX-JAW CERTIFICATE REQUIRES ONLY A NONZERO MOMENT SCALE.** -/
theorem selectionStratum_sixJaw_certificate_lt_one_of_k_ne_zero
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : k ≠ 0)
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
  rcases lt_or_gt_of_ne hk.symm with hkpos | hkneg
  · exact selectionStratum_sixJaw_certificate_lt_one ha hb hg hkpos hdl het
      hr1zero hr1one hr3zero hr3one hexcess hbeta hgamma h11 h12 h21 h22
  · have hnegK : 0 < -k := neg_pos.mpr hkneg
    have hnegDl : -dl ≠ 0 := neg_ne_zero.mpr hdl
    have hnegEt : -et ≠ 0 := neg_ne_zero.mpr het
    have hbetaNeg :
        selectionStratumTripleDet a b g (-k) (-dl) (-et) r1 r3 0 1 2 ≤ 0 := by
      rw [selectionStratumTripleDet_neg_axis]
      exact hbeta
    have hgammaNeg :
        selectionStratumTripleDet a b g (-k) (-dl) (-et) r1 r3 0 3 4 ≤ 0 := by
      rw [selectionStratumTripleDet_neg_axis]
      exact hgamma
    have h11Neg :
        selectionStratumTripleDet a b g (-k) (-dl) (-et) r1 r3 0 1 3 ≤ 0 := by
      rw [selectionStratumTripleDet_neg_axis]
      exact h11
    have h12Neg :
        selectionStratumTripleDet a b g (-k) (-dl) (-et) r1 r3 0 1 4 ≤ 0 := by
      rw [selectionStratumTripleDet_neg_axis]
      exact h12
    have h21Neg :
        selectionStratumTripleDet a b g (-k) (-dl) (-et) r1 r3 0 2 3 ≤ 0 := by
      rw [selectionStratumTripleDet_neg_axis]
      exact h21
    have h22Neg :
        selectionStratumTripleDet a b g (-k) (-dl) (-et) r1 r3 0 2 4 ≤ 0 := by
      rw [selectionStratumTripleDet_neg_axis]
      exact h22
    have hresult := selectionStratum_sixJaw_certificate_lt_one
      ha hb hg hnegK hnegDl hnegEt hr1zero hr1one hr3zero hr3one hexcess
      hbetaNeg hgammaNeg h11Neg h12Neg h21Neg h22Neg
    simpa only [neg_sq] using hresult

/-- The classified cubic law is equivalently the sum-one law for the three
class weights. -/
theorem selectionStratum_reciprocal_classWeights_sum_one
    {a b g : ℝ}
    (hexcess : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    1/(2*a^2+1) + 1/(2*b^2+1) + 1/(2*g^2+1) = 1 := by
  have haDenom : 2*a^2+1 ≠ 0 := by positivity
  have hbDenom : 2*b^2+1 ≠ 0 := by positivity
  have hgDenom : 2*g^2+1 ≠ 0 := by positivity
  field_simp [haDenom, hbDenom, hgDenom]
  nlinarith [hexcess]

/-- **ZERO MOMENT IS ALREADY STRICTLY INSIDE THE SIX-JAW MARGIN.**

At `k=0`, each doubled-class refusal bounds its own contrast energy by one.
The two corresponding reciprocal class weights sum strictly below one because
the singleton class weight is positive. -/
theorem selectionStratum_sixJaw_certificate_lt_one_of_k_eq_zero
    {a b g dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hr1zero : 0 < r1) (hr1one : r1 < 1)
    (hr3zero : 0 < r3) (hr3one : r3 < 1)
    (hexcess : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hbeta : selectionStratumTripleDet a b g 0 dl et r1 r3 0 1 2 ≤ 0)
    (hgamma : selectionStratumTripleDet a b g 0 dl et r1 r3 0 3 4 ≤ 0) :
    3*(0:ℝ)^2 + 2*((r1*(1-r1)*dl^2)/(2*b^2+1))
        + 2*((r3*(1-r3)*et^2)/(2*g^2+1)) < 1 := by
  have hbetaForm : selectionStratumTripleDet a b g 0 dl et r1 r3 0 1 2
      = -a^2*(1-2*r1*(1-r1)*dl^2) := by
    rw [selectionStratumTripleDet_zero_one_two, stratumWDet]
    ring
  have hgammaForm : selectionStratumTripleDet a b g 0 dl et r1 r3 0 3 4
      = -a^2*(1-2*r3*(1-r3)*et^2) := by
    rw [selectionStratumTripleDet_zero_three_four, stratumMirrorDet]
    ring
  rw [hbetaForm] at hbeta
  rw [hgammaForm] at hgamma
  have haSq : 0 < a^2 := sq_pos_of_pos ha
  have hbetaBound : 2*r1*(1-r1)*dl^2 ≤ 1 := by
    by_contra hnot
    push Not at hnot
    have hpositive : 0 < -a^2*(1-2*r1*(1-r1)*dl^2) := by
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos haSq) (by linarith)
    linarith
  have hgammaBound : 2*r3*(1-r3)*et^2 ≤ 1 := by
    by_contra hnot
    push Not at hnot
    have hpositive : 0 < -a^2*(1-2*r3*(1-r3)*et^2) := by
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos haSq) (by linarith)
    linarith
  have haWeightPos : 0 < 1/(2*a^2+1) := by positivity
  have hbDenom : 0 < 2*b^2+1 := by positivity
  have hgDenom : 0 < 2*g^2+1 := by positivity
  have hweightSum := selectionStratum_reciprocal_classWeights_sum_one hexcess
  have htwoWeightLt : 1/(2*b^2+1)+1/(2*g^2+1) < 1 := by
    linarith
  have hbetaTerm : 2*((r1*(1-r1)*dl^2)/(2*b^2+1)) ≤ 1/(2*b^2+1) := by
    calc
      _ = (2*r1*(1-r1)*dl^2)/(2*b^2+1) := by ring
      _ ≤ 1/(2*b^2+1) :=
        (div_le_div_iff_of_pos_right hbDenom).2 hbetaBound
  have hgammaTerm : 2*((r3*(1-r3)*et^2)/(2*g^2+1)) ≤ 1/(2*g^2+1) := by
    calc
      _ = (2*r3*(1-r3)*et^2)/(2*g^2+1) := by ring
      _ ≤ 1/(2*g^2+1) :=
        (div_le_div_iff_of_pos_right hgDenom).2 hgammaBound
  norm_num
  linarith

/-- **THE STRICT SIX-JAW CERTIFICATE HOLDS FOR EVERY REAL MOMENT SCALE.** -/
theorem selectionStratum_sixJaw_certificate_lt_one_all_k
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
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
  by_cases hk : k = 0
  · subst k
    exact selectionStratum_sixJaw_certificate_lt_one_of_k_eq_zero
      ha hb hg hr1zero hr1one hr3zero hr3one hexcess hbeta hgamma
  · exact selectionStratum_sixJaw_certificate_lt_one_of_k_ne_zero
      ha hb hg hk hdl het hr1zero hr1one hr3zero hr3one hexcess
      hbeta hgamma h11 h12 h21 h22

end Gtz
