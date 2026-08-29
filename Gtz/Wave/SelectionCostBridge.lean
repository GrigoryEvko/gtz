/-
# From the six-jaw chart bound to the product-multiplier cost

The incidence-free theorem proves

```
  3 k^2 + 2 V_beta + 2 V_gamma <= 1.
```

This is exactly the product certificate inequality.  The class leverage laws
make the common moment amplitude `k^2/2`, while weighted expansion of the five
axis readings gives energy `k^2 + V_beta + V_gamma`.  Thus, for
`sigma = 1 - energy`, the six-jaw conclusion is

```
  amplitude <= sigma - 1/2.
```

The final generic lemma turns this into `productCost <= sigma` using the
already-landed cost identity `productCost = 1-sigma+2 amplitude`.  Equality is
left visible: excluding it is the collapse/wedge obligation, not hidden in this
bridge.
-/
import Gtz.Wave.SelectionSixJaw
import Gtz.Wave.SpikeClassMomentAmplitude

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-- The non-strict product-cost consumer.  The strict sibling was already
landed in `SpikeProductMultiplierIdentity`. -/
theorem spikeProductCrossCost_le_sigma_of_amplitude_le
    {cost amplitude sigma : ℝ}
    (hcost : cost = 1 - sigma + 2*amplitude)
    (hamplitude : amplitude ≤ sigma - 1/2) :
    cost ≤ sigma := by
  rw [hcost]
  linarith

/-- **THE CANONICAL MOMENT SCALE HAS AMPLITUDE `k^2/2`.** -/
theorem selectionMomentAmplitude_eq_half_k_sq
    {classWeight a k classMoment amplitude : ℝ}
    (hweight : 0 < classWeight) (ha : 0 < a)
    (hclass : (2*a^2+1)*classWeight = 1)
    (hmoment : classMoment = classWeight*k*a)
    (hamplitude : classMoment^2
      = amplitude*classWeight*(1-classWeight)) :
    amplitude = k^2/2 := by
  have hgap : 1-classWeight = 2*a^2*classWeight := by
    nlinarith [hclass]
  have hfactor : 0 < 2*a^2*classWeight^2 := by positivity
  rw [hmoment, hgap] at hamplitude
  have hzero : 2*a^2*classWeight^2*(amplitude-k^2/2) = 0 := by
    nlinarith [hamplitude]
  rcases mul_eq_zero.mp hzero with hbad | hresult
  · exact absurd hbad (ne_of_gt hfactor)
  · linarith

/-- **THE FIVE AXIS READINGS HAVE ENERGY `k^2+V_beta+V_gamma`.** -/
theorem selectionStratum_axisEnergy_eq
    {firstWeight secondWeight thirdWeight a b g k dl et r1 r3 : ℝ}
    (hfirstClass : (2*a^2+1)*firstWeight = 1)
    (hsecondClass : (2*b^2+1)*secondWeight = 1)
    (hthirdClass : (2*g^2+1)*thirdWeight = 1)
    (hweightSum : firstWeight+secondWeight+thirdWeight = 1) :
    firstWeight*(k*a)^2
        + r1*secondWeight*(-(k*b)+(1-r1)*dl)^2
        + (1-r1)*secondWeight*(-(k*b)-r1*dl)^2
        + r3*thirdWeight*(-(k*g)+(1-r3)*et)^2
        + (1-r3)*thirdWeight*(-(k*g)-r3*et)^2
      = k^2 + secondWeight*r1*(1-r1)*dl^2
          + thirdWeight*r3*(1-r3)*et^2 := by
  have hmeanCoefficient :
      firstWeight*a^2 + secondWeight*b^2 + thirdWeight*g^2 = 1 := by
    nlinarith [hfirstClass, hsecondClass, hthirdClass, hweightSum]
  calc
    firstWeight*(k*a)^2
          + r1*secondWeight*(-(k*b)+(1-r1)*dl)^2
          + (1-r1)*secondWeight*(-(k*b)-r1*dl)^2
          + r3*thirdWeight*(-(k*g)+(1-r3)*et)^2
          + (1-r3)*thirdWeight*(-(k*g)-r3*et)^2
        = k^2*(firstWeight*a^2 + secondWeight*b^2 + thirdWeight*g^2)
            + secondWeight*r1*(1-r1)*dl^2
            + thirdWeight*r3*(1-r3)*et^2 := by ring
    _ = k^2 + secondWeight*r1*(1-r1)*dl^2
          + thirdWeight*r3*(1-r3)*et^2 := by rw [hmeanCoefficient]; ring

/-- **THE SIX ACTUAL REFUSALS IMPLY THE PRODUCT AMPLITUDE MARGIN.**

The hypotheses after the six determinants are only the semantic identities
supplied by the classified boundary: the three class leverage laws, the first
class moment on the canonical ray, the common-amplitude equation, and the
definition of the missing spike share through the five axis energies. -/
theorem selectionStratum_sixJaw_amplitude_le_margin
    {a b g k dl et r1 r3
      firstWeight secondWeight thirdWeight firstMoment amplitude sigma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hfirstWeight : 0 < firstWeight)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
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
    amplitude ≤ sigma - 1/2 := by
  have hcertificate := selectionStratum_sixJaw_certificate_le_one
    ha hb hg hk hr1zero hr1one hr3zero hr3one hexcess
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
