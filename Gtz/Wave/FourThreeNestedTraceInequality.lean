/-
# One limiting physical-trace inequality from a nested corrected package

This module composes the three sequence-level inputs already in the kernel:

* the positive-scaled recentered determinant slope of a total `(4,3)` triple;
* the determinant slope after adding both corrected-merge perturbations; and
* eventual nonpositivity of the complete physical package.

The conclusion is one of the four scalar inequalities consumed by the
physical-trace asymmetric two-split kill.
-/
import Gtz.Wave.FourThreeRecenteredDetSlope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Filter Topology

/-- **EVENTUAL PACKAGE REFUSAL GIVES THE LIMITING TRACE INEQUALITY.** -/
theorem fourThree_nestedTrace_nonpos_of_eventually_package
    (base : WeightedDesign 4 3) (hbaseTie : IsTie base)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection base left right = coVector left*coVector right)
    (excluded : Fin 4)
    (moving tiePath : ℕ → WeightedDesign 4 3)
    (hatom : ∀ label, Tendsto (fun n => (moving n).atom label)
      atTop (nhds (base.atom label)))
    (hmovingProjection : Tendsto (fun n => projectionOfDesign (moving n))
      atTop (nhds (projectionOfDesign base)))
    (htieProjection : Tendsto (fun n => projectionOfDesign (tiePath n))
      atTop (nhds (projectionOfDesign base)))
    (htieWeight : Tendsto (fun n => (tiePath n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (moving n).weight = (tiePath n).weight)
    {commonScale : ℕ → ℝ} (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    {direction : Matrix (Fin 4) (Fin 4) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (moving n)) (projectionOfDesign (tiePath n))
        (commonScale n)) atTop (nhds direction))
    (htieGap : ∀ n,
      (subsetSum (tiePath n) (fourThreeTotalTriple excluded)-1).det = 0)
    {frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : Tendsto frame atTop (nhds 1))
    {firstPerturbation secondPerturbation :
      ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    {firstLimit secondLimit : Matrix (Fin 3) (Fin 3) ℝ}
    (hfirst : Tendsto
      (fun n => (commonScale n)⁻¹ • firstPerturbation n)
      atTop (nhds firstLimit))
    (hsecond : Tendsto
      (fun n => (commonScale n)⁻¹ • secondPerturbation n)
      atTop (nhds secondLimit))
    (hnonpos : ∀ᶠ n in atTop,
      ((subsetSum (moving n) (fourThreeTotalTriple excluded)-1)
          + secondPerturbation n
          + (frame n)ᵀ * firstPerturbation n * frame n).det ≤ 0) :
    fourThreeDeterminantScale base excluded
          * chartTangentSlope (fourThreeUnitNullRow coVector excluded)
              direction 0
      + Matrix.trace
          ((subsetSum base (fourThreeTotalTriple excluded)-1).adjugate
            * secondLimit)
      + Matrix.trace
          ((subsetSum base (fourThreeTotalTriple excluded)-1).adjugate
            * firstLimit) ≤ 0 := by
  let selected := fourThreeTotalTriple excluded
  let baseGap := subsetSum base selected-1
  let basePath : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    subsetSum (moving n) selected-1
  have hbasePath : Tendsto basePath atTop (nhds baseGap) := by
    have hsum := tendsto_subsetSum_of_forall_atom base moving hatom selected
    simpa only [basePath, baseGap] using hsum.sub tendsto_const_nhds
  have hbaseSlope := tendsto_fourThree_recenteredTotalGapDet_div_scale
    base hbaseTie coVector hcoUnit hcoEntry excluded moving tiePath
      hmovingProjection htieProjection htieWeight hsameWeight
      hscalePos hscale hsecant htieGap
  have hlimit := tendsto_det_add_nestedPerturbations_div_scale_split
    basePath hbasePath hscalePos hscale hframe hfirst hsecond
      (by simpa only [basePath] using hbaseSlope)
  apply le_of_tendsto hlimit
  filter_upwards [hnonpos] with n hn
  exact div_nonpos_of_nonpos_of_nonneg hn (hscalePos n).le

end Gtz
