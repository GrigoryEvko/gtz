/-
# The gradient-span law split by count, with the weight equations dropped at counts seven to nine

`Gtz/Wave/GradientSpanCrossLaw.lean` states `GradientSpanCrossLawSixThree` for cruxes with at
most nine argmax triples, under the full annihilator package: the tight directions, the
assembly diagonal `sum_T mu_T y_T^2 = 1/6` (the weight equations), the weight-kernel clause,
the nonnegative multipliers of sum one, the weight sum, and the commutation of the chart
with the multiplier assembly.

**What the adversaries decided.** On the locus where only the weight equations are dropped
(tightness, chart stationarity `Gamma mu = 0`, `mu >= 0` of sum one, the strict floor), the
multiplier-averaged cross sum has no positive value at counts seven, eight and nine
(`scratchpad/fakecrux/logs/qlf_adv_c7_f1e-2.log`, `qlf_adv_c8_f1e-2.log`,
`qlf_adv_c9_f1e-2.log`, largest verified values `-0.030`, `-0.014`, `-0.016`), while at
count six it turns positive at the light-atom boundary (`qlf_adv_c6_f1e-2.log`, `+0.020`).
So the weight equations are load-bearing only at count six.

**The split.** `GradientSpanCrossLawAtMostSix` is the law with the bound six.
`GradientSpanCrossLawRelaxedSevenToNine` is the law at counts seven to nine with the two
weight hypotheses removed: it has fewer objects and it is what the relaxed locus supports.
Together they give the law up to nine (`gradientSpanCrossLawSixThree_of_atMostSix_of_relaxed`),
and with the count-nine strong law the relaxed piece is needed only at seven and eight.
-/
import Mathlib
import Gtz.Wave.StrongDescentAtCount

namespace Gtz

open Matrix

/-- **THE GRADIENT-SPAN LAW UP TO SIX ACTIVE BLOCKS.** -/
def GradientSpanCrossLawAtMostSix : Prop :=
  ∀ crux : SixThreeCrux,
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
        direction = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart) →
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 6 →
      ∃ (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
        (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ)
        (basis : Fin 3 × Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (span : Finset (Fin 3 × Fin 3)),
        frameVᵀ * frameV = 1
          ∧ frameV * frameVᵀ = (chartPointOfDesign crux.design).chart
          ∧ frameKᵀ * frameK = 1
          ∧ frameVᵀ * frameK = 0
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              IsEBRowPseudoInverse
                (chartShiftedGap (chartPointOfDesign crux.design).chart
                  (chartPointOfDesign crux.design).weight
                  (chartObjective (chartPointOfDesign crux.design)))
                triple (tightDir triple) (inv triple))
          ∧ (∀ k l, frobeniusPairing (basis k) (basis l) = if k = l then 1 else 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∃ coef : Fin 3 × Fin 3 → ℝ,
                Matrix.vecMulVec (frameKᵀ *ᵥ tightDir triple) (frameVᵀ *ᵥ tightDir triple)
                  = ∑ k ∈ span, coef k • basis k)
          ∧ 8 * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                multiplier triple
                  * ownGradientQuantity (chartPointOfDesign crux.design).weight
                    (chartObjective (chartPointOfDesign crux.design)) (inv triple)
                    (tightDir triple)
              < ∑ k ∈ span,
                  ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                    multiplier triple
                      * ebRowCrossTerm (chartPointOfDesign crux.design).chart
                        (frameK * basis k * frameVᵀ - frameV * (basis k)ᵀ * frameKᵀ)
                        (inv triple) (tightDir triple)

/-- **THE RELAXED GRADIENT-SPAN LAW AT COUNTS SEVEN TO NINE**: the weight equations (the
assembly diagonal) and the weight-kernel clause are not assumed. -/
def GradientSpanCrossLawRelaxedSevenToNine : Prop :=
  ∀ crux : SixThreeCrux,
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart) →
      7 ≤ (chartArgmaxFamily (chartPointOfDesign crux.design)).card →
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 9 →
      ∃ (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
        (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ)
        (basis : Fin 3 × Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (span : Finset (Fin 3 × Fin 3)),
        frameVᵀ * frameV = 1
          ∧ frameV * frameVᵀ = (chartPointOfDesign crux.design).chart
          ∧ frameKᵀ * frameK = 1
          ∧ frameVᵀ * frameK = 0
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              IsEBRowPseudoInverse
                (chartShiftedGap (chartPointOfDesign crux.design).chart
                  (chartPointOfDesign crux.design).weight
                  (chartObjective (chartPointOfDesign crux.design)))
                triple (tightDir triple) (inv triple))
          ∧ (∀ k l, frobeniusPairing (basis k) (basis l) = if k = l then 1 else 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∃ coef : Fin 3 × Fin 3 → ℝ,
                Matrix.vecMulVec (frameKᵀ *ᵥ tightDir triple) (frameVᵀ *ᵥ tightDir triple)
                  = ∑ k ∈ span, coef k • basis k)
          ∧ 8 * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                multiplier triple
                  * ownGradientQuantity (chartPointOfDesign crux.design).weight
                    (chartObjective (chartPointOfDesign crux.design)) (inv triple)
                    (tightDir triple)
              < ∑ k ∈ span,
                  ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                    multiplier triple
                      * ebRowCrossTerm (chartPointOfDesign crux.design).chart
                        (frameK * basis k * frameVᵀ - frameV * (basis k)ᵀ * frameKᵀ)
                        (inv triple) (tightDir triple)

/-- **THE COUNT SPLIT.**  The law up to six with the weight equations, and the relaxed law at
seven to nine, give the law up to nine. -/
theorem gradientSpanCrossLawSixThree_of_atMostSix_of_relaxed
    (hsix : GradientSpanCrossLawAtMostSix) (hrelaxed : GradientSpanCrossLawRelaxedSevenToNine) :
    GradientSpanCrossLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  rcases Nat.lt_or_ge (chartArgmaxFamily (chartPointOfDesign crux.design)).card 7 with hlt | hge
  · exact hsix crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute (Nat.lt_succ_iff.mp hlt)
  · exact hrelaxed crux tightDir multiplier htight hnonneg hmulSum hweightSum hcommute hge hcount

/-- **THE CHAIN**: the two pieces give the flat-critical descent law. -/
theorem flatCriticalDescentLawSixThree_of_atMostSix_of_relaxed
    (hsix : GradientSpanCrossLawAtMostSix) (hrelaxed : GradientSpanCrossLawRelaxedSevenToNine) :
    FlatCriticalDescentLawSixThree :=
  flatCriticalDescentLawSixThree_of_gradientSpan
    (gradientSpanCrossLawSixThree_of_atMostSix_of_relaxed hsix hrelaxed)

end Gtz

