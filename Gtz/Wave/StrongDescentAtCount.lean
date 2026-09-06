/-
# The strong descent law at one active count

`Gtz/Wave/ChartSecondOrderDescent.lean` states the strong form of the descent law:
`SecondOrderDescentLawSixThree`, every crux carries a `SecondOrderDescentCertificate`, one
chart direction that is flat at every argmax triple and descends at every argmax triple, with
no multiplier average. As a law of the stationarity equations the strong form is false: an
exact datum with ten active blocks has no direction that descends at every block
(`scratchpad/GOAL_LEDGER.md`). At count nine it is a law of the population: the full block
form is negative definite on the chart-flat space at every active block at 15 of 15 count-nine
stationary data (`scratchpad/fakecrux/logs/qcoord_ninefull.log`, largest eigenvalue
`-0.0168 .. -0.199`, the flat space a line at 14 of them), while the cross part alone is not
(4 of 15 fail, `qcoord_nineblock.log`), and at count six the strong form fails at every datum.

**The rung.** `StrongDescentLawAtCount count` restricts the strong law to the cruxes whose
argmax family has exactly `count` triples. It is strictly weaker than the all-count law
(`strongDescentLawAtCount_of_secondOrderDescentLaw`), and it excludes that count outright
through the landed contradiction `SixThreeCrux.false_of_secondOrderDescentCertificate`
(`isSixThreeActiveCountExcluded_of_strongDescentLawAtCount`). `NineStrongDescentLawSixThree`
is the count-nine instance, the one the population supports, and it gives
`IsSixThreeActiveCountExcluded 9` with no multiplier, no assembly and no range condition
(`isSixThreeActiveCountExcluded_nine_of_strongDescent`).

**What it changes.** The trace-law branch (`GradientSpanCrossLawSixThree` and its chain) is
stated for cruxes with at most nine active blocks. With count nine excluded on its own, that
branch needs only the cruxes with at most eight, and the count-nine wall becomes a
multiplier-free statement about one flat line.
-/
import Mathlib
import Gtz.Wave.GradientSpanCrossLaw
import Gtz.Quantitative.SixThreeIndexLadderSpine

namespace Gtz

open Matrix

/-- **THE STRONG DESCENT LAW AT ONE COUNT.**  Every crux with exactly `count` argmax triples
carries a second-order descent certificate. -/
def StrongDescentLawAtCount (count : ℕ) : Prop :=
  ∀ crux : SixThreeCrux,
    (chartArgmaxFamily (chartPointOfDesign crux.design)).card = count →
      Nonempty (SecondOrderDescentCertificate crux)

/-- The all-count strong law gives the strong law at every count. -/
theorem strongDescentLawAtCount_of_secondOrderDescentLaw
    (hlaw : SecondOrderDescentLawSixThree) (count : ℕ) : StrongDescentLawAtCount count :=
  fun crux _ => hlaw crux

/-- **THE EXCLUSION.**  The strong law at a count excludes that count, by the landed
contradiction of a certificate with the crux. -/
theorem isSixThreeActiveCountExcluded_of_strongDescentLawAtCount {count : ℕ}
    (hlaw : StrongDescentLawAtCount count) : IsSixThreeActiveCountExcluded count :=
  fun crux hcount => (hlaw crux hcount).elim crux.false_of_secondOrderDescentCertificate

/-- **THE COUNT-NINE STRONG LAW**, the instance that the population supports at 15 of 15
data. -/
def NineStrongDescentLawSixThree : Prop := StrongDescentLawAtCount 9

/-- Count nine is excluded by its strong law. -/
theorem isSixThreeActiveCountExcluded_nine_of_strongDescent
    (hlaw : NineStrongDescentLawSixThree) : IsSixThreeActiveCountExcluded 9 :=
  isSixThreeActiveCountExcluded_of_strongDescentLawAtCount hlaw

/-- **A LAW BELOW A COUNT AND THE EXCLUSION OF THAT COUNT** give the law up to that count.
The count bound of a Prop stated for cruxes with at most `bound` argmax triples drops by one
when `bound` itself is excluded. -/
theorem forall_card_le_succ_of_le_of_excluded {bound : ℕ} {motive : SixThreeCrux → Prop}
    (hbelow : ∀ crux : SixThreeCrux,
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ bound → motive crux)
    (hexcluded : IsSixThreeActiveCountExcluded (bound + 1)) :
    ∀ crux : SixThreeCrux,
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ bound + 1 → motive crux := by
  intro crux hcard
  rcases Nat.lt_or_ge (chartArgmaxFamily (chartPointOfDesign crux.design)).card (bound + 1)
    with hlt | hge
  · exact hbelow crux (Nat.lt_succ_iff.mp hlt)
  · exact absurd (le_antisymm hcard hge) (hexcluded crux)

/-- **THE GRADIENT-SPAN LAW UP TO EIGHT ACTIVE BLOCKS**: `GradientSpanCrossLawSixThree` with the
count bound `8` in place of `9`. -/
def GradientSpanCrossLawAtMostEight : Prop :=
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
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 8 →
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

/-- **THE COUNT BOUND DROPS TO EIGHT** when count nine is excluded on its own: the gradient-span
law up to eight blocks and the exclusion of count nine give the gradient-span law up to nine. -/
theorem gradientSpanCrossLawSixThree_of_atMostEight_of_excludedNine
    (hbelow : GradientSpanCrossLawAtMostEight) (hnine : IsSixThreeActiveCountExcluded 9) :
    GradientSpanCrossLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  rcases Nat.lt_or_ge (chartArgmaxFamily (chartPointOfDesign crux.design)).card 9 with hlt | hge
  · exact hbelow crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute (Nat.lt_succ_iff.mp hlt)
  · exact absurd (le_antisymm hcount hge) (hnine crux)

/-- **THE CHAIN WITH THE STRONG LAW AT NINE**: the gradient-span law up to eight blocks and the
strong descent law at count nine give the flat-critical descent law. -/
theorem flatCriticalDescentLawSixThree_of_atMostEight_of_nineStrong
    (hbelow : GradientSpanCrossLawAtMostEight) (hnine : NineStrongDescentLawSixThree) :
    FlatCriticalDescentLawSixThree :=
  flatCriticalDescentLawSixThree_of_gradientSpan
    (gradientSpanCrossLawSixThree_of_atMostEight_of_excludedNine hbelow
      (isSixThreeActiveCountExcluded_nine_of_strongDescent hnine))

end Gtz

