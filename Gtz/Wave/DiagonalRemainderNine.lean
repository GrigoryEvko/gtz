/-
# The count-nine flat direction as a diagonal part and a remainder

`Gtz/Wave/ChartSecondOrderDescent.lean` gives the diagonal-induced identity: at the skew
`K_h = (D_h P - P D_h) / 2`, weight direction zero and the test vectors `- h ⊙ y_T`, the
multiplier average of the straight second coefficients is `- 4 h^T Q h`, with
`Q = (P Xi P) ∘ (1 - P)` positive semidefinite. The identity uses no flatness. What is missing
at count nine is flatness alone: the chart-flat space is one line at 14 of the 15 count-nine
stationary data, and its direction `X*` is not in the diagonal family. The projection `X_h` of
`X*` onto the family has norm `0.985` to `1.000` (`scratchpad/fakecrux/logs/qcoord_ninediag.log`),
and the remainder `R = X* - X_h` is essential: the pair family `(K_h, dt)` with a weight
direction and no remainder has a positive second-order average on its whole two-dimensional
flat set at the count-nine datum `nc_r4_1310`, with the exact block pseudo-inverses
(`scratchpad/fakecrux/logs/qmain_diagpair.log`, least value `+0.0246`).

**The identity.** For any skew remainder `R`, with the test vectors `- h ⊙ y_T`,

    avg(K_h + R) = - 4 h^T Q h + [Curv(K_h + R) - Curv(K_h)] - 2 sum_c h_c (Xi S_R)_cc,

where `Curv` is the multiplier average of the straight curvature and `S_R` the slope matrix of
`R` at weight direction zero (`averageStraightCoefficient_diagonalRemainder_eq`). The proof is
the diagonal-test collapse at `K_h + R` and at `K_h`, the linearity of the slope matrix in the
skew, and the landed value `- 4 h^T Q h` at `K_h`.

**The rung.** `DiagonalRemainderLawNine`: at every crux with the annihilator package and
active count nine, some `h` and some skew `R` make `K_h + R` flat on every active block, and
the remainder terms are less than `4 h^T Q h`. `FlatCriticalDescentLawAtCount 9` is the
count-nine restriction of `FlatCriticalDescentLawSixThree`, and
`flatCriticalDescentLawAtCount_nine_of_diagonalRemainder` proves it from the rung with the
witness `(K_h + R, - h ⊙ y_T)`. `flatCriticalDescentLawSixThree_of_atMostEight_of_nine`
assembles the flat-critical law from its part up to eight blocks and its count-nine part.

**The measured record.** At the 14 count-nine data with a one-dimensional flat space the test
average at `X*` with the test vectors `- h ⊙ y_T` is negative at 14 of 14, the identity holds
to `1e-61`, and the remainder terms are small against `4 h^T Q h`
(`scratchpad/fakecrux/logs/qcoord_ninerem.log`).
-/
import Mathlib
import Gtz.Wave.ChartSecondOrderDescent

namespace Gtz

open Matrix

/-- The slope matrix at weight direction zero is additive in the skew. -/
theorem chartSlopeMatrix_add_zero (projection skew other : Matrix (Fin 6) (Fin 6) ℝ) :
    chartSlopeMatrix projection (skew + other) 0
      = chartSlopeMatrix projection skew 0 + chartSlopeMatrix projection other 0 := by
  have hdiagonalZero : Matrix.diagonal (0 : Fin 6 → ℝ) = 0 := Matrix.diagonal_zero
  simp only [chartSlopeMatrix, hdiagonalZero, sub_zero, Matrix.add_mul, Matrix.mul_add]
  module

/-- **THE DIAGONAL-REMAINDER IDENTITY.**  At the skew `K_h + R`, weight direction zero and the
test vectors `- h ⊙ y_T`, the average of the straight coefficients is `- 4 h^T Q h` plus the
curvature remainder `Curv(K_h + R) - Curv(K_h)` minus twice `sum_c h_c (Xi S_R)_cc`. -/
theorem averageStraightCoefficient_diagonalRemainder_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (diagDir : Fin 6 → ℝ) {remainder : Matrix (Fin 6) (Fin 6) ℝ}
    (hremainder : remainderᵀ = -remainder) :
    averageStraightCoefficient point family multiplier tightDir
        (fun triple atomIndex => -diagDir atomIndex * tightDir triple atomIndex)
        (diagonalInducedSkew point.chart diagDir + remainder) 0
      = -4 * diagonalInducedForm point family multiplier tightDir diagDir
        + (averageCurvature point family multiplier tightDir
              (diagonalInducedSkew point.chart diagDir + remainder)
            - averageCurvature point family multiplier tightDir
              (diagonalInducedSkew point.chart diagDir))
        - 2 * ∑ atomIndex, diagDir atomIndex
          * (chartAssemblyMatrix family multiplier tightDir
            * chartSlopeMatrix point.chart remainder 0) atomIndex atomIndex := by
  have hskewDiag := diagonalInducedSkew_transpose point.isSymmetric diagDir
  have hskewSum : (diagonalInducedSkew point.chart diagDir + remainder)ᵀ
      = -(diagonalInducedSkew point.chart diagDir + remainder) := by
    rw [Matrix.transpose_add, hskewDiag, hremainder, neg_add]
  have hsum := averageStraightCoefficient_diagonalTest_eq point family multiplier tightDir
    hskewSum (fun atomIndex => -diagDir atomIndex) hassembly
  have hdiag := averageStraightCoefficient_diagonalTest_eq point family multiplier tightDir
    hskewDiag (fun atomIndex => -diagDir atomIndex) hassembly
  have hvalue := averageStraightCoefficient_diagonalInduced_eq point htight hassembly hcommute
    diagDir
  beta_reduce at hsum hdiag
  have hsplit : ∑ atomIndex, -diagDir atomIndex
        * (chartAssemblyMatrix family multiplier tightDir
          * chartSlopeMatrix point.chart (diagonalInducedSkew point.chart diagDir + remainder) 0)
          atomIndex atomIndex
      = (∑ atomIndex, -diagDir atomIndex
          * (chartAssemblyMatrix family multiplier tightDir
            * chartSlopeMatrix point.chart (diagonalInducedSkew point.chart diagDir) 0)
            atomIndex atomIndex)
        - ∑ atomIndex, diagDir atomIndex
          * (chartAssemblyMatrix family multiplier tightDir
            * chartSlopeMatrix point.chart remainder 0) atomIndex atomIndex := by
    rw [chartSlopeMatrix_add_zero, Matrix.mul_add, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun atomIndex _ => by rw [Matrix.add_apply]; ring
  rw [hsum, hsplit]
  linarith [hdiag, hvalue]

/-- **THE FLAT-CRITICAL LAW AT ONE ACTIVE COUNT**: `FlatCriticalDescentLawSixThree` restricted
to the cruxes whose argmax family has exactly `count` triples. -/
def FlatCriticalDescentLawAtCount (count : ℕ) : Prop :=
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
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card = count →
      ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
        skewᵀ = -skew
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart skew 0
                (tightDir triple) = 0)
          ∧ ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design)
                skew 0 (tightDir triple) (testVec triple) < 0

/-- **THE FLAT-CRITICAL LAW UP TO EIGHT ACTIVE BLOCKS**: `FlatCriticalDescentLawSixThree` with
the count bound `8` in place of `9`. -/
def FlatCriticalDescentLawAtMostEight : Prop :=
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
      ∃ (skew : Matrix (Fin 6) (Fin 6) ℝ) (testVec : Finset (Fin 6) → (Fin 6 → ℝ)),
        skewᵀ = -skew
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∀ atomIndex : Fin 6, atomIndex ∉ triple → testVec triple atomIndex = 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart skew 0
                (tightDir triple) = 0)
          ∧ ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              multiplier triple * straightSecondCoefficient (chartPointOfDesign crux.design)
                skew 0 (tightDir triple) (testVec triple) < 0

/-- The flat-critical law restricts to every count up to nine. -/
theorem flatCriticalDescentLawAtCount_of_flatCriticalDescentLaw
    (hlaw : FlatCriticalDescentLawSixThree) {count : ℕ} (hcount : count ≤ 9) :
    FlatCriticalDescentLawAtCount count :=
  fun crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
    hcommute hcard =>
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute (hcard ▸ hcount)

/-- The flat-critical law restricts to the counts up to eight. -/
theorem flatCriticalDescentLawAtMostEight_of_flatCriticalDescentLaw
    (hlaw : FlatCriticalDescentLawSixThree) : FlatCriticalDescentLawAtMostEight :=
  fun crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
    hcommute hcard =>
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute (le_trans hcard (by norm_num))

/-- **THE FLAT-CRITICAL LAW FROM ITS TWO COUNT PARTS**: up to eight blocks, and at nine. -/
theorem flatCriticalDescentLawSixThree_of_atMostEight_of_nine
    (hbelow : FlatCriticalDescentLawAtMostEight) (hnine : FlatCriticalDescentLawAtCount 9) :
    FlatCriticalDescentLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  rcases Nat.lt_or_ge (chartArgmaxFamily (chartPointOfDesign crux.design)).card 9 with hlt | hge
  · exact hbelow crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute (Nat.lt_succ_iff.mp hlt)
  · exact hnine crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute (le_antisymm hcount hge)

/-- **THE DIAGONAL-REMAINDER LAW AT COUNT NINE.**  At every crux with the annihilator package
and active count nine, some `h` and some skew remainder `R` make `K_h + R` flat on every active
block at weight direction zero, with the remainder terms less than `4 h^T Q h`. -/
def DiagonalRemainderLawNine : Prop :=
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
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 9 →
      ∃ (diagDir : Fin 6 → ℝ) (remainder : Matrix (Fin 6) (Fin 6) ℝ),
        remainderᵀ = -remainder
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart
                (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir + remainder)
                0 (tightDir triple) = 0)
          ∧ -4 * diagonalInducedForm (chartPointOfDesign crux.design)
                (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir diagDir
              + (averageCurvature (chartPointOfDesign crux.design)
                    (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
                    (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir
                      + remainder)
                  - averageCurvature (chartPointOfDesign crux.design)
                    (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
                    (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir))
              - 2 * ∑ atomIndex, diagDir atomIndex
                * (chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design))
                    multiplier tightDir
                  * chartSlopeMatrix (chartPointOfDesign crux.design).chart remainder 0)
                  atomIndex atomIndex
              < 0

/-- **THE COUNT-NINE FLAT-CRITICAL LAW FROM THE DIAGONAL-REMAINDER LAW**, with the witness
`(K_h + R, - h ⊙ y_T)` and the diagonal-remainder identity. -/
theorem flatCriticalDescentLawAtCount_nine_of_diagonalRemainder
    (hlaw : DiagonalRemainderLawNine) : FlatCriticalDescentLawAtCount 9 := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  obtain ⟨diagDir, remainder, hremainder, hflat, hlt⟩ := hlaw crux tightDir multiplier htight
    hassembly hannihilator hnonneg hmulSum hweightSum hcommute hcount
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
        * (chartPointOfDesign crux.design).chart := hcommute
  refine ⟨diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir + remainder,
    fun triple atomIndex => -diagDir atomIndex * tightDir triple atomIndex, ?_,
    fun triple hmem atomIndex hout => ?_, hflat, ?_⟩
  · rw [Matrix.transpose_add,
      diagonalInducedSkew_transpose (chartPointOfDesign crux.design).isSymmetric, hremainder,
      neg_add]
  · show -diagDir atomIndex * tightDir triple atomIndex = 0
    rw [(htight triple hmem).hasSupport atomIndex hout, mul_zero]
  · have hvalue := averageStraightCoefficient_diagonalRemainder_eq
      (chartPointOfDesign crux.design) htight hassembly hcommuteBlock diagDir hremainder
    rw [averageStraightCoefficient] at hvalue
    rw [hvalue]
    exact hlt

/-- **THE FLAT-CRITICAL LAW FROM THE PART UP TO EIGHT AND THE DIAGONAL-REMAINDER LAW.** -/
theorem flatCriticalDescentLawSixThree_of_atMostEight_of_diagonalRemainder
    (hbelow : FlatCriticalDescentLawAtMostEight) (hnine : DiagonalRemainderLawNine) :
    FlatCriticalDescentLawSixThree :=
  flatCriticalDescentLawSixThree_of_atMostEight_of_nine hbelow
    (flatCriticalDescentLawAtCount_nine_of_diagonalRemainder hnine)

end Gtz
