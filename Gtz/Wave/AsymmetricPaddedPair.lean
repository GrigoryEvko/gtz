/-
# The asymmetric padded pair law

The padded pair law of `Gtz/Wave/PlanarClosedLaws.lean` splits the rank-one term of
the Schur complement EQUALLY between the two atoms of a pair. That split is one
member of a one-parameter family, and it is not the strongest member.

## The family

Fix a chart point, a value `v`, an axis atom `c` with a positive level diagonal
`q_c = P_cc − t_c − v` and a nonnegative shifted weight `τ_c = t_c + v`, and a ratio
`r > 0`. Write `α_x² = P_xc² / P_cc` and `β² = τ_c / q_c`. The Schur complement of
the level block of the triple `{c, x, y}` at the axis is

    M = G[{x, y}] − diag(τ_x, τ_y) − β² α αᵀ,

with `G_xy = P_xy − P_xc P_yc / P_cc` the planar Gram entry. The asymmetric padded
weights are

    σ_x(r) = τ_x + β² α_x² (1 + r),      σ_y(1/r) = τ_y + β² α_y² (1 + 1/r),

and the padded pair block is `M` minus the rank-one form `β² w_r w_rᵀ` at
`w_r = (√r α_x, −α_y/√r)`. The rank-one leftover has determinant zero, so a positive
definite asymmetric padded pair gives a positive definite `M`. At `r = 1` the two
padded weights agree with `planarPaddedWeight` and the family recovers the landed
symmetric law (`paddedPlanarDiagR_one`, `paddedPlanarPairMinorR_one`).

## The two identities

Write `D_x(r) = G_xx − σ_x(r)` for the padded planar diagonal and
`D_x(r) D_y(1/r) − G_xy²` for the padded planar pair minor. Two exact identities
carry the law:

    levelPairMinor c x = q_c D_x(r) + τ_c r P_xc² / P_cc
    levelTripleMinor c x y
      = q_c (D_x(r) D_y(1/r) − G_xy²)
        + τ_c (D_y(1/r) (r P_xc)² + 2 G_xy (r P_xc) P_yc + D_x(r) P_yc²) / (r P_cc).

The first follows from `q_c + τ_c = P_cc`. The second is the determinant form of the
Schur complement, and the substitution `first = r P_xc`, `second = P_yc` removes every
square root from the bracket, which is the binary form of
`quadForm_nonneg_of_pos_of_det_pos` at the padded diagonals. A positive padded pair
puts both level minors above zero, and `posDef_levelBlock_of_levelTripleMinor_pos`
closes the law (`lt_chartObjective_of_paddedPairR`). The route consumes no rank-two
input.

## What is not here

Measured, not proved: the ledger records a candidate existence criterion for a good
ratio, `2 β² (|s| √(M₁₁ M₂₂) + s M₁₂) < det M` with `s = α_x α_y`. No theorem of the tree
proves that formula. It needs the Schur complement as a named object and two square
roots, and it is not in this module.
-/
import Gtz.Wave.PlanarClosedLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {activeIndex : Type*}

/-! ### The asymmetric padded weights and minors -/

/-- The asymmetric padded weight `t_x + v + τ_c P_xc² (1 + r) / (P_cc q_c)` at the axis.
The ratio `r` splits the rank-one term of the Schur complement between the two atoms of a
pair. At `r = 1` it is `Gtz.planarPaddedWeight`. -/
noncomputable def planarPaddedWeightR (point : ChartPoint 6 3) (axisIndex other : Fin 6)
    (value ratio : ℝ) : ℝ :=
  point.weight other + value
    + (point.weight axisIndex + value) * point.chart other axisIndex ^ 2 * (1 + ratio)
        / (point.chart axisIndex axisIndex * levelDiag point value axisIndex)

/-- The asymmetric padded planar diagonal `G_xx − σ_x(r)` at the axis. -/
noncomputable def paddedPlanarDiagR (point : ChartPoint 6 3) (value ratio : ℝ)
    (axisIndex other : Fin 6) : ℝ :=
  planarGramEntry point axisIndex other other
    - planarPaddedWeightR point axisIndex other value ratio

/-- The asymmetric padded planar pair minor `D_x(r) D_y(1/r) − G_xy²` at the axis. The two
atoms carry reciprocal ratios, so the rank-one leftover keeps a zero determinant. -/
noncomputable def paddedPlanarPairMinorR (point : ChartPoint 6 3) (value ratio : ℝ)
    (axisIndex left right : Fin 6) : ℝ :=
  paddedPlanarDiagR point value ratio axisIndex left
      * paddedPlanarDiagR point value ratio⁻¹ axisIndex right
    - planarGramEntry point axisIndex left right ^ 2

/-! ### The symmetric case, recovered -/

/-- The asymmetric padded weight at ratio one is the padded weight of the corner law. -/
theorem planarPaddedWeightR_one (point : ChartPoint 6 3) (axisIndex other : Fin 6) (value : ℝ) :
    planarPaddedWeightR point axisIndex other value 1
      = planarPaddedWeight point axisIndex other value := by
  simp only [planarPaddedWeightR, planarPaddedWeight, levelDiag]
  ring

/-- The asymmetric padded planar diagonal at ratio one is the landed padded planar
diagonal. -/
theorem paddedPlanarDiagR_one (point : ChartPoint 6 3) (value : ℝ) (axisIndex other : Fin 6) :
    paddedPlanarDiagR point value 1 axisIndex other = paddedPlanarDiag point value axisIndex other :=
  by rw [paddedPlanarDiagR, paddedPlanarDiag, planarPaddedWeightR_one]

/-- The asymmetric padded planar pair minor at ratio one is the landed padded planar pair
minor, so the symmetric law is a member of this family. -/
theorem paddedPlanarPairMinorR_one (point : ChartPoint 6 3) (value : ℝ)
    (axisIndex left right : Fin 6) :
    paddedPlanarPairMinorR point value 1 axisIndex left right
      = paddedPlanarPairMinor point value axisIndex left right := by
  rw [paddedPlanarPairMinorR, paddedPlanarPairMinor, inv_one, paddedPlanarDiagR_one,
    paddedPlanarDiagR_one]

/-! ### The two Schur identities at a general ratio -/

/-- **THE PAIR IDENTITY AT A RATIO.** The level pair minor of the axis with an atom is the
level diagonal times the asymmetric padded planar diagonal, plus the ratio times the padded
rank-one term. The proof rests on `q_c + τ_c = P_cc`. -/
theorem levelPairMinor_eq_paddedR (point : ChartPoint 6 3) (value ratio : ℝ)
    (axisIndex left : Fin 6) (hchart : point.chart axisIndex axisIndex ≠ 0)
    (hdiag : levelDiag point value axisIndex ≠ 0) :
    levelPairMinor point value axisIndex left
      = levelDiag point value axisIndex * paddedPlanarDiagR point value ratio axisIndex left
        + (point.weight axisIndex + value) * ratio * point.chart left axisIndex ^ 2
          / point.chart axisIndex axisIndex := by
  have hcomm : point.chart axisIndex left = point.chart left axisIndex :=
    (chart_apply_comm point axisIndex left).symm
  simp only [levelPairMinor, paddedPlanarDiagR, planarGramEntry, planarPaddedWeightR, levelDiag,
    hcomm] at *
  field_simp
  ring

/-- **THE TRIPLE IDENTITY AT A RATIO.** The level triple minor of the axis with two atoms is
the level diagonal times the asymmetric padded planar pair minor, plus the padded rank-one
bracket. The substitution `first = r P_xc`, `second = P_yc` removes every square root from
the bracket. -/
theorem levelTripleMinor_eq_paddedR (point : ChartPoint 6 3) (value ratio : ℝ)
    (axisIndex left right : Fin 6) (hchart : point.chart axisIndex axisIndex ≠ 0)
    (hdiag : levelDiag point value axisIndex ≠ 0) (hratio : ratio ≠ 0) :
    levelTripleMinor point value axisIndex left right
      = levelDiag point value axisIndex
          * paddedPlanarPairMinorR point value ratio axisIndex left right
        + (point.weight axisIndex + value)
          * (paddedPlanarDiagR point value ratio⁻¹ axisIndex right
              * (ratio * point.chart left axisIndex) ^ 2
            + 2 * planarGramEntry point axisIndex left right
              * (ratio * point.chart left axisIndex) * point.chart right axisIndex
            + paddedPlanarDiagR point value ratio axisIndex left
              * point.chart right axisIndex ^ 2)
          / (ratio * point.chart axisIndex axisIndex) := by
  have hcommLeft : point.chart axisIndex left = point.chart left axisIndex :=
    (chart_apply_comm point axisIndex left).symm
  have hcommRight : point.chart axisIndex right = point.chart right axisIndex :=
    (chart_apply_comm point axisIndex right).symm
  simp only [levelTripleMinor, paddedPlanarPairMinorR, paddedPlanarDiagR, planarGramEntry,
    planarPaddedWeightR, levelDiag, hcommLeft, hcommRight] at *
  field_simp
  ring

/-! ### The law -/

/-- A positive asymmetric padded pair puts the level pair minor of the axis with the first
atom above zero. -/
theorem levelPairMinor_pos_of_paddedPairR (point : ChartPoint 6 3) (value ratio : ℝ)
    (axisIndex left : Fin 6) (hratio : 0 < ratio) (hdiag : 0 < levelDiag point value axisIndex)
    (hshift : 0 ≤ point.weight axisIndex + value)
    (hleft : 0 < paddedPlanarDiagR point value ratio axisIndex left) :
    0 < levelPairMinor point value axisIndex left := by
  have hchart := chart_diag_pos_of_levelDiag_pos point value axisIndex hdiag hshift
  rw [levelPairMinor_eq_paddedR point value ratio axisIndex left hchart.ne' hdiag.ne']
  have hrank : 0 ≤ (point.weight axisIndex + value) * ratio * point.chart left axisIndex ^ 2
      / point.chart axisIndex axisIndex :=
    div_nonneg (mul_nonneg (mul_nonneg hshift hratio.le) (sq_nonneg _)) hchart.le
  have hmain : 0 < levelDiag point value axisIndex
      * paddedPlanarDiagR point value ratio axisIndex left := mul_pos hdiag hleft
  linarith

/-- A positive asymmetric padded pair puts the level triple minor of the axis with the two
atoms above zero. -/
theorem levelTripleMinor_pos_of_paddedPairR (point : ChartPoint 6 3) (value ratio : ℝ)
    (axisIndex left right : Fin 6) (hratio : 0 < ratio)
    (hdiag : 0 < levelDiag point value axisIndex)
    (hshift : 0 ≤ point.weight axisIndex + value)
    (hleft : 0 < paddedPlanarDiagR point value ratio axisIndex left)
    (hminor : 0 < paddedPlanarPairMinorR point value ratio axisIndex left right) :
    0 < levelTripleMinor point value axisIndex left right := by
  have hchart := chart_diag_pos_of_levelDiag_pos point value axisIndex hdiag hshift
  rw [levelTripleMinor_eq_paddedR point value ratio axisIndex left right hchart.ne' hdiag.ne'
    hratio.ne']
  have hbracket : 0 ≤ paddedPlanarDiagR point value ratio⁻¹ axisIndex right
      * (ratio * point.chart left axisIndex) ^ 2
      + 2 * planarGramEntry point axisIndex left right
        * (ratio * point.chart left axisIndex) * point.chart right axisIndex
      + paddedPlanarDiagR point value ratio axisIndex left
        * point.chart right axisIndex ^ 2 := by
    refine quadForm_nonneg_of_pos_of_det_pos hleft ?_
    rw [paddedPlanarPairMinorR] at hminor
    exact hminor
  have hrank : 0 ≤ (point.weight axisIndex + value)
      * (paddedPlanarDiagR point value ratio⁻¹ axisIndex right
          * (ratio * point.chart left axisIndex) ^ 2
        + 2 * planarGramEntry point axisIndex left right
          * (ratio * point.chart left axisIndex) * point.chart right axisIndex
        + paddedPlanarDiagR point value ratio axisIndex left
          * point.chart right axisIndex ^ 2)
      / (ratio * point.chart axisIndex axisIndex) :=
    div_nonneg (mul_nonneg hshift hbracket) (mul_pos hratio hchart).le
  have hmain : 0 < levelDiag point value axisIndex
      * paddedPlanarPairMinorR point value ratio axisIndex left right := mul_pos hdiag hminor
  linarith

/-- **THE ASYMMETRIC PADDED PAIR LAW.** A positive asymmetric padded planar pair at an axis,
at any positive ratio, puts the chart objective strictly above the value. The landed
symmetric law is the case `ratio = 1`. -/
theorem lt_chartObjective_of_paddedPairR (point : ChartPoint 6 3) (value ratio : ℝ)
    {axisIndex left right : Fin 6} (hal : axisIndex ≠ left) (har : axisIndex ≠ right)
    (hlr : left ≠ right) (hratio : 0 < ratio)
    (hq : 0 < levelDiag point value axisIndex)
    (hshift : 0 ≤ point.weight axisIndex + value)
    (hdiag : 0 < paddedPlanarDiagR point value ratio axisIndex left)
    (hminor : 0 < paddedPlanarPairMinorR point value ratio axisIndex left right) :
    value < chartObjective point := by
  have hpair := levelPairMinor_pos_of_paddedPairR point value ratio axisIndex left hratio hq hshift
    hdiag
  have htriple := levelTripleMinor_pos_of_paddedPairR point value ratio axisIndex left right hratio
    hq hshift hdiag hminor
  have hinjective : Function.Injective ![axisIndex, left, right] := by
    intro first second hfirstSecond
    fin_cases first <;> fin_cases second <;>
      simp [hal, hal.symm, har, har.symm, hlr, hlr.symm] at hfirstSecond ⊢
  exact value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective point hinjective
    (posDef_levelBlock_of_levelTripleMinor_pos point value hal har hlr hq hpair htriple)

/-- **NO CRUX HAS A POSITIVE ASYMMETRIC PADDED PLANAR PAIR AT ANY RATIO.** -/
theorem SixThreeCrux.not_paddedPlanarPairR_pos (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    {axisIndex left right : Fin 6} (hal : axisIndex ≠ left) (har : axisIndex ≠ right)
    (hlr : left ≠ right) {ratio : ℝ} (hratio : 0 < ratio) :
    ¬ (0 < paddedPlanarDiagR (chartPointOfDesign crux.design)
          (chartObjective (chartPointOfDesign crux.design)) ratio axisIndex left
        ∧ 0 < paddedPlanarPairMinorR (chartPointOfDesign crux.design)
          (chartObjective (chartPointOfDesign crux.design)) ratio axisIndex left right) := by
  rintro ⟨hdiag, hminor⟩
  exact lt_irrefl _ (lt_chartObjective_of_paddedPairR (chartPointOfDesign crux.design) _ ratio hal
    har hlr hratio (crux.levelDiag_pos axisIndex)
    (crux.weight_add_value_pos hdata axisIndex).le hdiag hminor)

/-- The landed symmetric law is a corollary of the family at `ratio = 1`.

No consumer at this time. The tree consumes the symmetric law of
`Gtz/Wave/PlanarClosedLaws.lean` directly, and this theorem only records the agreement
of the two laws. -/
theorem lt_chartObjective_of_paddedPair_of_paddedPairR (point : ChartPoint 6 3) (value : ℝ)
    {axisIndex left right : Fin 6} (hal : axisIndex ≠ left) (har : axisIndex ≠ right)
    (hlr : left ≠ right) (hq : 0 < levelDiag point value axisIndex)
    (hshift : 0 ≤ point.weight axisIndex + value)
    (hdiag : 0 < paddedPlanarDiag point value axisIndex left)
    (hminor : 0 < paddedPlanarPairMinor point value axisIndex left right) :
    value < chartObjective point :=
  lt_chartObjective_of_paddedPairR point value 1 hal har hlr one_pos hq hshift
    (by rwa [paddedPlanarDiagR_one]) (by rwa [paddedPlanarPairMinorR_one])

end Gtz
