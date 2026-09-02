/-
# The closed corollaries of the planar frame law

The planar frame law of `Gtz/Wave/PlanarFrameLaw.lean` reweights the five atoms off
an axis by a positive vector `ν` and consumes the proved rank-two case. This module lands
the closed forms of the law at a support of size two and at a support of size three.

Measured, not proved: ledger addendum forty-eight measured that the optimum of the law
sits at a support of size two or three. No theorem of the tree states that, and this
module does not depend on it.

## The padded pair law, in chart coordinates

Fix a chart point, a value `v`, and an axis atom `c` with a positive level diagonal
`q_c = P_cc − t_c − v` and a nonnegative shifted weight `t_c + v`. The planar Gram
entry of two atoms off the axis is `G_xy = P_xy − P_xc P_yc / P_cc`, and the padded
weight of the corner law is
`σ_x = t_x + v + 2 (t_c + v) P_xc² / (P_cc q_c)` (`planarPaddedWeight`). Write
`D_x = G_xx − σ_x` for the padded planar diagonal and
`D_x D_y − G_xy²` for the padded planar pair minor.

Two exact identities carry the whole law:

    levelPairMinor c x = q_c D_x + (t_c + v) P_xc² / P_cc
    levelTripleMinor c x y
      = q_c (D_x D_y − G_xy²) + (t_c + v) (D_y P_xc² + 2 G_xy P_xc P_yc + D_x P_yc²) / P_cc.

The first is the Schur complement of the level block at the axis, with the rank-one
term padded symmetrically into the weights. The second is its determinant form. The
bracket of the second is a positive semidefinite binary form whenever the padded pair
minor is positive, so a positive padded pair puts the level triple minor above zero,
and `posDef_levelBlock_of_levelTripleMinor_pos` closes the law
(`lt_chartObjective_of_paddedPair`). The route needs no rank-two input at all: it is
pure algebra over the level block.

## The isotropic triple law

A nonnegative `ν` whose planar frame is a multiple `λ` of the plane projector is
isotropic. The frame law needs a strictly positive `ν`, so the isotropic `ν` of a
triple, which vanishes at two atoms, does not enter it directly. Adding a small
constant `ε` to every entry repairs that: the uniform frame is the plane projector
(`planarFrame_one`), so the perturbed frame is `(λ + ε) Π`, and the perturbed level
stays below `λ + ε` for a small enough `ε`
(`lt_chartObjective_of_isotropicPlanarFrame`).

## The crux consumers

At a crux the objective is the value, so no padded pair is positive definite
(`SixThreeCrux.not_paddedPlanarPair_pos`) and every isotropic planar frame has its
multiple at or below the padded level
(`SixThreeCrux.isotropicPlanarFrame_level_le`).
-/
import Gtz.Wave.PlanarFrameLaw
import Gtz.Wave.IcosahedralFakeCrux

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {activeIndex : Type*}

/-! ### The planar Gram entry and the padded planar minors -/

/-- The planar Gram entry `P_xy − P_xc P_yc / P_cc` of two atoms off the axis. -/
noncomputable def planarGramEntry (point : ChartPoint 6 3) (axisIndex left right : Fin 6) : ℝ :=
  point.chart left right
    - point.chart left axisIndex * point.chart right axisIndex / point.chart axisIndex axisIndex

/-- The padded planar diagonal `G_xx − σ_x` at the axis. -/
noncomputable def paddedPlanarDiag (point : ChartPoint 6 3) (value : ℝ)
    (axisIndex other : Fin 6) : ℝ :=
  planarGramEntry point axisIndex other other - planarPaddedWeight point axisIndex other value

/-- The padded planar pair minor `D_x D_y − G_xy²` at the axis. -/
noncomputable def paddedPlanarPairMinor (point : ChartPoint 6 3) (value : ℝ)
    (axisIndex left right : Fin 6) : ℝ :=
  paddedPlanarDiag point value axisIndex left * paddedPlanarDiag point value axisIndex right
    - planarGramEntry point axisIndex left right ^ 2

/-- A positive level diagonal and a nonnegative shifted weight put the axis share above
zero. -/
theorem chart_diag_pos_of_levelDiag_pos (point : ChartPoint 6 3) (value : ℝ) (axisIndex : Fin 6)
    (hdiag : 0 < levelDiag point value axisIndex)
    (hshift : 0 ≤ point.weight axisIndex + value) :
    0 < point.chart axisIndex axisIndex := by
  rw [levelDiag] at hdiag
  linarith

/-! ### The two Schur identities -/

/-- **THE PAIR IDENTITY.** The level pair minor of the axis with an atom is the level
diagonal times the padded planar diagonal, plus the padded rank-one term. -/
theorem levelPairMinor_eq_padded (point : ChartPoint 6 3) (value : ℝ)
    (axisIndex left : Fin 6) (hchart : point.chart axisIndex axisIndex ≠ 0)
    (hdiag : levelDiag point value axisIndex ≠ 0) :
    levelPairMinor point value axisIndex left
      = levelDiag point value axisIndex * paddedPlanarDiag point value axisIndex left
        + (point.weight axisIndex + value) * point.chart left axisIndex ^ 2
          / point.chart axisIndex axisIndex := by
  have hcomm : point.chart axisIndex left = point.chart left axisIndex :=
    (chart_apply_comm point axisIndex left).symm
  simp only [levelPairMinor, paddedPlanarDiag, planarGramEntry, planarPaddedWeight, levelDiag,
    hcomm] at *
  field_simp
  ring

/-- **THE TRIPLE IDENTITY.** The level triple minor of the axis with two atoms is the level
diagonal times the padded planar pair minor, plus the padded rank-one bracket. -/
theorem levelTripleMinor_eq_padded (point : ChartPoint 6 3) (value : ℝ)
    (axisIndex left right : Fin 6) (hchart : point.chart axisIndex axisIndex ≠ 0)
    (hdiag : levelDiag point value axisIndex ≠ 0) :
    levelTripleMinor point value axisIndex left right
      = levelDiag point value axisIndex
          * paddedPlanarPairMinor point value axisIndex left right
        + (point.weight axisIndex + value)
          * (paddedPlanarDiag point value axisIndex right * point.chart left axisIndex ^ 2
            + 2 * planarGramEntry point axisIndex left right
              * point.chart left axisIndex * point.chart right axisIndex
            + paddedPlanarDiag point value axisIndex left * point.chart right axisIndex ^ 2)
          / point.chart axisIndex axisIndex := by
  have hcommLeft : point.chart axisIndex left = point.chart left axisIndex :=
    (chart_apply_comm point axisIndex left).symm
  have hcommRight : point.chart axisIndex right = point.chart right axisIndex :=
    (chart_apply_comm point axisIndex right).symm
  simp only [levelTripleMinor, paddedPlanarPairMinor, paddedPlanarDiag, planarGramEntry,
    planarPaddedWeight, levelDiag, hcommLeft, hcommRight] at *
  field_simp
  ring

/-! ### The binary form of the bracket -/

/-- A binary form with a positive first diagonal entry and a positive determinant is
nonnegative, read with the two diagonal entries interchanged. -/
theorem quadForm_nonneg_of_pos_of_det_pos {leftDiag rightDiag offDiag first second : ℝ}
    (hleft : 0 < leftDiag) (hdet : 0 < leftDiag * rightDiag - offDiag ^ 2) :
    0 ≤ rightDiag * first ^ 2 + 2 * offDiag * first * second + leftDiag * second ^ 2 := by
  have hright : 0 < rightDiag := by nlinarith [sq_nonneg offDiag]
  nlinarith [sq_nonneg (rightDiag * first + offDiag * second), mul_nonneg hdet.le (sq_nonneg second),
    hright]

/-! ### The padded pair law -/

/-- A positive padded pair puts the level pair minor of the axis with the first atom above
zero. -/
theorem levelPairMinor_pos_of_paddedPair (point : ChartPoint 6 3) (value : ℝ)
    (axisIndex left : Fin 6) (hdiag : 0 < levelDiag point value axisIndex)
    (hshift : 0 ≤ point.weight axisIndex + value)
    (hleft : 0 < paddedPlanarDiag point value axisIndex left) :
    0 < levelPairMinor point value axisIndex left := by
  have hchart := chart_diag_pos_of_levelDiag_pos point value axisIndex hdiag hshift
  rw [levelPairMinor_eq_padded point value axisIndex left hchart.ne' hdiag.ne']
  have hrank : 0 ≤ (point.weight axisIndex + value) * point.chart left axisIndex ^ 2
      / point.chart axisIndex axisIndex :=
    div_nonneg (mul_nonneg hshift (sq_nonneg _)) hchart.le
  have hmain : 0 < levelDiag point value axisIndex * paddedPlanarDiag point value axisIndex left :=
    mul_pos hdiag hleft
  linarith

/-- A positive padded pair puts the level triple minor of the axis with the two atoms above
zero. -/
theorem levelTripleMinor_pos_of_paddedPair (point : ChartPoint 6 3) (value : ℝ)
    (axisIndex left right : Fin 6) (hdiag : 0 < levelDiag point value axisIndex)
    (hshift : 0 ≤ point.weight axisIndex + value)
    (hleft : 0 < paddedPlanarDiag point value axisIndex left)
    (hminor : 0 < paddedPlanarPairMinor point value axisIndex left right) :
    0 < levelTripleMinor point value axisIndex left right := by
  have hchart := chart_diag_pos_of_levelDiag_pos point value axisIndex hdiag hshift
  rw [levelTripleMinor_eq_padded point value axisIndex left right hchart.ne' hdiag.ne']
  have hbracket : 0 ≤ paddedPlanarDiag point value axisIndex right * point.chart left axisIndex ^ 2
      + 2 * planarGramEntry point axisIndex left right
        * point.chart left axisIndex * point.chart right axisIndex
      + paddedPlanarDiag point value axisIndex left * point.chart right axisIndex ^ 2 := by
    refine quadForm_nonneg_of_pos_of_det_pos hleft ?_
    rw [paddedPlanarPairMinor] at hminor
    exact hminor
  have hrank : 0 ≤ (point.weight axisIndex + value)
      * (paddedPlanarDiag point value axisIndex right * point.chart left axisIndex ^ 2
        + 2 * planarGramEntry point axisIndex left right
          * point.chart left axisIndex * point.chart right axisIndex
        + paddedPlanarDiag point value axisIndex left * point.chart right axisIndex ^ 2)
      / point.chart axisIndex axisIndex :=
    div_nonneg (mul_nonneg hshift hbracket) hchart.le
  have hmain : 0 < levelDiag point value axisIndex
      * paddedPlanarPairMinor point value axisIndex left right := mul_pos hdiag hminor
  linarith

/-- **THE PADDED PAIR LAW.** A positive padded planar pair at an axis puts the chart
objective strictly above the value. -/
theorem lt_chartObjective_of_paddedPair (point : ChartPoint 6 3) (value : ℝ)
    {axisIndex left right : Fin 6} (haxisLeft : axisIndex ≠ left) (haxisRight : axisIndex ≠ right)
    (hleftRight : left ≠ right) (hdiag : 0 < levelDiag point value axisIndex)
    (hshift : 0 ≤ point.weight axisIndex + value)
    (hleft : 0 < paddedPlanarDiag point value axisIndex left)
    (hminor : 0 < paddedPlanarPairMinor point value axisIndex left right) :
    value < chartObjective point := by
  have hpair := levelPairMinor_pos_of_paddedPair point value axisIndex left hdiag hshift hleft
  have htriple := levelTripleMinor_pos_of_paddedPair point value axisIndex left right hdiag hshift
    hleft hminor
  have hinjective : Function.Injective ![axisIndex, left, right] := by
    intro first second hfirstSecond
    fin_cases first <;> fin_cases second <;>
      simp [haxisLeft, haxisLeft.symm, haxisRight, haxisRight.symm, hleftRight, hleftRight.symm]
        at hfirstSecond ⊢
  exact value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective point hinjective
    (posDef_levelBlock_of_levelTripleMinor_pos point value haxisLeft haxisRight hleftRight hdiag
      hpair htriple)

/-- **NO CRUX HAS A POSITIVE PADDED PLANAR PAIR.** -/
theorem SixThreeCrux.not_paddedPlanarPair_pos (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    {axisIndex left right : Fin 6} (haxisLeft : axisIndex ≠ left) (haxisRight : axisIndex ≠ right)
    (hleftRight : left ≠ right) :
    ¬ (0 < paddedPlanarDiag (chartPointOfDesign crux.design)
          (chartObjective (chartPointOfDesign crux.design)) axisIndex left
        ∧ 0 < paddedPlanarPairMinor (chartPointOfDesign crux.design)
          (chartObjective (chartPointOfDesign crux.design)) axisIndex left right) := by
  rintro ⟨hleft, hminor⟩
  exact lt_irrefl _ (lt_chartObjective_of_paddedPair (chartPointOfDesign crux.design) _ haxisLeft
    haxisRight hleftRight (crux.levelDiag_pos axisIndex)
    (crux.weight_add_value_pos hdata axisIndex).le hleft hminor)

/-! ### The isotropic triple law -/

/-- The planar frame is additive in a constant shift of the weights. -/
theorem planarFrame_add_const (design : WeightedDesign 6 3) (axisIndex : Fin 6) (nu : Fin 5 → ℝ)
    (eps : ℝ) :
    planarFrame design axisIndex (fun index => nu index + eps)
      = planarFrame design axisIndex nu
        + eps • planarFrame design axisIndex (fun _ => 1) := by
  simp only [planarFrame, one_mul, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [← add_smul]
  congr 1
  ring

/-- The padded level is additive in a constant shift of the weights. -/
theorem planarLevel_add_const (design : WeightedDesign 6 3) (axisIndex : Fin 6) (nu : Fin 5 → ℝ)
    (value eps : ℝ) :
    planarLevel design axisIndex (fun index => nu index + eps) value
      = planarLevel design axisIndex nu value
        + eps * cornerPaddedTotal design axisIndex value := by
  simp only [planarLevel, cornerPaddedTotal, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **THE ISOTROPIC PLANAR FRAME LAW.** A nonnegative `ν` whose planar frame is `λ` times the
plane projector, with `λ` above the padded level, puts the chart objective strictly above the
value. The weights of `ν` are allowed to vanish, so a triple carries the law. -/
theorem lt_chartObjective_of_isotropicPlanarFrame (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (nu : Fin 5 → ℝ) (value : ℝ) {lam : ℝ}
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (hnu : ∀ index, 0 ≤ nu index)
    (hiso : planarFrame design axisIndex nu = lam • axisPlaneProjector design axisIndex)
    (hgap : planarLevel design axisIndex nu value < lam) :
    value < chartObjective (chartPointOfDesign design) := by
  have htotal : 0 < cornerPaddedTotal design axisIndex value :=
    cornerPaddedTotal_pos design axisIndex value hcorner hshift hothers
  set slack := lam - planarLevel design axisIndex nu value with hslack
  have hslackPos : 0 < slack := by rw [hslack]; linarith
  set eps := slack / (2 * (cornerPaddedTotal design axisIndex value + 1)) with heps
  have hepsPos : 0 < eps := div_pos hslackPos (by linarith)
  have hepsBound : eps * (cornerPaddedTotal design axisIndex value + 1) = slack / 2 := by
    rw [heps]
    field_simp
  refine lt_chartObjective_of_planarFrame design axisIndex (fun index => nu index + eps) value
    haxis hcorner hshift hothers (fun index => by linarith [hnu index])
    (lam := lam + eps) ?_ ?_
  · rw [planarLevel_add_const]
    nlinarith [hepsBound, hepsPos, htotal]
  · rw [planarFrame_add_const, hiso, planarFrame_one design axisIndex haxis, add_smul, sub_self]
    exact Matrix.PosSemidef.zero

/-- **A CRUX HAS NO ISOTROPIC PLANAR FRAME ABOVE ITS PADDED LEVEL.** -/
theorem SixThreeCrux.isotropicPlanarFrame_level_le (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (axisIndex : Fin 6) (nu : Fin 5 → ℝ) (hnu : ∀ index, 0 ≤ nu index) {lam : ℝ}
    (hiso : planarFrame crux.design axisIndex nu
      = lam • axisPlaneProjector crux.design axisIndex) :
    lam ≤ planarLevel crux.design axisIndex nu
      (chartObjective (chartPointOfDesign crux.design)) := by
  by_contra hcon
  rw [not_le] at hcon
  exact lt_irrefl _ (lt_chartObjective_of_isotropicPlanarFrame crux.design axisIndex nu _
    (crux.atom_dotProduct_self_ne_zero axisIndex) (crux.cornerEntry_pos axisIndex)
    (crux.weight_add_value_pos hdata axisIndex).le
    (fun index => crux.weight_add_value_pos hdata _) hnu hiso hcon)

end Gtz
