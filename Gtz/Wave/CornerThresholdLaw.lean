/-
# The corner threshold law

## The corner at an atom, at a level

Fix an atom `c` of a rank-three design and a level `v`.  The level gap block of a
triple `{c, a, b}` has the corner entry `κ = t_c l_c - t_c - v` at `c`.  Its Schur
complement is the planar gap of the pair `{a, b}` at the weights `t_a + v, t_b + v`,
minus a rank-one form.  That rank-one form is the square of
`sqrt(t_a) (g_c . g_a) x_a + sqrt(t_b) (g_c . g_b) x_b`, times the factor
`(t_c + v) / (l_c κ)`.  The identity is `corner_level_identity`.

## The rank-one bound

A square `(u + w)^2` is at most `2 u^2 + 2 w^2`.  So the rank-one form is at most a
diagonal form, and the Schur complement is at least the planar gap of the pair at
the padded weights `t_d + v + 2 t_d (g_c . g_d)^2 (t_c + v) / (l_c κ)`.  The padded
weights sum to `1 - t_c + 5 v + 2 (t_c + v)(1 - s_c) / κ`, with the share
`s_c = t_c l_c`.

## The law

When the padded weights sum to less than one, they scale to a chart point of size
five and rank two on the planar chart.  Rank-two GTZ on the closed chart domain
gives that point a weak dominator.  The slack of the scaling makes the pair block
strictly positive, and the corner identity lifts it to a triple strictly above the
level (`posDef_gap_triple_sub_smul_of_padded_pair`).  So each atom whose corner
slack is positive lies in a triple strictly above the level
(`lt_chartObjective_of_corner_slack`).  At the level zero the condition is
`3 s_c - t_c > 2`, and the wall `3 s_c - t_c = 2` holds at the heavy atoms of the
singular point of the campaign.

## The crux

At a crux the level is the crux value, every corner is positive, and every shifted
weight is positive.  So every atom of a crux has nonnegative corner slack
(`SixThreeCrux.corner_slack_nonneg`), which bounds its share by a concave function
of its weight.  The sum rules give `0 <= 2 + 51 v - 90 v^2`
(`SixThreeCrux.quadratic_value_bound`), so the crux value is above `-37/1000`.  The
kernel had only `-1/6 < v`.
-/
import Gtz.Wave.CruxNoFloorAtom
import Gtz.Design.ThreeLinesVertexCover

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {activeIndex : Type*}

/-! ## The corner entry, the corner factor, and the padded weights -/

/-- The corner entry `t_c l_c - t_c - v` of the level gap at the axis atom. -/
noncomputable def cornerEntry (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ) : ℝ :=
  design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
    - design.weight axisIndex - value

/-- The corner factor `(t_c + v) / (l_c κ)` of the rank-one form. -/
noncomputable def cornerFactor (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ) :
    ℝ :=
  (design.weight axisIndex + value)
    / ((design.atom axisIndex ⬝ᵥ design.atom axisIndex) * cornerEntry design axisIndex value)

/-- The raw padded weight `t_d + v + 2 t_d (g_c . g_d)^2 (t_c + v) / (l_c κ)`. -/
noncomputable def cornerPaddedWeightRaw (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (index : Fin 5) : ℝ :=
  design.weight (axisIndex.succAbove index) + value
    + 2 * design.weight (axisIndex.succAbove index)
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove index)) ^ 2
      * cornerFactor design axisIndex value

/-- The sum of the raw padded weights. -/
noncomputable def cornerPaddedTotal (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ) :
    ℝ :=
  ∑ index : Fin 5, cornerPaddedWeightRaw design axisIndex value index

/-- The scaled padded weight. -/
noncomputable def cornerPaddedWeight (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (index : Fin 5) : ℝ :=
  cornerPaddedWeightRaw design axisIndex value index / cornerPaddedTotal design axisIndex value

/-- The weighted axis readings of the other five atoms sum to `l_c - t_c l_c^2`. -/
theorem sum_weight_mul_axis_dotProduct_sq (design : WeightedDesign 6 3) (axisIndex : Fin 6) :
    ∑ index : Fin 5, design.weight (axisIndex.succAbove index)
        * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove index)) ^ 2
      = (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
        - design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex) ^ 2 := by
  have hsum := dotProduct_eq_sum_weight_mul_pair design (design.atom axisIndex)
    (design.atom axisIndex)
  rw [Fin.sum_univ_succAbove _ axisIndex] at hsum
  have hterm : ∀ index : Fin 5, design.weight (axisIndex.succAbove index)
      * ((design.atom (axisIndex.succAbove index) ⬝ᵥ design.atom axisIndex)
        * (design.atom (axisIndex.succAbove index) ⬝ᵥ design.atom axisIndex))
      = design.weight (axisIndex.succAbove index)
        * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove index)) ^ 2 := by
    intro index
    rw [dotProduct_comm (design.atom (axisIndex.succAbove index)) (design.atom axisIndex)]
    ring
  rw [Finset.sum_congr rfl fun index _ => hterm index] at hsum
  rw [pow_two]
  linarith

/-- **THE PADDED TOTAL.**  The padded weights sum to
`1 - t_c + 5 v + 2 (t_c + v) (1 - s_c) / κ`. -/
theorem cornerPaddedTotal_eq (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : cornerEntry design axisIndex value ≠ 0) :
    cornerPaddedTotal design axisIndex value
      = 1 - design.weight axisIndex + 5 * value
        + 2 * (design.weight axisIndex + value)
          * (1 - design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
          / cornerEntry design axisIndex value := by
  have hweights : ∑ index : Fin 5, design.weight (axisIndex.succAbove index)
      = 1 - design.weight axisIndex := by
    have hsum := design.weight_sum_one
    rw [Fin.sum_univ_succAbove _ axisIndex] at hsum
    linarith
  have hexpand : ∀ index : Fin 5, cornerPaddedWeightRaw design axisIndex value index
      = (design.weight (axisIndex.succAbove index) + value)
        + 2 * cornerFactor design axisIndex value
          * (design.weight (axisIndex.succAbove index)
            * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove index)) ^ 2) := by
    intro index
    rw [cornerPaddedWeightRaw]
    ring
  rw [cornerPaddedTotal, Finset.sum_congr rfl fun index _ => hexpand index, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hweights, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_weight_mul_axis_dotProduct_sq, cornerFactor]
  push_cast
  field_simp
  try ring

/-- The corner factor is nonnegative when the corner is positive and the shifted
axis weight is nonnegative. -/
theorem cornerFactor_nonneg (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value) :
    0 ≤ cornerFactor design axisIndex value :=
  div_nonneg hshift (mul_nonneg (dotProduct_self_nonneg _) hcorner.le)

/-- Each raw padded weight is at least the shifted weight. -/
theorem shifted_le_cornerPaddedWeightRaw (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value) (index : Fin 5) :
    design.weight (axisIndex.succAbove index) + value
      ≤ cornerPaddedWeightRaw design axisIndex value index := by
  rw [cornerPaddedWeightRaw]
  have hpad : 0 ≤ 2 * design.weight (axisIndex.succAbove index)
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove index)) ^ 2
      * cornerFactor design axisIndex value :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (design.weight_pos _).le) (sq_nonneg _))
      (cornerFactor_nonneg design axisIndex value hcorner hshift)
  linarith

/-- The raw padded weights are positive when the shifted weights are positive. -/
theorem cornerPaddedWeightRaw_pos (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (index : Fin 5) : 0 < cornerPaddedWeightRaw design axisIndex value index :=
  lt_of_lt_of_le (hothers index) (shifted_le_cornerPaddedWeightRaw design axisIndex value hcorner hshift index)

/-- The padded total is positive. -/
theorem cornerPaddedTotal_pos (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value) :
    0 < cornerPaddedTotal design axisIndex value :=
  Finset.sum_pos (fun index _ => cornerPaddedWeightRaw_pos design axisIndex value hcorner hshift hothers index)
    Finset.univ_nonempty

/-- **THE SLACK.**  The corner slack condition puts the padded total below one. -/
theorem cornerPaddedTotal_lt_one (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hslack : 2 * (design.weight axisIndex + value)
        * (1 - design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
      < cornerEntry design axisIndex value * (design.weight axisIndex - 5 * value)) :
    cornerPaddedTotal design axisIndex value < 1 := by
  rw [cornerPaddedTotal_eq design axisIndex value haxis hcorner.ne']
  have hdiv : 2 * (design.weight axisIndex + value)
      * (1 - design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
      / cornerEntry design axisIndex value < design.weight axisIndex - 5 * value :=
    (div_lt_iff₀ hcorner).mpr (by linarith)
  linarith

/-- The scaled padded weights sum to one. -/
theorem sum_cornerPaddedWeight (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (htotal : cornerPaddedTotal design axisIndex value ≠ 0) :
    ∑ index : Fin 5, cornerPaddedWeight design axisIndex value index = 1 := by
  simp only [cornerPaddedWeight]
  rw [← Finset.sum_div]
  exact div_self htotal

/-- The raw padded weight is the total times the scaled padded weight. -/
theorem cornerPaddedWeightRaw_eq_total_mul (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (htotal : cornerPaddedTotal design axisIndex value ≠ 0) (index : Fin 5) :
    cornerPaddedWeightRaw design axisIndex value index
      = cornerPaddedTotal design axisIndex value * cornerPaddedWeight design axisIndex value index := by
  rw [cornerPaddedWeight, mul_div_cancel₀ _ htotal]

/-- **THE PADDED CHART POINT.**  The planar chart with the scaled padded weights. -/
noncomputable def cornerPaddedChartPoint (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value) :
    ChartPoint 5 2 where
  chart := planarChart design axisIndex
  weight := cornerPaddedWeight design axisIndex value
  isSymmetric := planarChart_transpose design axisIndex
  isIdempotent := planarChart_mul_self design axisIndex haxis
  hasTraceRank := by
    rw [trace_planarChart design axisIndex haxis]
    norm_num
  weight_nonneg := fun index => div_nonneg
    (cornerPaddedWeightRaw_pos design axisIndex value hcorner hshift hothers index).le
    (cornerPaddedTotal_pos design axisIndex value hcorner hshift hothers).le
  weight_sum_one := sum_cornerPaddedWeight design axisIndex value
    (cornerPaddedTotal_pos design axisIndex value hcorner hshift hothers).ne'

/-- The padded chart point has positive weights. -/
theorem cornerPaddedChartPoint_weight_pos (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (index : Fin 5) :
    0 < (cornerPaddedChartPoint design axisIndex value haxis hcorner hshift hothers).weight index :=
  div_pos (cornerPaddedWeightRaw_pos design axisIndex value hcorner hshift hothers index)
    (cornerPaddedTotal_pos design axisIndex value hcorner hshift hothers)

/-! ## The corner identity at a level -/

/-- **THE CORNER IDENTITY AT A LEVEL.**  The level gap form of a triple through the
axis, multiplied by the corner entry, is a square plus the corner entry times the
Schur form.  The Schur form is the planar gap form of the pair at the shifted
weights, minus the corner factor times a rank-one square. -/
theorem corner_level_identity (axisNorm axisRoot leftRoot rightRoot axisLeft axisRight leftRight
    leftNorm rightNorm value corner axisCoord leftCoord rightCoord : ℝ) (hnorm : axisNorm ≠ 0)
    (hcornerEq : corner = axisRoot * axisRoot * axisNorm - axisRoot * axisRoot - value)
    (hcorner : corner ≠ 0) :
    corner * (corner * axisCoord ^ 2
        + 2 * axisCoord * (axisRoot * leftRoot * axisLeft * leftCoord
          + axisRoot * rightRoot * axisRight * rightCoord)
        + (leftRoot * leftRoot * leftNorm - leftRoot * leftRoot - value) * leftCoord ^ 2
        + 2 * (leftRoot * rightRoot * leftRight) * leftCoord * rightCoord
        + (rightRoot * rightRoot * rightNorm - rightRoot * rightRoot - value) * rightCoord ^ 2)
      = (corner * axisCoord + axisRoot * leftRoot * axisLeft * leftCoord
          + axisRoot * rightRoot * axisRight * rightCoord) ^ 2
        + corner * ((leftRoot * leftRoot * (leftNorm - axisLeft * axisLeft / axisNorm)
              - (leftRoot * leftRoot + value)) * leftCoord ^ 2
            + 2 * (leftRoot * rightRoot * (leftRight - axisLeft * axisRight / axisNorm))
              * leftCoord * rightCoord
            + (rightRoot * rightRoot * (rightNorm - axisRight * axisRight / axisNorm)
              - (rightRoot * rightRoot + value)) * rightCoord ^ 2
            - (axisRoot * axisRoot + value) / (axisNorm * corner)
              * (leftRoot * axisLeft * leftCoord + rightRoot * axisRight * rightCoord) ^ 2) := by
  field_simp
  subst hcornerEq
  ring

/-- The gap form of a padded pair, expanded. -/
theorem quadForm_padded_pair (design : WeightedDesign 6 3) (axisIndex : Fin 6) (value : ℝ)
    (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    {pick : Fin 2 → Fin 5} (hinjective : Function.Injective pick) (probe : Fin 2 → ℝ) :
    probe ⬝ᵥ (((chartPointGap (cornerPaddedChartPoint design axisIndex value haxis hcorner hshift hothers)).submatrix
        pick pick) *ᵥ probe)
      = (design.weight (axisIndex.succAbove (pick 0))
            * ((design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
              - (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
                * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
                / (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
          - cornerPaddedWeight design axisIndex value (pick 0)) * probe 0 ^ 2
        + 2 * (Real.sqrt (design.weight (axisIndex.succAbove (pick 0)))
            * Real.sqrt (design.weight (axisIndex.succAbove (pick 1)))
            * ((design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
              - (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
                * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
                / (design.atom axisIndex ⬝ᵥ design.atom axisIndex))) * probe 0 * probe 1
        + (design.weight (axisIndex.succAbove (pick 1))
            * ((design.atom (axisIndex.succAbove (pick 1)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
              - (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
                * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
                / (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
          - cornerPaddedWeight design axisIndex value (pick 1)) * probe 1 ^ 2 := by
  have hzeroOne : (0 : Fin 2) ≠ 1 := by decide
  have hsymmPair : design.atom (axisIndex.succAbove (pick 1)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))
      = design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)) :=
    dotProduct_comm _ _
  have hchart : (cornerPaddedChartPoint design axisIndex value haxis hcorner hshift hothers).chart
      = planarChart design axisIndex := rfl
  have hweight : ∀ index, (cornerPaddedChartPoint design axisIndex value haxis hcorner hshift hothers).weight index
      = cornerPaddedWeight design axisIndex value index := fun _ => rfl
  rw [dotProduct_mulVec_two]
  simp only [chartPointGap, Matrix.sub_apply, Matrix.submatrix_apply, hchart, Matrix.diagonal_apply,
    hweight, planarChart, Matrix.of_apply, planarEntry, hinjective.eq_iff, hzeroOne,
    hzeroOne.symm, ↓reduceIte, sub_zero, planeProject_dotProduct_planeProject _ _ _ haxis, hsymmPair,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 0))).le,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 1))).le]
  ring

/-! ## A weak padded pair gives a triple strictly above the level -/

/-- **A WEAK PADDED PAIR GIVES A TRIPLE STRICTLY ABOVE THE LEVEL.**  The pair block
of the padded chart point is only positive semidefinite, but the padded total is
below one, so the slack of the scaling makes the Schur form strictly positive. -/
theorem posDef_gap_triple_sub_smul_of_padded_pair (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (value : ℝ) (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (htotalLt : cornerPaddedTotal design axisIndex value < 1) {pick : Fin 2 → Fin 5}
    (hinjective : Function.Injective pick)
    (hpair : (((chartPointGap (cornerPaddedChartPoint design axisIndex value haxis hcorner hshift hothers)).submatrix
        pick pick)).PosSemidef) :
    (((chartPointGap (chartPointOfDesign design)).submatrix
        ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
        ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef := by
  have haxisLeft : axisIndex ≠ axisIndex.succAbove (pick 0) := (Fin.succAbove_ne _ _).symm
  have haxisRight : axisIndex ≠ axisIndex.succAbove (pick 1) := (Fin.succAbove_ne _ _).symm
  have hleftRight : axisIndex.succAbove (pick 0) ≠ axisIndex.succAbove (pick 1) := by
    intro heq
    have h01 := hinjective (Fin.succAbove_right_injective heq)
    exact absurd h01 (by decide)
  have htotalPos : 0 < cornerPaddedTotal design axisIndex value :=
    cornerPaddedTotal_pos design axisIndex value hcorner hshift hothers
  have hfactor : 0 ≤ cornerFactor design axisIndex value :=
    cornerFactor_nonneg design axisIndex value hcorner hshift
  have hleftPos : 0 < cornerPaddedWeight design axisIndex value (pick 0) :=
    cornerPaddedChartPoint_weight_pos design axisIndex value haxis hcorner hshift hothers (pick 0)
  have hrightPos : 0 < cornerPaddedWeight design axisIndex value (pick 1) :=
    cornerPaddedChartPoint_weight_pos design axisIndex value haxis hcorner hshift hothers (pick 1)
  have hscaleLeft := cornerPaddedWeightRaw_eq_total_mul design axisIndex value htotalPos.ne' (pick 0)
  have hscaleRight := cornerPaddedWeightRaw_eq_total_mul design axisIndex value htotalPos.ne' (pick 1)
  rw [cornerPaddedWeightRaw] at hscaleLeft hscaleRight
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun probe hprobe => ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_submatrix, chartPointGap_transpose]
  rw [star_trivial, quadForm_gap_triple_sub_smul design haxisLeft haxisRight hleftRight]
  have hplanarNonneg : 0 ≤ (![probe 1, probe 2] : Fin 2 → ℝ) ⬝ᵥ (((chartPointGap
      (cornerPaddedChartPoint design axisIndex value haxis hcorner hshift hothers)).submatrix pick pick)
        *ᵥ ![probe 1, probe 2]) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpair).2 ![probe 1, probe 2]
    rwa [star_trivial] at h
  rw [quadForm_padded_pair design axisIndex value haxis hcorner hshift hothers hinjective]
    at hplanarNonneg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hplanarNonneg
  clear hpair
  have hidentity := corner_level_identity (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
    (Real.sqrt (design.weight axisIndex)) (Real.sqrt (design.weight (axisIndex.succAbove (pick 0))))
    (Real.sqrt (design.weight (axisIndex.succAbove (pick 1))))
    (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
    (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
    (design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
    (design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)))
    (design.atom (axisIndex.succAbove (pick 1)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)))
    value (cornerEntry design axisIndex value) (probe 0) (probe 1) (probe 2) haxis
    (by rw [cornerEntry, Real.mul_self_sqrt (design.weight_pos axisIndex).le]) hcorner.ne'
  rw [Real.mul_self_sqrt (design.weight_pos axisIndex).le,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 0))).le,
    Real.mul_self_sqrt (design.weight_pos (axisIndex.succAbove (pick 1))).le] at hidentity
  have hfactorEq : (design.weight axisIndex + value)
      / ((design.atom axisIndex ⬝ᵥ design.atom axisIndex) * cornerEntry design axisIndex value)
      = cornerFactor design axisIndex value := rfl
  rw [hfactorEq] at hidentity
  have hcornerForm : cornerEntry design axisIndex value
      = design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex)
        - design.weight axisIndex - value := rfl
  rw [← hcornerForm]
  -- the rank-one bound
  have hrankOne := sq_add_le_two_mul
    (Real.sqrt (design.weight (axisIndex.succAbove (pick 0)))
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))) * probe 1)
    (Real.sqrt (design.weight (axisIndex.succAbove (pick 1)))
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))) * probe 2)
  have hleftSq : (Real.sqrt (design.weight (axisIndex.succAbove (pick 0)))
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))) * probe 1) ^ 2
      = design.weight (axisIndex.succAbove (pick 0))
        * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))) ^ 2 * probe 1 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (design.weight_pos (axisIndex.succAbove (pick 0))).le]
  have hrightSq : (Real.sqrt (design.weight (axisIndex.succAbove (pick 1)))
      * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))) * probe 2) ^ 2
      = design.weight (axisIndex.succAbove (pick 1))
        * (design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))) ^ 2 * probe 2 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (design.weight_pos (axisIndex.succAbove (pick 1))).le]
  rw [hleftSq, hrightSq] at hrankOne
  have hpadding := mul_le_mul_of_nonneg_left hrankOne hfactor
  -- names for the scalar atoms
  set corner := cornerEntry design axisIndex value with hcornerDef
  set total := cornerPaddedTotal design axisIndex value with htotalDef
  set factor := cornerFactor design axisIndex value with hfactorDef
  set leftScaled := cornerPaddedWeight design axisIndex value (pick 0) with hleftScaled
  set rightScaled := cornerPaddedWeight design axisIndex value (pick 1) with hrightScaled
  set axisWeight := design.weight axisIndex with haxisWeight
  set leftWeight := design.weight (axisIndex.succAbove (pick 0)) with hleftWeight
  set rightWeight := design.weight (axisIndex.succAbove (pick 1)) with hrightWeight
  set axisRoot := Real.sqrt axisWeight with haxisRoot
  set leftRoot := Real.sqrt leftWeight with hleftRoot
  set rightRoot := Real.sqrt rightWeight with hrightRoot
  set axisNorm := design.atom axisIndex ⬝ᵥ design.atom axisIndex with haxisNorm
  set leftNorm := design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 0))
    with hleftNorm
  set rightNorm := design.atom (axisIndex.succAbove (pick 1)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))
    with hrightNorm
  set axisLeft := design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 0)) with haxisLeftDef
  set axisRight := design.atom axisIndex ⬝ᵥ design.atom (axisIndex.succAbove (pick 1)) with haxisRightDef
  set leftRight := design.atom (axisIndex.succAbove (pick 0)) ⬝ᵥ design.atom (axisIndex.succAbove (pick 1))
    with hleftRightDef
  clear_value axisRoot leftRoot rightRoot corner total factor leftScaled rightScaled axisWeight
    leftWeight rightWeight axisNorm leftNorm rightNorm axisLeft axisRight leftRight
  clear hcornerDef htotalDef hfactorDef hleftScaled hrightScaled haxisWeight hleftWeight hrightWeight
    haxisRoot hleftRoot hrightRoot haxisNorm hleftNorm hrightNorm haxisLeftDef haxisRightDef
    hleftRightDef
  have hslackPos : 0 < 1 - total := by linarith
  have hscaleLeftSq : (leftWeight + value + 2 * leftWeight * axisLeft ^ 2 * factor) * probe 1 ^ 2
      = total * leftScaled * probe 1 ^ 2 := by rw [hscaleLeft]
  have hscaleRightSq : (rightWeight + value + 2 * rightWeight * axisRight ^ 2 * factor) * probe 2 ^ 2
      = total * rightScaled * probe 2 ^ 2 := by rw [hscaleRight]
  -- the Schur form is at least the slack times the scaled weights
  have hschurGe : (1 - total) * (leftScaled * probe 1 ^ 2 + rightScaled * probe 2 ^ 2)
      ≤ (leftWeight * (leftNorm - axisLeft * axisLeft / axisNorm) - (leftWeight + value)) * probe 1 ^ 2
        + 2 * (leftRoot * rightRoot * (leftRight - axisLeft * axisRight / axisNorm)) * probe 1 * probe 2
        + (rightWeight * (rightNorm - axisRight * axisRight / axisNorm) - (rightWeight + value))
          * probe 2 ^ 2
        - factor * (leftRoot * axisLeft * probe 1 + rightRoot * axisRight * probe 2) ^ 2 := by
    linarith [hpadding, hplanarNonneg, hscaleLeftSq, hscaleRightSq]
  have hscaled := mul_le_mul_of_nonneg_left hschurGe hcorner.le
  have hsquare : 0 ≤ (corner * probe 0 + axisRoot * leftRoot * axisLeft * probe 1
      + axisRoot * rightRoot * axisRight * probe 2) ^ 2 := sq_nonneg _
  by_cases hplanarZero : probe 1 = 0 ∧ probe 2 = 0
  · obtain ⟨hone, htwo⟩ := hplanarZero
    have hzero : probe 0 ≠ 0 := by
      intro hzero
      apply hprobe
      funext index
      fin_cases index
      · simpa using hzero
      · simpa using hone
      · simpa using htwo
    rw [hone, htwo] at hidentity hscaled ⊢
    have hpos : 0 < (corner * probe 0) ^ 2 := by positivity
    rw [← mul_pos_iff_of_pos_left hcorner, hidentity]
    linarith [hpos, hscaled]
  · have hcoordPos : 0 < leftScaled * probe 1 ^ 2 + rightScaled * probe 2 ^ 2 := by
      rcases em (probe 1 = 0) with hone | hone
      · have htwo : probe 2 ≠ 0 := fun htwo => hplanarZero ⟨hone, htwo⟩
        have hsqPos : 0 < probe 2 ^ 2 := by positivity
        exact add_pos_of_nonneg_of_pos (mul_nonneg hleftPos.le (sq_nonneg _))
          (mul_pos hrightPos hsqPos)
      · have hsqPos : 0 < probe 1 ^ 2 := by positivity
        exact add_pos_of_pos_of_nonneg (mul_pos hleftPos hsqPos)
          (mul_nonneg hrightPos.le (sq_nonneg _))
    have hproductPos : 0 < corner * ((1 - total)
        * (leftScaled * probe 1 ^ 2 + rightScaled * probe 2 ^ 2)) :=
      mul_pos hcorner (mul_pos hslackPos hcoordPos)
    rw [← mul_pos_iff_of_pos_left hcorner]
    linarith [hidentity, hsquare, hproductPos, hscaled]

/-! ## The corner threshold law -/

/-- **THE CORNER THRESHOLD LAW, EXISTENCE FORM.**  An atom with a positive corner,
a nonnegative shifted weight, positive shifted weights at the other atoms, and a
positive corner slack lies in a triple strictly above the level. -/
theorem exists_posDef_gap_triple_sub_smul_of_corner_slack (design : WeightedDesign 6 3)
    (axisIndex : Fin 6) (value : ℝ) (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (hslack : 2 * (design.weight axisIndex + value)
        * (1 - design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
      < cornerEntry design axisIndex value * (design.weight axisIndex - 5 * value)) :
    ∃ pick : Fin 2 → Fin 5, Function.Injective pick ∧
      (((chartPointGap (chartPointOfDesign design)).submatrix
          ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
          ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)]
        - value • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef := by
  obtain ⟨selected, hcard, hdominates⟩ :=
    chartGtz_five_two (cornerPaddedChartPoint design axisIndex value haxis hcorner hshift hothers)
  have hpair := (chartDominates_iff_posSemidef_submatrix _ selected hcard).mp hdominates
  exact ⟨selected.orderEmbOfFin hcard, (selected.orderEmbOfFin hcard).injective,
    posDef_gap_triple_sub_smul_of_padded_pair design axisIndex value haxis hcorner hshift hothers
      (cornerPaddedTotal_lt_one design axisIndex value haxis hcorner hslack)
      (selected.orderEmbOfFin hcard).injective hpair⟩

/-- The enumeration of a triple through the axis is injective. -/
theorem injective_axis_triple (axisIndex : Fin 6) {pick : Fin 2 → Fin 5}
    (hinjective : Function.Injective pick) :
    Function.Injective
      ![axisIndex, axisIndex.succAbove (pick 0), axisIndex.succAbove (pick 1)] := by
  have hne : pick 0 ≠ pick 1 := fun heq => absurd (hinjective heq) (by decide)
  have hleftRight : axisIndex.succAbove (pick 0) ≠ axisIndex.succAbove (pick 1) :=
    fun heq => hne (Fin.succAbove_right_injective heq)
  intro first second hfirstSecond
  fin_cases first <;> fin_cases second <;>
    simp [Fin.succAbove_ne, (Fin.succAbove_ne _ _).symm, hleftRight, hleftRight.symm]
      at hfirstSecond ⊢

/-- **THE CORNER THRESHOLD LAW.**  A positive corner slack at an atom puts the chart
objective strictly above the level. -/
theorem lt_chartObjective_of_corner_slack (design : WeightedDesign 6 3) (axisIndex : Fin 6)
    (value : ℝ) (haxis : design.atom axisIndex ⬝ᵥ design.atom axisIndex ≠ 0)
    (hcorner : 0 < cornerEntry design axisIndex value)
    (hshift : 0 ≤ design.weight axisIndex + value)
    (hothers : ∀ index : Fin 5, 0 < design.weight (axisIndex.succAbove index) + value)
    (hslack : 2 * (design.weight axisIndex + value)
        * (1 - design.weight axisIndex * (design.atom axisIndex ⬝ᵥ design.atom axisIndex))
      < cornerEntry design axisIndex value * (design.weight axisIndex - 5 * value)) :
    value < chartObjective (chartPointOfDesign design) := by
  obtain ⟨pick, hinjective, hpd⟩ := exists_posDef_gap_triple_sub_smul_of_corner_slack design
    axisIndex value haxis hcorner hshift hothers hslack
  exact value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective _
    (injective_axis_triple axisIndex hinjective) hpd

/-! At the level zero the corner slack condition reads `2 + t_c < 3 s_c`.  That form is
prior art: `Gtz.exists_dominating_triple_of_share_budget` in
`Gtz/Reduction/ShareBudgetLifting.lean` gives a dominating triple through the atom
from `2 + t_c <= 3 s_c` at every size, through projection certificates.  The level
version above is the new content. -/

/-! ## The crux consequences -/

/-- The atom vectors of a crux are nonzero. -/
theorem SixThreeCrux.atom_dotProduct_self_ne_zero (crux : SixThreeCrux) (atomIndex : Fin 6) :
    crux.design.atom atomIndex ⬝ᵥ crux.design.atom atomIndex ≠ 0 := by
  intro hnorm
  have hzero : crux.design.atom atomIndex = 0 := dotProduct_self_eq_zero.mp hnorm
  obtain ⟨other, hother⟩ := Fintype.exists_ne_of_one_lt_card (by simp) atomIndex
  exact crux.hasNoParallelPair ⟨other, atomIndex, 0, hother, by rw [hzero, zero_smul]⟩

/-- The corner of a crux at its value is positive: all atoms are heavy and the value
is negative. -/
theorem SixThreeCrux.cornerEntry_pos (crux : SixThreeCrux) (atomIndex : Fin 6) :
    0 < cornerEntry crux.design atomIndex (chartObjective (chartPointOfDesign crux.design)) := by
  have hheavy : 1 < crux.design.atom atomIndex ⬝ᵥ crux.design.atom atomIndex := by
    have h := crux.isAllHeavy atomIndex
    rwa [leverageOf_eq_dotProduct] at h
  have hweight := crux.design.weight_pos atomIndex
  have hnegative := crux.hasNegativeChartValue
  rw [cornerEntry]
  nlinarith

/-- **THE CORNER SLACK OF A CRUX IS NONNEGATIVE.**  At every atom of a crux,
`κ (t_c - 5 v) <= 2 (t_c + v)(1 - s_c)`. -/
theorem SixThreeCrux.corner_slack_nonneg (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (atomIndex : Fin 6) :
    cornerEntry crux.design atomIndex (chartObjective (chartPointOfDesign crux.design))
        * (crux.design.weight atomIndex - 5 * chartObjective (chartPointOfDesign crux.design))
      ≤ 2 * (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
        * (1 - crux.design.weight atomIndex
          * (crux.design.atom atomIndex ⬝ᵥ crux.design.atom atomIndex)) := by
  by_contra hcon
  rw [not_le] at hcon
  have hlt := lt_chartObjective_of_corner_slack crux.design atomIndex
    (chartObjective (chartPointOfDesign crux.design)) (crux.atom_dotProduct_self_ne_zero atomIndex)
    (crux.cornerEntry_pos atomIndex) (crux.weight_add_value_pos hdata atomIndex).le
    (fun index => crux.weight_add_value_pos hdata _) hcon
  exact lt_irrefl _ hlt

/-- **THE SHARE BOUND OF A CRUX.**  At every atom of a crux,
`3 (t_c - v) s_c <= (t_c + v)(2 + t_c - 5 v)`. -/
theorem SixThreeCrux.three_mul_share_le (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (atomIndex : Fin 6) :
    3 * (crux.design.weight atomIndex - chartObjective (chartPointOfDesign crux.design))
        * (crux.design.weight atomIndex * (crux.design.atom atomIndex ⬝ᵥ crux.design.atom atomIndex))
      ≤ (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
        * (2 + crux.design.weight atomIndex - 5 * chartObjective (chartPointOfDesign crux.design)) := by
  have hslack := crux.corner_slack_nonneg hdata atomIndex
  rw [cornerEntry] at hslack
  linear_combination hslack

/-- **THE TANGENT BOUND.**  The share bound of an atom, read against the tangent line
of the concave share ceiling at the weight one sixth. -/
theorem tangent_share_bound (weight value share : ℝ) (hweight : 0 < weight) (hvalue : value < 0)
    (hshare : 3 * (weight - value) * share ≤ (weight + value) * (2 + weight - 5 * value)) :
    3 * (1 / 6 - value) ^ 2 * share
      ≤ (1 / 6 - value) * (1 / 6 + value) * (13 / 6 - 5 * value)
        + ((1 / 6 - value) ^ 2 - 4 * value * (1 - 2 * value)) * (weight - 1 / 6) := by
  have hdiff : 0 < weight - value := by linarith
  have hkey : (weight - value) * ((1 / 6 - value) * (1 / 6 + value) * (13 / 6 - 5 * value)
        + ((1 / 6 - value) ^ 2 - 4 * value * (1 - 2 * value)) * (weight - 1 / 6)
        - 3 * (1 / 6 - value) ^ 2 * share)
      = value * (2 * value - 1) * (6 * weight - 1) ^ 2 / 9
        + (1 / 6 - value) ^ 2 * ((weight + value) * (2 + weight - 5 * value)
          - 3 * (weight - value) * share) := by
    ring
  have hfirst : 0 ≤ value * (2 * value - 1) * (6 * weight - 1) ^ 2 / 9 :=
    div_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hvalue.le (by linarith)) (sq_nonneg _))
      (by norm_num)
  have hsecond : 0 ≤ (1 / 6 - value) ^ 2 * ((weight + value) * (2 + weight - 5 * value)
      - 3 * (weight - value) * share) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hproduct : 0 ≤ (weight - value) * ((1 / 6 - value) * (1 / 6 + value) * (13 / 6 - 5 * value)
      + ((1 / 6 - value) ^ 2 - 4 * value * (1 - 2 * value)) * (weight - 1 / 6)
      - 3 * (1 / 6 - value) ^ 2 * share) := by
    rw [hkey]
    exact add_nonneg hfirst hsecond
  have hfactor := nonneg_of_mul_nonneg_right hproduct hdiff
  linarith

/-- **THE QUADRATIC VALUE BOUND OF A CRUX.**  The crux value satisfies
`0 <= 2 + 51 v - 90 v^2`. -/
theorem SixThreeCrux.quadratic_value_bound (crux : SixThreeCrux) :
    0 ≤ 2 + 51 * chartObjective (chartPointOfDesign crux.design)
      - 90 * chartObjective (chartPointOfDesign crux.design) ^ 2 := by
  have hstrong := crux.isChartStrongStationaryData
  set point := chartPointOfDesign crux.design with hpoint
  let selection : Finset (Fin 6) → (Fin 6 → ℝ) := fun activeLabel =>
    if hmem : activeLabel ∈ chartArgmaxFamily point
      then Classical.choose (hstrong.exists_tightDir activeLabel hmem) else 0
  have hselection : ∀ activeLabel ∈ chartArgmaxFamily point,
      IsChartTightDirection point.chart point.weight (chartObjective point)
        (id activeLabel) (selection activeLabel) := by
    intro activeLabel hmem
    simp only [selection, hmem, ↓reduceDIte]
    exact Classical.choose_spec (hstrong.exists_tightDir activeLabel hmem)
  obtain ⟨multiplier, hdata⟩ :=
    exists_multiplier_isChartStationaryData_of_isChartStrongStationaryData hstrong selection
      hselection
  set value := chartObjective point with hvalue
  have hnegative : value < 0 := crux.hasNegativeChartValue
  have hbound : ∀ atomIndex : Fin 6,
      3 * (1 / 6 - value) ^ 2
          * (crux.design.weight atomIndex * (crux.design.atom atomIndex ⬝ᵥ crux.design.atom atomIndex))
        ≤ (1 / 6 - value) * (1 / 6 + value) * (13 / 6 - 5 * value)
          + ((1 / 6 - value) ^ 2 - 4 * value * (1 - 2 * value))
            * (crux.design.weight atomIndex - 1 / 6) :=
    fun atomIndex => tangent_share_bound _ _ _ (crux.design.weight_pos atomIndex) hnegative
      (crux.three_mul_share_le hdata atomIndex)
  have hsum := Finset.sum_le_sum fun atomIndex (_ : atomIndex ∈ Finset.univ) => hbound atomIndex
  have hshares : ∑ atomIndex : Fin 6,
      crux.design.weight atomIndex * (crux.design.atom atomIndex ⬝ᵥ crux.design.atom atomIndex)
      = 3 := by
    have h := sum_weight_mul_leverage crux.design
    simp only [leverageOf_eq_dotProduct] at h
    rw [h]
    norm_num
  have hweights : ∑ atomIndex : Fin 6, (crux.design.weight atomIndex - 1 / 6) = 0 := by
    rw [Finset.sum_sub_distrib, crux.design.weight_sum_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [← Finset.mul_sum, hshares, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hweights, mul_zero, add_zero] at hsum
  have hdiff : 0 < 1 / 6 - value := by linarith
  nlinarith [hsum, hdiff]

/-- **THE CRUX VALUE IS ABOVE MINUS THIRTY-SEVEN THOUSANDTHS.** -/
theorem SixThreeCrux.neg_thirty_seven_thousandths_lt_value (crux : SixThreeCrux) :
    -(37 / 1000 : ℝ) < chartObjective (chartPointOfDesign crux.design) := by
  have hquadratic := crux.quadratic_value_bound
  have hnegative := crux.hasNegativeChartValue
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(37 / 1000) - chartObjective (chartPointOfDesign crux.design)
    by linarith) (show (0 : ℝ) ≤ 37 / 1000 - chartObjective (chartPointOfDesign crux.design)
    by linarith)]

end Gtz
