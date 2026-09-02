/-
# The pair averaging law

## The level minors of a pair

Fix a chart point of size six and rank three, a level `v`, and a pair of atoms
`(c, d)`.  The level gap block of the pair has the diagonal entries
`q_c = P_cc - t_c - v` and `q_d`, and the off-diagonal entry `p = P_cd`.  Its
determinant is the level pair minor.  For an atom `b` outside the pair, the level
gap block of the ordered triple `(c, d, b)` has the determinant
`q_b (q_c q_d - p^2) - (q_d P_cb^2 - 2 p P_cb P_db + q_c P_db^2)`, the level triple
minor.  When the pair block is positive definite, the triple block is positive
definite exactly when the triple minor is positive (`posDef_of_leading_minors_three`).

## The identity

The chart is a symmetric idempotent of trace three, so the squares of a row sum to
the diagonal entry, the products of two rows sum to their common entry, and the
level diagonals sum to `2 - 6 v`.  So the four triple minors outside the pair sum
to a closed form in the pair data (`outsideMinorSum_eq`):

    (q_c q_d - p^2) (2 + t_c + t_d - P_cc - P_dd - 4 v)
      - q_d (P_cc - P_cc^2 - p^2) + 2 p^2 (1 - P_cc - P_dd) - q_c (P_dd - P_dd^2 - p^2).

## The law

A positive outside sum has a positive term, so one triple through the pair is
strictly above the level (`lt_chartObjective_of_outsideMinorSum_pos`).  The sum is
sharp as an average: it is zero when all four triples through the pair are singular
at the level, which is the case of the rigid corner families.

## The crux

At a crux the level is the crux value and every level diagonal is positive, so
every pair whose level block is positive definite has a nonpositive outside sum
(`SixThreeCrux.outsideMinorSum_nonpos`), which is the closed inequality
`SixThreeCrux.pair_average_bound`.
-/
import Gtz.Wave.CornerThresholdLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## The level minors -/

/-- The level diagonal entry `P_cc - t_c - v`. -/
noncomputable def levelDiag (point : ChartPoint 6 3) (value : ℝ) (index : Fin 6) : ℝ :=
  point.chart index index - point.weight index - value

/-- The level pair minor, the determinant of the level gap block of a pair. -/
noncomputable def levelPairMinor (point : ChartPoint 6 3) (value : ℝ) (left right : Fin 6) : ℝ :=
  levelDiag point value left * levelDiag point value right - point.chart left right ^ 2

/-- The level triple minor, the determinant of the level gap block of the ordered
triple `(left, right, outside)`. -/
noncomputable def levelTripleMinor (point : ChartPoint 6 3) (value : ℝ)
    (left right outside : Fin 6) : ℝ :=
  levelDiag point value left * levelDiag point value right * levelDiag point value outside
    + 2 * point.chart left right * point.chart left outside * point.chart right outside
    - levelDiag point value left * point.chart right outside ^ 2
    - levelDiag point value right * point.chart left outside ^ 2
    - levelDiag point value outside * point.chart left right ^ 2

/-- The sum of the level triple minors over the atoms outside the pair. -/
noncomputable def outsideMinorSum (point : ChartPoint 6 3) (value : ℝ) (left right : Fin 6) : ℝ :=
  ∑ outside ∈ (Finset.univ.erase left).erase right, levelTripleMinor point value left right outside

/-! ## The chart sums -/

/-- The chart is symmetric, entrywise. -/
theorem chart_apply_comm (point : ChartPoint 6 3) (left right : Fin 6) :
    point.chart right left = point.chart left right := by
  have h := congrFun (congrFun point.isSymmetric left) right
  rw [Matrix.transpose_apply] at h
  exact h

/-- The products of two rows of the chart sum to their common entry. -/
theorem sum_chart_mul_chart (point : ChartPoint 6 3) (left right : Fin 6) :
    ∑ index : Fin 6, point.chart left index * point.chart right index = point.chart left right := by
  have h := congrFun (congrFun point.isIdempotent left) right
  rw [Matrix.mul_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun index _ => ?_
  rw [chart_apply_comm point index right]

/-- The diagonal of the chart sums to three. -/
theorem sum_chart_diag (point : ChartPoint 6 3) : ∑ index : Fin 6, point.chart index index = 3 := by
  have h := point.hasTraceRank
  simp only [Matrix.trace, Matrix.diag] at h
  rw [h]
  norm_num

/-- The level diagonals sum to `2 - 6 v`. -/
theorem sum_levelDiag (point : ChartPoint 6 3) (value : ℝ) :
    ∑ index : Fin 6, levelDiag point value index = 2 - 6 * value := by
  simp only [levelDiag]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_chart_diag, point.weight_sum_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ## The identity -/

/-- The level triple minor, read against the pair minor. -/
theorem levelTripleMinor_eq (point : ChartPoint 6 3) (value : ℝ) (left right outside : Fin 6) :
    levelTripleMinor point value left right outside
      = levelPairMinor point value left right * levelDiag point value outside
        - levelDiag point value right * point.chart left outside ^ 2
        + 2 * point.chart left right * (point.chart left outside * point.chart right outside)
        - levelDiag point value left * point.chart right outside ^ 2 := by
  simp only [levelTripleMinor, levelPairMinor]
  ring

/-- The level triple minors over all six atoms sum to a closed form. -/
theorem sum_levelTripleMinor (point : ChartPoint 6 3) (value : ℝ) (left right : Fin 6) :
    ∑ outside : Fin 6, levelTripleMinor point value left right outside
      = levelPairMinor point value left right * (2 - 6 * value)
        - levelDiag point value right * point.chart left left
        + 2 * point.chart left right * point.chart left right
        - levelDiag point value left * point.chart right right := by
  rw [Finset.sum_congr rfl fun outside _ => levelTripleMinor_eq point value left right outside]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_levelDiag]
  have hleft : ∑ outside : Fin 6, point.chart left outside ^ 2 = point.chart left left := by
    rw [← sum_chart_mul_chart point left left]
    exact Finset.sum_congr rfl fun outside _ => by ring
  have hright : ∑ outside : Fin 6, point.chart right outside ^ 2 = point.chart right right := by
    rw [← sum_chart_mul_chart point right right]
    exact Finset.sum_congr rfl fun outside _ => by ring
  rw [hleft, hright, sum_chart_mul_chart point left right]

/-- The level triple minor at the left atom itself. -/
theorem levelTripleMinor_left (point : ChartPoint 6 3) (value : ℝ) (left right : Fin 6) :
    levelTripleMinor point value left right left
      = levelDiag point value left * levelPairMinor point value left right
        + 2 * point.chart left right ^ 2 * point.chart left left
        - levelDiag point value left * point.chart left right ^ 2
        - levelDiag point value right * point.chart left left ^ 2 := by
  simp only [levelTripleMinor, levelPairMinor]
  rw [chart_apply_comm point left right]
  ring

/-- The level triple minor at the right atom itself. -/
theorem levelTripleMinor_right (point : ChartPoint 6 3) (value : ℝ) (left right : Fin 6) :
    levelTripleMinor point value left right right
      = levelDiag point value right * levelPairMinor point value left right
        + 2 * point.chart left right ^ 2 * point.chart right right
        - levelDiag point value right * point.chart left right ^ 2
        - levelDiag point value left * point.chart right right ^ 2 := by
  simp only [levelTripleMinor, levelPairMinor]
  ring

/-- **THE PAIR AVERAGING IDENTITY.**  The four level triple minors outside a pair sum
to a closed form in the pair data. -/
theorem outsideMinorSum_eq (point : ChartPoint 6 3) (value : ℝ) {left right : Fin 6}
    (hne : left ≠ right) :
    outsideMinorSum point value left right
      = levelPairMinor point value left right
          * (2 + point.weight left + point.weight right - point.chart left left
            - point.chart right right - 4 * value)
        - (levelDiag point value right
              * (point.chart left left - point.chart left left ^ 2 - point.chart left right ^ 2)
            - 2 * point.chart left right ^ 2 * (1 - point.chart left left - point.chart right right)
            + levelDiag point value left
              * (point.chart right right - point.chart right right ^ 2
                - point.chart left right ^ 2)) := by
  have hsplitLeft := Finset.add_sum_erase Finset.univ (levelTripleMinor point value left right)
    (Finset.mem_univ left)
  have hsplitRight := Finset.add_sum_erase (Finset.univ.erase left)
    (levelTripleMinor point value left right) (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ right⟩)
  have hsum := sum_levelTripleMinor point value left right
  have hleft := levelTripleMinor_left point value left right
  have hright := levelTripleMinor_right point value left right
  have houtside : outsideMinorSum point value left right
      = ∑ outside : Fin 6, levelTripleMinor point value left right outside
        - levelTripleMinor point value left right left
        - levelTripleMinor point value left right right := by
    rw [outsideMinorSum]
    linarith
  rw [houtside, hsum, hleft, hright]
  simp only [levelPairMinor, levelDiag]
  ring

/-! ## The three-by-three certificate -/

/-- **POSITIVE LEADING MINORS GIVE A POSITIVE DEFINITE MATRIX.**  A symmetric
three-by-three matrix with positive leading minors is positive definite.  The
quadratic form times the first two minors is a sum of three squares. -/
theorem posDef_of_leading_minors_three (M : Matrix (Fin 3) (Fin 3) ℝ) (hsymm : Mᵀ = M)
    (hfirst : 0 < M 0 0) (hsecond : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (hthird : 0 < M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2
      - M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2) :
    M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq hsymm, fun probe hprobe => ?_⟩
  have h10 : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun hsymm 0) 1
    rw [Matrix.transpose_apply] at h
    exact h
  have h20 : M 2 0 = M 0 2 := by
    have h := congrFun (congrFun hsymm 0) 2
    rw [Matrix.transpose_apply] at h
    exact h
  have h21 : M 2 1 = M 1 2 := by
    have h := congrFun (congrFun hsymm 1) 2
    rw [Matrix.transpose_apply] at h
    exact h
  rw [star_trivial, dotProduct_mulVec_three, h10, h20, h21]
  have hidentity : M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2)
        * (probe 0 * (M 0 0 * probe 0 + M 0 1 * probe 1 + M 0 2 * probe 2)
          + probe 1 * (M 0 1 * probe 0 + M 1 1 * probe 1 + M 1 2 * probe 2)
          + probe 2 * (M 0 2 * probe 0 + M 1 2 * probe 1 + M 2 2 * probe 2))
      = (M 0 0 * M 1 1 - M 0 1 ^ 2) * (M 0 0 * probe 0 + M 0 1 * probe 1 + M 0 2 * probe 2) ^ 2
        + ((M 0 0 * M 1 1 - M 0 1 ^ 2) * probe 1 + (M 0 0 * M 1 2 - M 0 1 * M 0 2) * probe 2) ^ 2
        + M 0 0 * (M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2
          - M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2) * probe 2 ^ 2 := by
    ring
  have hproduct : 0 < M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := mul_pos hfirst hsecond
  have hfirstSquare : 0 ≤ (M 0 0 * M 1 1 - M 0 1 ^ 2)
      * (M 0 0 * probe 0 + M 0 1 * probe 1 + M 0 2 * probe 2) ^ 2 :=
    mul_nonneg hsecond.le (sq_nonneg _)
  have hsecondSquare : 0 ≤ ((M 0 0 * M 1 1 - M 0 1 ^ 2) * probe 1
      + (M 0 0 * M 1 2 - M 0 1 * M 0 2) * probe 2) ^ 2 := sq_nonneg _
  have hthirdSquare : 0 ≤ M 0 0 * (M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2
      - M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2) * probe 2 ^ 2 :=
    mul_nonneg (mul_nonneg hfirst.le hthird.le) (sq_nonneg _)
  have hkey : 0 < M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2)
      * (probe 0 * (M 0 0 * probe 0 + M 0 1 * probe 1 + M 0 2 * probe 2)
        + probe 1 * (M 0 1 * probe 0 + M 1 1 * probe 1 + M 1 2 * probe 2)
        + probe 2 * (M 0 2 * probe 0 + M 1 2 * probe 1 + M 2 2 * probe 2)) := by
    rw [hidentity]
    by_contra hnonpos
    rw [not_lt] at hnonpos
    have hthirdZero : M 0 0 * (M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2
        - M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2) * probe 2 ^ 2 = 0 := by
      linarith
    have hlast : probe 2 = 0 := by
      rcases mul_eq_zero.mp hthirdZero with hcoeff | hsquare
      · exact absurd hcoeff (mul_pos hfirst hthird).ne'
      · exact (pow_eq_zero_iff two_ne_zero).mp hsquare
    have hsecondZero : ((M 0 0 * M 1 1 - M 0 1 ^ 2) * probe 1
        + (M 0 0 * M 1 2 - M 0 1 * M 0 2) * probe 2) ^ 2 = 0 := by
      linarith
    have hmiddle : probe 1 = 0 := by
      have hbase := (pow_eq_zero_iff two_ne_zero).mp hsecondZero
      rw [hlast, mul_zero, add_zero] at hbase
      rcases mul_eq_zero.mp hbase with hcoeff | hentry
      · exact absurd hcoeff hsecond.ne'
      · exact hentry
    have hfirstZero : (M 0 0 * M 1 1 - M 0 1 ^ 2)
        * (M 0 0 * probe 0 + M 0 1 * probe 1 + M 0 2 * probe 2) ^ 2 = 0 := by
      linarith
    have hhead : probe 0 = 0 := by
      rcases mul_eq_zero.mp hfirstZero with hcoeff | hsquare
      · exact absurd hcoeff hsecond.ne'
      · have hbase := (pow_eq_zero_iff two_ne_zero).mp hsquare
        rw [hmiddle, hlast, mul_zero, mul_zero, add_zero, add_zero] at hbase
        rcases mul_eq_zero.mp hbase with hcoeff | hentry
        · exact absurd hcoeff hfirst.ne'
        · exact hentry
    apply hprobe
    funext index
    fin_cases index
    · simpa using hhead
    · simpa using hmiddle
    · simpa using hlast
  exact (mul_pos_iff_of_pos_left hproduct).mp hkey

/-! ## The level block of a triple -/

/-- The entry of the level block of a triple. -/
theorem levelBlock_apply (point : ChartPoint 6 3) (value : ℝ) (pick : Fin 3 → Fin 6)
    (row col : Fin 3) :
    ((chartPointGap point).submatrix pick pick - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)) row col
      = point.chart (pick row) (pick col)
        - (if pick row = pick col then point.weight (pick row) else 0)
        - (if row = col then value else 0) := by
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, chartPointGap, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **A POSITIVE TRIPLE MINOR OVER A POSITIVE PAIR IS A BLOCK STRICTLY ABOVE THE LEVEL.** -/
theorem posDef_levelBlock_of_levelTripleMinor_pos (point : ChartPoint 6 3) (value : ℝ)
    {left right outside : Fin 6} (hlr : left ≠ right) (hlo : left ≠ outside) (hro : right ≠ outside)
    (hfirst : 0 < levelDiag point value left) (hpair : 0 < levelPairMinor point value left right)
    (htriple : 0 < levelTripleMinor point value left right outside) :
    (((chartPointGap point).submatrix ![left, right, outside] ![left, right, outside]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef := by
  have hsymm : ((chartPointGap point).submatrix ![left, right, outside] ![left, right, outside]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ
      = (chartPointGap point).submatrix ![left, right, outside] ![left, right, outside]
        - value • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_submatrix, chartPointGap_transpose]
  have h00 : ((chartPointGap point).submatrix ![left, right, outside] ![left, right, outside]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 = levelDiag point value left := by
    rw [levelBlock_apply]
    simp [levelDiag]
  have h11 : ((chartPointGap point).submatrix ![left, right, outside] ![left, right, outside]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 = levelDiag point value right := by
    rw [levelBlock_apply]
    simp [levelDiag]
  have h22 : ((chartPointGap point).submatrix ![left, right, outside] ![left, right, outside]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 2 2 = levelDiag point value outside := by
    rw [levelBlock_apply]
    simp [levelDiag]
  have h01 : ((chartPointGap point).submatrix ![left, right, outside] ![left, right, outside]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 1 = point.chart left right := by
    rw [levelBlock_apply]
    simp [hlr]
  have h02 : ((chartPointGap point).submatrix ![left, right, outside] ![left, right, outside]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 2 = point.chart left outside := by
    rw [levelBlock_apply]
    simp [hlo]
  have h12 : ((chartPointGap point).submatrix ![left, right, outside] ![left, right, outside]
      - value • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 2 = point.chart right outside := by
    rw [levelBlock_apply]
    simp [hro]
  refine posDef_of_leading_minors_three _ hsymm ?_ ?_ ?_
  · rw [h00]
    exact hfirst
  · rw [h00, h11, h01]
    rw [levelPairMinor] at hpair
    exact hpair
  · rw [h00, h11, h22, h01, h02, h12]
    rw [levelTripleMinor] at htriple
    linarith

/-! ## The pair averaging law -/

/-- A positive outside sum has a positive term. -/
theorem exists_levelTripleMinor_pos_of_outsideMinorSum_pos (point : ChartPoint 6 3) (value : ℝ)
    {left right : Fin 6} (hsum : 0 < outsideMinorSum point value left right) :
    ∃ outside : Fin 6, outside ≠ left ∧ outside ≠ right
      ∧ 0 < levelTripleMinor point value left right outside := by
  by_contra hcon
  have hnonpos : ∀ outside ∈ (Finset.univ.erase left).erase right,
      levelTripleMinor point value left right outside ≤ 0 := by
    intro outside hmem
    rw [Finset.mem_erase, Finset.mem_erase] at hmem
    by_contra hpos
    rw [not_le] at hpos
    exact hcon ⟨outside, hmem.2.1, hmem.1, hpos⟩
  have hsumNonpos := Finset.sum_nonpos hnonpos
  rw [outsideMinorSum] at hsum
  linarith

/-- **THE PAIR AVERAGING LAW.**  A pair with a positive level diagonal, a positive
level pair minor, and a positive outside sum lies in a triple strictly above the
level, so the chart objective is strictly above the level. -/
theorem lt_chartObjective_of_outsideMinorSum_pos (point : ChartPoint 6 3) (value : ℝ)
    {left right : Fin 6} (hne : left ≠ right) (hfirst : 0 < levelDiag point value left)
    (hpair : 0 < levelPairMinor point value left right)
    (hsum : 0 < outsideMinorSum point value left right) :
    value < chartObjective point := by
  obtain ⟨outside, hol, hor, hpos⟩ :=
    exists_levelTripleMinor_pos_of_outsideMinorSum_pos point value hsum
  have hinjective : Function.Injective ![left, right, outside] := by
    intro first second hfirstSecond
    fin_cases first <;> fin_cases second <;>
      simp [hne, hne.symm, hol, hol.symm, hor, hor.symm] at hfirstSecond ⊢
  exact value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective point hinjective
    (posDef_levelBlock_of_levelTripleMinor_pos point value hne hol.symm hor.symm hfirst hpair hpos)

/-! ## The crux consequences -/

/-- The level diagonal of a crux at its value is positive. -/
theorem SixThreeCrux.levelDiag_pos (crux : SixThreeCrux) (atomIndex : Fin 6) :
    0 < levelDiag (chartPointOfDesign crux.design) (chartObjective (chartPointOfDesign crux.design))
      atomIndex := by
  have hcorner := crux.cornerEntry_pos atomIndex
  rw [cornerEntry] at hcorner
  have hchart : (chartPointOfDesign crux.design).chart atomIndex atomIndex
      = crux.design.weight atomIndex * (crux.design.atom atomIndex ⬝ᵥ crux.design.atom atomIndex) := by
    show projectionOfDesign crux.design atomIndex atomIndex = _
    rw [projectionOfDesign_apply, Real.mul_self_sqrt (crux.design.weight_pos atomIndex).le]
  rw [levelDiag, hchart]
  exact hcorner

/-- **THE OUTSIDE SUM OF A CRUX IS NONPOSITIVE.**  At a crux, every pair whose level
block is positive definite has a nonpositive outside sum. -/
theorem SixThreeCrux.outsideMinorSum_nonpos (crux : SixThreeCrux) {left right : Fin 6}
    (hne : left ≠ right)
    (hpair : 0 < levelPairMinor (chartPointOfDesign crux.design)
      (chartObjective (chartPointOfDesign crux.design)) left right) :
    outsideMinorSum (chartPointOfDesign crux.design) (chartObjective (chartPointOfDesign crux.design))
      left right ≤ 0 := by
  by_contra hcon
  rw [not_le] at hcon
  exact lt_irrefl _ (lt_chartObjective_of_outsideMinorSum_pos _ _ hne (crux.levelDiag_pos left)
    hpair hcon)

/-- **THE PAIR AVERAGE BOUND OF A CRUX.**  At a crux, for every pair whose level
block is positive definite,
`(q_c q_d - p^2)(2 + t_c + t_d - P_cc - P_dd - 4 v)
  <= q_d (P_cc - P_cc^2 - p^2) - 2 p^2 (1 - P_cc - P_dd) + q_c (P_dd - P_dd^2 - p^2)`. -/
theorem SixThreeCrux.pair_average_bound (crux : SixThreeCrux) {left right : Fin 6}
    (hne : left ≠ right)
    (hpair : 0 < levelPairMinor (chartPointOfDesign crux.design)
      (chartObjective (chartPointOfDesign crux.design)) left right) :
    levelPairMinor (chartPointOfDesign crux.design) (chartObjective (chartPointOfDesign crux.design))
        left right
        * (2 + crux.design.weight left + crux.design.weight right
          - (chartPointOfDesign crux.design).chart left left
          - (chartPointOfDesign crux.design).chart right right
          - 4 * chartObjective (chartPointOfDesign crux.design))
      ≤ levelDiag (chartPointOfDesign crux.design) (chartObjective (chartPointOfDesign crux.design))
            right
          * ((chartPointOfDesign crux.design).chart left left
            - (chartPointOfDesign crux.design).chart left left ^ 2
            - (chartPointOfDesign crux.design).chart left right ^ 2)
        - 2 * (chartPointOfDesign crux.design).chart left right ^ 2
          * (1 - (chartPointOfDesign crux.design).chart left left
            - (chartPointOfDesign crux.design).chart right right)
        + levelDiag (chartPointOfDesign crux.design) (chartObjective (chartPointOfDesign crux.design))
            left
          * ((chartPointOfDesign crux.design).chart right right
            - (chartPointOfDesign crux.design).chart right right ^ 2
            - (chartPointOfDesign crux.design).chart left right ^ 2) := by
  have hsum := crux.outsideMinorSum_nonpos hne hpair
  rw [outsideMinorSum_eq _ _ hne] at hsum
  have hweightLeft : (chartPointOfDesign crux.design).weight left = crux.design.weight left := rfl
  have hweightRight : (chartPointOfDesign crux.design).weight right = crux.design.weight right := rfl
  rw [hweightLeft, hweightRight] at hsum
  linarith

end Gtz
