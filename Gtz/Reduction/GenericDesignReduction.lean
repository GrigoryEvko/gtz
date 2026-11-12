/-
# The generic design reduction: each size, each rank, each principal minor, generic brackets

`Gtz/Reduction/WeightedCaseOneLimit.lean` proves that the cell `(6,3)` follows from the cell at the
designs with twenty nonzero triple determinants.  This module gives the scale of that result.

EACH RESULT OF THIS MODULE IS A REDUCTION.  Each one is field-blind.  NO RESULT IS A STEP ON THE TWO
OPEN STATEMENTS `Gtz.LawW` (or `Gtz.WeightedCaseOneStrict`) and `Gtz.WeightedSomeDeterminantNonneg`.
A reduction makes the set of the designs smaller.  It does not prove the cell on that set.

## The results

* EACH SIZE AT RANK THREE.  `Gtz.gtzWeightedAll_three_of_lawW_of_someDeterminantNonneg`,
  `Gtz.gtzWeightedAll_three_of_weightedCaseOneStrict_of_someDeterminantNonneg` and
  `Gtz.gtzWeightedAll_three_iff_strict_and_someDeterminantNonneg`: the two open statements at the
  cell `(6,3)` give the weighted statement at rank three for each size.
  `Gtz.gtzOriginal_rank_three_of_lawW_of_someDeterminantNonneg` gives the statement of 1997.
* EACH PRINCIPAL MINOR, EACH CELL.  `Gtz.exists_subsetDetGeneric_design`: let a design of the size
  `m ≥ 2` and the rank `k` have no subset that dominates.  Then some design with the same chart has
  no subset that dominates, and `det (1 - S_S) ≠ 0` for each subset `S` of the labels.  By the
  identity of Sylvester `Gtz.chartMinor_eq`, each principal minor of its chart gap is not zero.
* `Gtz.gtzWeighted_of_subsetDetGeneric` and `Gtz.gtzWeighted_of_detGeneric`: the cell `(m, k)`
  follows from the cell at the generic designs, for each size and each rank.
* THE ATOM LANGUAGE.  At a design with `Gtz.SubsetDetGeneric`: no leverage is one
  (`Gtz.leverageOf_ne_one_of_subsetDetGeneric`), and at the rank three no pair minor is zero
  (`Gtz.pairGapMinor_ne_zero_of_subsetDetGeneric`).  At `(6,3)` the numbers `Gtz.columnSide`,
  `Gtz.rowSide` and `Gtz.doubleGapDet` of the window law are not zero.  The two surplus values of
  the window law are quotients with a denominator that is not zero.
* STRESS-FREE AT NO COST.  `Gtz.gtzWeighted_six_three_of_subsetDetGeneric_of_stressFree`: the cell
  `(6,3)` follows from the cell at the designs that are generic and stress-free.  A design with a
  stress has a triple that dominates (`Gtz.exists_dominating_sixThree_of_stress`).  The form with no
  parallel pair is `Gtz.gtzWeighted_six_three_of_subsetDetGeneric_of_noParallelPair`.
* THE TWO OPEN STATEMENTS AT THE GENERIC DESIGNS ONLY.
  `Gtz.gtzWeighted_six_three_of_strict_of_det_at_generic`: the strict form of weighted Case I and
  the determinant statement are necessary only at the designs that are generic and stress-free.
* THE CONFIGURATION MOVE, EACH CELL.  `Gtz.exists_frameGeneric_chart_design`: let an `(m, k)` design
  have no subset that dominates.  Then some design with the same weights has no subset that
  dominates, and each `k` different atoms of that design are independent (`Gtz.FrameGeneric`).
  `Gtz.gtzWeighted_of_frameGeneric`: the cell `(m, k)` follows from the cell at the designs with
  independent atoms that are generic at each subset.
* TWENTY NONZERO BRACKETS AT `(6,3)`.  `Gtz.gtzWeighted_six_three_of_bracketGeneric` and
  `Gtz.gtzWeighted_six_three_of_bracketGeneric_of_detGeneric`: the cell `(6,3)` follows from the
  cell at the designs with twenty nonzero brackets (`Gtz.BracketGeneric`) and generic weights.
  `Gtz.gtzWeighted_six_three_of_strict_of_det_at_bracketGeneric` is the form with the two open
  statements at those designs only.

## The method

The weight move is the method of `Gtz/Reduction/WeightedCaseOneLimit.lean`: the weights move along
a direction with the sum zero, by a small generic step.  The direction of this module is the
balance direction `Gtz.balanceDirection`: `-1` at one label and `1 / (m - 1)` at each other label.
Its entries are not zero for each size `m ≥ 2`, and the size can be odd.  The determinant of a
moved block is, up to a factor that is not zero, a value of a characteristic polynomial
(`Gtz.det_sub_smul_diagonal_ne_zero_of_ne_zero`).

The configuration move changes the chart and keeps the weights.  The scaled frame `W` of the design
moves to `W + step • E` with a fixed Vandermonde frame `E` (`Gtz.vandermondeFrame`).  The chart of
the moved frame is the projection on its column space (`Gtz.frameChart`).  It is continuous at the
step zero (`Gtz.continuousAt_frameChart_movedFrame`).  Each failure has a vector with a negative
value, and a small step keeps the value negative.

## Prior art

* `Gtz.exists_persistence_bound`, `Gtz.gtzWeighted_six_three_of_detGeneric`, `Gtz.DetGeneric` and
  `Gtz.hasDominatingSubset_of_det_pos` (`Gtz/Reduction/WeightedCaseOneLimit.lean`).  The persistence
  lemma is general in the size and the rank.
* `Gtz.chartMinor` and `Gtz.chartMinor_eq`, the identity of Sylvester for each principal minor of
  the chart gap, and the numbers `Gtz.columnSide`, `Gtz.rowSide`, `Gtz.doubleGapDet`
  (`Gtz/Reduction/WeightedCaseOneLawW.lean`).
* `Gtz.rank_three_iff_six_three` (`Gtz/Reduction/StressWalk.lean`).
* `Gtz.exists_dominating_sixThree_of_stress` and `Gtz.not_hasParallelPair_of_no_stress`
  (`Gtz/Reduction/StressConditionalWalk.lean`), `Gtz.IsStressFreeDesign`
  (`Gtz/Design/LineFreeConicBridge.lean`).
* `Gtz.det_one_sub_vecMulVec` (`Gtz/Quantitative/ProjectionOnePointMarginal.lean`).
* `Gtz.pairGapMinor` (`Gtz/Design/TripleGramSylvester.lean`) and
  `Gtz.det_pairGap_eq_neg_pairGapMinor` (`Gtz/Wave/InsertionDowndateLedger.lean`).
* `Gtz.perturbedWeightChartPoint`, `Gtz.chartPointHasDesign`, `Gtz.exists_weight_floor`.
* `Gtz.scaledAtomRows`, `Gtz.transpose_mul_scaledAtomRows`, `Gtz.projectionOfDesign` and
  `Gtz.submatrix_mul_transpose_eq` (`Gtz/LinAlg/ProjectionForm.lean`).
* `Gtz.atomBracket` (`Gtz/Design/PrimitiveTightClassification.lean`).

## What this module does not prove

* It does not prove `Gtz.LawW`, `Gtz.WeightedCaseOneStrict` or `Gtz.WeightedSomeDeterminantNonneg`.
* It does not prove a reduction to ONE open chirotope cell.  The designs with twenty nonzero
  brackets are the union of all the open chirotope cells.  The two moves are small, and a small
  move does not go from one open cell into a different open cell.
* It does not prove that the generic designs are dense, or that they have the full measure.  Each
  reduction uses one generic design near a design with no subset that dominates.

The module makes no change to a declaration of the tree.
-/
import Mathlib
import Gtz.Reduction.WeightedCaseOneLimit
import Gtz.Reduction.StressConditionalWalk
import Gtz.Design.LineFreeConicBridge
import Gtz.Design.PrimitiveTightClassification
import Gtz.Quantitative.ProjectionOnePointMarginal
import Gtz.Wave.InsertionDowndateLedger

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {size rank : ℕ}

/-! ## 1. Each size at rank three -/

/-- **RANK THREE FROM THE STRICT FORM.**  The strict form of weighted Case I and the weighted
determinant statement are statements about the cell `(6,3)`.  They give the weighted statement at
rank three for each size.  The step from the cell `(6,3)` to each size is the prior theorem
`Gtz.rank_three_iff_six_three`. -/
theorem gtzWeightedAll_three_of_weightedCaseOneStrict_of_someDeterminantNonneg
    (hstrict : WeightedCaseOneStrict) (hW : WeightedSomeDeterminantNonneg) : GtzWeightedAll 3 :=
  rank_three_iff_six_three.mpr
    (gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg hstrict hW)

/-- **RANK THREE FROM THE WINDOW LAW.**  The window law `Gtz.LawW` and the weighted determinant
statement give the weighted statement at rank three for each size. -/
theorem gtzWeightedAll_three_of_lawW_of_someDeterminantNonneg (hlaw : LawW)
    (hW : WeightedSomeDeterminantNonneg) : GtzWeightedAll 3 :=
  gtzWeightedAll_three_of_weightedCaseOneStrict_of_someDeterminantNonneg
    (weightedCaseOneStrict_of_lawW hlaw) hW

/-- **RANK THREE IS THE STRICT FORM TOGETHER WITH THE DETERMINANT STATEMENT.**  The weighted
statement at rank three for each size is equivalent to the pair `Gtz.WeightedCaseOneStrict` and
`Gtz.WeightedSomeDeterminantNonneg`. -/
theorem gtzWeightedAll_three_iff_strict_and_someDeterminantNonneg :
    GtzWeightedAll 3 ↔ WeightedCaseOneStrict ∧ WeightedSomeDeterminantNonneg :=
  rank_three_iff_six_three.trans gtzWeighted_six_three_iff_strict_and_someDeterminantNonneg

/-- **THE STATEMENT OF 1997 AT RANK THREE.**  The window law and the weighted determinant statement
give the statement `Gtz.GtzOriginal n 3` for each number of rows. -/
theorem gtzOriginal_rank_three_of_lawW_of_someDeterminantNonneg (hlaw : LawW)
    (hW : WeightedSomeDeterminantNonneg) : ∀ n, 0 < n → GtzOriginal n 3 :=
  original_of_weighted 3 (gtzWeightedAll_three_of_lawW_of_someDeterminantNonneg hlaw hW)

/-! ## 2. The generic step for each subset of the labels -/

/-- **The determinant of a moved block, for entries that are not zero.**  Let each entry of
`entries` be not zero.  Let the step not be a root of the characteristic polynomial of
`diagonal entries⁻¹ * block`.  Then `block - step • diagonal entries` has a nonzero determinant.
The index type can be each finite type.  The lemma `Gtz.det_sub_smul_diagonal_ne_zero` is the case
of three slots and entries with the square one. -/
theorem det_sub_smul_diagonal_ne_zero_of_ne_zero {index : Type*} [Fintype index]
    [DecidableEq index] (block : Matrix index index ℝ) (entries : index → ℝ)
    (hentries : ∀ slot, entries slot ≠ 0) {step : ℝ}
    (hroot : (Matrix.diagonal (fun slot => (entries slot)⁻¹) * block).charpoly.eval step ≠ 0) :
    (block - step • Matrix.diagonal entries).det ≠ 0 := by
  intro hzero
  apply hroot
  have hinverse : Matrix.diagonal (fun slot => (entries slot)⁻¹) * Matrix.diagonal entries
      = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext slot
    exact inv_mul_cancel₀ (hentries slot)
  have hfactor : Matrix.scalar index step
        - Matrix.diagonal (fun slot => (entries slot)⁻¹) * block
      = -(Matrix.diagonal (fun slot => (entries slot)⁻¹)
          * (block - step • Matrix.diagonal entries)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hinverse, neg_sub, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal]
  rw [Matrix.eval_charpoly, hfactor, Matrix.det_neg, Matrix.det_mul, hzero, mul_zero, mul_zero]

/-- The characteristic polynomial of the scaled block of a subset `S` of the labels.  The block is
the principal block of the chart gap on `S`, and the scale is the inverse of the direction. -/
noncomputable def scaledMinorCharpoly (point : ChartPoint size rank) (direction : Fin size → ℝ)
    (S : Finset (Fin size)) : Polynomial ℝ :=
  (Matrix.diagonal (fun label : S => (direction label)⁻¹)
    * (chartPointGap point).submatrix (fun label : S => (label : Fin size))
        (fun label : S => (label : Fin size))).charpoly

/-- **THE GENERIC STEP FOR EACH SUBSET.**  Let each entry of the direction be not zero.  Each
interval from zero to a positive bound has a step with this property.  For each subset `S` of the
labels, the principal block on `S` of `K - step • diagonal direction` has a nonzero determinant.
Here `K` is the chart gap.

The product of the characteristic polynomials of all the subsets is a polynomial that is not zero.
It has a finite number of roots, and the interval has an infinite number of points. -/
theorem exists_generic_step_of_ne_zero (point : ChartPoint size rank) (direction : Fin size → ℝ)
    (hdirection : ∀ label, direction label ≠ 0) {bound : ℝ} (hbound : 0 < bound) :
    ∃ step : ℝ, 0 < step ∧ step < bound ∧ ∀ S : Finset (Fin size),
      ((chartPointGap point - step • Matrix.diagonal direction).submatrix
        (fun label : S => (label : Fin size)) (fun label : S => (label : Fin size))).det ≠ 0 := by
  have hproductNe : (∏ S : Finset (Fin size), scaledMinorCharpoly point direction S) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun S _ => (Matrix.charpoly_monic _).ne_zero
  obtain ⟨step, hstepMem, hstepRoot⟩ := (Set.Ioo_infinite hbound).exists_notMem_finset
    (∏ S : Finset (Fin size), scaledMinorCharpoly point direction S).roots.toFinset
  refine ⟨step, hstepMem.1, hstepMem.2, fun S => ?_⟩
  have hevalProduct :
      (∏ S' : Finset (Fin size), scaledMinorCharpoly point direction S').eval step ≠ 0 := by
    intro hzero
    exact hstepRoot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hproductNe).mpr hzero))
  have hevalOne : (scaledMinorCharpoly point direction S).eval step ≠ 0 := by
    intro hzero
    apply hevalProduct
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ S) hzero
  have hsubmatrix : (chartPointGap point - step • Matrix.diagonal direction).submatrix
        (fun label : S => (label : Fin size)) (fun label : S => (label : Fin size))
      = (chartPointGap point).submatrix (fun label : S => (label : Fin size))
          (fun label : S => (label : Fin size))
        - step • Matrix.diagonal (fun label : S => direction label) := by
    ext rowLabel colLabel
    rcases eq_or_ne rowLabel colLabel with rfl | hne
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_eq]
    · have hvalueNe : (rowLabel : Fin size) ≠ (colLabel : Fin size) :=
        fun heq => hne (Subtype.ext heq)
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hvalueNe]
  rw [hsubmatrix]
  exact det_sub_smul_diagonal_ne_zero_of_ne_zero
    ((chartPointGap point).submatrix (fun label : S => (label : Fin size))
      (fun label : S => (label : Fin size)))
    (fun label : S => direction label) (fun label => hdirection label) hevalOne

/-! ## 3. The balance direction -/

/-- **The balance direction.**  The entry is `-1` at the donor and `1 / (m - 1)` at each other
label.  For a size `m ≥ 2` each entry is not zero and the sum is zero.  The size can be odd. -/
noncomputable def balanceDirection (m : ℕ) (donor : Fin m) : Fin m → ℝ :=
  fun label => ((m : ℝ) - 1)⁻¹ - (if label = donor then 1 + ((m : ℝ) - 1)⁻¹ else 0)

/-- The balance direction is `-1` at the donor. -/
theorem balanceDirection_donor (m : ℕ) (donor : Fin m) : balanceDirection m donor donor = -1 := by
  show ((m : ℝ) - 1)⁻¹ - (if donor = donor then 1 + ((m : ℝ) - 1)⁻¹ else 0) = -1
  rw [ite_eq_left rfl]
  ring

/-- The balance direction is `1 / (m - 1)` at a label that is not the donor. -/
theorem balanceDirection_of_ne {m : ℕ} {donor label : Fin m} (hlabel : label ≠ donor) :
    balanceDirection m donor label = ((m : ℝ) - 1)⁻¹ := by
  show ((m : ℝ) - 1)⁻¹ - (if label = donor then 1 + ((m : ℝ) - 1)⁻¹ else 0) = ((m : ℝ) - 1)⁻¹
  rw [ite_eq_right hlabel, sub_zero]

/-- For a size `m ≥ 2` the number `1 / (m - 1)` is positive. -/
theorem inv_cast_sub_one_pos {m : ℕ} (hm : 2 ≤ m) : 0 < ((m : ℝ) - 1)⁻¹ := by
  have hcast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact inv_pos.mpr (by linarith)

/-- For a size `m ≥ 2` each entry of the balance direction is not zero. -/
theorem balanceDirection_ne_zero {m : ℕ} (hm : 2 ≤ m) (donor label : Fin m) :
    balanceDirection m donor label ≠ 0 := by
  by_cases hlabel : label = donor
  · rw [hlabel, balanceDirection_donor]
    norm_num
  · rw [balanceDirection_of_ne hlabel]
    exact (inv_cast_sub_one_pos hm).ne'

/-- For a size `m ≥ 2` each entry of the balance direction is `-1` or more. -/
theorem neg_one_le_balanceDirection {m : ℕ} (hm : 2 ≤ m) (donor label : Fin m) :
    -1 ≤ balanceDirection m donor label := by
  by_cases hlabel : label = donor
  · rw [hlabel, balanceDirection_donor]
  · rw [balanceDirection_of_ne hlabel]
    linarith [inv_cast_sub_one_pos hm]

/-- For a size `m ≥ 2` the balance direction has the sum zero. -/
theorem sum_balanceDirection {m : ℕ} (hm : 2 ≤ m) (donor : Fin m) :
    ∑ label, balanceDirection m donor label = 0 := by
  have hcast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcancel : ((m : ℝ) - 1) * ((m : ℝ) - 1)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  unfold balanceDirection
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ donor), nsmul_eq_mul]
  linear_combination hcancel

/-! ## 4. A generic design with the same chart -/

/-- **A generic design, each subset.**  For each subset `S` of the labels, the determinant of
`1 - S_S` is not zero.  By the identity of Sylvester `Gtz.chartMinor_eq`, each principal minor of
the chart gap `K = P - diag(t)` is not zero. -/
def SubsetDetGeneric {m k : ℕ} (D : WeightedDesign m k) : Prop :=
  ∀ S : Finset (Fin m), (1 - subsetSum D S).det ≠ 0

/-- **A generic design, the subsets of the size of the rank.**  For each subset `C` with `k`
labels, the determinant of the atom gap `S_C - 1` is not zero.  At the cell `(6,3)` this is
`Gtz.DetGeneric`. -/
def RankDetGeneric {m k : ℕ} (D : WeightedDesign m k) : Prop :=
  ∀ C : Finset (Fin m), C.card = k → (subsetSum D C - 1).det ≠ 0

/-- A design that is generic at each subset is generic at the subsets of the size of the rank.
The two determinants are equal up to the sign. -/
theorem rankDetGeneric_of_subsetDetGeneric {m k : ℕ} (D : WeightedDesign m k)
    (hgeneric : SubsetDetGeneric D) : RankDetGeneric D := by
  intro C _ hzero
  apply hgeneric C
  rw [← neg_sub (subsetSum D C) 1, Matrix.det_neg, hzero, mul_zero]

/-- **EACH PRINCIPAL MINOR OF THE CHART GAP.**  A design is generic at each subset if and only if
each principal minor of its chart gap is not zero.  This is the identity of Sylvester
`Gtz.chartMinor_eq` with positive weights. -/
theorem subsetDetGeneric_iff_chartMinor_ne_zero {m k : ℕ} (D : WeightedDesign m k) :
    SubsetDetGeneric D ↔ ∀ S : Finset (Fin m), chartMinor D S ≠ 0 := by
  have hweights : ∀ S : Finset (Fin m), (∏ label ∈ S, D.weight label) ≠ 0 :=
    fun S => (Finset.prod_pos fun label _ => D.weight_pos label).ne'
  have hsign : ∀ S : Finset (Fin m), ((-1 : ℝ) ^ S.card) ≠ 0 :=
    fun S => pow_ne_zero _ (by norm_num)
  constructor
  · intro hgeneric S
    rw [chartMinor_eq]
    exact mul_ne_zero (hweights S) (mul_ne_zero (hsign S) (hgeneric S))
  · intro hminor S hzero
    apply hminor S
    rw [chartMinor_eq, hzero, mul_zero, mul_zero]

/-- **A GENERIC DESIGN WITH THE SAME CHART.**  Let a design of the size `m ≥ 2` and the rank `k`
have no subset of `k` labels that dominates.  Then there is a design with these three properties.
It has the same projection chart.  It is generic at each subset of the labels.  It has no subset
of `k` labels that dominates.

The weights move along the balance direction by a small generic step.  The chart does not change.
The persistence `Gtz.exists_persistence_bound` keeps each failure.  The generic step
`Gtz.exists_generic_step_of_ne_zero` makes each principal minor of the chart gap nonzero. -/
theorem exists_subsetDetGeneric_design {m k : ℕ} (hm : 2 ≤ m) (D : WeightedDesign m k)
    (hnone : ∀ Q : Finset (Fin m), Q.card = k → ¬ Dominates D Q) :
    ∃ moved : WeightedDesign m k, projectionOfDesign moved = projectionOfDesign D
      ∧ SubsetDetGeneric moved ∧ ∀ Q : Finset (Fin m), Q.card = k → ¬ Dominates moved Q := by
  have hsize : 0 < m := by omega
  obtain ⟨donor⟩ : Nonempty (Fin m) := ⟨⟨0, hsize⟩⟩
  have hfails : ∀ Q : Finset (Fin m), Q.card = k → ¬ ChartDominates (chartPointOfDesign D) Q :=
    fun Q hQ hdominates => hnone Q hQ ((dominates_iff_chartDominates D Q hQ).mpr hdominates)
  have hsum := sum_balanceDirection hm donor
  obtain ⟨floor, hfloorPos, hfloor⟩ := exists_weight_floor D hsize
  obtain ⟨bound, hboundPos, hpersist⟩ := exists_persistence_bound (chartPointOfDesign D)
    (balanceDirection m donor) (neg_one_le_balanceDirection hm donor)
  obtain ⟨step, hstepPos, hstepLt, hdet⟩ := exists_generic_step_of_ne_zero (chartPointOfDesign D)
    (balanceDirection m donor) (balanceDirection_ne_zero hm donor) (lt_min hfloorPos hboundPos)
  have hstepFloor : step < floor := lt_of_lt_of_le hstepLt (min_le_left floor bound)
  have hstepBound : step < bound := lt_of_lt_of_le hstepLt (min_le_right floor bound)
  have hpositive : ∀ label,
      0 < (chartPointOfDesign D).weight label + step * balanceDirection m donor label := by
    intro label
    have hweight : floor ≤ (chartPointOfDesign D).weight label := hfloor label
    nlinarith [mul_nonneg hstepPos.le
      (by linarith [neg_one_le_balanceDirection hm donor label] :
        (0 : ℝ) ≤ balanceDirection m donor label + 1)]
  obtain ⟨moved, hmoved⟩ := chartPointHasDesign m k
    (perturbedWeightChartPoint (chartPointOfDesign D) (balanceDirection m donor) step
      (fun label => (hpositive label).le) hsum) hpositive
  refine ⟨moved, congrArg ChartPoint.chart hmoved, ?_, ?_⟩
  · intro S hzero
    have hminor := chartMinor_eq moved S
    rw [hzero, mul_zero, mul_zero] at hminor
    have hgap : chartGapOfDesign moved
        = chartPointGap (chartPointOfDesign D)
          - step • Matrix.diagonal (balanceDirection m donor) := by
      have hgapMoved := congrArg chartPointGap hmoved
      rw [chartPointGap_perturbedWeightChartPoint] at hgapMoved
      exact hgapMoved
    rw [chartMinor, hgap] at hminor
    exact hdet S hminor
  · intro Q hQ hdominates
    have hchartDominates := (dominates_iff_chartDominates moved Q hQ).mp hdominates
    rw [hmoved] at hchartDominates
    exact hpersist step (fun label => (hpositive label).le) hsum hstepPos.le hstepBound Q
      (hfails Q hQ) hchartDominates

/-! ## 5. Each cell follows from its generic designs -/

/-- **GENERIC DESIGNS ARE SUFFICIENT, EACH PRINCIPAL MINOR.**  Let the size be `m ≥ 2`.  If each
`(m, k)` design that is generic at each subset has a subset of `k` labels that dominates, the cell
`Gtz.GtzWeighted m k` is true. -/
theorem gtzWeighted_of_subsetDetGeneric {m k : ℕ} (hm : 2 ≤ m)
    (hgeneric : ∀ D : WeightedDesign m k, SubsetDetGeneric D → HasDominatingSubset D) :
    GtzWeighted m k := by
  intro D
  by_contra hnone
  obtain ⟨moved, -, hmovedGeneric, hmovedNone⟩ :=
    exists_subsetDetGeneric_design hm D fun Q hQ hdominates => hnone ⟨Q, hQ, hdominates⟩
  obtain ⟨Q, hQ, hQdom⟩ := hgeneric moved hmovedGeneric
  exact hmovedNone Q hQ hQdom

/-- **The cells of a size less than two.**  Each cell `(m, k)` with `m ≤ 1` is true.  The rank of a
design is not more than its size.  The cell is a square cell or a cell of the rank zero. -/
theorem gtzWeighted_of_size_lt_two {m k : ℕ} (hsmall : m < 2) : GtzWeighted m k := by
  intro D
  have hrank : k ≤ m := rank_le_of_design D
  have hcases : m = k ∨ k = 0 := by omega
  rcases hcases with heq | hzero
  · subst heq
    exact gtzWeighted_square m D
  · subst hzero
    exact (chartGtz_iff_gtzWeighted m 0).mp (chartGtz_rank_zero m) D

/-- **GENERIC DESIGNS ARE SUFFICIENT AT EACH CELL.**  For each size `m` and each rank `k`: if each
`(m, k)` design with a nonzero determinant of each `k`-subset gap has a `k`-subset that dominates,
the cell `Gtz.GtzWeighted m k` is true.  The cells with `m ≤ 1` are theorems with no hypothesis.
At the cell `(6,3)` this is `Gtz.gtzWeighted_six_three_of_detGeneric`. -/
theorem gtzWeighted_of_detGeneric (m k : ℕ)
    (hgeneric : ∀ D : WeightedDesign m k, RankDetGeneric D → HasDominatingSubset D) :
    GtzWeighted m k := by
  rcases Nat.lt_or_ge m 2 with hsmall | hm
  · exact gtzWeighted_of_size_lt_two hsmall
  · exact gtzWeighted_of_subsetDetGeneric hm fun D hD =>
      hgeneric D (rankDetGeneric_of_subsetDetGeneric D hD)

/-- At the cell `(6,3)` the two names of the generic designs are the same statement. -/
theorem rankDetGeneric_iff_detGeneric (D : WeightedDesign 6 3) : RankDetGeneric D ↔ DetGeneric D :=
  Iff.rfl

/-! ## 6. A generic design in the atom language -/

/-- **No leverage is one.**  At a design that is generic at each subset, no atom has the leverage
one.  The determinant of `1 - g gᵀ` is `1 - |g|²`.  This is the subset with one label. -/
theorem leverageOf_ne_one_of_subsetDetGeneric {m k : ℕ} (D : WeightedDesign m k)
    (hgeneric : SubsetDetGeneric D) (label : Fin m) : leverageOf (D.atom label) ≠ 1 := by
  intro hone
  have hsum : ∑ coord, D.atom label coord ^ 2 = 1 := hone
  apply hgeneric {label}
  rw [subsetSum, Finset.sum_singleton, atomMatrix, det_one_sub_vecMulVec,
    dotProduct_self_eq_sum_sq, hsum, sub_self]

/-- **The pair minor is not zero.**  At a design of the rank three that is generic at each subset,
the pair minor `Gtz.pairGapMinor` of each two different atoms is not zero.  This is the subset
with two labels.  The determinant of the pair gap is minus the pair minor
(`Gtz.det_pairGap_eq_neg_pairGapMinor`). -/
theorem pairGapMinor_ne_zero_of_subsetDetGeneric {m : ℕ} (D : WeightedDesign m 3)
    (hgeneric : SubsetDetGeneric D) {c d : Fin m} (hcd : c ≠ d) :
    pairGapMinor (D.atom c) (D.atom d) ≠ 0 := by
  intro hzero
  apply hgeneric {c, d}
  have hsum : subsetSum D {c, d} = atomMatrix (D.atom c) + atomMatrix (D.atom d) := by
    rw [subsetSum, Finset.sum_pair hcd]
  rw [hsum, det_one_sub_eq_neg_det_sub_one, det_pairGap_eq_neg_pairGapMinor, hzero, neg_neg]

/-- **The column side is not zero.**  At a `(6,3)` design that is generic at each subset, the
number `Gtz.columnSide` of each column is not zero.  This is the subset `Tᶜ - d` with two labels.
The column surplus `Gtz.columnSurplus` is a quotient with this denominator. -/
theorem columnSide_ne_zero_of_subsetDetGeneric (D : WeightedDesign 6 3)
    (hgeneric : SubsetDetGeneric D) (T : Finset (Fin 6)) (d : Fin 6) : columnSide D T d ≠ 0 :=
  hgeneric (Tᶜ.erase d)

/-- **The row side is not zero.**  At a `(6,3)` design that is generic at each subset, the number
`Gtz.rowSide` of each row is not zero.  This is the subset `c + Tᶜ` with four labels.  The row
surplus `Gtz.rowSurplus` is a quotient with this denominator. -/
theorem rowSide_ne_zero_of_subsetDetGeneric (D : WeightedDesign 6 3)
    (hgeneric : SubsetDetGeneric D) (T : Finset (Fin 6)) (c : Fin 6) : rowSide D T c ≠ 0 := by
  intro hzero
  rw [rowSide] at hzero
  apply hgeneric (insert c Tᶜ)
  rw [det_one_sub_eq_neg_det_sub_one, hzero, neg_zero]

/-- **The determinant of each double exchange is not zero.**  At a `(6,3)` design that is generic
at each subset, the number `Gtz.doubleGapDet` is not zero for each pair of labels. -/
theorem doubleGapDet_ne_zero_of_subsetDetGeneric (D : WeightedDesign 6 3)
    (hgeneric : SubsetDetGeneric D) (T : Finset (Fin 6)) (c d : Fin 6) :
    doubleGapDet D T c d ≠ 0 := by
  intro hzero
  rw [doubleGapDet] at hzero
  apply hgeneric (insert c (Tᶜ.erase d))
  rw [det_one_sub_eq_neg_det_sub_one, hzero, neg_zero]

/-- A `(6,3)` design that is generic at each subset has twenty nonzero triple determinants. -/
theorem detGeneric_of_subsetDetGeneric (D : WeightedDesign 6 3) (hgeneric : SubsetDetGeneric D) :
    DetGeneric D :=
  rankDetGeneric_of_subsetDetGeneric D hgeneric

/-! ## 7. Stress-free at no cost, and the two open statements at the generic designs -/

/-- **A design with a stress has a triple that dominates.**  This is the prior theorem
`Gtz.exists_dominating_sixThree_of_stress` in the language of `Gtz.IsStressFreeDesign`.  It has no
open hypothesis. -/
theorem hasDominatingSubset_of_not_stressFree (D : WeightedDesign 6 3)
    (hstressed : ¬ IsStressFreeDesign D) : HasDominatingSubset D := by
  rw [IsStressFreeDesign] at hstressed
  push Not at hstressed
  obtain ⟨stress, hstress, hnonzero⟩ := hstressed
  exact exists_dominating_sixThree_of_stress D hnonzero hstress

/-- **GENERIC AND STRESS-FREE DESIGNS ARE SUFFICIENT.**  If each `(6,3)` design that is generic at
each subset and stress-free has a triple that dominates, the cell `Gtz.GtzWeighted 6 3` is true.
A design with a stress has a triple that dominates, with no open hypothesis
(`Gtz.hasDominatingSubset_of_not_stressFree`). -/
theorem gtzWeighted_six_three_of_subsetDetGeneric_of_stressFree
    (hgeneric : ∀ D : WeightedDesign 6 3, SubsetDetGeneric D → IsStressFreeDesign D →
      HasDominatingSubset D) : GtzWeighted 6 3 := by
  refine gtzWeighted_of_subsetDetGeneric (by norm_num) fun D hD => ?_
  by_cases hfree : IsStressFreeDesign D
  · exact hgeneric D hD hfree
  · exact hasDominatingSubset_of_not_stressFree D hfree

/-- **The form with twenty nonzero triple determinants.**  If each `(6,3)` design that has twenty
nonzero triple determinants and is stress-free has a triple that dominates, the cell
`Gtz.GtzWeighted 6 3` is true. -/
theorem gtzWeighted_six_three_of_detGeneric_of_stressFree
    (hgeneric : ∀ D : WeightedDesign 6 3, DetGeneric D → IsStressFreeDesign D →
      HasDominatingSubset D) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_subsetDetGeneric_of_stressFree fun D hD hfree =>
    hgeneric D (detGeneric_of_subsetDetGeneric D hD) hfree

/-- **The form with no parallel pair.**  Let each `(6,3)` design that is generic at each subset and
has no parallel pair have a triple that dominates.  Then the cell `Gtz.GtzWeighted 6 3` is true.
A stress-free design has no parallel pair (`Gtz.not_hasParallelPair_of_no_stress`). -/
theorem gtzWeighted_six_three_of_subsetDetGeneric_of_noParallelPair
    (hgeneric : ∀ D : WeightedDesign 6 3, SubsetDetGeneric D → ¬ HasParallelPair D →
      HasDominatingSubset D) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_subsetDetGeneric_of_stressFree fun D hD hfree =>
    hgeneric D hD (not_hasParallelPair_of_no_stress D hfree)

/-- **THE TWO OPEN STATEMENTS AT THE GENERIC DESIGNS ONLY.**  Let the strict form of weighted Case I
be true at each `(6,3)` design that is generic at each subset and stress-free.  Let the determinant
statement be true at the same designs.  Then the cell `Gtz.GtzWeighted 6 3` is true.  The two open
statements are not necessary at a design with a zero principal minor of its chart gap, or with a
stress. -/
theorem gtzWeighted_six_three_of_strict_of_det_at_generic
    (hstrict : ∀ D : WeightedDesign 6 3, SubsetDetGeneric D → IsStressFreeDesign D →
      ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T → ¬ Dominates D Tᶜ →
        0 < (subsetSum D T - 1).det → ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)))
    (hW : ∀ D : WeightedDesign 6 3, SubsetDetGeneric D → IsStressFreeDesign D →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ 0 ≤ (subsetSum D C - 1).det) : GtzWeighted 6 3 := by
  refine gtzWeighted_six_three_of_subsetDetGeneric_of_stressFree fun D hD hfree => ?_
  obtain ⟨C, hC, hnonneg⟩ := hW D hD hfree
  have hpos : 0 < (subsetSum D C - 1).det :=
    lt_of_le_of_ne hnonneg (Ne.symm (rankDetGeneric_of_subsetDetGeneric D hD C hC))
  exact hasDominatingSubset_of_det_pos D (hstrict D hD hfree) hC hpos

/-! ## 8. The configuration move: each set of `k` atoms is independent

The weights do not change in this section.  The chart moves.  A frame of the design is an `m × k`
matrix `W` with `Wᵀ W = 1` and the chart `W Wᵀ`.  The moved frame is `W + step • E`.  The matrix `E`
is a fixed frame, and each `k` rows of `E` are independent.

The chart of a frame `F` is the projection on the column space of `F` (`Gtz.frameChart`).  It is a
continuous function of the step at the step zero.  Each failure stays a failure for a small step.
The determinant of `k` rows of the moved frame is a value of a characteristic polynomial, up to a
factor that is not zero. -/

/-- **The chart of a frame.**  For a matrix `F` with `det (Fᵀ F) ≠ 0` this is the projection on the
column space of `F`: `F (Fᵀ F)⁻¹ Fᵀ`.  The definition uses the adjugate and the determinant of the
Gram matrix `Fᵀ F`. -/
noncomputable def frameChart (F : Matrix (Fin size) (Fin rank) ℝ) :
    Matrix (Fin size) (Fin size) ℝ :=
  ((Fᵀ * F).det)⁻¹ • (F * (Fᵀ * F).adjugate * Fᵀ)

/-- The chart of a frame is symmetric. -/
theorem frameChart_transpose (F : Matrix (Fin size) (Fin rank) ℝ) :
    (frameChart F)ᵀ = frameChart F := by
  have hgram : (Fᵀ * F)ᵀ = Fᵀ * F := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [frameChart, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.adjugate_transpose, hgram, Matrix.mul_assoc]

/-- The chart of a frame with a nonzero Gram determinant is idempotent. -/
theorem frameChart_mul_self (F : Matrix (Fin size) (Fin rank) ℝ) (hdet : (Fᵀ * F).det ≠ 0) :
    frameChart F * frameChart F = frameChart F := by
  have hregroup : (F * (Fᵀ * F).adjugate * Fᵀ) * (F * (Fᵀ * F).adjugate * Fᵀ)
      = F * ((Fᵀ * F).adjugate * (Fᵀ * F)) * ((Fᵀ * F).adjugate * Fᵀ) := by
    simp only [Matrix.mul_assoc]
  have hcore : (F * (Fᵀ * F).adjugate * Fᵀ) * (F * (Fᵀ * F).adjugate * Fᵀ)
      = (Fᵀ * F).det • (F * (Fᵀ * F).adjugate * Fᵀ) := by
    rw [hregroup, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [frameChart, Matrix.smul_mul, Matrix.mul_smul, hcore, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ hdet, mul_one]

/-- The chart of a frame with a nonzero Gram determinant has the trace `rank`. -/
theorem trace_frameChart (F : Matrix (Fin size) (Fin rank) ℝ) (hdet : (Fᵀ * F).det ≠ 0) :
    Matrix.trace (frameChart F) = (rank : ℝ) := by
  have hcore : Matrix.trace (F * (Fᵀ * F).adjugate * Fᵀ) = (Fᵀ * F).det * (rank : ℝ) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [frameChart, Matrix.trace_smul, hcore, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hdet,
    one_mul]

/-- **A principal minor of the chart of a frame.**  Let the Gram determinant of the frame `F` be
not zero.  Let the square block of the rows `pick` of `F` have a nonzero determinant.  Then the
principal minor of the chart on the labels `pick` is not zero. -/
theorem det_frameChart_submatrix_ne_zero (F : Matrix (Fin size) (Fin rank) ℝ)
    (hdet : (Fᵀ * F).det ≠ 0) (pick : Fin rank → Fin size)
    (hpick : (F.submatrix pick id).det ≠ 0) : ((frameChart F).submatrix pick pick).det ≠ 0 := by
  have hshape : (frameChart F).submatrix pick pick
      = ((Fᵀ * F).det)⁻¹
        • (F.submatrix pick id * (Fᵀ * F).adjugate * (F.submatrix pick id)ᵀ) := by
    ext rowSlot colSlot
    simp only [frameChart, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, id]
  rw [hshape, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_adjugate]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hdet))
    (mul_ne_zero (mul_ne_zero hpick (pow_ne_zero _ hdet)) hpick)

/-- **The fixed frame.**  The row of the label `x` is `(1, x, x², …)`, with `k` entries.  Each `k`
rows are a Vandermonde matrix. -/
noncomputable def vandermondeFrame (m k : ℕ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun label coord => ((label : ℕ) : ℝ) ^ (coord : ℕ)

/-- Each `k` different rows of the fixed frame have a nonzero determinant. -/
theorem det_vandermondeFrame_submatrix_ne_zero {m k : ℕ} {pick : Fin k → Fin m}
    (hpick : Function.Injective pick) : ((vandermondeFrame m k).submatrix pick id).det ≠ 0 := by
  have hshape : (vandermondeFrame m k).submatrix pick id
      = Matrix.vandermonde fun slot => ((pick slot : ℕ) : ℝ) := by
    ext slot coord
    rfl
  rw [hshape, Matrix.det_vandermonde_ne_zero_iff]
  intro first second heq
  exact hpick (Fin.ext (Nat.cast_injective heq))

/-- **The determinant of a moved square matrix.**  Let `move` have a nonzero determinant.  Let the
step not be a root of the characteristic polynomial of `-(move⁻¹ * base)`.  Then
`base + step • move` has a nonzero determinant.  The matrix is `move * (move⁻¹ * base + step)`. -/
theorem det_add_smul_ne_zero {n : ℕ} (base move : Matrix (Fin n) (Fin n) ℝ)
    (hmove : move.det ≠ 0) {step : ℝ} (hroot : (-(move⁻¹ * base)).charpoly.eval step ≠ 0) :
    (base + step • move).det ≠ 0 := by
  intro hzero
  apply hroot
  have hunit : IsUnit move.det := isUnit_iff_ne_zero.mpr hmove
  have hfactor : base + step • move
      = move * (Matrix.scalar (Fin n) step - -(move⁻¹ * base)) := by
    rw [sub_neg_eq_add, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv move hunit,
      Matrix.one_mul, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one, add_comm]
  rw [hfactor, Matrix.det_mul] at hzero
  rw [Matrix.eval_charpoly]
  exact (mul_eq_zero.mp hzero).resolve_left hmove

/-- **The moved frame of a design.**  The sum of the scaled frame of the design and `step • E`.
The matrix `E` is the fixed frame `Gtz.vandermondeFrame`. -/
noncomputable def movedFrame {m k : ℕ} (D : WeightedDesign m k) (step : ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  scaledAtomRows D + step • vandermondeFrame m k

/-- The moved frame at the step zero is the scaled frame of the design. -/
theorem movedFrame_zero {m k : ℕ} (D : WeightedDesign m k) :
    movedFrame D 0 = scaledAtomRows D := by
  rw [movedFrame, zero_smul, add_zero]

/-- The moved frame is a continuous function of the step. -/
theorem continuous_movedFrame {m k : ℕ} (D : WeightedDesign m k) : Continuous (movedFrame D) :=
  continuous_const.add (continuous_id.smul continuous_const)

/-- The Gram determinant of the moved frame at the step zero is one. -/
theorem det_gram_movedFrame_zero {m k : ℕ} (D : WeightedDesign m k) :
    ((movedFrame D 0)ᵀ * movedFrame D 0).det = 1 := by
  rw [movedFrame_zero, transpose_mul_scaledAtomRows, Matrix.det_one]

/-- The chart of the moved frame at the step zero is the projection chart of the design. -/
theorem frameChart_movedFrame_zero {m k : ℕ} (D : WeightedDesign m k) :
    frameChart (movedFrame D 0) = projectionOfDesign D := by
  rw [frameChart, movedFrame_zero, transpose_mul_scaledAtomRows, Matrix.det_one, inv_one,
    one_smul, Matrix.adjugate_one, Matrix.mul_one, projectionOfDesign]

/-- **The chart of the moved frame is continuous at the step zero.**  Each entry is a polynomial of
the step divided by the Gram determinant, and the Gram determinant is one at the step zero. -/
theorem continuousAt_frameChart_movedFrame {m k : ℕ} (D : WeightedDesign m k) :
    ContinuousAt (fun step => frameChart (movedFrame D step)) 0 := by
  have hgram : Continuous fun step => (movedFrame D step)ᵀ * movedFrame D step :=
    (continuous_movedFrame D).matrix_transpose.matrix_mul (continuous_movedFrame D)
  have hcore : Continuous fun step => movedFrame D step
      * ((movedFrame D step)ᵀ * movedFrame D step).adjugate * (movedFrame D step)ᵀ :=
    ((continuous_movedFrame D).matrix_mul hgram.matrix_adjugate).matrix_mul
      (continuous_movedFrame D).matrix_transpose
  have hdetZero : ((movedFrame D 0)ᵀ * movedFrame D 0).det ≠ 0 := by
    rw [det_gram_movedFrame_zero]
    exact one_ne_zero
  exact (hgram.matrix_det.continuousAt.inv₀ hdetZero).smul hcore.continuousAt

/-- The characteristic polynomial for the determinant of the rows `pick` of the moved frame. -/
noncomputable def movedBracketCharpoly {m k : ℕ} (D : WeightedDesign m k) (pick : Fin k → Fin m) :
    Polynomial ℝ :=
  (-(((vandermondeFrame m k).submatrix pick id)⁻¹
    * (scaledAtomRows D).submatrix pick id)).charpoly

/-- **A DESIGN WITH NONZERO CHART MINORS OF THE SIZE OF THE RANK.**  Let an `(m, k)` design have no
subset of `k` labels that dominates.  Then there is a design with these three properties.  It has
the same weights.  Each principal minor of `k` different labels of its projection chart is not
zero.  It has no subset of `k` labels that dominates.

The frame of the design moves by a small step along the fixed frame.  Each failure has a vector
with a negative value, and the value is continuous at the step zero.  A step that is not a root of
a finite number of polynomials makes each determinant of `k` rows of the moved frame nonzero. -/
theorem exists_frameGeneric_chart_design {m k : ℕ} (D : WeightedDesign m k)
    (hnone : ∀ Q : Finset (Fin m), Q.card = k → ¬ Dominates D Q) :
    ∃ moved : WeightedDesign m k, moved.weight = D.weight
      ∧ (∀ pick : Fin k → Fin m, Function.Injective pick →
        ((projectionOfDesign moved).submatrix pick pick).det ≠ 0)
      ∧ ∀ Q : Finset (Fin m), Q.card = k → ¬ Dominates moved Q := by
  have hprobe : ∀ Q : Finset (Fin m), ∃ probe : Fin m → ℝ, Q.card = k →
      (∀ label, label ∉ Q → probe label = 0)
        ∧ probe ⬝ᵥ ((projectionOfDesign D - Matrix.diagonal D.weight) *ᵥ probe) < 0 := by
    intro Q
    by_cases hQ : Q.card = k
    · have hfails : ¬ ChartDominates (chartPointOfDesign D) Q :=
        fun hdominates => hnone Q hQ ((dominates_iff_chartDominates D Q hQ).mpr hdominates)
      rw [ChartDominates] at hfails
      push Not at hfails
      obtain ⟨probe, hsupport, hvalue⟩ := hfails
      exact ⟨probe, fun _ => ⟨hsupport, hvalue⟩⟩
    · exact ⟨0, fun hcard => absurd hcard hQ⟩
  choose failProbe hfailProbe using hprobe
  -- Each failure stays a failure near the step zero.
  have hvalues : ∀ᶠ step in nhds (0 : ℝ), ∀ Q : Finset (Fin m), Q.card = k →
      failProbe Q ⬝ᵥ ((frameChart (movedFrame D step) - Matrix.diagonal D.weight)
        *ᵥ failProbe Q) < 0 := by
    rw [Filter.eventually_all]
    intro Q
    by_cases hQ : Q.card = k
    · have houter : Continuous fun chart : Matrix (Fin m) (Fin m) ℝ =>
          failProbe Q ⬝ᵥ ((chart - Matrix.diagonal D.weight) *ᵥ failProbe Q) := by
        fun_prop
      have hcontinuous : ContinuousAt (fun step => failProbe Q
          ⬝ᵥ ((frameChart (movedFrame D step) - Matrix.diagonal D.weight) *ᵥ failProbe Q)) 0 :=
        houter.continuousAt.comp (continuousAt_frameChart_movedFrame D)
      have hnegative : failProbe Q ⬝ᵥ ((frameChart (movedFrame D 0) - Matrix.diagonal D.weight)
          *ᵥ failProbe Q) < 0 := by
        rw [frameChart_movedFrame_zero]
        exact (hfailProbe Q hQ).2
      exact (hcontinuous.eventually_lt continuousAt_const hnegative).mono fun step hstep _ => hstep
    · exact Filter.Eventually.of_forall fun step hcard => absurd hcard hQ
  have hgramDet : ∀ᶠ step in nhds (0 : ℝ),
      ((movedFrame D step)ᵀ * movedFrame D step).det ≠ 0 := by
    have hcontinuous : ContinuousAt
        (fun step => ((movedFrame D step)ᵀ * movedFrame D step).det) 0 :=
      (((continuous_movedFrame D).matrix_transpose.matrix_mul
        (continuous_movedFrame D)).matrix_det).continuousAt
    refine hcontinuous.eventually_ne ?_
    rw [det_gram_movedFrame_zero]
    exact one_ne_zero
  obtain ⟨radius, hradiusPos, hball⟩ := Metric.eventually_nhds_iff.mp (hvalues.and hgramDet)
  -- A step in the ball that is not a root of the polynomials of the moved frame.
  have hproductNe : (∏ pick : Fin k → Fin m, movedBracketCharpoly D pick) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun pick _ => (Matrix.charpoly_monic _).ne_zero
  obtain ⟨step, hstepMem, hstepRoot⟩ := (Set.Ioo_infinite hradiusPos).exists_notMem_finset
    (∏ pick : Fin k → Fin m, movedBracketCharpoly D pick).roots.toFinset
  have hevalProduct :
      (∏ pick : Fin k → Fin m, movedBracketCharpoly D pick).eval step ≠ 0 := by
    intro hzero
    exact hstepRoot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hproductNe).mpr hzero))
  have hevalOne : ∀ pick : Fin k → Fin m, (movedBracketCharpoly D pick).eval step ≠ 0 := by
    intro pick hzero
    apply hevalProduct
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ pick) hzero
  have hdistance : dist step 0 < radius := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hstepMem.1]
    exact hstepMem.2
  obtain ⟨hstepValues, hstepDet⟩ := hball hdistance
  -- The chart point of the moved frame and its design.
  obtain ⟨point, hchart, hweight⟩ : ∃ point : ChartPoint m k,
      point.chart = frameChart (movedFrame D step) ∧ point.weight = D.weight :=
    ⟨⟨frameChart (movedFrame D step), D.weight, frameChart_transpose _,
      frameChart_mul_self _ hstepDet, trace_frameChart _ hstepDet,
      fun label => (D.weight_pos label).le, D.weight_sum_one⟩, rfl, rfl⟩
  have hpositive : ∀ label, 0 < point.weight label := by
    intro label
    rw [hweight]
    exact D.weight_pos label
  obtain ⟨moved, hmoved⟩ := chartPointHasDesign m k point hpositive
  refine ⟨moved, (congrArg ChartPoint.weight hmoved).trans hweight, ?_, ?_⟩
  · intro pick hpick
    have hprojection : projectionOfDesign moved = frameChart (movedFrame D step) :=
      (congrArg ChartPoint.chart hmoved).trans hchart
    rw [hprojection]
    refine det_frameChart_submatrix_ne_zero _ hstepDet pick ?_
    have hshape : (movedFrame D step).submatrix pick id
        = (scaledAtomRows D).submatrix pick id
          + step • (vandermondeFrame m k).submatrix pick id := by
      ext rowSlot coord
      rfl
    rw [hshape]
    exact det_add_smul_ne_zero _ _ (det_vandermondeFrame_submatrix_ne_zero hpick) (hevalOne pick)
  · intro Q hQ hdominates
    have hchartDominates := (dominates_iff_chartDominates moved Q hQ).mp hdominates
    rw [hmoved] at hchartDominates
    have hvalue := hchartDominates (failProbe Q) (hfailProbe Q hQ).1
    rw [chartPointGap, hchart, hweight] at hvalue
    exact absurd hvalue (not_le.mpr (hstepValues Q hQ))

/-- **A design with independent atoms.**  Each `k` different atoms of the design are independent:
the determinant of the matrix with these atoms as the rows is not zero. -/
def FrameGeneric {m k : ℕ} (D : WeightedDesign m k) : Prop :=
  ∀ pick : Fin k → Fin m, Function.Injective pick →
    (Matrix.of fun slot => D.atom (pick slot)).det ≠ 0

/-- **The atoms from the chart.**  Let each principal minor of `k` different labels of the
projection chart of a design be not zero.  Then each `k` different atoms are independent.  The
block of the chart on `k` labels is `V Vᵀ` with the `k` scaled atoms as the rows of `V`. -/
theorem frameGeneric_of_projection_minors {m k : ℕ} (D : WeightedDesign m k)
    (hminors : ∀ pick : Fin k → Fin m, Function.Injective pick →
      ((projectionOfDesign D).submatrix pick pick).det ≠ 0) : FrameGeneric D := by
  intro pick hpick hzero
  apply hminors pick hpick
  have hblock : (projectionOfDesign D).submatrix pick pick
      = (scaledAtomRows D).submatrix pick id * ((scaledAtomRows D).submatrix pick id)ᵀ :=
    submatrix_mul_transpose_eq (scaledAtomRows D) pick
  have hrows : (scaledAtomRows D).submatrix pick id
      = Matrix.diagonal (fun slot => Real.sqrt (D.weight (pick slot)))
        * Matrix.of fun slot => D.atom (pick slot) := by
    ext slot coord
    rw [Matrix.diagonal_mul]
    rfl
  rw [hblock, Matrix.det_mul, Matrix.det_transpose, hrows, Matrix.det_mul, hzero, mul_zero,
    mul_zero]

/-- **A GENERIC DESIGN IN THE TWO SENSES.**  Let a design of the size `m ≥ 2` and the rank `k` have
no subset of `k` labels that dominates.  Then some design has independent atoms, is generic at
each subset, and has no subset of `k` labels that dominates.

The frame moves first (`Gtz.exists_frameGeneric_chart_design`).  Then the weights move
(`Gtz.exists_subsetDetGeneric_design`).  The second move does not change the chart, and the atoms
stay independent. -/
theorem exists_frameGeneric_subsetDetGeneric_design {m k : ℕ} (hm : 2 ≤ m)
    (D : WeightedDesign m k) (hnone : ∀ Q : Finset (Fin m), Q.card = k → ¬ Dominates D Q) :
    ∃ moved : WeightedDesign m k, FrameGeneric moved ∧ SubsetDetGeneric moved
      ∧ ∀ Q : Finset (Fin m), Q.card = k → ¬ Dominates moved Q := by
  obtain ⟨framed, -, hminors, hframedNone⟩ := exists_frameGeneric_chart_design D hnone
  obtain ⟨moved, hchart, hmovedGeneric, hmovedNone⟩ :=
    exists_subsetDetGeneric_design hm framed hframedNone
  refine ⟨moved, frameGeneric_of_projection_minors moved ?_, hmovedGeneric, hmovedNone⟩
  rw [hchart]
  exact hminors

/-- **INDEPENDENT ATOMS AND GENERIC WEIGHTS ARE SUFFICIENT AT EACH CELL.**  Let `m` be a size and
`k` a rank.  Let each `(m, k)` design with independent atoms, that is generic at each subset, have
a subset of `k` labels that dominates.  Then the cell `Gtz.GtzWeighted m k` is true. -/
theorem gtzWeighted_of_frameGeneric (m k : ℕ)
    (hgeneric : ∀ D : WeightedDesign m k, FrameGeneric D → SubsetDetGeneric D →
      HasDominatingSubset D) : GtzWeighted m k := by
  rcases Nat.lt_or_ge m 2 with hsmall | hm
  · exact gtzWeighted_of_size_lt_two hsmall
  · intro D
    by_contra hnone
    obtain ⟨moved, hframe, hmovedGeneric, hmovedNone⟩ :=
      exists_frameGeneric_subsetDetGeneric_design hm D
        fun Q hQ hdominates => hnone ⟨Q, hQ, hdominates⟩
    obtain ⟨Q, hQ, hQdom⟩ := hgeneric moved hframe hmovedGeneric
    exact hmovedNone Q hQ hQdom

/-- **A design with twenty nonzero brackets.**  No three atoms of the design are in one plane: the
bracket `Gtz.atomBracket` of each three different atoms is not zero. -/
def BracketGeneric (D : WeightedDesign 6 3) : Prop :=
  ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → atomBracket D a b c ≠ 0

/-- A `(6,3)` design with independent atoms has twenty nonzero brackets. -/
theorem bracketGeneric_of_frameGeneric (D : WeightedDesign 6 3) (hframe : FrameGeneric D) :
    BracketGeneric D := by
  intro a b c hab hac hbc hzero
  have hinjective : Function.Injective ![a, b, c] := by
    intro first second heq
    fin_cases first <;> fin_cases second <;> simp_all
  apply hframe ![a, b, c] hinjective
  have hshape : (Matrix.of fun slot => D.atom (![a, b, c] slot))
      = Matrix.of ![D.atom a, D.atom b, D.atom c] := by
    ext slot coord
    fin_cases slot <;> rfl
  rw [hshape]
  exact hzero

/-- **GENERIC BRACKETS ARE SUFFICIENT.**  Let each `(6,3)` design with twenty nonzero brackets, that
is generic at each subset and stress-free, have a triple that dominates.  Then the cell
`Gtz.GtzWeighted 6 3` is true. -/
theorem gtzWeighted_six_three_of_bracketGeneric
    (hgeneric : ∀ D : WeightedDesign 6 3, BracketGeneric D → SubsetDetGeneric D →
      IsStressFreeDesign D → HasDominatingSubset D) : GtzWeighted 6 3 := by
  refine gtzWeighted_of_frameGeneric 6 3 fun D hframe hD => ?_
  by_cases hfree : IsStressFreeDesign D
  · exact hgeneric D (bracketGeneric_of_frameGeneric D hframe) hD hfree
  · exact hasDominatingSubset_of_not_stressFree D hfree

/-- **The form with twenty nonzero brackets and twenty nonzero triple determinants.**  If each
`(6,3)` design with twenty nonzero brackets and `Gtz.DetGeneric` has a triple that dominates, the
cell `Gtz.GtzWeighted 6 3` is true. -/
theorem gtzWeighted_six_three_of_bracketGeneric_of_detGeneric
    (hgeneric : ∀ D : WeightedDesign 6 3, BracketGeneric D → DetGeneric D →
      HasDominatingSubset D) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_bracketGeneric fun D hbracket hD _ =>
    hgeneric D hbracket (detGeneric_of_subsetDetGeneric D hD)

/-- **THE TWO OPEN STATEMENTS AT THE DESIGNS WITH GENERIC BRACKETS ONLY.**  The hypotheses are about
the `(6,3)` designs with twenty nonzero brackets, that are generic at each subset and stress-free.
Let the strict form of weighted Case I and the determinant statement be true at each such design.
Then the cell `Gtz.GtzWeighted 6 3` is true. -/
theorem gtzWeighted_six_three_of_strict_of_det_at_bracketGeneric
    (hstrict : ∀ D : WeightedDesign 6 3, BracketGeneric D → SubsetDetGeneric D →
      IsStressFreeDesign D → ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T →
        ¬ Dominates D Tᶜ → 0 < (subsetSum D T - 1).det →
          ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)))
    (hW : ∀ D : WeightedDesign 6 3, BracketGeneric D → SubsetDetGeneric D →
      IsStressFreeDesign D → ∃ C : Finset (Fin 6), C.card = 3 ∧ 0 ≤ (subsetSum D C - 1).det) :
    GtzWeighted 6 3 := by
  refine gtzWeighted_six_three_of_bracketGeneric fun D hbracket hD hfree => ?_
  obtain ⟨C, hC, hnonneg⟩ := hW D hbracket hD hfree
  have hpos : 0 < (subsetSum D C - 1).det :=
    lt_of_le_of_ne hnonneg (Ne.symm (rankDetGeneric_of_subsetDetGeneric D hD C hC))
  exact hasDominatingSubset_of_det_pos D (hstrict D hbracket hD hfree) hC hpos

end Gtz
