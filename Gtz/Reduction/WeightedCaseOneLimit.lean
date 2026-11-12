/-
# The case `det = 0` of the chain to the cell `(6,3)`: generic designs are sufficient

The chain of `Gtz/Reduction/WeightedCaseOne.lean` uses `Gtz.WeightedCaseOne`, with a determinant
that can be zero.  The window law of `Gtz/Reduction/WeightedCaseOneLawW.lean` gives the strict form
`Gtz.WeightedCaseOneStrict` only, and that module names two gaps at the determinant zero:
`Gtz.WeightedCaseOneClosed` and `Gtz.WeightedBoundaryCell`.  This module removes the two gaps.

## The results

* `Gtz.gtzWeighted_six_three_of_detGeneric`: GENERIC DESIGNS ARE SUFFICIENT.  If each `(6,3)` design
  with twenty nonzero triple determinants has a triple that dominates, the cell
  `Gtz.GtzWeighted 6 3` is true.
* `Gtz.gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg`: the strict form of
  weighted Case I and the weighted determinant statement give the cell.
* `Gtz.gtzWeighted_six_three_of_lawW_of_someDeterminantNonneg`: the window law and the determinant
  statement give the cell.  The chain has two open statements and no gap at the determinant zero.
* `Gtz.gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantPosGeneric`: the determinant
  statement is necessary only at the designs with twenty nonzero determinants.
* `Gtz.weightedCaseOne_of_gtzWeighted`: the cell gives weighted Case I with a determinant that can
  be zero, and the triple that dominates is a double exchange.  The prior theorem
  `Gtz.weightedCaseOneStrict_of_gtzWeighted` gives the strict form only.
* `Gtz.weightedBoundaryCell_of_strict_of_someDeterminantNonneg` and
  `Gtz.weightedCaseOneClosed_of_strict_of_someDeterminantNonneg`: the strict form and the
  determinant statement give the two gaps.
* `Gtz.gtzWeighted_six_three_iff_strict_and_someDeterminantNonneg` and
  `Gtz.gtzWeighted_six_three_iff_weightedCaseOne_and_someDeterminantNonneg`: the cell is equivalent
  to each of the two pairs of statements.
* `Gtz.exists_chartDominates_doubleExchange_through_pole_of_det_nonneg` and
  `Gtz.weightedCaseOne_facet_matrix`: THE FACET THEOREM WITH A DETERMINANT THAT CAN BE ZERO.  At a
  chart point with the weight zero at a pole out of `T`, the hypotheses of `Gtz.WeightedCaseOne`
  give a double exchange through the pole.  This statement has no open hypothesis.

## The method

The weights of a chart point move along a direction with the sum zero.  The direction of a triple
`T` is `1` on `T` and `-1` on the complement (`Gtz.signDirection`).  The gap of the moved point is
`K - step • diagonal direction`.  It is an affine function of the step.

* PERSISTENCE (`Gtz.exists_persistence_bound`).  Each subset that does not dominate has a vector
  with the value `-1`.  A small step keeps each of these values negative.  One bound of the step is
  sufficient for all the subsets, because the number of the subsets is finite.
* THE GENERIC STEP (`Gtz.exists_generic_step`).  The determinant of a moved block is, up to a sign,
  a value of a characteristic polynomial.  This polynomial is monic, and it has a finite number of
  roots.  Each interval has a step that is not a root for each of the twenty triples.
* THE NEGATIVE PLANE (`Gtz.chartTwoNegative_perturbedWeightChartPoint`).  Let the block of `T` have
  a nonnegative determinant and not be positive semidefinite.  Then it has a plane on which its
  form is nonpositive.  The step along the direction of `T` makes the form negative on this plane.

No sequence, no limit and no pigeonhole are necessary.  Each proof is by contradiction at one step.

## Prior art

* The moved point `Gtz.perturbedWeightChartPoint` (`Gtz/Quantitative/ChartSecondOrder.lean`) and its
  gap `Gtz.chartPointGap_perturbedWeightChartPoint` (`Gtz/Wave/FlatWeightExclusionGeneral.lean`).
* The vectors with the value `-1` and one step for all the subsets: the density theorem
  `Gtz.chartGtz_of_chartGtzInterior` (`Gtz/Reduction/CompactnessReduction.lean`).  That theorem
  mixes the weights with the uniform weight.  It does not make the determinants nonzero.
* `Gtz.chartPointHasDesign` and `Gtz.chartGtz_iff_gtzWeighted`
  (`Gtz/Reduction/ChartPointFactorisation.lean`).
* The least weight of a design, `Gtz.exists_weight_floor` (`Gtz/Reduction/PolarTiltLedger.lean`).
* The selection `Gtz.eq_doubleExchange_of_chartDominates` and the determinant dictionary
  `Gtz.det_chartPointGapBlock_chartPointOfDesign` (`Gtz/Reduction/WeightedCaseOneFacet.lean`).
* The inertia lemmas `Gtz.exists_negative_pair_of_not_posSemidef`,
  `Gtz.dotProduct_mulVec_eigen_combination` and `Gtz.eigen_combination_ne_zero`
  (`Gtz/Reduction/UniformTopTwoChain.lean`).
* The statements `Gtz.LawW`, `Gtz.WeightedCaseOneClosed`, `Gtz.WeightedBoundaryCell` and the theorem
  `Gtz.weightedCaseOneStrict_of_lawW` (`Gtz/Reduction/WeightedCaseOneLawW.lean`).

## The field

Each step of this module is field-blind.  The same steps are correct for a Hermitian chart.  The
real field is in the hypotheses: `Gtz.WeightedCaseOneStrict`, `Gtz.LawW` and the cell are real-only
statements.

## What this module does not prove

It does not prove `Gtz.WeightedCaseOneStrict`, `Gtz.LawW` or `Gtz.WeightedSomeDeterminantNonneg`.
These statements are open.  It does not prove the facet statement at the determinant zero for a
pole in `T`.  The report of the agent FA1 has a hand proof of that statement.  The module makes no
change to a declaration of the tree.
-/
import Mathlib
import Gtz.Reduction.WeightedCaseOneFacet
import Gtz.Reduction.WeightedCaseOneLawW
import Gtz.Wave.FlatWeightExclusionGeneral

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {size rank : ℕ}

/-! ## 1. Persistence: a small step keeps each failure -/

/-- **A vector with the value `-1`.**  Let a subset not dominate a chart point.  Then some vector
with its support in the subset has the value `-1` of the gap form.  The vector is a multiple of a
vector with a negative value. -/
theorem exists_normalisedProbe_of_not_chartDominates (point : ChartPoint size rank)
    {S : Finset (Fin size)} (hfails : ¬ ChartDominates point S) :
    ∃ probe : Fin size → ℝ, (∀ label, label ∉ S → probe label = 0)
      ∧ probe ⬝ᵥ (chartPointGap point *ᵥ probe) = -1 := by
  rw [ChartDominates] at hfails
  push Not at hfails
  obtain ⟨rawProbe, hsupport, hvalue⟩ := hfails
  have hnegative : (0 : ℝ) < -(rawProbe ⬝ᵥ (chartPointGap point *ᵥ rawProbe)) := by linarith
  have hroot := Real.mul_self_sqrt hnegative.le
  have hrootNonzero : Real.sqrt (-(rawProbe ⬝ᵥ (chartPointGap point *ᵥ rawProbe))) ≠ 0 :=
    (Real.sqrt_pos.mpr hnegative).ne'
  refine ⟨(Real.sqrt (-(rawProbe ⬝ᵥ (chartPointGap point *ᵥ rawProbe))))⁻¹ • rawProbe, ?_, ?_⟩
  · intro label hnot
    rw [Pi.smul_apply, hsupport label hnot, smul_zero]
  · rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    field_simp
    linarith [hroot]

/-- **PERSISTENCE.**  Let each entry of the direction be `-1` or more.  Then there is a positive
bound of the step with this property.  For each step from zero to the bound, each subset that does
not dominate the chart point does not dominate the moved point.

Each failure has a vector with the value `-1`.  At the moved point the value is at most
`-1 + step * |vector|²`.  The bound is `1 / (1 + B)`, where `B` is the sum of `|vector|²` for all
the subsets.  The method is the method of `Gtz.chartGtz_of_chartGtzInterior`. -/
theorem exists_persistence_bound (point : ChartPoint size rank) (direction : Fin size → ℝ)
    (hdirection : ∀ label, -1 ≤ direction label) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ (step : ℝ)
      (hnonneg : ∀ label, 0 ≤ point.weight label + step * direction label)
      (hsum : ∑ label, direction label = 0), 0 ≤ step → step < bound →
        ∀ S : Finset (Fin size), ¬ ChartDominates point S →
          ¬ ChartDominates (perturbedWeightChartPoint point direction step hnonneg hsum) S := by
  have hprobe : ∀ S : Finset (Fin size), ∃ probe : Fin size → ℝ, ¬ ChartDominates point S →
      (∀ label, label ∉ S → probe label = 0)
        ∧ probe ⬝ᵥ (chartPointGap point *ᵥ probe) = -1 := by
    intro S
    by_cases hdominates : ChartDominates point S
    · exact ⟨0, fun hfails => absurd hdominates hfails⟩
    · obtain ⟨probe, hsupport, hvalue⟩ :=
        exists_normalisedProbe_of_not_chartDominates point hdominates
      exact ⟨probe, fun _ => ⟨hsupport, hvalue⟩⟩
  choose failProbe hfailProbe using hprobe
  have hbudgetNonneg : 0 ≤ ∑ S : Finset (Fin size), failProbe S ⬝ᵥ failProbe S :=
    Finset.sum_nonneg fun S _ => dotProduct_self_nonneg (failProbe S)
  have hdenominator : 0 < 1 + ∑ S : Finset (Fin size), failProbe S ⬝ᵥ failProbe S := by linarith
  refine ⟨(1 + ∑ S : Finset (Fin size), failProbe S ⬝ᵥ failProbe S)⁻¹, inv_pos.mpr hdenominator,
    ?_⟩
  intro step hnonneg hsum hstepNonneg hstepLt S hfails hdominates
  obtain ⟨hsupport, hvalue⟩ := hfailProbe S hfails
  have hmovedValue := hdominates (failProbe S) hsupport
  rw [chartPointGap_perturbedWeightChartPoint, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hvalue] at hmovedValue
  have hnormBound : failProbe S ⬝ᵥ failProbe S
      ≤ ∑ S' : Finset (Fin size), failProbe S' ⬝ᵥ failProbe S' :=
    Finset.single_le_sum (f := fun S' => failProbe S' ⬝ᵥ failProbe S')
      (fun S' _ => dotProduct_self_nonneg (failProbe S')) (Finset.mem_univ S)
  have hdiagonal : -(failProbe S ⬝ᵥ failProbe S)
      ≤ failProbe S ⬝ᵥ (Matrix.diagonal direction *ᵥ failProbe S) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun label _ => ?_
    nlinarith [mul_nonneg (by linarith [hdirection label] : (0 : ℝ) ≤ direction label + 1)
      (mul_self_nonneg (failProbe S label))]
  have hscale : step * (1 + ∑ S' : Finset (Fin size), failProbe S' ⬝ᵥ failProbe S') < 1 := by
    have hproduct := mul_lt_mul_of_pos_right hstepLt hdenominator
    rwa [inv_mul_cancel₀ hdenominator.ne'] at hproduct
  have hfirst := mul_nonneg hstepNonneg
    (by linarith : (0 : ℝ) ≤ failProbe S ⬝ᵥ (Matrix.diagonal direction *ᵥ failProbe S)
      + failProbe S ⬝ᵥ failProbe S)
  have hsecond := mul_nonneg hstepNonneg
    (by linarith : (0 : ℝ) ≤ (∑ S' : Finset (Fin size), failProbe S' ⬝ᵥ failProbe S')
      - failProbe S ⬝ᵥ failProbe S)
  nlinarith [hfirst, hsecond, hscale, hmovedValue]

/-! ## 2. The sign direction of a subset -/

/-- **The sign direction of a subset `T`.**  The entry is `1` at a label of `T` and `-1` at a label
of the complement. -/
noncomputable def signDirection (T : Finset (Fin size)) : Fin size → ℝ :=
  fun label => if label ∈ T then 1 else -1

/-- The sign direction is `1` at a label of the subset. -/
theorem signDirection_of_mem {T : Finset (Fin size)} {label : Fin size} (hlabel : label ∈ T) :
    signDirection T label = 1 :=
  ite_eq_left hlabel

/-- The sign direction is `-1` at a label of the complement. -/
theorem signDirection_of_notMem {T : Finset (Fin size)} {label : Fin size} (hlabel : label ∉ T) :
    signDirection T label = -1 :=
  ite_eq_right hlabel

/-- Each entry of the sign direction has the square one. -/
theorem signDirection_mul_self (T : Finset (Fin size)) (label : Fin size) :
    signDirection T label * signDirection T label = 1 := by
  by_cases hlabel : label ∈ T
  · rw [signDirection_of_mem hlabel, mul_one]
  · rw [signDirection_of_notMem hlabel]
    norm_num

/-- Each entry of the sign direction is `-1` or more. -/
theorem neg_one_le_signDirection (T : Finset (Fin size)) (label : Fin size) :
    -1 ≤ signDirection T label := by
  by_cases hlabel : label ∈ T
  · rw [signDirection_of_mem hlabel]
    norm_num
  · rw [signDirection_of_notMem hlabel]

/-- The sign direction of a triple of six labels has the sum zero: three entries are `1` and three
entries are `-1`. -/
theorem sum_signDirection {T : Finset (Fin 6)} (hT : T.card = 3) :
    ∑ label, signDirection T label = 0 := by
  have hsplit := Finset.sum_add_sum_compl T (signDirection T)
  have hinside : ∑ label ∈ T, signDirection T label = 3 := by
    rw [Finset.sum_congr rfl fun label hlabel => signDirection_of_mem hlabel, Finset.sum_const, hT]
    norm_num
  have houtside : ∑ label ∈ Tᶜ, signDirection T label = -3 := by
    rw [Finset.sum_congr rfl fun label hlabel =>
        signDirection_of_notMem (Finset.mem_compl.mp hlabel), Finset.sum_const,
      card_compl_three hT]
    norm_num
  linarith

/-! ## 3. The moved point of a design -/

/-- Let a step along a sign direction be less than the least weight of a design.  Then each weight
of the moved point is positive. -/
theorem weight_add_step_mul_signDirection_pos (D : WeightedDesign 6 3) (T : Finset (Fin 6))
    {floor step : ℝ} (hfloor : ∀ label, floor ≤ D.weight label) (hstepNonneg : 0 ≤ step)
    (hstepLt : step < floor) (label : Fin 6) :
    0 < (chartPointOfDesign D).weight label + step * signDirection T label := by
  have hweight : floor ≤ (chartPointOfDesign D).weight label := hfloor label
  nlinarith [mul_nonneg hstepNonneg
    (by linarith [neg_one_le_signDirection T label] : (0 : ℝ) ≤ signDirection T label + 1)]

/-- **The block of the moved point.**  Let `B` be the block of the gap of the first point on a
triple.  The block of the moved point is `B - step • diagonal d`, where `d` is the direction on the
labels of the triple. -/
theorem chartPointGapBlock_perturbedWeightChartPoint (point : ChartPoint size 3)
    (direction : Fin size → ℝ) (step : ℝ)
    (hnonneg : ∀ label, 0 ≤ point.weight label + step * direction label)
    (hsum : ∑ label, direction label = 0) (C : Finset (Fin size)) (hC : C.card = 3) :
    chartPointGapBlock (perturbedWeightChartPoint point direction step hnonneg hsum) C hC
      = chartPointGapBlock point C hC
        - step • Matrix.diagonal (fun slot => direction (C.orderEmbOfFin hC slot)) := by
  unfold chartPointGapBlock
  rw [chartPointGap_perturbedWeightChartPoint]
  ext rowSlot colSlot
  rcases eq_or_ne rowSlot colSlot with rfl | hne
  · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq]
  · have hlabelNe : C.orderEmbOfFin hC rowSlot ≠ C.orderEmbOfFin hC colSlot :=
      fun heq => hne ((C.orderEmbOfFin hC).injective heq)
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hlabelNe]

/-! ## 4. The generic step -/

/-- **The determinant of a moved block is a value of a characteristic polynomial.**  Let each entry
of `sign` have the square one.  If the step is not a root of the characteristic polynomial of
`diagonal sign * block`, the matrix `block - step • diagonal sign` has a nonzero determinant.  The
product `diagonal sign * (block - step • diagonal sign)` is `diagonal sign * block - step • 1`. -/
theorem det_sub_smul_diagonal_ne_zero (block : Matrix (Fin 3) (Fin 3) ℝ) (sign : Fin 3 → ℝ)
    (hsign : ∀ slot, sign slot * sign slot = 1) {step : ℝ}
    (hroot : (Matrix.diagonal sign * block).charpoly.eval step ≠ 0) :
    (block - step • Matrix.diagonal sign).det ≠ 0 := by
  intro hzero
  apply hroot
  have hsquare : Matrix.diagonal sign * Matrix.diagonal sign = 1 := by
    have hone : (fun slot => sign slot * sign slot) = fun _ => (1 : ℝ) := funext hsign
    rw [Matrix.diagonal_mul_diagonal, hone, Matrix.diagonal_one]
  have hfactor : Matrix.scalar (Fin 3) step - Matrix.diagonal sign * block
      = -(Matrix.diagonal sign * (block - step • Matrix.diagonal sign)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hsquare, neg_sub, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal]
  rw [Matrix.eval_charpoly, hfactor, Matrix.det_neg, Matrix.det_mul, hzero, mul_zero, mul_zero]

/-- The characteristic polynomial of the signed block of a selection of three labels.  The
selection is a map from three slots to the labels.  It is not necessary that the map is
injective. -/
noncomputable def signedBlockCharpoly (point : ChartPoint size rank) (direction : Fin size → ℝ)
    (pick : Fin 3 → Fin size) : Polynomial ℝ :=
  (Matrix.diagonal (fun slot => direction (pick slot))
    * (chartPointGap point).submatrix pick pick).charpoly

/-- **THE GENERIC STEP.**  Let each entry of the direction have the square one.  Each interval from
zero to a positive bound has a step with this property.  For each triple with the block `B` and the
direction `d` on its labels, the matrix `B - step • diagonal d` has a nonzero determinant.

The product of the characteristic polynomials of all the selections is a polynomial that is not
zero.  It has a finite number of roots, and the interval has an infinite number of points. -/
theorem exists_generic_step (point : ChartPoint size 3) (direction : Fin size → ℝ)
    (hsign : ∀ label, direction label * direction label = 1) {bound : ℝ} (hbound : 0 < bound) :
    ∃ step : ℝ, 0 < step ∧ step < bound ∧ ∀ (C : Finset (Fin size)) (hC : C.card = 3),
      (chartPointGapBlock point C hC
        - step • Matrix.diagonal (fun slot => direction (C.orderEmbOfFin hC slot))).det ≠ 0 := by
  have hproductNe : (∏ pick : Fin 3 → Fin size, signedBlockCharpoly point direction pick) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun pick _ => (Matrix.charpoly_monic _).ne_zero
  obtain ⟨step, hstepMem, hstepRoot⟩ := (Set.Ioo_infinite hbound).exists_notMem_finset
    (∏ pick : Fin 3 → Fin size, signedBlockCharpoly point direction pick).roots.toFinset
  refine ⟨step, hstepMem.1, hstepMem.2, fun C hC => ?_⟩
  have hevalProduct :
      (∏ pick : Fin 3 → Fin size, signedBlockCharpoly point direction pick).eval step ≠ 0 := by
    intro hzero
    exact hstepRoot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hproductNe).mpr hzero))
  have hevalOne : (signedBlockCharpoly point direction (C.orderEmbOfFin hC)).eval step ≠ 0 := by
    intro hzero
    apply hevalProduct
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ _) hzero
  exact det_sub_smul_diagonal_ne_zero (chartPointGapBlock point C hC) _
    (fun slot => hsign _) hevalOne

/-! ## 5. Generic designs are sufficient -/

/-- **A generic design.**  Each of the twenty triples has a nonzero determinant of its atom gap
`S_C - 1`. -/
def DetGeneric (D : WeightedDesign 6 3) : Prop :=
  ∀ C : Finset (Fin 6), C.card = 3 → (subsetSum D C - 1).det ≠ 0

/-- **GENERIC DESIGNS ARE SUFFICIENT.**  If each generic `(6,3)` design has a triple that dominates,
each `(6,3)` design has a triple that dominates.

Suppose that no triple dominates a design.  The weights move along the sign direction of a triple
by a small generic step.  The moved point has positive weights.  It is the chart point of a design
(`Gtz.chartPointHasDesign`).

The twenty determinants of this design are not zero (`Gtz.exists_generic_step`).  No triple
dominates this design (`Gtz.exists_persistence_bound`).  This is a contradiction. -/
theorem gtzWeighted_six_three_of_detGeneric
    (hgeneric : ∀ D : WeightedDesign 6 3, DetGeneric D → HasDominatingSubset D) :
    GtzWeighted 6 3 := by
  intro D
  by_contra hnone
  have hfails : ∀ Q : Finset (Fin 6), Q.card = 3 → ¬ ChartDominates (chartPointOfDesign D) Q :=
    fun Q hQ hdominates => hnone ⟨Q, hQ, (dominates_iff_chartDominates D Q hQ).mpr hdominates⟩
  have hbase : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  have hsum := sum_signDirection hbase
  obtain ⟨floor, hfloorPos, hfloor⟩ := exists_weight_floor D (by norm_num)
  obtain ⟨bound, hboundPos, hpersist⟩ := exists_persistence_bound (chartPointOfDesign D)
    (signDirection {0, 1, 2}) (neg_one_le_signDirection _)
  obtain ⟨step, hstepPos, hstepLt, hdet⟩ := exists_generic_step (chartPointOfDesign D)
    (signDirection {0, 1, 2}) (signDirection_mul_self _) (lt_min hfloorPos hboundPos)
  have hstepFloor : step < floor := lt_of_lt_of_le hstepLt (min_le_left floor bound)
  have hstepBound : step < bound := lt_of_lt_of_le hstepLt (min_le_right floor bound)
  have hpositive := weight_add_step_mul_signDirection_pos D {0, 1, 2} hfloor hstepPos.le hstepFloor
  obtain ⟨moved, hmoved⟩ := chartPointHasDesign 6 3
    (perturbedWeightChartPoint (chartPointOfDesign D) (signDirection {0, 1, 2}) step
      (fun label => (hpositive label).le) hsum) hpositive
  have hmovedGeneric : DetGeneric moved := by
    intro C hC hzero
    have hchart := det_chartPointGapBlock_chartPointOfDesign moved hC
    rw [hzero, mul_zero, hmoved, chartPointGapBlock_perturbedWeightChartPoint] at hchart
    exact hdet C hC hchart
  obtain ⟨Q, hQ, hQdom⟩ := hgeneric moved hmovedGeneric
  have hQchart := (dominates_iff_chartDominates moved Q hQ).mp hQdom
  rw [hmoved] at hQchart
  exact hpersist step (fun label => (hpositive label).le) hsum hstepPos.le hstepBound Q
    (hfails Q hQ) hQchart

/-- The statement is at one `(6,3)` design.  Let the strict form of weighted Case I be true there,
and let a triple have a positive determinant of its atom gap.  Then a triple dominates: the triple,
or its complement, or a double exchange. -/
theorem hasDominatingSubset_of_det_pos (D : WeightedDesign 6 3)
    (hstrict : ∀ T : Finset (Fin 6), T.card = 3 → ¬ Dominates D T → ¬ Dominates D Tᶜ →
      0 < (subsetSum D T - 1).det → ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)))
    {C : Finset (Fin 6)} (hC : C.card = 3) (hpos : 0 < (subsetSum D C - 1).det) :
    HasDominatingSubset D := by
  by_cases hdom : Dominates D C
  · exact ⟨C, hC, hdom⟩
  by_cases hdomCompl : Dominates D Cᶜ
  · exact ⟨Cᶜ, card_compl_three hC, hdomCompl⟩
  obtain ⟨c, hc, d, hd, hdouble⟩ := hstrict C hC hdom hdomCompl hpos
  have hnotMem : c ∉ Cᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  exact ⟨insert c (Cᶜ.erase d), card_insert_erase_eq_three (card_compl_three hC) hnotMem hd,
    hdouble⟩

/-- **The determinant statement at the generic designs.**  Each `(6,3)` design with twenty nonzero
determinants has a triple with a positive determinant of its atom gap.  The statement
`Gtz.WeightedSomeDeterminantNonneg` gives it.  OPEN. -/
def WeightedSomeDeterminantPosGeneric : Prop :=
  ∀ D : WeightedDesign 6 3, DetGeneric D →
    ∃ C : Finset (Fin 6), C.card = 3 ∧ 0 < (subsetSum D C - 1).det

/-- The weighted determinant statement gives the determinant statement at the generic designs: a
determinant that is nonnegative and not zero is positive. -/
theorem weightedSomeDeterminantPosGeneric_of_someDeterminantNonneg
    (hW : WeightedSomeDeterminantNonneg) : WeightedSomeDeterminantPosGeneric := by
  intro D hgeneric
  obtain ⟨C, hC, hnonneg⟩ := hW D
  exact ⟨C, hC, lt_of_le_of_ne hnonneg (Ne.symm (hgeneric C hC))⟩

/-- **THE CHAIN WITH THE GENERIC DETERMINANT STATEMENT.**  The strict form of weighted Case I and
the determinant statement at the generic designs give `Gtz.GtzWeighted 6 3`.  The determinant
statement is necessary only at the designs with twenty nonzero determinants. -/
theorem gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantPosGeneric
    (hstrict : WeightedCaseOneStrict) (hW : WeightedSomeDeterminantPosGeneric) :
    GtzWeighted 6 3 := by
  refine gtzWeighted_six_three_of_detGeneric fun D hgeneric => ?_
  obtain ⟨C, hC, hpos⟩ := hW D hgeneric
  exact hasDominatingSubset_of_det_pos D (hstrict D) hC hpos

/-- **THE CHAIN WITH NO GAP AT THE DETERMINANT ZERO.**  The strict form of weighted Case I and the
weighted determinant statement give `Gtz.GtzWeighted 6 3`.  The prior chain
`Gtz.gtzWeighted_six_three_of_weightedCaseOne_of_someDeterminantNonneg` uses weighted Case I with a
determinant that can be zero.  This chain uses a positive determinant only, because generic
designs are sufficient (`Gtz.gtzWeighted_six_three_of_detGeneric`). -/
theorem gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg
    (hstrict : WeightedCaseOneStrict) (hW : WeightedSomeDeterminantNonneg) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantPosGeneric hstrict
    (weightedSomeDeterminantPosGeneric_of_someDeterminantNonneg hW)

/-- **The boundary cell is not a gap.**  The strict form of weighted Case I and the weighted
determinant statement give `Gtz.WeightedBoundaryCell`. -/
theorem weightedBoundaryCell_of_strict_of_someDeterminantNonneg (hstrict : WeightedCaseOneStrict)
    (hW : WeightedSomeDeterminantNonneg) : WeightedBoundaryCell :=
  weightedBoundaryCell_of_gtzWeighted
    (gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg hstrict hW)

/-- **THE CHAIN FROM THE WINDOW LAW WITH TWO OPEN STATEMENTS.**  The window law `Gtz.LawW` and the
weighted determinant statement give `Gtz.GtzWeighted 6 3`.  The closed case
`Gtz.WeightedCaseOneClosed` and the boundary cell `Gtz.WeightedBoundaryCell` are not hypotheses. -/
theorem gtzWeighted_six_three_of_lawW_of_someDeterminantNonneg (hlaw : LawW)
    (hW : WeightedSomeDeterminantNonneg) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg
    (weightedCaseOneStrict_of_lawW hlaw) hW

/-! ## 6. The cell gives weighted Case I with a determinant that can be zero -/

/-- **A negative plane of a block gives the negative plane of the subset.**  Let `u` and `v` be two
vectors of `ℝ³`.  Let the form of the block of `T` be negative at each combination of `u` and `v`
with a coefficient that is not zero.  Then the block of `T` has two negative eigenvalues
(`Gtz.ChartTwoNegative`).  The selection matrix puts the two vectors into the space of all the
labels. -/
theorem chartTwoNegative_of_block_plane (point : ChartPoint size 3) {T : Finset (Fin size)}
    (hT : T.card = 3) {planeFirst planeSecond : Fin 3 → ℝ}
    (hplane : ∀ alpha beta : ℝ, (alpha ≠ 0 ∨ beta ≠ 0) →
      (alpha • planeFirst + beta • planeSecond)
        ⬝ᵥ (chartPointGapBlock point T hT *ᵥ (alpha • planeFirst + beta • planeSecond)) < 0) :
    ChartTwoNegative point T := by
  have hmember : ∀ slot : Fin 3, T.orderEmbOfFin hT slot ∈ T :=
    fun slot => Finset.orderEmbOfFin_mem T hT slot
  refine ⟨selectionInjection (T.orderEmbOfFin hT) *ᵥ planeFirst,
    selectionInjection (T.orderEmbOfFin hT) *ᵥ planeSecond, ?_, ?_, ?_⟩
  · intro label hlabel
    refine selectionInjection_mulVec_eq_zero_of_notMem _ _ fun slot hslot => hlabel ?_
    rw [← hslot]
    exact hmember slot
  · intro label hlabel
    refine selectionInjection_mulVec_eq_zero_of_notMem _ _ fun slot hslot => hlabel ?_
    rw [← hslot]
    exact hmember slot
  · intro alpha beta hcoefficient
    have hcombination : alpha • (selectionInjection (T.orderEmbOfFin hT) *ᵥ planeFirst)
          + beta • (selectionInjection (T.orderEmbOfFin hT) *ᵥ planeSecond)
        = selectionInjection (T.orderEmbOfFin hT) *ᵥ (alpha • planeFirst + beta • planeSecond) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hcombination, dotProduct_selectionInjection_mulVec]
    exact hplane alpha beta hcoefficient

/-- **THE NEGATIVE PLANE AFTER A STEP.**  Let the block of the gap on the triple `T` have a
nonnegative determinant, and let `T` not dominate.  Let the direction be one positive constant on
`T`.  Then at each positive step along the direction, the block of `T` at the moved point has two
negative eigenvalues.

The block has two eigenvectors with one negative eigenvalue and one nonpositive eigenvalue
(`Gtz.exists_negative_pair_of_not_posSemidef`).  The moved block is the block minus a positive
multiple of the identity matrix.  Its form on the plane of the two eigenvectors is negative. -/
theorem chartTwoNegative_perturbedWeightChartPoint_of_constant (point : ChartPoint size 3)
    {T : Finset (Fin size)} (hT : T.card = 3) (hdom : ¬ ChartDominates point T)
    (hdet : 0 ≤ (chartPointGapBlock point T hT).det) (direction : Fin size → ℝ) {level : ℝ}
    (hlevel : 0 < level) (hconstant : ∀ label ∈ T, direction label = level) {step : ℝ}
    (hstep : 0 < step) (hnonneg : ∀ label, 0 ≤ point.weight label + step * direction label)
    (hsum : ∑ label, direction label = 0) :
    ChartTwoNegative (perturbedWeightChartPoint point direction step hnonneg hsum) T := by
  have hherm := chartPointGapBlock_isHermitian point T hT
  have hnotPsd : ¬ (chartPointGapBlock point T hT).PosSemidef := fun hpsd =>
    hdom ((chartDominates_iff_posSemidef_submatrix point T hT).mpr hpsd)
  obtain ⟨i, j, hij, hi, hj⟩ := exists_negative_pair_of_not_posSemidef hherm hnotPsd hdet
  have hdiagonal : Matrix.diagonal (fun slot => direction (T.orderEmbOfFin hT slot))
      = level • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hlevelEq : (fun slot => direction (T.orderEmbOfFin hT slot)) = fun _ => level :=
      funext fun slot => hconstant _ (Finset.orderEmbOfFin_mem T hT slot)
    rw [hlevelEq, Matrix.smul_one_eq_diagonal]
  refine chartTwoNegative_of_block_plane _ hT
    (planeFirst := (⇑(hherm.eigenvectorBasis i) : Fin 3 → ℝ))
    (planeSecond := (⇑(hherm.eigenvectorBasis j) : Fin 3 → ℝ)) fun alpha beta hcoefficient => ?_
  have hnormPos := dotProduct_self_pos (eigen_combination_ne_zero hherm hij hcoefficient)
  have hformNonpos : hherm.eigenvalues i * alpha ^ 2 + hherm.eigenvalues j * beta ^ 2 ≤ 0 :=
    add_nonpos (mul_nonpos_iff.mpr (Or.inr ⟨hi.le, sq_nonneg alpha⟩))
      (mul_nonpos_iff.mpr (Or.inr ⟨hj, sq_nonneg beta⟩))
  rw [chartPointGapBlock_perturbedWeightChartPoint, hdiagonal, Matrix.sub_mulVec,
    dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_mulVec_eigen_combination hherm hij]
  nlinarith [mul_pos hstep (mul_pos hlevel hnormPos)]

/-- **The negative plane after a step along the sign direction.**  The case of
`Gtz.chartTwoNegative_perturbedWeightChartPoint_of_constant` with the sign direction of `T`, which
is `1` on `T`. -/
theorem chartTwoNegative_perturbedWeightChartPoint (point : ChartPoint size 3)
    {T : Finset (Fin size)} (hT : T.card = 3) (hdom : ¬ ChartDominates point T)
    (hdet : 0 ≤ (chartPointGapBlock point T hT).det) {step : ℝ} (hstep : 0 < step)
    (hnonneg : ∀ label, 0 ≤ point.weight label + step * signDirection T label)
    (hsum : ∑ label, signDirection T label = 0) :
    ChartTwoNegative (perturbedWeightChartPoint point (signDirection T) step hnonneg hsum) T :=
  chartTwoNegative_perturbedWeightChartPoint_of_constant point hT hdom hdet (signDirection T)
    one_pos (fun _ hlabel => signDirection_of_mem hlabel) hstep hnonneg hsum

/-- **THE CELL GIVES WEIGHTED CASE I.**  The cell statement `Gtz.GtzWeighted 6 3` gives
`Gtz.WeightedCaseOne`: the determinant of the gap of `T` can be zero, and the triple that dominates
is a double exchange.  The prior theorem `Gtz.weightedCaseOneStrict_of_gtzWeighted` is for a
positive determinant.

Suppose that no double exchange dominates the design.  The weights move along the sign direction
of `T` by a small step.  At the moved point the block of `T` has two negative eigenvalues
(`Gtz.chartTwoNegative_perturbedWeightChartPoint`), and the complement does not dominate
(`Gtz.exists_persistence_bound`).

The cell on the closed chart domain gives a triple that dominates the moved point.  It is a double
exchange (`Gtz.eq_doubleExchange_of_chartDominates`).  The same double exchange does not dominate
the moved point, because of the persistence.  This is a contradiction. -/
theorem weightedCaseOne_of_gtzWeighted (hcell : GtzWeighted 6 3) : WeightedCaseOne := by
  intro D T hT hdom hdomCompl hdet
  by_contra hnone
  have hchartCell : ChartGtz 6 3 := (chartGtz_iff_gtzWeighted 6 3).mpr hcell
  have hTc : Tᶜ.card = 3 := card_compl_three hT
  have hdomChart : ¬ ChartDominates (chartPointOfDesign D) T :=
    fun hdominates => hdom ((dominates_iff_chartDominates D T hT).mpr hdominates)
  have hdomComplChart : ¬ ChartDominates (chartPointOfDesign D) Tᶜ :=
    fun hdominates => hdomCompl ((dominates_iff_chartDominates D Tᶜ hTc).mpr hdominates)
  have hdetChart : 0 ≤ (chartPointGapBlock (chartPointOfDesign D) T hT).det := by
    rw [det_chartPointGapBlock_chartPointOfDesign D hT]
    exact mul_nonneg (Finset.prod_nonneg fun slot _ => (D.weight_pos _).le) hdet
  have hsum := sum_signDirection hT
  obtain ⟨floor, hfloorPos, hfloor⟩ := exists_weight_floor D (by norm_num)
  obtain ⟨bound, hboundPos, hpersist⟩ := exists_persistence_bound (chartPointOfDesign D)
    (signDirection T) (neg_one_le_signDirection T)
  have hminPos : 0 < min floor bound := lt_min hfloorPos hboundPos
  obtain ⟨step, hstepPos, hstepFloor, hstepBound⟩ :
      ∃ step : ℝ, 0 < step ∧ step < floor ∧ step < bound :=
    ⟨min floor bound / 2, by linarith, by linarith [min_le_left floor bound],
      by linarith [min_le_right floor bound]⟩
  have hnonneg : ∀ label, 0 ≤ (chartPointOfDesign D).weight label + step * signDirection T label :=
    fun label => (weight_add_step_mul_signDirection_pos D T hfloor hstepPos.le hstepFloor label).le
  have htwo := chartTwoNegative_perturbedWeightChartPoint (chartPointOfDesign D) hT hdomChart
    hdetChart hstepPos hnonneg hsum
  have hdomComplMoved := hpersist step hnonneg hsum hstepPos.le hstepBound Tᶜ hdomComplChart
  obtain ⟨Q, hQ, hQdom⟩ := hchartCell
    (perturbedWeightChartPoint (chartPointOfDesign D) (signDirection T) step hnonneg hsum)
  obtain ⟨c, hc, d, hd, hQeq⟩ :=
    eq_doubleExchange_of_chartDominates _ hT htwo hdomComplMoved hQ hQdom
  have hnotMem : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  have hcard : (insert c (Tᶜ.erase d)).card = 3 := card_insert_erase_eq_three hTc hnotMem hd
  have hdoubleFails : ¬ ChartDominates (chartPointOfDesign D) (insert c (Tᶜ.erase d)) :=
    fun hdominates =>
      hnone ⟨c, hc, d, hd, (dominates_iff_chartDominates D _ hcard).mpr hdominates⟩
  rw [hQeq] at hQdom
  exact hpersist step hnonneg hsum hstepPos.le hstepBound _ hdoubleFails hQdom

/-- The cell statement gives the closed case of weighted Case I: at the determinant zero a double
exchange dominates. -/
theorem weightedCaseOneClosed_of_gtzWeighted (hcell : GtzWeighted 6 3) : WeightedCaseOneClosed :=
  (weightedCaseOne_iff_strict_and_closed.mp (weightedCaseOne_of_gtzWeighted hcell)).2

/-- **Weighted Case I from its strict form.**  The strict form of weighted Case I and the weighted
determinant statement give `Gtz.WeightedCaseOne`, with a determinant that can be zero. -/
theorem weightedCaseOne_of_strict_of_someDeterminantNonneg (hstrict : WeightedCaseOneStrict)
    (hW : WeightedSomeDeterminantNonneg) : WeightedCaseOne :=
  weightedCaseOne_of_gtzWeighted
    (gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg hstrict hW)

/-- **The closed case is not a gap.**  The strict form of weighted Case I and the weighted
determinant statement give `Gtz.WeightedCaseOneClosed`. -/
theorem weightedCaseOneClosed_of_strict_of_someDeterminantNonneg (hstrict : WeightedCaseOneStrict)
    (hW : WeightedSomeDeterminantNonneg) : WeightedCaseOneClosed :=
  weightedCaseOneClosed_of_gtzWeighted
    (gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg hstrict hW)

/-- **THE CELL IS THE STRICT FORM TOGETHER WITH THE DETERMINANT STATEMENT.**  The cell
`Gtz.GtzWeighted 6 3` is equivalent to the pair `Gtz.WeightedCaseOneStrict` and
`Gtz.WeightedSomeDeterminantNonneg`. -/
theorem gtzWeighted_six_three_iff_strict_and_someDeterminantNonneg :
    GtzWeighted 6 3 ↔ WeightedCaseOneStrict ∧ WeightedSomeDeterminantNonneg :=
  ⟨weightedCaseOneStrict_and_someDeterminantNonneg_of_gtzWeighted, fun hpair =>
    gtzWeighted_six_three_of_weightedCaseOneStrict_of_someDeterminantNonneg hpair.1 hpair.2⟩

/-- **THE CELL IS WEIGHTED CASE I TOGETHER WITH THE DETERMINANT STATEMENT.**  The cell
`Gtz.GtzWeighted 6 3` is equivalent to the pair `Gtz.WeightedCaseOne` and
`Gtz.WeightedSomeDeterminantNonneg`. -/
theorem gtzWeighted_six_three_iff_weightedCaseOne_and_someDeterminantNonneg :
    GtzWeighted 6 3 ↔ WeightedCaseOne ∧ WeightedSomeDeterminantNonneg :=
  ⟨fun hcell => ⟨weightedCaseOne_of_gtzWeighted hcell,
      weightedSomeDeterminantNonneg_of_gtzWeighted hcell⟩,
    fun hpair => gtzWeighted_six_three_of_weightedCaseOne_of_someDeterminantNonneg hpair.1 hpair.2⟩

/-! ## 7. The facet theorem with a determinant that can be zero

The facet theorem `Gtz.exists_chartDominates_doubleExchange_through_pole` has the hypothesis "two
negative eigenvalues".  This section gives it with the hypotheses of `Gtz.WeightedCaseOne`: the
determinant of the block of `T` can be zero.  The weights move in the facet.  The pole keeps the
weight zero.  Each label of `T` gets one third of the step.  One label of the complement with a
positive weight gives the step. -/

/-- The form of the chart is nonnegative: `xᵀ P x = |P x|²` for a symmetric idempotent `P`. -/
theorem chartPoint_form_nonneg (point : ChartPoint size rank) (probe : Fin size → ℝ) :
    0 ≤ probe ⬝ᵥ (point.chart *ᵥ probe) := by
  have hsquare : (point.chart *ᵥ probe) ⬝ᵥ (point.chart *ᵥ probe)
      = probe ⬝ᵥ (point.chart *ᵥ probe) := by
    rw [mulVec_dotProduct_transpose, point.isSymmetric, Matrix.mulVec_mulVec, point.isIdempotent]
  rw [← hsquare]
  exact dotProduct_self_nonneg _

/-- **A subset that does not dominate has a positive weight.**  If each weight of the subset is
zero, the gap form on the subset is the form of the chart, which is nonnegative. -/
theorem exists_weight_pos_of_not_chartDominates (point : ChartPoint size rank)
    {S : Finset (Fin size)} (hfails : ¬ ChartDominates point S) :
    ∃ label ∈ S, 0 < point.weight label := by
  by_contra hnone
  push Not at hnone
  refine hfails fun probe hsupport => ?_
  have hdiagonalZero : probe ⬝ᵥ (Matrix.diagonal point.weight *ᵥ probe) = 0 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_eq_zero fun label _ => ?_
    by_cases hlabel : label ∈ S
    · have hweightZero : point.weight label = 0 :=
        le_antisymm (hnone label hlabel) (point.weight_nonneg label)
      rw [hweightZero, zero_mul, mul_zero]
    · rw [hsupport label hlabel, zero_mul]
  rw [chartPointGap, Matrix.sub_mulVec, dotProduct_sub, hdiagonalZero, sub_zero]
  exact chartPoint_form_nonneg point probe

/-- **The transfer direction.**  The entry is `1/3` at a label of the triple `T`, `-1` at the
donor, and zero at each other label.  The donor is a label out of `T`. -/
noncomputable def transferDirection (T : Finset (Fin size)) (donor : Fin size) : Fin size → ℝ :=
  fun label => (if label ∈ T then 1 / 3 else 0) - (if label = donor then 1 else 0)

/-- The transfer direction is `1/3` at a label of `T`. -/
theorem transferDirection_of_mem {T : Finset (Fin size)} {donor label : Fin size}
    (hdonor : donor ∉ T) (hlabel : label ∈ T) : transferDirection T donor label = 1 / 3 := by
  have hne : label ≠ donor := by
    intro heq
    rw [heq] at hlabel
    exact hdonor hlabel
  show (if label ∈ T then (1 : ℝ) / 3 else 0) - (if label = donor then 1 else 0) = 1 / 3
  rw [ite_eq_left hlabel, ite_eq_right hne, sub_zero]

/-- The transfer direction is `-1` at the donor. -/
theorem transferDirection_donor {T : Finset (Fin size)} {donor : Fin size} (hdonor : donor ∉ T) :
    transferDirection T donor donor = -1 := by
  show (if donor ∈ T then (1 : ℝ) / 3 else 0) - (if donor = donor then 1 else 0) = -1
  rw [ite_eq_right hdonor, ite_eq_left rfl, zero_sub]

/-- The transfer direction is zero at a label that is not in `T` and is not the donor. -/
theorem transferDirection_of_notMem {T : Finset (Fin size)} {donor label : Fin size}
    (hlabel : label ∉ T) (hne : label ≠ donor) : transferDirection T donor label = 0 := by
  show (if label ∈ T then (1 : ℝ) / 3 else 0) - (if label = donor then 1 else 0) = 0
  rw [ite_eq_right hlabel, ite_eq_right hne, sub_zero]

/-- Each entry of the transfer direction is `-1` or more. -/
theorem neg_one_le_transferDirection {T : Finset (Fin size)} {donor : Fin size}
    (hdonor : donor ∉ T) (label : Fin size) : -1 ≤ transferDirection T donor label := by
  by_cases hlabel : label ∈ T
  · rw [transferDirection_of_mem hdonor hlabel]
    norm_num
  · by_cases hlabelDonor : label = donor
    · rw [hlabelDonor, transferDirection_donor hdonor]
    · rw [transferDirection_of_notMem hlabel hlabelDonor]
      norm_num

/-- The transfer direction of a triple of six labels has the sum zero: three entries `1/3` and one
entry `-1`. -/
theorem sum_transferDirection {T : Finset (Fin 6)} (hT : T.card = 3) (donor : Fin 6) :
    ∑ label, transferDirection T donor label = 0 := by
  have hfirst : ∑ label : Fin 6, (if label ∈ T then (1 : ℝ) / 3 else 0) = 1 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hT]
    norm_num
  have hsecond : ∑ label : Fin 6, (if label = donor then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ donor)]
  unfold transferDirection
  rw [Finset.sum_sub_distrib, hfirst, hsecond, sub_self]

/-- **THE FACET THEOREM WITH A DETERMINANT THAT CAN BE ZERO.**  Let a chart point of the cell
`(6,3)` have the weight zero at the pole, and let the pole be out of the triple `T`.  Let `T` and
its complement not dominate, and let the block of the gap on `T` have a nonnegative determinant.
Then some double exchange `c + Tᶜ - d` dominates, and the pole stays in it.

Suppose that no such double exchange dominates.  The complement has a label with a positive weight,
the donor.  The weights move along the transfer direction by a small step, and the pole keeps the
weight zero.  At the moved point the block of `T` has two negative eigenvalues, and the complement
does not dominate.

The facet theorem `Gtz.exists_chartDominates_doubleExchange_through_pole` gives a double exchange
through the pole that dominates the moved point.  The same double exchange does not dominate the
moved point, because of the persistence.  This is a contradiction.

The statement has no open hypothesis.  It is real-only through the facet theorem. -/
theorem exists_chartDominates_doubleExchange_through_pole_of_det_nonneg (point : ChartPoint 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) {pole : Fin 6} (hpole : pole ∉ T)
    (hzero : point.weight pole = 0) (hdom : ¬ ChartDominates point T)
    (hdomCompl : ¬ ChartDominates point Tᶜ) (hdet : 0 ≤ (chartPointGapBlock point T hT).det) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, d ≠ pole ∧ ChartDominates point (insert c (Tᶜ.erase d)) := by
  by_contra hnone
  obtain ⟨donor, hdonorMem, hdonorPos⟩ := exists_weight_pos_of_not_chartDominates point hdomCompl
  have hdonor : donor ∉ T := Finset.mem_compl.mp hdonorMem
  have hpoleNe : pole ≠ donor := by
    intro heq
    rw [heq] at hzero
    linarith
  have hsum := sum_transferDirection hT donor
  obtain ⟨bound, hboundPos, hpersist⟩ := exists_persistence_bound point
    (transferDirection T donor) (neg_one_le_transferDirection hdonor)
  have hminPos : 0 < min (point.weight donor) bound := lt_min hdonorPos hboundPos
  obtain ⟨step, hstepPos, hstepDonor, hstepBound⟩ :
      ∃ step : ℝ, 0 < step ∧ step < point.weight donor ∧ step < bound :=
    ⟨min (point.weight donor) bound / 2, by linarith,
      by linarith [min_le_left (point.weight donor) bound],
      by linarith [min_le_right (point.weight donor) bound]⟩
  have hnonneg : ∀ label, 0 ≤ point.weight label + step * transferDirection T donor label := by
    intro label
    by_cases hlabel : label ∈ T
    · rw [transferDirection_of_mem hdonor hlabel]
      linarith [point.weight_nonneg label]
    · by_cases hlabelDonor : label = donor
      · rw [hlabelDonor, transferDirection_donor hdonor]
        linarith
      · rw [transferDirection_of_notMem hlabel hlabelDonor, mul_zero, add_zero]
        exact point.weight_nonneg label
  have hzeroMoved : (perturbedWeightChartPoint point (transferDirection T donor) step hnonneg
      hsum).weight pole = 0 := by
    show point.weight pole + step * transferDirection T donor pole = 0
    rw [transferDirection_of_notMem hpole hpoleNe, mul_zero, add_zero, hzero]
  have htwo := chartTwoNegative_perturbedWeightChartPoint_of_constant point hT hdom hdet
    (transferDirection T donor) (by norm_num : (0 : ℝ) < 1 / 3)
    (fun _ hlabel => transferDirection_of_mem hdonor hlabel) hstepPos hnonneg hsum
  have hdomComplMoved := hpersist step hnonneg hsum hstepPos.le hstepBound Tᶜ hdomCompl
  obtain ⟨c, hc, d, hd, hdPole, hdouble⟩ :=
    exists_chartDominates_doubleExchange_through_pole _ hT hpole hzeroMoved htwo hdomComplMoved
  have hdoubleFails : ¬ ChartDominates point (insert c (Tᶜ.erase d)) :=
    fun hdominates => hnone ⟨c, hc, d, hd, hdPole, hdominates⟩
  exact hpersist step hnonneg hsum hstepPos.le hstepBound _ hdoubleFails hdouble

/-- **THE FACET THEOREM WITH A DETERMINANT THAT CAN BE ZERO, MATRIX FORM.**  Let `P` be a real
symmetric idempotent `6 × 6` matrix of trace three, and let `t` be weights with `t ≥ 0` and the sum
one.  Put `K = P - diagonal t`.  Let `T` be a triple of labels and let the pole be a label out of
`T` with `t pole = 0`.  Let the block `K[T]` have a nonnegative determinant and not be positive
semidefinite, and let the block of the complement not be positive semidefinite.  Then for some `c`
in `T` and some `d` in the complement with `d ≠ pole`, the block of `K` on the triple `c + Tᶜ - d`
is positive semidefinite.

The hypotheses are the hypotheses of `Gtz.WeightedCaseOne` in the chart.  The strict form is
`Gtz.weightedCaseOneStrict_facet_matrix`. -/
theorem weightedCaseOne_facet_matrix (P : Matrix (Fin 6) (Fin 6) ℝ) (hsymmetric : Pᵀ = P)
    (hidempotent : P * P = P) (htrace : Matrix.trace P = 3) (t : Fin 6 → ℝ)
    (hnonneg : ∀ label, 0 ≤ t label) (hsum : ∑ label, t label = 1) {T : Finset (Fin 6)}
    (hT : T.card = 3) {pole : Fin 6} (hpole : pole ∉ T) (hzero : t pole = 0)
    (hdom : ¬ ((P - Matrix.diagonal t).submatrix (T.orderEmbOfFin hT)
      (T.orderEmbOfFin hT)).PosSemidef)
    (hdomCompl : ¬ ((P - Matrix.diagonal t).submatrix (Tᶜ.orderEmbOfFin (card_compl_three hT))
      (Tᶜ.orderEmbOfFin (card_compl_three hT))).PosSemidef)
    (hdet : 0 ≤ ((P - Matrix.diagonal t).submatrix (T.orderEmbOfFin hT)
      (T.orderEmbOfFin hT)).det) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, d ≠ pole ∧ ∃ hcard : (insert c (Tᶜ.erase d)).card = 3,
      ((P - Matrix.diagonal t).submatrix ((insert c (Tᶜ.erase d)).orderEmbOfFin hcard)
        ((insert c (Tᶜ.erase d)).orderEmbOfFin hcard)).PosSemidef := by
  have htraceRank : Matrix.trace P = ((3 : ℕ) : ℝ) := htrace.trans (by norm_num)
  obtain ⟨point, hchart, hweight⟩ :
      ∃ point : ChartPoint 6 3, point.chart = P ∧ point.weight = t :=
    ⟨⟨P, t, hsymmetric, hidempotent, htraceRank, hnonneg, hsum⟩, rfl, rfl⟩
  have hgap : chartPointGap point = P - Matrix.diagonal t := by
    rw [chartPointGap, hchart, hweight]
  have hTc : Tᶜ.card = 3 := card_compl_three hT
  have hzeroPoint : point.weight pole = 0 := by
    rw [hweight]
    exact hzero
  have hdomPoint : ¬ ChartDominates point T := by
    intro hdominates
    refine hdom ?_
    rw [← hgap]
    exact (chartDominates_iff_posSemidef_submatrix point T hT).mp hdominates
  have hdomComplPoint : ¬ ChartDominates point Tᶜ := by
    intro hdominates
    refine hdomCompl ?_
    rw [← hgap]
    exact (chartDominates_iff_posSemidef_submatrix point Tᶜ hTc).mp hdominates
  have hdetPoint : 0 ≤ (chartPointGapBlock point T hT).det := by
    rw [chartPointGapBlock, hgap]
    exact hdet
  obtain ⟨c, hc, d, hd, hdPole, hdouble⟩ :=
    exists_chartDominates_doubleExchange_through_pole_of_det_nonneg point hT hpole hzeroPoint
      hdomPoint hdomComplPoint hdetPoint
  have hnotMem : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  have hcard : (insert c (Tᶜ.erase d)).card = 3 := card_insert_erase_eq_three hTc hnotMem hd
  refine ⟨c, hc, d, hd, hdPole, hcard, ?_⟩
  rw [← hgap]
  exact (chartDominates_iff_posSemidef_submatrix point _ hcard).mp hdouble

end Gtz
