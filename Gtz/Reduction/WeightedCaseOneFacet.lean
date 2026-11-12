/-
# Weighted Case I on a facet of the weight simplex: one weight is zero

`Gtz.WeightedCaseOneStrict` is open at general weights.  This module proves its statement on the
boundary of the closed chart domain: at each chart point where one weight is zero.  It does not
prove weighted Case I.

## The objects

A design of the tree has positive weights.  A point of a facet is not a design.  The statements
of this module are about a chart point `Gtz.ChartPoint 6 3`.  A chart point is a symmetric
idempotent matrix `P` of trace three on six labels, with weights `t ≥ 0` of sum one.

The gap is `K = P - diagonal t` (`Gtz.chartPointGap`).  A subset `C` dominates the chart point if
the form of `K` is nonnegative on each vector with its support in `C` (`Gtz.ChartDominates`).  For
a triple this is the statement that the block `K[C]` is positive semidefinite.  The label with the
weight zero is the POLE.

## The results

* `Gtz.ChartTwoNegative`: the block of a subset `T` has two negative eigenvalues or more.  The
  statement is a plane of vectors with their support in `T`.  The form of `K` is negative on this
  plane.
* `Gtz.not_chartDominates_of_chartTwoNegative_of_erase_subset`: THE INTERLACING STEP.  If the block
  of `T` has two negative eigenvalues, no subset that contains `T - c` dominates.  The single
  exchanges of `T` fail.
* `Gtz.eq_doubleExchange_of_chartDominates`: at a chart point with the Case I pattern, each triple
  that dominates is a double exchange `c + Tᶜ - d`.
* `Gtz.chartDominates_of_deadLabel`: a label with the weight zero and the diagonal entry zero has a
  zero row and a zero column in the gap.  It can go into each subset.
* `Gtz.exists_chartDominates_doubleExchange_through_pole`: THE FACET THEOREM.  Let the pole be out
  of `T`, let the block of `T` have two negative eigenvalues, and let the complement not dominate.
  Then a double exchange `c + Tᶜ - d` dominates, and the pole stays in it.
* `Gtz.exists_chartDominates_doubleExchange_of_pole_mem`: THE TWIN.  If the pole is in `T`, the
  double exchange `pole + Tᶜ - d` dominates for some `d`.
* `Gtz.exists_chartDominates_doubleExchange_of_weight_eq_zero`: the two statements together.
* `Gtz.weightedCaseOneStrict_facet`, `Gtz.weightedCaseOneStrict_facet_twin`: the same statements
  with the hypothesis of `Gtz.WeightedCaseOneStrict`: a positive determinant of the block of `T`.
* `Gtz.weightedCaseOneStrict_facet_matrix`: the facet theorem with no chart point in its statement.
  The data are the matrix `P`, the weights `t`, and blocks of `P - diagonal t`.
* `Gtz.ChartCaseOneStrict` and `Gtz.chartCaseOneStrict_iff_weightedCaseOneStrict`: THE BOUNDARY IS
  FREE.  The strict form of weighted Case I on the closed chart domain is equivalent to the design
  statement `Gtz.WeightedCaseOneStrict`.
* `Gtz.weight_pos_of_chartCaseOneStrict_counterexample` and
  `Gtz.exists_design_of_chartCaseOneStrict_counterexample`: a chart point that is a counterexample
  has six positive weights.  It is the chart point of a design that is a counterexample.

The module has no hypothesis that the five other weights are positive.  The lower cells are
theorems on the closed chart domain.

## The proof

At a weight zero the tree gives a triple that dominates.  If the diagonal entry `P_zz` of the pole
is positive, the Schur complement of that entry is a chart point of the cell `(5,2)`.  A pair that
dominates there gives a triple through the pole.  If `P_zz = 0`, the other five labels are a chart
point of the cell `(5,3)`.

The step of this module is the selection.  Under the Case I pattern the triple is not `T`, it is
not the complement, and it is not a single exchange.  It is a double exchange.

## Prior art

* The closed chart domain, the Schur step `Gtz.chartDominates_insert_of_deflate` and the lift
  `Gtz.chartDominates_image_of_chartPointDelete`: `Gtz/Reduction/CompactnessReduction.lean`.
* The lower cells `Gtz.chartGtz_five_two` and `Gtz.chartGtz_five_three`:
  `Gtz/Reduction/ChartRealization.lean`.
* The negative plane `Gtz.exists_negative_plane_of_det_pos_of_not_posSemidef`:
  `Gtz/Reduction/UniformShareTwo.lean`.
* The exchange lemma `Gtz.exists_exchange_of_inter_card_two` and the design form of the selection,
  `Gtz.weightedCaseOneStrict_of_gtzWeighted`: `Gtz/Reduction/WeightedCaseOne.lean`.
* The hand proof: Lemma F of the agent CA3 report
  `scratchpad/fakecrux/logs/fresh/forks/ca3_report.txt`, section 2, and the ledger section XVI.35.

## The field

The facet theorem is real-only.  Its real step is `Gtz.gtz_rank_two`, through the lower cells
`Gtz.chartGtz_five_two` and `Gtz.chartGtz_five_three`.  The other steps are field-blind.  The
failure for Hermitian charts is a numerical record of the CA3 report (a design from the SIC of
`ℂ²`).  It is not a Lean statement.

## What this module does not prove

* The statement at a positive weight of the pole.  The facet theorem is a boundary statement.  It
  gives no margin at a small positive weight, because the facet has tight points (Theorem S of
  the CA3 report).  The statement "some double exchange dominates near the facet" is weighted
  Case I.  It is open.
* The lift of the same subset from the Schur complement to a positive weight.  It is false at
  each positive weight, at the cell `(4,2)` (`Gtz.not_compressionLiftClaim`).
* The boundary `det = 0` of `Gtz.WeightedCaseOne`.  With one negative eigenvalue and one zero
  eigenvalue the block has no negative plane, and the interlacing step is not applicable.  The
  report of the agent FA1 has a hand proof for this boundary on the facet.  It is not in Lean.

The module makes no change to a declaration of the tree.
-/
import Mathlib
import Gtz.Reduction.WeightedCaseOne
import Gtz.Reduction.ChartRealization

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {size rank : ℕ}

/-! ## 1. Two negative eigenvalues, and the interlacing step -/

/-- **Two negative eigenvalues.**  The gap of the chart point has a negative plane in the
coordinate space of the subset `T`.  The plane has two vectors with their support in `T`.  The
form of the gap is negative on each combination of the two vectors with a coefficient that is not
zero.  The block of the gap on `T` then has two negative eigenvalues or more.  The definition has
no determinant and no eigenvalue. -/
def ChartTwoNegative (point : ChartPoint size rank) (T : Finset (Fin size)) : Prop :=
  ∃ first second : Fin size → ℝ, (∀ label, label ∉ T → first label = 0)
    ∧ (∀ label, label ∉ T → second label = 0)
    ∧ ∀ alpha beta : ℝ, (alpha ≠ 0 ∨ beta ≠ 0) →
        (alpha • first + beta • second)
          ⬝ᵥ (chartPointGap point *ᵥ (alpha • first + beta • second)) < 0

/-- A subset with two negative eigenvalues in its block does not dominate.  The first vector of
the negative plane is a vector of `T` with a negative value of the form. -/
theorem not_chartDominates_of_chartTwoNegative (point : ChartPoint size rank)
    {T : Finset (Fin size)} (htwo : ChartTwoNegative point T) : ¬ ChartDominates point T := by
  obtain ⟨first, second, hfirst, hsecond, hnegative⟩ := htwo
  intro hdominates
  have hsupport : ∀ label, label ∉ T → ((1 : ℝ) • first + (0 : ℝ) • second) label = 0 := by
    intro label hlabel
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hfirst label hlabel, hsecond label hlabel,
      smul_zero, smul_zero, add_zero]
  have hvalue := hdominates _ hsupport
  have hstrict := hnegative 1 0 (Or.inl one_ne_zero)
  linarith

/-- **THE INTERLACING STEP.**  Let the block of `T` have two negative eigenvalues.  Then no subset
`S` that contains `T - c` dominates.  The negative plane has a vector that is not zero with the
coordinate zero at `c`.  Its support is in `T - c`, and `T - c` is in `S`.  The form of the gap is
negative at this vector.  In the language of eigenvalues: a positive semidefinite block on `T - c`
gives at most one negative eigenvalue of the block on `T`.  The label `c` can be each label. -/
theorem not_chartDominates_of_chartTwoNegative_of_erase_subset (point : ChartPoint size rank)
    {T S : Finset (Fin size)} (htwo : ChartTwoNegative point T) (c : Fin size)
    (hsubset : T.erase c ⊆ S) : ¬ ChartDominates point S := by
  obtain ⟨first, second, hfirst, hsecond, hnegative⟩ := htwo
  intro hdominates
  by_cases hboth : first c = 0 ∧ second c = 0
  · -- The first vector has the coordinate zero at `c`.
    have hsupport : ∀ label, label ∉ S → ((1 : ℝ) • first + (0 : ℝ) • second) label = 0 := by
      intro label hlabel
      have hfirstZero : first label = 0 := by
        by_cases hlabelEq : label = c
        · rw [hlabelEq]
          exact hboth.1
        · exact hfirst label fun hmem =>
            hlabel (hsubset (Finset.mem_erase.mpr ⟨hlabelEq, hmem⟩))
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hfirstZero, smul_zero, zero_smul, add_zero]
    have hvalue := hdominates _ hsupport
    have hstrict := hnegative 1 0 (Or.inl one_ne_zero)
    linarith
  · -- The combination with the coefficients `second c` and `-(first c)` has the coordinate zero.
    have hcoefficient : second c ≠ 0 ∨ -(first c) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hboth ⟨by linarith [hnone.2], hnone.1⟩
    have hsupport : ∀ label, label ∉ S →
        (second c • first + (-(first c)) • second) label = 0 := by
      intro label hlabel
      by_cases hlabelEq : label = c
      · rw [hlabelEq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · have hnotMem : label ∉ T := fun hmem =>
          hlabel (hsubset (Finset.mem_erase.mpr ⟨hlabelEq, hmem⟩))
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hfirst label hnotMem,
          hsecond label hnotMem, smul_zero, smul_zero, add_zero]
    have hvalue := hdominates _ hsupport
    have hstrict := hnegative (second c) (-(first c)) hcoefficient
    linarith

/-! ## 2. The determinant form of the hypothesis -/

/-- The block of the gap of a chart point on a triple `T`, along the order of the labels of
`T`. -/
noncomputable def chartPointGapBlock (point : ChartPoint size 3) (T : Finset (Fin size))
    (hT : T.card = 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (chartPointGap point).submatrix (T.orderEmbOfFin hT) (T.orderEmbOfFin hT)

/-- The block of the gap on a triple is symmetric. -/
theorem chartPointGapBlock_isHermitian (point : ChartPoint size 3) (T : Finset (Fin size))
    (hT : T.card = 3) : (chartPointGapBlock point T hT).IsHermitian :=
  isHermitian_of_transpose_eq (by
    rw [chartPointGapBlock, Matrix.transpose_submatrix, chartPointGap_transpose])

/-- **The determinant form gives the negative plane.**  Let the block of the gap on the triple `T`
have a positive determinant, and let `T` not dominate.  Then the block has two negative
eigenvalues.  `Gtz.exists_negative_plane_of_det_pos_of_not_posSemidef` gives the negative plane of
the block.  The selection matrix puts this plane into the space of all the labels. -/
theorem chartTwoNegative_of_det_pos (point : ChartPoint size 3) {T : Finset (Fin size)}
    (hT : T.card = 3) (hdom : ¬ ChartDominates point T)
    (hdet : 0 < (chartPointGapBlock point T hT).det) : ChartTwoNegative point T := by
  have hnotPsd : ¬ (chartPointGapBlock point T hT).PosSemidef := fun hpsd =>
    hdom ((chartDominates_iff_posSemidef_submatrix point T hT).mpr hpsd)
  obtain ⟨planeFirst, planeSecond, hplane⟩ :=
    exists_negative_plane_of_det_pos_of_not_posSemidef
      (chartPointGapBlock_isHermitian point T hT) hdet hnotPsd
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
    exact (hplane alpha beta hcoefficient).2

/-! ## 3. The selection: a triple that dominates is a double exchange -/

/-- **THE SELECTION.**  The statement is at a chart point of the cell `(6,3)`.  Let the block of
the triple `T` have two negative eigenvalues, and let the complement of `T` not dominate.  Then
each triple `Q` that dominates is a double exchange `c + Tᶜ - d`.

The triple `Q` is not `T` and it is not the complement.  It does not have two labels in `T`,
because of the interlacing step.  It has one label in `T`.  This is the chart form of
`Gtz.weightedCaseOneStrict_of_gtzWeighted`, at one point and with weights that can be zero. -/
theorem eq_doubleExchange_of_chartDominates (point : ChartPoint 6 3) {T Q : Finset (Fin 6)}
    (hT : T.card = 3) (htwo : ChartTwoNegative point T) (hdomCompl : ¬ ChartDominates point Tᶜ)
    (hQ : Q.card = 3) (hQdom : ChartDominates point Q) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, Q = insert c (Tᶜ.erase d) := by
  have hTc : Tᶜ.card = 3 := card_compl_three hT
  have hsplit : (Q ∩ T).card + (Q ∩ Tᶜ).card = 3 := by
    rw [← hQ, ← Finset.sdiff_eq_inter_compl, add_comm]
    exact Finset.card_sdiff_add_card_inter Q T
  have hcases : (Q ∩ T).card = 0 ∨ (Q ∩ T).card = 1 ∨ (Q ∩ T).card = 2 ∨ (Q ∩ T).card = 3 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- `Q` is the complement.
    have hsub : Q ⊆ Tᶜ := by
      intro label hlabel
      rw [Finset.mem_compl]
      intro hlabelT
      have hmem : label ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hlabel, hlabelT⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact absurd hmem (Finset.notMem_empty label)
    have heq : Q = Tᶜ := Finset.eq_of_subset_of_card_le hsub (by rw [hTc, hQ])
    rw [heq] at hQdom
    exact absurd hQdom hdomCompl
  · -- `Q` is a double exchange.
    have hinter : (Tᶜ ∩ Q).card = 2 := by
      rw [Finset.inter_comm]
      omega
    obtain ⟨d, hd, c, hc, hQeq⟩ := exists_exchange_of_inter_card_two hTc hQ hinter
    have hcT : c ∈ T := by
      by_contra hnotT
      exact hc (Finset.mem_compl.mpr hnotT)
    exact ⟨c, hcT, d, hd, hQeq⟩
  · -- `Q` is a single exchange.  It contains `T - c`.
    have hinter : (T ∩ Q).card = 2 := by
      rw [Finset.inter_comm]
      exact h2
    obtain ⟨c, _, d, _, hQeq⟩ := exists_exchange_of_inter_card_two hT hQ hinter
    refine absurd hQdom
      (not_chartDominates_of_chartTwoNegative_of_erase_subset point htwo c ?_)
    rw [hQeq]
    exact Finset.subset_insert d (T.erase c)
  · -- `Q` is `T`.
    have hsub : Q ⊆ T := by
      intro label hlabel
      have heq : Q ∩ T = Q :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, hQ])
      rw [← heq] at hlabel
      exact (Finset.mem_inter.mp hlabel).2
    have heq : Q = T := Finset.eq_of_subset_of_card_le hsub (by rw [hT, hQ])
    rw [heq] at hQdom
    exact absurd hQdom (not_chartDominates_of_chartTwoNegative point htwo)

/-! ## 4. The dead label -/

/-- **THE DEAD LABEL.**  Let a label have the weight zero and the diagonal entry zero in the
chart.  Then its row and its column in the gap are zero.  If the subset `S` dominates, each subset
`S'` with `S' - label ⊆ S` dominates.  The form of the gap at a vector of `S'` does not use the
coordinate of the dead label. -/
theorem chartDominates_of_deadLabel (point : ChartPoint size rank) {deadLabel : Fin size}
    (hdiag : point.chart deadLabel deadLabel = 0) (hweightZero : point.weight deadLabel = 0)
    {S S' : Finset (Fin size)} (hsubset : ∀ label ∈ S', label ≠ deadLabel → label ∈ S)
    (hS : ChartDominates point S) : ChartDominates point S' := by
  intro probe hsupport
  have hcolumn := chartPointColumn_eq_zero_of_diag_eq_zero point hdiag
  have htrimmedSupport : ∀ label, label ∉ S →
      (if label = deadLabel then 0 else probe label) = 0 := by
    intro label hnot
    rcases eq_or_ne label deadLabel with rfl | hne
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right hne]
      exact hsupport label fun hmem => hnot (hsubset label hmem hne)
  have hdownValue := hS (fun label => if label = deadLabel then 0 else probe label)
    htrimmedSupport
  have hdecomposition : probe = (fun label => if label = deadLabel then 0 else probe label)
      + probe deadLabel • Pi.single deadLabel (1 : ℝ) := by
    funext label
    rcases eq_or_ne label deadLabel with rfl | hne
    · simp
    · simp [hne]
  have hpivotGap : chartPointGap point deadLabel deadLabel = 0 := by
    rw [chartPointGap, Matrix.sub_apply, Matrix.diagonal_apply_eq, hweightZero, hdiag, sub_zero]
  have hzeroColumn : chartPointColumn point deadLabel = 0 := by
    funext label
    exact hcolumn label
  have hcross : (chartPointGap point
      *ᵥ fun label => if label = deadLabel then 0 else probe label) deadLabel = 0 := by
    rw [chartPointGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, hweightZero,
      zero_mul, sub_zero, ← chartPointColumn_dotProduct point deadLabel, hzeroColumn,
      zero_dotProduct]
  rw [hdecomposition, dotProduct_mulVec_add_spike (chartPointGap point)
    (chartPointGap_transpose point), hcross, hpivotGap]
  linarith [hdownValue]

/-! ## 5. The facet theorem -/

/-- **A triple that dominates at a weight zero, with its position.**  At a chart point of the
cell `(6,3)` with the weight zero at the pole, some triple dominates.  The pole is in the triple,
or the diagonal entry of the pole in the chart is zero.

If the diagonal entry is positive, the Schur complement of that entry is a chart point of the cell
`(5,2)`.  A pair that dominates there gives a triple through the pole
(`Gtz.chartDominates_insert_of_deflate`).  If the diagonal entry is zero, the other five labels
are a chart point of the cell `(5,3)`.  This is `Gtz.exists_chartDominates_of_weight_eq_zero` with
the two lower cells proved and with the position of the pole in the conclusion. -/
theorem exists_chartDominates_triple_of_weight_eq_zero (point : ChartPoint 6 3) {pole : Fin 6}
    (hzero : point.weight pole = 0) :
    ∃ Q : Finset (Fin 6), Q.card = 3 ∧ ChartDominates point Q
      ∧ (pole ∈ Q ∨ point.chart pole pole = 0) := by
  have hweight : point.weight pole < 1 := by
    rw [hzero]
    norm_num
  rcases eq_or_lt_of_le (chartPoint_diag_nonneg point pole) with hvanishes | hescapes
  · -- The diagonal entry is zero: the cell `(5,3)` on the other five labels.
    have hcolumn := chartPointColumn_eq_zero_of_diag_eq_zero point hvanishes.symm
    obtain ⟨selectedDown, hcard, hdown⟩ :=
      chartGtz_five_three (chartPointDelete (size := 5) (rank := 3) point pole hweight hcolumn)
    refine ⟨selectedDown.image pole.succAbove, ?_, ?_, Or.inr hvanishes.symm⟩
    · rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hcard]
    · exact chartDominates_image_of_chartPointDelete (size := 5) (rank := 3) point pole hweight
        hcolumn selectedDown hdown
  · -- The diagonal entry is positive: the Schur step and the cell `(5,2)`.
    have hcolumn := deflatedChartMatrix_column_eq_zero point hescapes.ne'
    obtain ⟨selectedDown, hcard, hdown⟩ :=
      chartGtz_five_two (chartPointDelete (size := 5) (rank := 2)
        (deflatePoint (size := 6) (rank := 2) point pole hescapes) pole hweight hcolumn)
    refine ⟨insert pole (selectedDown.image pole.succAbove), ?_, ?_,
      Or.inl (Finset.mem_insert_self _ _)⟩
    · have hfresh : pole ∉ selectedDown.image pole.succAbove := by
        intro hmem
        obtain ⟨label, _, heq⟩ := Finset.mem_image.mp hmem
        exact Fin.succAbove_ne pole label heq
      rw [Finset.card_insert_of_notMem hfresh,
        Finset.card_image_of_injective _ Fin.succAbove_right_injective, hcard]
    · refine chartDominates_insert_of_deflate (size := 6) (rank := 2) point pole hescapes hzero
        _ ?_
      exact chartDominates_image_of_chartPointDelete (size := 5) (rank := 2)
        (deflatePoint (size := 6) (rank := 2) point pole hescapes) pole hweight hcolumn
        selectedDown hdown

/-- **THE FACET THEOREM OF WEIGHTED CASE I.**  Let a chart point of the cell `(6,3)` have the
weight zero at the pole, and let the pole be out of the triple `T`.  Let the block of `T` have two
negative eigenvalues, and let the complement of `T` not dominate.  Then some double exchange
`c + Tᶜ - d` dominates, and `d` is not the pole: the pole stays in the triple.

The proof uses the triple of `Gtz.exists_chartDominates_triple_of_weight_eq_zero`.  The selection
`Gtz.eq_doubleExchange_of_chartDominates` shows that it is a double exchange.  If the pole is in
the triple, the label `d` is not the pole.  If the pole is not in the triple, the pole is a dead
label.  Then the pole can replace one of the two other labels of the complement.

The statement is real-only: the proofs of the two lower cells use `Gtz.gtz_rank_two`.  This is
Lemma F of the CA3 report.  There is no hypothesis that the five other weights are positive. -/
theorem exists_chartDominates_doubleExchange_through_pole (point : ChartPoint 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) {pole : Fin 6} (hpole : pole ∉ T)
    (hzero : point.weight pole = 0) (htwo : ChartTwoNegative point T)
    (hdomCompl : ¬ ChartDominates point Tᶜ) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, d ≠ pole ∧ ChartDominates point (insert c (Tᶜ.erase d)) := by
  obtain ⟨Q, hQ, hQdom, hposition⟩ := exists_chartDominates_triple_of_weight_eq_zero point hzero
  obtain ⟨c, hc, d, hd, hQeq⟩ :=
    eq_doubleExchange_of_chartDominates point hT htwo hdomCompl hQ hQdom
  by_cases hdPole : d = pole
  · -- The pole is not in `Q`.  It is a dead label.
    have hpoleNe : pole ≠ c := by
      intro heq
      rw [heq] at hpole
      exact hpole hc
    have hpoleNotMem : pole ∉ Q := by
      rw [hQeq, hdPole]
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmemErase
      · exact hpoleNe heq
      · exact (Finset.mem_erase.mp hmemErase).1 rfl
    have hdiag : point.chart pole pole = 0 := hposition.resolve_left hpoleNotMem
    have hTc : Tᶜ.card = 3 := card_compl_three hT
    have hpoleCompl : pole ∈ Tᶜ := Finset.mem_compl.mpr hpole
    obtain ⟨other, hother⟩ : (Tᶜ.erase pole).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hpoleCompl, hTc]
      norm_num
    refine ⟨c, hc, other, Finset.mem_of_mem_erase hother, Finset.ne_of_mem_erase hother, ?_⟩
    refine chartDominates_of_deadLabel point hdiag hzero ?_ hQdom
    intro label hlabel hlabelNe
    rw [hQeq, hdPole]
    rcases Finset.mem_insert.mp hlabel with heq | hmemErase
    · exact Finset.mem_insert.mpr (Or.inl heq)
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_erase.mpr ⟨hlabelNe, Finset.mem_of_mem_erase hmemErase⟩))
  · refine ⟨c, hc, d, hd, hdPole, ?_⟩
    rw [← hQeq]
    exact hQdom

/-- **THE TWIN OF THE FACET THEOREM: THE POLE IN THE TRIPLE.**  Let a chart point of the cell
`(6,3)` have the weight zero at the pole, and let the pole be in the triple `T`.  Let the block of
`T` have two negative eigenvalues, and let the complement of `T` not dominate.  Then for some
label `d` of the complement the double exchange `pole + Tᶜ - d` dominates.

The steps are the steps of the facet theorem.  The triple that dominates is a double exchange
`c + Tᶜ - d`.  The label `c` is the pole, or the pole is a dead label that can replace `c`. -/
theorem exists_chartDominates_doubleExchange_of_pole_mem (point : ChartPoint 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) {pole : Fin 6} (hpole : pole ∈ T)
    (hzero : point.weight pole = 0) (htwo : ChartTwoNegative point T)
    (hdomCompl : ¬ ChartDominates point Tᶜ) :
    ∃ d ∈ Tᶜ, ChartDominates point (insert pole (Tᶜ.erase d)) := by
  obtain ⟨Q, hQ, hQdom, hposition⟩ := exists_chartDominates_triple_of_weight_eq_zero point hzero
  obtain ⟨c, _, d, hd, hQeq⟩ :=
    eq_doubleExchange_of_chartDominates point hT htwo hdomCompl hQ hQdom
  refine ⟨d, hd, ?_⟩
  by_cases hcPole : c = pole
  · rw [← hcPole, ← hQeq]
    exact hQdom
  · -- The pole is not in `Q`.  It is a dead label.
    have hpoleNotMem : pole ∉ Q := by
      rw [hQeq]
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmemErase
      · exact hcPole heq.symm
      · exact (Finset.mem_compl.mp (Finset.mem_of_mem_erase hmemErase)) hpole
    have hdiag : point.chart pole pole = 0 := hposition.resolve_left hpoleNotMem
    refine chartDominates_of_deadLabel point hdiag hzero ?_ hQdom
    intro label hlabel hlabelNe
    rw [hQeq]
    rcases Finset.mem_insert.mp hlabel with heq | hmemErase
    · exact absurd heq hlabelNe
    · exact Finset.mem_insert.mpr (Or.inr hmemErase)

/-- **WEIGHTED CASE I AT EACH WEIGHT ZERO.**  Let a chart point of the cell `(6,3)` have a weight
zero.  Let the block of the triple `T` have two negative eigenvalues, and let the complement of
`T` not dominate.  Then some double exchange `c + Tᶜ - d` dominates.  The label with the weight
zero can be in `T` or in the complement. -/
theorem exists_chartDominates_doubleExchange_of_weight_eq_zero (point : ChartPoint 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) {pole : Fin 6} (hzero : point.weight pole = 0)
    (htwo : ChartTwoNegative point T) (hdomCompl : ¬ ChartDominates point Tᶜ) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, ChartDominates point (insert c (Tᶜ.erase d)) := by
  by_cases hpole : pole ∈ T
  · obtain ⟨d, hd, hdouble⟩ :=
      exists_chartDominates_doubleExchange_of_pole_mem point hT hpole hzero htwo hdomCompl
    exact ⟨pole, hpole, d, hd, hdouble⟩
  · obtain ⟨c, hc, d, hd, _, hdouble⟩ :=
      exists_chartDominates_doubleExchange_through_pole point hT hpole hzero htwo hdomCompl
    exact ⟨c, hc, d, hd, hdouble⟩

/-! ## 6. The determinant form and the matrix form -/

/-- **THE FACET THEOREM, DETERMINANT FORM.**  The hypotheses are the hypotheses of
`Gtz.WeightedCaseOneStrict` at a chart point.  The triple `T` does not dominate, its complement
does not dominate, and the block of the gap on `T` has a positive determinant.  If the pole has
the weight zero and is out of `T`, some double exchange `c + Tᶜ - d` dominates, and the pole stays
in it. -/
theorem weightedCaseOneStrict_facet (point : ChartPoint 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) {pole : Fin 6} (hpole : pole ∉ T) (hzero : point.weight pole = 0)
    (hdom : ¬ ChartDominates point T) (hdomCompl : ¬ ChartDominates point Tᶜ)
    (hdet : 0 < (chartPointGapBlock point T hT).det) :
    ∃ c ∈ T, ∃ d ∈ Tᶜ, d ≠ pole ∧ ChartDominates point (insert c (Tᶜ.erase d)) :=
  exists_chartDominates_doubleExchange_through_pole point hT hpole hzero
    (chartTwoNegative_of_det_pos point hT hdom hdet) hdomCompl

/-- **THE TWIN, DETERMINANT FORM.**  The hypotheses of `Gtz.WeightedCaseOneStrict` at a chart
point, with the weight zero at a pole in `T`.  Then the double exchange `pole + Tᶜ - d` dominates
for some label `d` of the complement. -/
theorem weightedCaseOneStrict_facet_twin (point : ChartPoint 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) {pole : Fin 6} (hpole : pole ∈ T) (hzero : point.weight pole = 0)
    (hdom : ¬ ChartDominates point T) (hdomCompl : ¬ ChartDominates point Tᶜ)
    (hdet : 0 < (chartPointGapBlock point T hT).det) :
    ∃ d ∈ Tᶜ, ChartDominates point (insert pole (Tᶜ.erase d)) :=
  exists_chartDominates_doubleExchange_of_pole_mem point hT hpole hzero
    (chartTwoNegative_of_det_pos point hT hdom hdet) hdomCompl

/-- **THE FACET THEOREM, MATRIX FORM.**  Let `P` be a real symmetric idempotent `6 × 6` matrix of
trace three, and let `t` be weights with `t ≥ 0` and the sum one.  Put `K = P - diagonal t`.  Let
`T` be a triple of labels and let the pole be a label out of `T` with `t pole = 0`.  Let the block
`K[T]` have a positive determinant and not be positive semidefinite, and let the block of the
complement not be positive semidefinite.  Then for some `c` in `T` and some `d` in the complement
with `d ≠ pole`, the block of `K` on the triple `c + Tᶜ - d` is positive semidefinite.  This triple
contains `c`, the pole, and one more label of the complement.

The statement has no design and no chart point.  Each block is along the order of the labels of
its triple.  The statement is real-only through `Gtz.gtz_rank_two`. -/
theorem weightedCaseOneStrict_facet_matrix (P : Matrix (Fin 6) (Fin 6) ℝ) (hsymmetric : Pᵀ = P)
    (hidempotent : P * P = P) (htrace : Matrix.trace P = 3) (t : Fin 6 → ℝ)
    (hnonneg : ∀ label, 0 ≤ t label) (hsum : ∑ label, t label = 1) {T : Finset (Fin 6)}
    (hT : T.card = 3) {pole : Fin 6} (hpole : pole ∉ T) (hzero : t pole = 0)
    (hdom : ¬ ((P - Matrix.diagonal t).submatrix (T.orderEmbOfFin hT)
      (T.orderEmbOfFin hT)).PosSemidef)
    (hdomCompl : ¬ ((P - Matrix.diagonal t).submatrix (Tᶜ.orderEmbOfFin (card_compl_three hT))
      (Tᶜ.orderEmbOfFin (card_compl_three hT))).PosSemidef)
    (hdet : 0 < ((P - Matrix.diagonal t).submatrix (T.orderEmbOfFin hT)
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
  have hdetPoint : 0 < (chartPointGapBlock point T hT).det := by
    rw [chartPointGapBlock, hgap]
    exact hdet
  obtain ⟨c, hc, d, hd, hdPole, hdouble⟩ :=
    weightedCaseOneStrict_facet point hT hpole hzeroPoint hdomPoint hdomComplPoint hdetPoint
  have hnotMem : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
  have hcard : (insert c (Tᶜ.erase d)).card = 3 := card_insert_erase_eq_three hTc hnotMem hd
  refine ⟨c, hc, d, hd, hdPole, hcard, ?_⟩
  rw [← hgap]
  exact (chartDominates_iff_posSemidef_submatrix point _ hcard).mp hdouble

/-! ## 7. The bridge to the design statement: the boundary is free

A design has a chart point with six positive weights.  Each chart point with six positive weights
is the chart point of a design (`Gtz.chartPointHasDesign`).  The facet theorem gives the chart
points with a weight zero.  As a result, the strict form of weighted Case I on the closed chart
domain is the design statement `Gtz.WeightedCaseOneStrict`.  A counterexample has no weight
zero. -/

/-- **The determinant of the block of a triple, in atom form.**  The statement is at the chart
point of a design.  The determinant of the block of the gap on a triple `T` is a product.  The
factors are the three weights and the determinant of the atom gap `S_T - 1`.  It is the form at
general weights of `Gtz.uniformTripleDet_eq_prod_weight_mul_det_subsetSum_sub_one`. -/
theorem det_chartPointGapBlock_chartPointOfDesign (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) :
    (chartPointGapBlock (chartPointOfDesign D) T hT).det
      = (∏ slot : Fin 3, D.weight (T.orderEmbOfFin hT slot)) * (subsetSum D T - 1).det := by
  have hrows : (selectedAtomRows D (T.orderEmbOfFin hT))ᵀ * selectedAtomRows D (T.orderEmbOfFin hT)
      = subsetSum D T := by
    rw [transpose_mul_selectedAtomRows D _ (T.orderEmbOfFin hT).injective,
      image_orderEmbOfFin_eq hT]
  rw [chartPointGapBlock, chartPointGap_submatrix_chartPointOfDesign D T hT,
    det_projectionBlock_sub_weightDiagonal, det_mul_transpose_sub_one_eq, hrows]

/-- The statement is at the chart point of a design.  The determinant of the block of a triple is
positive if and only if the determinant of the atom gap `S_T - 1` is positive.  The cause is that
the three weights are positive. -/
theorem det_chartPointGapBlock_pos_iff (D : WeightedDesign 6 3) {T : Finset (Fin 6)}
    (hT : T.card = 3) :
    0 < (chartPointGapBlock (chartPointOfDesign D) T hT).det ↔ 0 < (subsetSum D T - 1).det := by
  have hproduct : 0 < ∏ slot : Fin 3, D.weight (T.orderEmbOfFin hT slot) :=
    Finset.prod_pos fun slot _ => D.weight_pos _
  rw [det_chartPointGapBlock_chartPointOfDesign D hT]
  constructor
  · intro hpositive
    by_contra hnot
    have hle : (subsetSum D T - 1).det ≤ 0 := not_lt.mp hnot
    nlinarith [mul_nonneg hproduct.le (neg_nonneg.mpr hle)]
  · intro hpositive
    exact mul_pos hproduct hpositive

/-- The conclusion of weighted Case I at a design is the same statement at its chart point.  A
double exchange dominates the design if and only if it dominates the chart point. -/
theorem exists_dominates_doubleExchange_iff_chartDominates (D : WeightedDesign 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) :
    (∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)))
      ↔ ∃ c ∈ T, ∃ d ∈ Tᶜ, ChartDominates (chartPointOfDesign D) (insert c (Tᶜ.erase d)) := by
  have hTc : Tᶜ.card = 3 := card_compl_three hT
  constructor
  · rintro ⟨c, hc, d, hd, hdouble⟩
    have hnotMem : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
    exact ⟨c, hc, d, hd, (dominates_iff_chartDominates D _
      (card_insert_erase_eq_three hTc hnotMem hd)).mp hdouble⟩
  · rintro ⟨c, hc, d, hd, hdouble⟩
    have hnotMem : c ∉ Tᶜ := fun hmem => (Finset.mem_compl.mp hmem) hc
    exact ⟨c, hc, d, hd, (dominates_iff_chartDominates D _
      (card_insert_erase_eq_three hTc hnotMem hd)).mpr hdouble⟩

/-- **STRICT WEIGHTED CASE I ON THE CLOSED CHART DOMAIN.**  The statement is at each chart point
of the cell `(6,3)`, with weights that can be zero.  Let the triple `T` and its complement not
dominate, and let the block of the gap on `T` have a positive determinant.  Then some double
exchange `c + Tᶜ - d` dominates.

The hypotheses have the form and the sequence of `Gtz.WeightedCaseOneStrict`.  The statement is
equivalent to `Gtz.WeightedCaseOneStrict` (`Gtz.chartCaseOneStrict_iff_weightedCaseOneStrict`).
OPEN. -/
def ChartCaseOneStrict : Prop :=
  ∀ point : ChartPoint 6 3, ∀ T : Finset (Fin 6), ∀ hT : T.card = 3, ¬ ChartDominates point T →
    ¬ ChartDominates point Tᶜ → 0 < (chartPointGapBlock point T hT).det →
      ∃ c ∈ T, ∃ d ∈ Tᶜ, ChartDominates point (insert c (Tᶜ.erase d))

/-- **THE BOUNDARY IS FREE.**  The strict form of weighted Case I on the closed chart domain is
equivalent to the design statement `Gtz.WeightedCaseOneStrict`.  A chart point with six positive
weights is the chart point of a design, and the two statements agree there.  A chart point with a
weight zero has the conclusion from the facet theorem.  The open content of weighted Case I is at
positive weights only. -/
theorem chartCaseOneStrict_iff_weightedCaseOneStrict :
    ChartCaseOneStrict ↔ WeightedCaseOneStrict := by
  constructor
  · intro hchart D T hT hdom hdomCompl hdet
    exact (exists_dominates_doubleExchange_iff_chartDominates D hT).mpr
      (hchart (chartPointOfDesign D) T hT
        (fun hdominates => hdom ((dominates_iff_chartDominates D T hT).mpr hdominates))
        (fun hdominates =>
          hdomCompl ((dominates_iff_chartDominates D Tᶜ (card_compl_three hT)).mpr hdominates))
        ((det_chartPointGapBlock_pos_iff D hT).mpr hdet))
  · intro hdesign point T hT hdom hdomCompl hdet
    by_cases hpositive : ∀ label, 0 < point.weight label
    · obtain ⟨D, rfl⟩ := chartPointHasDesign 6 3 point hpositive
      exact (exists_dominates_doubleExchange_iff_chartDominates D hT).mp
        (hdesign D T hT
          (fun hdominates => hdom ((dominates_iff_chartDominates D T hT).mp hdominates))
          (fun hdominates =>
            hdomCompl ((dominates_iff_chartDominates D Tᶜ (card_compl_three hT)).mp hdominates))
          ((det_chartPointGapBlock_pos_iff D hT).mp hdet))
    · obtain ⟨pole, hpole⟩ := not_forall.mp hpositive
      have hzero : point.weight pole = 0 :=
        le_antisymm (not_lt.mp hpole) (point.weight_nonneg pole)
      exact exists_chartDominates_doubleExchange_of_weight_eq_zero point hT hzero
        (chartTwoNegative_of_det_pos point hT hdom hdet) hdomCompl

/-- **EACH COUNTEREXAMPLE HAS SIX POSITIVE WEIGHTS.**  Let a chart point of the cell `(6,3)` have
the strict Case I pattern at the triple `T`, and let no double exchange `c + Tᶜ - d` dominate.
Then each weight of the chart point is positive.  A compactness argument on the closed chart
domain can use this form of the facet theorem.  The statement is about one specified point, and it
does not move the point. -/
theorem weight_pos_of_chartCaseOneStrict_counterexample (point : ChartPoint 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hdom : ¬ ChartDominates point T)
    (hdomCompl : ¬ ChartDominates point Tᶜ) (hdet : 0 < (chartPointGapBlock point T hT).det)
    (hfails : ¬ ∃ c ∈ T, ∃ d ∈ Tᶜ, ChartDominates point (insert c (Tᶜ.erase d)))
    (label : Fin 6) : 0 < point.weight label := by
  rcases eq_or_lt_of_le (point.weight_nonneg label) with hzero | hpositive
  · exact absurd (exists_chartDominates_doubleExchange_of_weight_eq_zero point hT hzero.symm
      (chartTwoNegative_of_det_pos point hT hdom hdet) hdomCompl) hfails
  · exact hpositive

/-- **EACH COUNTEREXAMPLE IS A DESIGN.**  Let a chart point have the strict Case I pattern at `T`,
and let no double exchange dominate.  Then it is the chart point of a design.  This design is a
counterexample of `Gtz.WeightedCaseOneStrict` at the same triple. -/
theorem exists_design_of_chartCaseOneStrict_counterexample (point : ChartPoint 6 3)
    {T : Finset (Fin 6)} (hT : T.card = 3) (hdom : ¬ ChartDominates point T)
    (hdomCompl : ¬ ChartDominates point Tᶜ) (hdet : 0 < (chartPointGapBlock point T hT).det)
    (hfails : ¬ ∃ c ∈ T, ∃ d ∈ Tᶜ, ChartDominates point (insert c (Tᶜ.erase d))) :
    ∃ D : WeightedDesign 6 3, chartPointOfDesign D = point ∧ ¬ Dominates D T ∧ ¬ Dominates D Tᶜ
      ∧ 0 < (subsetSum D T - 1).det
      ∧ ¬ ∃ c ∈ T, ∃ d ∈ Tᶜ, Dominates D (insert c (Tᶜ.erase d)) := by
  have hpositive :=
    weight_pos_of_chartCaseOneStrict_counterexample point hT hdom hdomCompl hdet hfails
  obtain ⟨D, rfl⟩ := chartPointHasDesign 6 3 point hpositive
  refine ⟨D, rfl, ?_, ?_, ?_, ?_⟩
  · exact fun hdominates => hdom ((dominates_iff_chartDominates D T hT).mp hdominates)
  · exact fun hdominates =>
      hdomCompl ((dominates_iff_chartDominates D Tᶜ (card_compl_three hT)).mp hdominates)
  · exact (det_chartPointGapBlock_pos_iff D hT).mp hdet
  · exact fun hdouble =>
      hfails ((exists_dominates_doubleExchange_iff_chartDominates D hT).mp hdouble)

end Gtz
