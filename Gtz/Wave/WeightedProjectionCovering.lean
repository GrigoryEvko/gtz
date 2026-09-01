/-
# The weighted projection chart: `GtzWeighted 6 3` as a matrix statement

The tree carries the projection chart of the CLASSICAL statement,
`Gtz.FrameProjectionCovering`, whose weight diagonal is the constant `1/n`.
This module carries the chart of the WEIGHTED statement, whose weight diagonal
is arbitrary and whose only constraint is that the weights are positive and
total one.

## The chart

A `(6,3)` design gives a symmetric idempotent `P` of trace three on `R^6`
(`Gtz.projectionOfDesign`) together with its weights, and the landed
`Gtz.dominates_iff_posSemidef_projectionBlock` says that a triple dominates
exactly when the principal block of `P - diag(t)` on that triple is positive
semidefinite.  So the cell follows from a statement with NO design vocabulary:

  `Gtz.WeightedProjectionCoveringSixThree`: for every symmetric idempotent `P`
  of trace three on `R^6` and every positive weight vector of total one, some
  three rows carry a principal block of `P - diag(t)` that is positive
  semidefinite.

`Gtz.gtzWeighted_six_three_of_weightedProjectionCovering` closes the cell from
it.

## The Loewner relaxation

The chart also has a relaxation that drops idempotence and keeps only the two
Loewner bounds `0 <= A` and `A <= 1` together with the trace:
`Gtz.LoewnerBlockCoveringSixThree`.  It is STRICTLY STRONGER than the
projection form, because a symmetric idempotent of trace three satisfies both
bounds while the converse fails.  It is recorded here because its constraint
set is CONVEX, which the idempotent set is not, and because its measured
infimum is the same.

MEASURED, `relaxed.jl` and `ingredient.jl`: over two hundred thousand random
Loewner points the best block is never negative, its measured worst value is
`0.0725`, and three adversarial searches of six hundred thousand evaluations
each return `+1.9e-4`, `+3.7e-6` and `+2.5e-5`.  The projection control returns
`+1.0e-5`.  Both infima are zero and neither is attained.

MEASURED, `ingredient.jl`: the total weight ONE is exactly critical.  With the
total raised to `1.05` the projection form already fails, four times in sixty
thousand samples, with a worst block of `-0.0036`.  So no proof of either
statement can carry slack in the weight normalization.
-/
import Gtz.LinAlg.ProjectionForm
import Gtz.Quantitative.CauchyBinetValueFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## 2. The two chart statements -/

/-- **THE WEIGHTED PROJECTION CHART OF THE CELL.**  Every symmetric idempotent
of trace three on `R^6`, against every positive weight vector of total one, has
three rows whose principal block clears the weight diagonal. -/
def WeightedProjectionCoveringSixThree : Prop :=
  ∀ (projection : Matrix (Fin 6) (Fin 6) ℝ) (weight : Fin 6 → ℝ),
    projectionᵀ = projection → projection * projection = projection →
    Matrix.trace projection = 3 →
    (∀ label : Fin 6, 0 < weight label) → (∑ label, weight label = 1) →
      ∃ rowPick : Fin 3 → Fin 6, Function.Injective rowPick ∧
        (projection.submatrix rowPick rowPick
          - Matrix.diagonal (fun index => weight (rowPick index))).PosSemidef

/-- **THE LOEWNER RELAXATION.**  The same conclusion from the two Loewner
bounds and the trace, with no idempotence.  STRICTLY STRONGER than the
projection form. -/
def LoewnerBlockCoveringSixThree : Prop :=
  ∀ (form : Matrix (Fin 6) (Fin 6) ℝ) (weight : Fin 6 → ℝ),
    form.PosSemidef → ((1 : Matrix (Fin 6) (Fin 6) ℝ) - form).PosSemidef →
    Matrix.trace form = 3 →
    (∀ label : Fin 6, 0 < weight label) → (∑ label, weight label = 1) →
      ∃ rowPick : Fin 3 → Fin 6, Function.Injective rowPick ∧
        (form.submatrix rowPick rowPick
          - Matrix.diagonal (fun index => weight (rowPick index))).PosSemidef

/-! ## 3. The bridges -/

/-- **THE RELAXATION IS STRONGER.**  A symmetric idempotent is positive
semidefinite and is dominated by one, so the Loewner statement contains the
projection statement. -/
theorem weightedProjectionCoveringSixThree_of_loewnerBlockCovering
    (hloewner : LoewnerBlockCoveringSixThree) : WeightedProjectionCoveringSixThree := by
  intro projection weight hsymm hidem htrace hpos hsum
  refine hloewner projection weight ?_ ?_ htrace hpos hsum
  · have hsq : projectionᵀ * projection = projection := by rw [hsymm, hidem]
    have := Matrix.posSemidef_conjTranspose_mul_self projection
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsq] at this
  · have hsq : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - projection)
        * ((1 : Matrix (Fin 6) (Fin 6) ℝ) - projection) = 1 - projection := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hidem]
      abel
    have hsy : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - projection)ᵀ = 1 - projection := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hsymm]
    have := Matrix.posSemidef_conjTranspose_mul_self
      ((1 : Matrix (Fin 6) (Fin 6) ℝ) - projection)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsy, hsq] at this

/-- **THE CELL FROM THE PROJECTION CHART.**  A matrix statement with no design
vocabulary closes `Gtz.GtzWeighted 6 3`. -/
theorem gtzWeighted_six_three_of_weightedProjectionCovering
    (hcover : WeightedProjectionCoveringSixThree) : GtzWeighted 6 3 := by
  classical
  intro D
  obtain ⟨rowPick, hinj, hpsd⟩ := hcover (projectionOfDesign D) D.weight
    (projectionOfDesign_transpose D) (projectionOfDesign_mul_self D)
    (by rw [trace_projectionOfDesign]; norm_num)
    D.weight_pos D.weight_sum_one
  refine ⟨Finset.image rowPick Finset.univ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  · exact (dominates_iff_posSemidef_projectionBlock D rowPick hinj).mpr hpsd

/-- **THE CELL FROM THE LOEWNER RELAXATION.** -/
theorem gtzWeighted_six_three_of_loewnerBlockCovering
    (hloewner : LoewnerBlockCoveringSixThree) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_weightedProjectionCovering
    (weightedProjectionCoveringSixThree_of_loewnerBlockCovering hloewner)

end Gtz
