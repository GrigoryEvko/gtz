/-
# The squared Gram as a rank-one update of the pair-minor grid

For a rank-three six-atom design put `x_i = leverage_i - 1` and let `Q` be the
six-by-six matrix of pair gap minors.  The defining identity of a pair minor,
including its diagonal value, gives

  `squaredPairingGrid = x xᵀ - Q`.

The general landed row law says `Q * weight = leverage - 2`.  At uniform
weight `1/6`, removing the diagonal term `Q_ii = 1 - 2 leverage_i` gives the
exact unweighted row identity

  `sum_{j != i} Q_ij = 8 (leverage_i - 1) - 5`.

Consequently, nonnegative off-diagonal pair minors force every leverage excess
to be at least `5/8`.  This is the first exact pointwise floor on the uniform
pair-family region and is one of the polynomial consequences suggested by the
exact `sqrt(85)` minimizer.
-/
import Gtz.Wave.DisjointCramerBridge
import Gtz.Wave.InsertionDowndateLedger
import Gtz.Reduction.StrengthenedInductionHypothesis
import Gtz.Design.CapSlack

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- The six-vector of leverage excesses. -/
noncomputable def leverageExcessVector (D : WeightedDesign 6 3) : Fin 6 → ℝ :=
  fun label => leverageOf (D.atom label) - 1

/-- The full six-by-six pair-gap-minor grid, including its negative diagonal. -/
noncomputable def pairGapMinorGrid (D : WeightedDesign 6 3) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun left right => pairGapMinor (D.atom left) (D.atom right)

/-- **THE SQUARED GRAM IS EXCESS OUTER PRODUCT MINUS THE PAIR-MINOR GRID.** -/
theorem squaredPairingGrid_eq_excess_outer_sub_pairGapMinorGrid
    (D : WeightedDesign 6 3) :
    squaredPairingGrid D.atom
      = atomMatrix (leverageExcessVector D) - pairGapMinorGrid D := by
  ext left right
  change (D.atom left ⬝ᵥ D.atom right) ^ 2
    = (leverageOf (D.atom left) - 1) * (leverageOf (D.atom right) - 1)
      - pairGapMinor (D.atom left) (D.atom right)
  rw [pairGapMinor]
  ring

/-- **THE PAIR-MINOR GRID ROW LAW.**  Matrix form of the landed per-vertex
minor budget. -/
theorem pairGapMinorGrid_mulVec_weight (D : WeightedDesign 6 3) :
    pairGapMinorGrid D *ᵥ D.weight
      = fun label => leverageOf (D.atom label) - 2 := by
  funext label
  change (∑ other, pairGapMinor (D.atom label) (D.atom other) * D.weight other)
    = leverageOf (D.atom label) - 2
  simpa [mul_comm] using sum_weight_mul_pairGapMinor D label

/-- **THE UNIFORM OFF-DIAGONAL ROW IDENTITY.** -/
theorem sum_erase_pairGapMinor_eq_eight_mul_excess_sub_five_of_uniform
    (D : WeightedDesign 6 3)
    (huniform : ∀ label : Fin 6, D.weight label = 1 / 6)
    (fixed : Fin 6) :
    (∑ other ∈ (Finset.univ : Finset (Fin 6)).erase fixed,
        pairGapMinor (D.atom fixed) (D.atom other))
      = 8 * (leverageOf (D.atom fixed) - 1) - 5 := by
  have hrow := sum_weight_mul_pairGapMinor D fixed
  simp_rw [huniform] at hrow
  rw [← Finset.mul_sum] at hrow
  have hsplit := Finset.sum_erase_add
    (s := (Finset.univ : Finset (Fin 6)))
    (f := fun other => pairGapMinor (D.atom fixed) (D.atom other))
    (Finset.mem_univ fixed)
  rw [pairGapMinor_self] at hsplit
  norm_num at hrow
  linarith

/-- **THE FIVE-EIGHTHS UNIFORM EXCESS FLOOR.**  Nonnegative pair minors on all
distinct labels force every leverage excess above `5/8`. -/
theorem five_eighths_le_leverageExcess_of_uniform_of_pairMinorNonneg
    (D : WeightedDesign 6 3)
    (huniform : ∀ label : Fin 6, D.weight label = 1 / 6)
    (hpairs : ∀ left right : Fin 6, left ≠ right →
      0 ≤ pairGapMinor (D.atom left) (D.atom right))
    (fixed : Fin 6) :
    (5 : ℝ) / 8 ≤ leverageOf (D.atom fixed) - 1 := by
  have hsum : 0 ≤ ∑ other ∈ (Finset.univ : Finset (Fin 6)).erase fixed,
      pairGapMinor (D.atom fixed) (D.atom other) := by
    refine Finset.sum_nonneg fun other hmem => hpairs fixed other ?_
    exact (Finset.ne_of_mem_erase hmem).symm
  rw [sum_erase_pairGapMinor_eq_eight_mul_excess_sub_five_of_uniform
    D huniform fixed] at hsum
  linarith

/-! ## The Lorentzian side of the pair-minor grid -/

/-- Off the conic locus the entrywise-squared Gram is positive definite. -/
theorem squaredPairingGrid_posDef_of_stressFree
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D) :
    (squaredPairingGrid D.atom).PosDef := by
  exact (posSemidef_squaredPairingGrid D.atom).posDef_iff_det_ne_zero.mpr
    (det_squaredPairingGrid_ne_zero_of_stressFree D hstressFree)

/-- **THE EXCESS HAS INVERSE SQUARED-GRAM NORM AT LEAST FOUR THIRDS.** -/
theorem four_thirds_le_excess_squaredPairingGrid_inv_form
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D) :
    (4 : ℝ) / 3 ≤ leverageExcessVector D
      ⬝ᵥ ((squaredPairingGrid D.atom)⁻¹ *ᵥ leverageExcessVector D) := by
  set gram := squaredPairingGrid D.atom with hgram
  set excess := leverageExcessVector D with hexcess
  set leverage : Fin 6 → ℝ := fun label => leverageOf (D.atom label) with hleverage
  have hpd : gram.PosDef := by
    rw [hgram]
    exact squaredPairingGrid_posDef_of_stressFree D hstressFree
  have hunit : IsUnit gram.det := isUnit_iff_ne_zero.mpr (ne_of_gt hpd.det_pos)
  have hsolve : gram⁻¹ *ᵥ leverage = D.weight := by
    rw [hleverage, ← squaredPairingGrid_mulVec_weight D, ← hgram,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul gram hunit,
      Matrix.one_mulVec]
  have hexcessWeight : excess ⬝ᵥ D.weight = 2 := by
    simp only [hexcess, leverageExcessVector, dotProduct]
    have hsplit :
        (∑ label, (leverageOf (D.atom label) - 1) * D.weight label)
          = (∑ label, D.weight label * leverageOf (D.atom label))
            - ∑ label, D.weight label := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun label _ => ?_
      ring
    rw [hsplit, sum_weighted_leverage D, D.weight_sum_one]
    norm_num
  have hleverageWeight : leverage ⬝ᵥ D.weight = 3 := by
    rw [hleverage, dotProduct]
    simpa [mul_comm] using sum_weighted_leverage D
  have hcross : excess ⬝ᵥ (gram⁻¹ *ᵥ leverage) = 2 := by
    rw [hsolve, hexcessWeight]
  have hlevForm : leverage ⬝ᵥ (gram⁻¹ *ᵥ leverage) = 3 := by
    rw [hsolve, hleverageWeight]
  have hcauchy := quadForm_sq_le_mul_of_posSemidef hpd.inv.posSemidef excess leverage
  rw [hcross, hlevForm] at hcauchy
  rw [hexcess, hgram]
  nlinarith

/-- **THE NEGATED PAIR-MINOR GRID HAS NEGATIVE DETERMINANT OFF THE CONIC
LOCUS.**  It is a positive definite squared Gram minus one outer square, and
the removed vector has inverse norm strictly above one. -/
theorem det_neg_pairGapMinorGrid_lt_zero_of_stressFree
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D) :
    (-pairGapMinorGrid D).det < 0 := by
  have hpd := squaredPairingGrid_posDef_of_stressFree D hstressFree
  have hunit : IsUnit (squaredPairingGrid D.atom).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hpd.det_pos)
  have hfloor := four_thirds_le_excess_squaredPairingGrid_inv_form D hstressFree
  have hfactor :
      1 - leverageExcessVector D
        ⬝ᵥ ((squaredPairingGrid D.atom)⁻¹ *ᵥ leverageExcessVector D) < 0 := by
    nlinarith
  have hdet := det_sub_atomMatrix hunit (leverageExcessVector D)
  have hshape : squaredPairingGrid D.atom - atomMatrix (leverageExcessVector D)
      = -pairGapMinorGrid D := by
    rw [squaredPairingGrid_eq_excess_outer_sub_pairGapMinorGrid]
    module
  rw [hshape] at hdet
  rw [hdet]
  exact mul_neg_of_pos_of_neg hpd.det_pos hfactor

end Gtz
