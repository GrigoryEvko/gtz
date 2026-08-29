/-
# The split obstruction at the diamond tie

The diamond `(5,3)` tie, in its grounded potential chart, has the full
Laplacian `L` and, for each edge triple `T`, the selected gap
`M_T = sum_{e in T} 5 c_e b_e b_e^T - L`.  A triple dominates the design
exactly when `M_T` is positive semidefinite (the whitener congruence).

This module proves the exact algebraic core of the split obstruction.
Four weak dominators receive rational rank-two certificates and integer
null vectors.  For every edge `e`, two weak dominators contain `e`, read
`e` with a nonzero null coefficient, and their null vectors complete
`L^{-1} b_e` to a basis.  A first-order split of the atom `e` into two
nearly parallel atoms must keep every incident weak dominator
non-strict, and the two nonzero readings with the basis fact leave no
transverse direction.  The perturbation consumer lands separately.  All
facts here are rational arithmetic.
-/
import Gtz.Wave.SameClassReadingGap
import Gtz.Design.PrimitiveTightClassification
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- The five grounded incidence vectors of the diamond graph. -/
def diamondEdge : Fin 5 → Fin 3 → ℝ :=
  ![![1, -1, 0], ![1, 0, -1], ![1, 0, 0], ![0, 1, -1], ![0, 1, 0]]

/-- The five conductances of the diamond tie. -/
def diamondConductance : Fin 5 → ℝ := ![2, 3, 3, 3, 3]

/-- The grounded full Laplacian of the diamond. -/
noncomputable def diamondPotentialLap : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ e, diamondConductance e • atomMatrix (diamondEdge e)

/-- The selected gap of an edge triple in the potential chart. -/
noncomputable def diamondSplitGap (T : Finset (Fin 5)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (∑ e ∈ T, (5 * diamondConductance e) • atomMatrix (diamondEdge e))
    - diamondPotentialLap

/-- The inverse Laplacian of the diamond, as an explicit matrix. -/
noncomputable def diamondLapInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![13/60, 7/60, 1/6], ![7/60, 13/60, 1/6], ![1/6, 1/6, 1/3]]

theorem diamondLapInv_mul : diamondPotentialLap * diamondLapInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diamondPotentialLap, diamondLapInv, diamondEdge, diamondConductance,
      atomMatrix, Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_five,
      Fin.sum_univ_three, Matrix.one_apply] <;> norm_num

/-- The gap of `{0,1,2}` with its rational rank-two certificate. -/
theorem diamondSplitGap_zeroOneTwo :
    diamondSplitGap {0, 1, 2}
      = (1/2 : ℝ) • atomMatrix ![8, -2, -3]
        + (9/2 : ℝ) • atomMatrix ![0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diamondSplitGap, diamondPotentialLap, diamondEdge,
      diamondConductance, atomMatrix, Matrix.vecMulVec_apply,
      Fin.sum_univ_five, Finset.sum_insert, Finset.sum_singleton] <;>
    norm_num

/-- The gap of `{0,1,4}` with its rational rank-two certificate. -/
theorem diamondSplitGap_zeroOneFour :
    diamondSplitGap {0, 1, 4}
      = (1/17 : ℝ) • atomMatrix ![17, -8, -12]
        + (9/17 : ℝ) • atomMatrix ![0, 5, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diamondSplitGap, diamondPotentialLap, diamondEdge,
      diamondConductance, atomMatrix, Matrix.vecMulVec_apply,
      Fin.sum_univ_five, Finset.sum_insert, Finset.sum_singleton] <;>
    norm_num

/-- The gap of `{0,2,3}` with its rational rank-two certificate. -/
theorem diamondSplitGap_zeroTwoThree :
    diamondSplitGap {0, 2, 3}
      = (1/17 : ℝ) • atomMatrix ![17, -8, 3]
        + (9/17 : ℝ) • atomMatrix ![0, 5, -4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diamondSplitGap, diamondPotentialLap, diamondEdge,
      diamondConductance, atomMatrix, Matrix.vecMulVec_apply,
      Fin.sum_univ_five, Finset.sum_insert, Finset.sum_singleton] <;>
    norm_num

/-- The gap of `{0,3,4}` with its rational rank-two certificate. -/
theorem diamondSplitGap_zeroThreeFour :
    diamondSplitGap {0, 3, 4}
      = (1/2 : ℝ) • atomMatrix ![2, -8, 3]
        + (9/2 : ℝ) • atomMatrix ![0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diamondSplitGap, diamondPotentialLap, diamondEdge,
      diamondConductance, atomMatrix, Matrix.vecMulVec_apply,
      Fin.sum_univ_five, Finset.sum_insert, Finset.sum_singleton] <;>
    norm_num

/-- A rational rank-two certificate is positive semidefinite. -/
theorem posSemidef_of_two_atom_certificate {d1 d2 : ℝ} (h1 : 0 ≤ d1)
    (h2 : 0 ≤ d2) (v1 v2 : Fin 3 → ℝ) :
    (d1 • atomMatrix v1 + d2 • atomMatrix v2).PosSemidef :=
  ((posSemidef_atomMatrix v1).smul h1).add ((posSemidef_atomMatrix v2).smul h2)

theorem diamondSplitGap_zeroOneTwo_posSemidef :
    (diamondSplitGap {0, 1, 2}).PosSemidef := by
  rw [diamondSplitGap_zeroOneTwo]
  exact posSemidef_of_two_atom_certificate (by norm_num) (by norm_num) _ _

theorem diamondSplitGap_zeroOneFour_posSemidef :
    (diamondSplitGap {0, 1, 4}).PosSemidef := by
  rw [diamondSplitGap_zeroOneFour]
  exact posSemidef_of_two_atom_certificate (by norm_num) (by norm_num) _ _

theorem diamondSplitGap_zeroTwoThree_posSemidef :
    (diamondSplitGap {0, 2, 3}).PosSemidef := by
  rw [diamondSplitGap_zeroTwoThree]
  exact posSemidef_of_two_atom_certificate (by norm_num) (by norm_num) _ _

theorem diamondSplitGap_zeroThreeFour_posSemidef :
    (diamondSplitGap {0, 3, 4}).PosSemidef := by
  rw [diamondSplitGap_zeroThreeFour]
  exact posSemidef_of_two_atom_certificate (by norm_num) (by norm_num) _ _

theorem diamondSplitGap_zeroOneTwo_null :
    diamondSplitGap {0, 1, 2} *ᵥ ![1, 4, 0] = 0 := by
  rw [diamondSplitGap_zeroOneTwo]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, atomMatrix, Matrix.vecMulVec_apply, dotProduct,
      Fin.sum_univ_three] <;> norm_num

theorem diamondSplitGap_zeroOneFour_null :
    diamondSplitGap {0, 1, 4} *ᵥ ![4, 1, 5] = 0 := by
  rw [diamondSplitGap_zeroOneFour]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, atomMatrix, Matrix.vecMulVec_apply, dotProduct,
      Fin.sum_univ_three] <;> norm_num

theorem diamondSplitGap_zeroTwoThree_null :
    diamondSplitGap {0, 2, 3} *ᵥ ![1, 4, 5] = 0 := by
  rw [diamondSplitGap_zeroTwoThree]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, atomMatrix, Matrix.vecMulVec_apply, dotProduct,
      Fin.sum_univ_three] <;> norm_num

theorem diamondSplitGap_zeroThreeFour_null :
    diamondSplitGap {0, 3, 4} *ᵥ ![4, 1, 0] = 0 := by
  rw [diamondSplitGap_zeroThreeFour]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, atomMatrix, Matrix.vecMulVec_apply, dotProduct,
      Fin.sum_univ_three] <;> norm_num

/-- **THE DIAMOND SPLIT OBSTRUCTION, ALGEBRAIC CORE.**  Every edge of the
diamond sits in two weak dominators that read it with nonzero null
coefficients, and their null vectors complete `L^{-1} b_e` to a basis. -/
theorem diamond_split_obstruction :
    ∀ e : Fin 5, ∃ T1 T2 : Finset (Fin 5), ∃ u1 u2 : Fin 3 → ℝ,
      e ∈ T1 ∧ e ∈ T2
      ∧ (diamondSplitGap T1).PosSemidef ∧ (diamondSplitGap T2).PosSemidef
      ∧ diamondSplitGap T1 *ᵥ u1 = 0 ∧ diamondSplitGap T2 *ᵥ u2 = 0
      ∧ u1 ⬝ᵥ diamondEdge e ≠ 0 ∧ u2 ⬝ᵥ diamondEdge e ≠ 0
      ∧ tripleBracket (diamondLapInv *ᵥ diamondEdge e) u1 u2 ≠ 0 := by
  intro e
  fin_cases e
  · exact ⟨{0, 1, 2}, {0, 1, 4}, ![1, 4, 0], ![4, 1, 5],
      by decide, by decide,
      diamondSplitGap_zeroOneTwo_posSemidef,
      diamondSplitGap_zeroOneFour_posSemidef,
      diamondSplitGap_zeroOneTwo_null, diamondSplitGap_zeroOneFour_null,
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [tripleBracket_eq, diamondLapInv, diamondEdge,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail]⟩
  · exact ⟨{0, 1, 2}, {0, 1, 4}, ![1, 4, 0], ![4, 1, 5],
      by decide, by decide,
      diamondSplitGap_zeroOneTwo_posSemidef,
      diamondSplitGap_zeroOneFour_posSemidef,
      diamondSplitGap_zeroOneTwo_null, diamondSplitGap_zeroOneFour_null,
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [tripleBracket_eq, diamondLapInv, diamondEdge,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail]⟩
  · exact ⟨{0, 1, 2}, {0, 2, 3}, ![1, 4, 0], ![1, 4, 5],
      by decide, by decide,
      diamondSplitGap_zeroOneTwo_posSemidef,
      diamondSplitGap_zeroTwoThree_posSemidef,
      diamondSplitGap_zeroOneTwo_null, diamondSplitGap_zeroTwoThree_null,
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [tripleBracket_eq, diamondLapInv, diamondEdge,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail]⟩
  · exact ⟨{0, 2, 3}, {0, 3, 4}, ![1, 4, 5], ![4, 1, 0],
      by decide, by decide,
      diamondSplitGap_zeroTwoThree_posSemidef,
      diamondSplitGap_zeroThreeFour_posSemidef,
      diamondSplitGap_zeroTwoThree_null, diamondSplitGap_zeroThreeFour_null,
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [tripleBracket_eq, diamondLapInv, diamondEdge,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail]⟩
  · exact ⟨{0, 1, 4}, {0, 3, 4}, ![4, 1, 5], ![4, 1, 0],
      by decide, by decide,
      diamondSplitGap_zeroOneFour_posSemidef,
      diamondSplitGap_zeroThreeFour_posSemidef,
      diamondSplitGap_zeroOneFour_null, diamondSplitGap_zeroThreeFour_null,
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [diamondEdge, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons],
      by norm_num [tripleBracket_eq, diamondLapInv, diamondEdge,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail]⟩

end Gtz
