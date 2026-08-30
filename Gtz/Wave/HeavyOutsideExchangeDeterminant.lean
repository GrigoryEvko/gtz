/-
# The scalar determinant of a heavy outside exchange

In the inverse-normalized frame of a total four-block, every block vector is
unit.  An exchange triple through an outside vector `y` has the form

```
  I + yy^T - uu^T - vv^T.
```

This module eliminates the matrix.  For unit `u,v` its determinant is

```
  (u.v) * (2 (u.y)(v.y) - (1 + y.y) (u.v)).
```

Moreover, if `u.y != 0`, determinant positivity is equivalent to positive
definiteness.  Indeed `I+yy^T` is positive definite, its first downdate by the
unit `u` has determinant `(u.y)^2>0`, and a second rank-one downdate is decided
by its determinant.

Thus the heavy-outside jaw is reduced to selecting one pair among four unit
vectors for which one explicit scalar is positive.  No eigenvalue or matrix
inverse remains in that selection problem.
-/
import Gtz.Wave.FourBlockOutsideReadingDichotomy
import Gtz.Wave.CellHDowndatePromotion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## 1. Polynomial determinant identities -/

/-- The general three-update identity before the two unit hypotheses are
inserted. -/
theorem det_one_add_atomMatrix_sub_two_general
    (y u v : Fin 3 → ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix y
        - atomMatrix u - atomMatrix v).det
      = (1 + leverageOf y)
          * ((1 - leverageOf u) * (1 - leverageOf v) - (u ⬝ᵥ v) ^ 2)
        + (u ⬝ᵥ y) ^ 2 * (1 - leverageOf v)
        + 2 * (u ⬝ᵥ y) * (v ⬝ᵥ y) * (u ⬝ᵥ v)
        + (v ⬝ᵥ y) ^ 2 * (1 - leverageOf u) := by
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, atomMatrix, Matrix.vecMulVec_apply, leverageOf,
    dotProduct, Fin.sum_univ_three]
  norm_num [Fin.ext_iff]
  ring

/-- **THE HEAVY-OUTSIDE EXCHANGE DETERMINANT.** -/
theorem det_one_add_atomMatrix_sub_two_unit
    (y u v : Fin 3 → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix y
        - atomMatrix u - atomMatrix v).det
      = (u ⬝ᵥ v)
          * (2 * (u ⬝ᵥ y) * (v ⬝ᵥ y)
            - (1 + y ⬝ᵥ y) * (u ⬝ᵥ v)) := by
  rw [det_one_add_atomMatrix_sub_two_general]
  rw [show leverageOf u = 1 from by rwa [leverageOf_eq_dotProduct u],
    show leverageOf v = 1 from by rwa [leverageOf_eq_dotProduct v],
    show leverageOf y = y ⬝ᵥ y from leverageOf_eq_dotProduct y]
  ring

/-- The first downdate determinant, before unit normalization. -/
theorem det_one_add_atomMatrix_sub_one
    (y u : Fin 3 → ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix y - atomMatrix u).det
      = (1 + leverageOf y) * (1 - leverageOf u) + (u ⬝ᵥ y) ^ 2 := by
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, atomMatrix, Matrix.vecMulVec_apply, leverageOf,
    dotProduct, Fin.sum_univ_three]
  norm_num [Fin.ext_iff]
  ring

/-- A unit first downdate has determinant exactly the squared outside reading. -/
theorem det_one_add_atomMatrix_sub_one_unit
    (y u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix y - atomMatrix u).det
      = (u ⬝ᵥ y) ^ 2 := by
  rw [det_one_add_atomMatrix_sub_one,
    show leverageOf u = 1 from by rwa [leverageOf_eq_dotProduct]]
  ring

/-! ## 2. The determinant decides the exchange -/

/-- The identity plus one atom matrix is positive definite. -/
theorem posDef_one_add_atomMatrix (y : Fin 3 → ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix y).PosDef :=
  Matrix.PosDef.add_posSemidef Matrix.PosDef.one (posSemidef_atomMatrix y)

/-- A unit first vector that reads the outside atom nontrivially leaves a
positive-definite first downdate. -/
theorem posDef_one_add_atomMatrix_sub_one_unit
    (y u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1)
    (hread : u ⬝ᵥ y ≠ 0) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix y - atomMatrix u).PosDef := by
  apply posDef_sub_atomMatrix_of_det_pos (posDef_one_add_atomMatrix y)
  rw [det_one_add_atomMatrix_sub_one_unit y u hu]
  exact sq_pos_of_ne_zero hread

/-- **POSITIVE DETERMINANT IS EQUIVALENT TO A STRICT EXCHANGE.**  The first
downdate is positive definite, so the second rank-one downdate is decided by
its determinant. -/
theorem posDef_one_add_atomMatrix_sub_two_unit_iff_det_pos
    (y u v : Fin 3 → ℝ)
    (hu : u ⬝ᵥ u = 1) (hread : u ⬝ᵥ y ≠ 0) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix y
        - atomMatrix u - atomMatrix v).PosDef
      ↔ 0 < ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix y
        - atomMatrix u - atomMatrix v).det := by
  constructor
  · exact fun hpos => hpos.det_pos
  · intro hdet
    exact posDef_sub_atomMatrix_of_det_pos
      (posDef_one_add_atomMatrix_sub_one_unit y u hu hread) hdet

/-- **THE SCALAR STRICT-EXCHANGE CRITERION.** -/
theorem posDef_one_add_atomMatrix_sub_two_unit_iff_scalar_pos
    (y u v : Fin 3 → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hread : u ⬝ᵥ y ≠ 0) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix y
        - atomMatrix u - atomMatrix v).PosDef
      ↔ 0 < (u ⬝ᵥ v)
          * (2 * (u ⬝ᵥ y) * (v ⬝ᵥ y)
            - (1 + y ⬝ᵥ y) * (u ⬝ᵥ v)) := by
  rw [posDef_one_add_atomMatrix_sub_two_unit_iff_det_pos y u v hu hread,
    det_one_add_atomMatrix_sub_two_unit y u v hu hv]

end Gtz
