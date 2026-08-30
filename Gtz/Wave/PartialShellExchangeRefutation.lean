/-
# Exact refutation of the free partial-shell exchange selector

The total-shell exchange theorem needs all four block atoms on the inverse
unit shell.  It is tempting to replace one of them by a vector strictly above
the shell and hope that an outside vector above the shell still forces a
strict two-for-one exchange.  That free-geometric statement is false.

Three unit vectors at angles `120°` in one plane, a length-two normal vector,
and the outside vector `(1,0,1)` give an exact counterexample.  The four-block
gap is `diag(1/2,1/2,3)`, all five directions are pairwise nonparallel, but
each of the six exchange determinants is strictly negative.  Thus any kill of
the partial-shell witness produced by `PositivePairCircuitIncidence` must use
the design's Parseval/tie balance, not only inverse-shell geometry.
-/
import Gtz.Wave.FourBlockOrientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- The four block vectors: a planar equilateral triple and a heavy normal. -/
noncomputable def partialShellCounterAtom : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, 0],
    ![-(1 / 2), Real.sqrt 3 / 2, 0],
    ![-(1 / 2), -(Real.sqrt 3 / 2), 0],
    ![0, 0, 2]]

/-- The heavy outside vector. -/
noncomputable def partialShellCounterOutside : Fin 3 → ℝ := ![1, 0, 1]

theorem partialShellCounter_sq3 : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

theorem partialShellCounter_atom_zero_unit :
    partialShellCounterAtom 0 ⬝ᵥ partialShellCounterAtom 0 = 1 := by
  simp [partialShellCounterAtom, dotProduct, Fin.sum_univ_three]

theorem partialShellCounter_atom_one_unit :
    partialShellCounterAtom 1 ⬝ᵥ partialShellCounterAtom 1 = 1 := by
  have hs := partialShellCounter_sq3
  simp only [partialShellCounterAtom, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  nlinarith

theorem partialShellCounter_atom_two_unit :
    partialShellCounterAtom 2 ⬝ᵥ partialShellCounterAtom 2 = 1 := by
  have hs := partialShellCounter_sq3
  simp only [partialShellCounterAtom, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  nlinarith

theorem partialShellCounter_atom_three_heavy :
    1 < partialShellCounterAtom 3 ⬝ᵥ partialShellCounterAtom 3 := by
  simp only [partialShellCounterAtom, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  norm_num

theorem partialShellCounter_outside_heavy :
    1 < partialShellCounterOutside ⬝ᵥ partialShellCounterOutside := by
  simp only [partialShellCounterOutside, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  norm_num

/-- The counterexample four-block gap is exactly diagonal. -/
theorem partialShellCounter_totalGap_apply (i j : Fin 3) :
    ((∑ index, atomMatrix (partialShellCounterAtom index)) - 1) i j
      = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 3] i j := by
  have hs := partialShellCounter_sq3
  fin_cases i <;> fin_cases j <;>
    simp [partialShellCounterAtom, atomMatrix, Fin.sum_univ_four,
      Matrix.diagonal_apply] <;> nlinarith

theorem partialShellCounter_totalGap_eq :
    (∑ index, atomMatrix (partialShellCounterAtom index)) - 1
      = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 3] := by
  ext i j
  exact partialShellCounter_totalGap_apply i j

/-- **THE FOUR-BLOCK GAP IS POSITIVE DEFINITE.** -/
theorem partialShellCounter_totalGap_posDef :
    ((∑ index, atomMatrix (partialShellCounterAtom index)) - 1).PosDef := by
  rw [partialShellCounter_totalGap_eq]
  let diag : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 3]
  have hsymm : diagᵀ = diag := by simp [diag]
  apply (posDef_finThree_iff_leadingMinors diag hsymm).mpr
  dsimp only [diag]
  simp [Matrix.det_fin_three]

/-- Every exchange determinant is negative. -/
theorem partialShellCounter_exchange_det_neg
    (first second : Fin 4) (hne : first ≠ second) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellCounterOutside
      - atomMatrix (partialShellCounterAtom first)
      - atomMatrix (partialShellCounterAtom second)).det < 0 := by
  have hs := partialShellCounter_sq3
  fin_cases first <;> fin_cases second <;>
    simp_all [partialShellCounterAtom, partialShellCounterOutside, atomMatrix,
      Matrix.det_fin_three] <;> ring_nf at * <;>
      nlinarith [partialShellCounter_sq3]

/-- Hence none of the six two-for-one exchanges is positive definite. -/
theorem partialShellCounter_no_posDef_exchange
    (first second : Fin 4) (hne : first ≠ second) :
    ¬ ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellCounterOutside
      - atomMatrix (partialShellCounterAtom first)
      - atomMatrix (partialShellCounterAtom second)).PosDef := by
  intro hpos
  nlinarith [hpos.det_pos, partialShellCounter_exchange_det_neg first second hne]

/-- The four block directions are pairwise nonparallel. -/
theorem partialShellCounterAtom_not_parallel
    (first second : Fin 4) (hne : first ≠ second) (ratio : ℝ) :
    partialShellCounterAtom second ≠ ratio • partialShellCounterAtom first := by
  intro hparallel
  have hzero := congrFun hparallel 0
  have hone := congrFun hparallel 1
  have htwo := congrFun hparallel 2
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  clear hparallel
  fin_cases first <;> fin_cases second
  all_goals norm_num [partialShellCounterAtom, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hzero
  all_goals norm_num [partialShellCounterAtom, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hone
  all_goals norm_num [partialShellCounterAtom, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at htwo
  all_goals norm_num at hne
  all_goals nlinarith

/-- The outside direction is parallel to none of the block directions. -/
theorem partialShellCounter_outside_not_parallel (index : Fin 4) (ratio : ℝ) :
    partialShellCounterOutside ≠ ratio • partialShellCounterAtom index := by
  intro hparallel
  have hzero := congrFun hparallel 0
  have hone := congrFun hparallel 1
  have htwo := congrFun hparallel 2
  clear hparallel
  fin_cases index
  all_goals norm_num [partialShellCounterOutside, partialShellCounterAtom,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons] at hzero
  all_goals norm_num [partialShellCounterOutside, partialShellCounterAtom,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons] at hone
  all_goals norm_num [partialShellCounterOutside, partialShellCounterAtom,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons] at htwo

/-- **THE EXACT FREE-GEOMETRY COUNTERPACKAGE.** -/
theorem partialShell_free_exchange_selector_counterexample :
    (∀ index : Fin 3,
      partialShellCounterAtom index.castSucc ⬝ᵥ
        partialShellCounterAtom index.castSucc = 1)
      ∧ 1 < partialShellCounterAtom 3 ⬝ᵥ partialShellCounterAtom 3
      ∧ ((∑ index, atomMatrix (partialShellCounterAtom index)) - 1).PosDef
      ∧ 1 < partialShellCounterOutside ⬝ᵥ partialShellCounterOutside
      ∧ (∀ first second : Fin 4, first ≠ second → ∀ ratio : ℝ,
          partialShellCounterAtom second ≠ ratio • partialShellCounterAtom first)
      ∧ (∀ index : Fin 4, ∀ ratio : ℝ,
          partialShellCounterOutside ≠ ratio • partialShellCounterAtom index)
      ∧ ∀ first second : Fin 4, first ≠ second →
        ¬ ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellCounterOutside
          - atomMatrix (partialShellCounterAtom first)
          - atomMatrix (partialShellCounterAtom second)).PosDef := by
  refine ⟨?_, partialShellCounter_atom_three_heavy,
    partialShellCounter_totalGap_posDef, partialShellCounter_outside_heavy,
    partialShellCounterAtom_not_parallel, partialShellCounter_outside_not_parallel,
    partialShellCounter_no_posDef_exchange⟩
  intro index
  fin_cases index
  · exact partialShellCounter_atom_zero_unit
  · exact partialShellCounter_atom_one_unit
  · exact partialShellCounter_atom_two_unit

end Gtz
