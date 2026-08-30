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

/-! ## A fixed weak exchange still does not rescue the selector -/

/-- The outside vector that makes the `{2,3}` exchange weak and singular. -/
noncomputable def partialShellWeakOutside : Fin 3 → ℝ :=
  ![Real.sqrt 3 / 2, -(1 / 2), Real.sqrt 6]

/-- The rank-one vector of that weak exchange matrix. -/
noncomputable def partialShellWeakRankOne : Fin 3 → ℝ :=
  ![Real.sqrt 6 / 2, -(Real.sqrt 2 / 2), Real.sqrt 3]

theorem partialShellCounter_sq2 : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

theorem partialShellCounter_sq6 : Real.sqrt 6 ^ 2 = 6 :=
  Real.sq_sqrt (by norm_num)

theorem partialShellCounter_sqrt2_mul_sqrt3 :
    Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem partialShellCounter_sqrt6_mul_sqrt2 :
    Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
  calc
    Real.sqrt 6 * Real.sqrt 2
        = (Real.sqrt 3 * Real.sqrt 2) * Real.sqrt 2 := by
            rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
            norm_num
    _ = Real.sqrt 3 * (Real.sqrt 2 ^ 2) := by ring
    _ = 2 * Real.sqrt 3 := by rw [partialShellCounter_sq2]; ring

theorem partialShellCounter_sqrt6_mul_sqrt3 :
    Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
  calc
    Real.sqrt 6 * Real.sqrt 3
        = (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 3 := by
            rw [partialShellCounter_sqrt2_mul_sqrt3]
    _ = Real.sqrt 2 * (Real.sqrt 3 ^ 2) := by ring
    _ = 3 * Real.sqrt 2 := by rw [partialShellCounter_sq3]; ring

theorem partialShellWeakOutside_heavy :
    partialShellWeakOutside ⬝ᵥ partialShellWeakOutside = 7 := by
  have hs3 := partialShellCounter_sq3
  have hs6 := partialShellCounter_sq6
  simp only [partialShellWeakOutside, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  nlinarith

/-- The prescribed exchange is exactly rank one, hence PSD singular. -/
theorem partialShellWeak_fixedExchange_eq_rankOne :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellWeakOutside
        - atomMatrix (partialShellCounterAtom 2)
        - atomMatrix (partialShellCounterAtom 3)
      = atomMatrix partialShellWeakRankOne := by
  have hs2 := partialShellCounter_sq2
  have hs3 := partialShellCounter_sq3
  have hs6 := partialShellCounter_sq6
  have h23 := partialShellCounter_sqrt2_mul_sqrt3
  have h62 := partialShellCounter_sqrt6_mul_sqrt2
  have h63 := partialShellCounter_sqrt6_mul_sqrt3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [partialShellWeakOutside, partialShellWeakRankOne,
      partialShellCounterAtom, atomMatrix, Matrix.vecMulVec_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    ring_nf at * <;>
    nlinarith

theorem partialShellWeak_fixedExchange_posSemidef :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellWeakOutside
        - atomMatrix (partialShellCounterAtom 2)
        - atomMatrix (partialShellCounterAtom 3)).PosSemidef := by
  rw [partialShellWeak_fixedExchange_eq_rankOne]
  exact posSemidef_atomMatrix partialShellWeakRankOne

theorem partialShellWeak_fixedExchange_det_zero :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellWeakOutside
        - atomMatrix (partialShellCounterAtom 2)
        - atomMatrix (partialShellCounterAtom 3)).det = 0 := by
  rw [partialShellWeak_fixedExchange_eq_rankOne, Matrix.det_fin_three]
  simp [partialShellWeakRankOne, atomMatrix]
  ring

/-- Every other distinct two-for-one exchange has negative determinant. -/
theorem partialShellWeak_otherExchange_det_neg
    (first second : Fin 4) (hne : first ≠ second)
    (hfixed : ({first, second} : Finset (Fin 4)) ≠ {2, 3}) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellWeakOutside
      - atomMatrix (partialShellCounterAtom first)
      - atomMatrix (partialShellCounterAtom second)).det < 0 := by
  have hs2 := partialShellCounter_sq2
  have hs3 := partialShellCounter_sq3
  have hs6 := partialShellCounter_sq6
  have h23 := partialShellCounter_sqrt2_mul_sqrt3
  have h62 := partialShellCounter_sqrt6_mul_sqrt2
  have h63 := partialShellCounter_sqrt6_mul_sqrt3
  fin_cases first <;> fin_cases second
  all_goals norm_num at hne
  all_goals try { exfalso; apply hfixed; decide }
  all_goals simp only [partialShellWeakOutside, partialShellCounterAtom,
    atomMatrix, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.det_fin_three,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals ring_nf at *
  all_goals nlinarith [partialShellCounter_sq2, partialShellCounter_sq3,
    partialShellCounter_sq6, partialShellCounter_sqrt2_mul_sqrt3,
    partialShellCounter_sqrt6_mul_sqrt2,
    partialShellCounter_sqrt6_mul_sqrt3]

theorem partialShellWeak_otherExchange_not_posDef
    (first second : Fin 4) (hne : first ≠ second)
    (hfixed : ({first, second} : Finset (Fin 4)) ≠ {2, 3}) :
    ¬ ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellWeakOutside
      - atomMatrix (partialShellCounterAtom first)
      - atomMatrix (partialShellCounterAtom second)).PosDef := by
  intro hpos
  nlinarith [hpos.det_pos,
    partialShellWeak_otherExchange_det_neg first second hne hfixed]

theorem partialShellWeakOutside_not_parallel (index : Fin 4) (ratio : ℝ) :
    partialShellWeakOutside ≠ ratio • partialShellCounterAtom index := by
  intro hparallel
  have hzero := congrFun hparallel 0
  have hone := congrFun hparallel 1
  have htwo := congrFun hparallel 2
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  clear hparallel
  fin_cases index
  all_goals norm_num [partialShellWeakOutside, partialShellCounterAtom,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons] at hzero
  all_goals norm_num [partialShellWeakOutside, partialShellCounterAtom,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons] at hone
  all_goals norm_num [partialShellWeakOutside, partialShellCounterAtom,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons] at htwo

/-- **EXACT COUNTERPACKAGE WITH ONE PRESCRIBED WEAK EXCHANGE.** -/
theorem partialShell_oneWeakExchange_selector_counterexample :
    ((∑ index, atomMatrix (partialShellCounterAtom index)) - 1).PosDef
      ∧ partialShellWeakOutside ⬝ᵥ partialShellWeakOutside = 7
      ∧ (∀ (index : Fin 4) (ratio : ℝ),
          partialShellWeakOutside ≠ ratio • partialShellCounterAtom index)
      ∧ ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellWeakOutside
          - atomMatrix (partialShellCounterAtom 2)
          - atomMatrix (partialShellCounterAtom 3)).PosSemidef
      ∧ ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellWeakOutside
          - atomMatrix (partialShellCounterAtom 2)
          - atomMatrix (partialShellCounterAtom 3)).det = 0
      ∧ ∀ first second : Fin 4, first ≠ second →
        ({first, second} : Finset (Fin 4)) ≠ {2, 3} →
          ¬ ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix partialShellWeakOutside
            - atomMatrix (partialShellCounterAtom first)
            - atomMatrix (partialShellCounterAtom second)).PosDef := by
  exact ⟨partialShellCounter_totalGap_posDef, partialShellWeakOutside_heavy,
    partialShellWeakOutside_not_parallel, partialShellWeak_fixedExchange_posSemidef,
    partialShellWeak_fixedExchange_det_zero,
    partialShellWeak_otherExchange_not_posDef⟩

/-! ## The mirror completion forces zero weights -/

noncomputable def partialShellWeakOutsideMirror : Fin 3 → ℝ :=
  ![-(Real.sqrt 3 / 2), 1 / 2, Real.sqrt 6]

noncomputable def partialShellWeakSixAtom : Fin 6 → Fin 3 → ℝ :=
  ![partialShellCounterAtom 0, partialShellCounterAtom 1,
    partialShellCounterAtom 2, partialShellCounterAtom 3,
    partialShellWeakOutside, partialShellWeakOutsideMirror]

@[simp] theorem partialShellWeakSixAtom_zero :
    partialShellWeakSixAtom 0 = partialShellCounterAtom 0 := rfl

@[simp] theorem partialShellWeakSixAtom_one :
    partialShellWeakSixAtom 1 = partialShellCounterAtom 1 := rfl

@[simp] theorem partialShellWeakSixAtom_two :
    partialShellWeakSixAtom 2 = partialShellCounterAtom 2 := rfl

@[simp] theorem partialShellWeakSixAtom_three :
    partialShellWeakSixAtom 3 = partialShellCounterAtom 3 := rfl

@[simp] theorem partialShellWeakSixAtom_four :
    partialShellWeakSixAtom 4 = partialShellWeakOutside := rfl

@[simp] theorem partialShellWeakSixAtom_five :
    partialShellWeakSixAtom 5 = partialShellWeakOutsideMirror := rfl

/-- **THE MIRRORED TWO-OUTSIDE PACKAGE HAS ONLY A ZERO-WEIGHT PARSEVAL
SOLUTION.**  This is the exact reason the free one-outside counterexample does
not extend to a weighted design with positive weights. -/
theorem partialShellWeakMirror_weight_rigidity
    (weight : Fin 6 → ℝ)
    (hweightSum : ∑ label, weight label = 1)
    (hmoment : ∑ label, weight label • atomMatrix (partialShellWeakSixAtom label)
      = (∑ index, atomMatrix (partialShellCounterAtom index)) - 1) :
    weight 0 = 0 ∧ weight 1 = 0 ∧ weight 2 = 1 / 2
      ∧ weight 3 = 0 ∧ weight 4 = 1 / 4 ∧ weight 5 = 1 / 4 := by
  have hentry (i j : Fin 3) :
      (∑ label, weight label • atomMatrix (partialShellWeakSixAtom label)) i j
        = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 3] i j := by
    rw [hmoment, partialShellCounter_totalGap_eq]
  have h00 := hentry 0 0
  have h11 := hentry 1 1
  have h22 := hentry 2 2
  have h01 := hentry 0 1
  have h02 := hentry 0 2
  have hs2 := partialShellCounter_sq2
  have hs3 := partialShellCounter_sq3
  have hs6 := partialShellCounter_sq6
  simp only [Matrix.sum_apply, Fin.sum_univ_six, Matrix.smul_apply,
    partialShellWeakSixAtom_zero, partialShellWeakSixAtom_one,
    partialShellWeakSixAtom_two, partialShellWeakSixAtom_three,
    partialShellWeakSixAtom_four, partialShellWeakSixAtom_five,
    partialShellWeakOutside,
    partialShellWeakOutsideMirror, partialShellCounterAtom,
    atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Fin.reduceEq, ite_false] at h00 h11 h22 h01 h02
  norm_num at h00 h11 h22 h01 h02
  rw [Fin.sum_univ_six] at hweightSum
  have hsqrt3Pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt6Pos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hthreeQuarter : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
    nlinarith [hs3]
  rw [hthreeQuarter] at h00 h11
  have h45prod : (Real.sqrt 3 / 2 * Real.sqrt 6) * (weight 4 - weight 5) = 0 := by
    calc
      (Real.sqrt 3 / 2 * Real.sqrt 6) * (weight 4 - weight 5) =
          weight 4 * (Real.sqrt 3 / 2 * Real.sqrt 6)
            - weight 5 * (Real.sqrt 3 / 2 * Real.sqrt 6) := by ring
      _ = 0 := by linarith [h02]
  have h45 : weight 4 = weight 5 := by
    have hcoefficient : Real.sqrt 3 / 2 * Real.sqrt 6 ≠ 0 :=
      ne_of_gt (mul_pos (div_pos hsqrt3Pos (by norm_num)) hsqrt6Pos)
    have hz := (mul_eq_zero.mp h45prod).resolve_left hcoefficient
    linarith
  have h01prod : (Real.sqrt 3 / 4)
      * (-weight 1 + weight 2 - weight 4 - weight 5) = 0 := by
    calc
      (Real.sqrt 3 / 4) * (-weight 1 + weight 2 - weight 4 - weight 5) =
          -(weight 1 * (1 / 2 * (Real.sqrt 3 / 2)))
            + weight 2 * (1 / 2 * (Real.sqrt 3 / 2))
            - weight 4 * (Real.sqrt 3 / 2 * (1 / 2))
            - weight 5 * (Real.sqrt 3 / 2 * (1 / 2)) := by ring
      _ = 0 := h01
  have h01linear : -weight 1 + weight 2 - weight 4 - weight 5 = 0 :=
    (mul_eq_zero.mp h01prod).resolve_left (ne_of_gt (div_pos hsqrt3Pos (by norm_num)))
  constructor
  · nlinarith [h00, h11, h22, hweightSum]
  constructor
  · nlinarith [h00, h11, h22, hweightSum]
  constructor
  · nlinarith [h00, h11, h22, hweightSum]
  constructor
  · nlinarith [h00, h11, h22, hweightSum]
  constructor <;> nlinarith [h00, h11, h22, hweightSum]

theorem partialShellWeakMirror_no_positive_weights
    (weight : Fin 6 → ℝ) (hpositive : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hmoment : ∑ label, weight label • atomMatrix (partialShellWeakSixAtom label)
      = (∑ index, atomMatrix (partialShellCounterAtom index)) - 1) : False := by
  have hzero := (partialShellWeakMirror_weight_rigidity weight hweightSum hmoment).1
  nlinarith [hpositive 0]

end Gtz
