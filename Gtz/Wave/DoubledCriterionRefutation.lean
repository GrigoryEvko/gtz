/-
# A kernel witness (part one): the rational design behind the refutation
-/
import Gtz.Wave.FourSetCoweightCap
import Gtz.Wave.PrimitiveTiePackage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace Gtz

open Matrix Finset

/-- The integer frame of the witness. -/
def refutingNum : Fin 6 → Fin 3 → ℤ :=
  ![![2842242802055, 4155839316032, -2869135385587328],
    ![3796630293393344, 1568493063694727, -2334156735012224],
    ![-1047745547235712, 1747352252865920, -4104436855344761],
    ![-3481344410229376, -2816621523326656, -2153894880564608],
    ![2064557048497088, -3353446082199616, -690574522112000],
    ![-2068016179601152, 3388014305414528, 726802773782272]]

/-- The common denominator of the witness frame. -/
def refutingScale : ℤ := 6014235281649273

/-- The rational weights of the witness. -/
noncomputable def refutingWeight : Fin 6 → ℝ :=
  ![1/120, 1/120, 1/8, 11/60, 1/3, 41/120]

theorem refutingWeight_pos (label : Fin 6) : 0 < refutingWeight label := by
  fin_cases label <;> simp [refutingWeight] <;> norm_num

theorem refutingWeight_sum : ∑ label, refutingWeight label = 1 := by
  simp [Fin.sum_univ_six, refutingWeight]
  norm_num

theorem refutingNum_col_dot (i j : Fin 3) :
    (∑ label, refutingNum label i * refutingNum label j)
      = if i = j then refutingScale ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_six, refutingNum, refutingScale]

/-- The atoms of the witness: the integer rows, scaled by the frame denominator and by the
square root of the weight. -/
noncomputable def refutingAtom (label : Fin 6) : Fin 3 → ℝ :=
  fun coord => (refutingNum label coord : ℝ)
    / ((refutingScale : ℝ) * Real.sqrt (refutingWeight label))

/-- **THE RANK-ONE ATOM IS RATIONAL.**  The square root cancels against itself. -/
theorem atomMatrix_refutingAtom (label : Fin 6) (rowCoord colCoord : Fin 3) :
    atomMatrix (refutingAtom label) rowCoord colCoord
      = (refutingNum label rowCoord : ℝ) * (refutingNum label colCoord : ℝ)
        / ((refutingScale : ℝ) ^ 2 * refutingWeight label) := by
  have hw := refutingWeight_pos label
  have hsq : Real.sqrt (refutingWeight label) ^ 2 = refutingWeight label :=
    Real.sq_sqrt hw.le
  have hentry : atomMatrix (refutingAtom label) rowCoord colCoord
      = refutingAtom label rowCoord * refutingAtom label colCoord := rfl
  rw [hentry, refutingAtom, refutingAtom, div_mul_div_comm,
    show ((refutingScale : ℝ) * Real.sqrt (refutingWeight label))
        * ((refutingScale : ℝ) * Real.sqrt (refutingWeight label))
      = (refutingScale : ℝ) ^ 2 * Real.sqrt (refutingWeight label) ^ 2 by ring, hsq]

/-- **PARSEVAL.**  The weight cancels against its own reciprocal and the integer identity
closes the sum. -/
theorem refutingParseval :
    (∑ label, refutingWeight label • atomMatrix (refutingAtom label))
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext rowCoord colCoord
  have hscale : ((refutingScale : ℝ)) ^ 2 ≠ 0 := by
    simp [refutingScale]
  have hterm : ∀ label : Fin 6,
      (refutingWeight label • atomMatrix (refutingAtom label)) rowCoord colCoord
        = (refutingNum label rowCoord : ℝ) * (refutingNum label colCoord : ℝ)
            / (refutingScale : ℝ) ^ 2 := by
    intro label
    have hw := refutingWeight_pos label
    rw [Matrix.smul_apply, atomMatrix_refutingAtom, smul_eq_mul]
    field_simp
  rw [Matrix.sum_apply]
  rw [Finset.sum_congr rfl fun label (_ : label ∈ Finset.univ) => hterm label, ← Finset.sum_div]
  have hcast : (∑ label, (refutingNum label rowCoord : ℝ) * (refutingNum label colCoord : ℝ))
      = ((∑ label, refutingNum label rowCoord * refutingNum label colCoord : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, refutingNum_col_dot]
  by_cases hcoord : rowCoord = colCoord
  · have hne : ((refutingScale : ℝ)) ≠ 0 := by simp [refutingScale]
    rw [if_pos hcoord, hcoord, Matrix.one_apply_eq]
    push_cast
    field_simp
  · rw [if_neg hcoord, Matrix.one_apply_ne hcoord]
    push_cast
    simp

/-- **THE WITNESS DESIGN.** -/
noncomputable def refutingDesign : WeightedDesign 6 3 where
  atom := refutingAtom
  weight := refutingWeight
  weight_pos := refutingWeight_pos
  weight_sum_one := refutingWeight_sum
  isParseval := refutingParseval

@[simp] theorem refutingDesign_atom (label : Fin 6) :
    refutingDesign.atom label = refutingAtom label := rfl

@[simp] theorem refutingDesign_weight (label : Fin 6) :
    refutingDesign.weight label = refutingWeight label := rfl

/-! ## Part 2 — the leverages, the co-leverage data, and all-heaviness

Every scalar of the design is rational: the square root cancels in the leverage exactly as
it does in the rank-one atom. -/

/-- **THE LEVERAGE IS RATIONAL.** -/
theorem leverageOf_refutingAtom (label : Fin 6) :
    leverageOf (refutingAtom label)
      = (∑ coord, ((refutingNum label coord : ℝ)) ^ 2)
        / ((refutingScale : ℝ) ^ 2 * refutingWeight label) := by
  have hw := refutingWeight_pos label
  have hsq : Real.sqrt (refutingWeight label) ^ 2 = refutingWeight label :=
    Real.sq_sqrt hw.le
  rw [leverageOf, Finset.sum_div]
  refine Finset.sum_congr rfl fun coord _ => ?_
  rw [refutingAtom, div_pow, mul_pow, hsq]

/-- **THE SHARE IS WEIGHT-FREE.**  `t_c · l_c = |Num_c|² / Scale²`. -/
theorem weight_mul_leverageOf_refutingAtom (label : Fin 6) :
    refutingWeight label * leverageOf (refutingAtom label)
      = (∑ coord, ((refutingNum label coord : ℝ)) ^ 2) / (refutingScale : ℝ) ^ 2 := by
  have hw := refutingWeight_pos label
  have hscale : ((refutingScale : ℝ)) ^ 2 ≠ 0 := by simp [refutingScale]
  rw [leverageOf_refutingAtom]
  field_simp

/-- **THE WITNESS IS ALL-HEAVY.**  Six rational inequalities in the integer frame. -/
theorem allHeavy_refutingDesign : AllHeavy refutingDesign := by
  intro label
  have hw := refutingWeight_pos label
  have hlev := leverageOf_refutingAtom label
  have hden : (0:ℝ) < (refutingScale : ℝ) ^ 2 * refutingWeight label := by
    have : (0:ℝ) < (refutingScale : ℝ) ^ 2 := by simp [refutingScale]
    exact mul_pos this hw
  have hgoal : 1 < leverageOf (refutingAtom label) := by
    rw [hlev, lt_div_iff₀ hden]
    fin_cases label <;>
      simp [Fin.sum_univ_three, refutingNum, refutingScale, refutingWeight] <;> norm_num
  exact hgoal

end Gtz
