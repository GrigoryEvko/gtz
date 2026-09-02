/-
# A stationary datum with every closed law and a negative value

This module puts an exact witness in the kernel. The witness is a chart point
of size six and rank three with a FULL first-order stationary datum
(`Gtz.IsChartStationaryData`) at a NEGATIVE value. At the witness every closed
law of the campaign holds: the strict floor `0 < t_c + v`, the heavy law
`t_c < P_cc`, the corner slack (`Gtz/Wave/CornerThresholdLaw.lean`), and the
pair averaging bound (`Gtz/Wave/PairAveragingLaw.lean`). But the witness is
NOT a crux: one level block is positive definite, so the chart objective is
strictly above the value.

The consequence is a closed door. No proof of the target can consume only the
first-order datum and the closed local laws. A kill of a crux must consume the
ARGMAX condition, which says that every level block has a nonpositive smallest
eigenvalue.

## The witness

Write `r` for the square root of two and let `S` be the integer matrix

    S = [ 0 -1 -1  2  1  1 ]
        [-1  0 -1  1 -2 -1 ]
        [-1 -1  0 -1 -1  2 ]
        [ 2  1 -1  0 -1  1 ]
        [ 1 -2 -1 -1  0 -1 ]
        [ 1 -1  2  1 -1  0 ]

which is symmetric with `S * S = 8 • 1`. The chart is `P = (1/2) • 1 + (r/8) • S`.
It is idempotent because `1/4 + 8 (r/8)^2 = 1/2`, and its trace is three. The
weights are all `1/6`, and the value is `v = 1/3 - r/4`, which is negative
because `r > 4/3`.

The level block of a triple `T` is `(r/8) • (S[T] + 2 • 1)`. Seven triples carry
an integer null vector of `S[T] + 2 • 1`: the triples `{0,1,2}`, `{0,4,5}`,
`{1,3,5}`, `{2,3,4}` with null vectors of the form `(±1, ±1, ±1)` and the
multiplier `1/8`, and the triples `{0,1,4}`, `{0,3,5}`, `{2,4,5}` with null
vectors of the form `(0, ±1, ±1)` and the multiplier `1/6`. The assembled
multiplier matrix is `(1/6) • 1 - (1/24) • S`, a polynomial in `S`. Its diagonal
is the constant `1/6`, and it commutes with the chart because the chart is also a
polynomial in `S`.

The triple `{0,1,5}` has the level block `(r/8) • M` with
`M = [[2,-1,1],[-1,2,-1],[1,-1,2]]`, whose leading minors are `2`, `3`, `4`. The
block is positive definite, so the value is below the chart objective.

## Provenance

The witness came from a Levenberg-Marquardt solve of the square datum system
at a fixed active set, polished at 256 bits and identified in `Q(√2)`. The
scripts and the logs are in the git-ignored folder `scratchpad/fakecrux/`.
-/
import Gtz.Wave.PairAveragingLaw

namespace Gtz

open Matrix

/-! ### The scalars -/

/-- The square root of two. It is the only irrational scalar of the chart. -/
noncomputable def datumWitnessRoot : ℝ := Real.sqrt 2

theorem datumWitnessRoot_mul_self : datumWitnessRoot * datumWitnessRoot = 2 :=
  Real.mul_self_sqrt (by norm_num)

theorem datumWitnessRoot_cube : datumWitnessRoot * datumWitnessRoot * datumWitnessRoot = 2 * datumWitnessRoot := by
  rw [datumWitnessRoot_mul_self]

theorem four_thirds_lt_datumWitnessRoot : 4 / 3 < datumWitnessRoot := by
  unfold datumWitnessRoot
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem datumWitnessRoot_lt_three_halves : datumWitnessRoot < 3 / 2 := by
  unfold datumWitnessRoot
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The reciprocal of the square root of three. It scales four tight directions. -/
noncomputable def datumInvRootThree : ℝ := 1 / Real.sqrt 3

theorem datumInvRootThree_mul_self : datumInvRootThree * datumInvRootThree = 1 / 3 := by
  unfold datumInvRootThree
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The reciprocal of the square root of two. It scales three tight directions. -/
noncomputable def datumInvRootTwo : ℝ := 1 / Real.sqrt 2

theorem datumInvRootTwo_mul_self : datumInvRootTwo * datumInvRootTwo = 1 / 2 := by
  unfold datumInvRootTwo
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### The sign matrix and the chart -/

/-- The integer sign matrix `S` of the witness. -/
noncomputable def datumWitnessSign : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, -1, -1, 2, 1, 1;
     -1, 0, -1, 1, -2, -1;
     -1, -1, 0, -1, -1, 2;
     2, 1, -1, 0, -1, 1;
     1, -2, -1, -1, 0, -1;
     1, -1, 2, 1, -1, 0]

theorem datumWitnessSign_transpose : datumWitnessSignᵀ = datumWitnessSign := by
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;> rfl

theorem datumWitnessSign_diag (atomIndex : Fin 6) : datumWitnessSign atomIndex atomIndex = 0 := by
  fin_cases atomIndex <;> rfl

/-- The sign matrix squares to eight times the identity. -/
theorem datumWitnessSign_mul_self :
    datumWitnessSign * datumWitnessSign = (8 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  ext rowIndex colIndex
  simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  fin_cases rowIndex <;> fin_cases colIndex <;> simp [datumWitnessSign] <;> norm_num

/-- The chart of the witness, `(1/2) • 1 + (r/8) • S`. -/
noncomputable def datumWitnessChart : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + (datumWitnessRoot / 8) • datumWitnessSign

theorem datumWitnessChart_transpose : datumWitnessChartᵀ = datumWitnessChart := by
  rw [datumWitnessChart, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, datumWitnessSign_transpose]

theorem datumWitnessChart_apply (rowIndex colIndex : Fin 6) :
    datumWitnessChart rowIndex colIndex
      = 1 / 2 * (if rowIndex = colIndex then 1 else 0)
        + datumWitnessRoot / 8 * datumWitnessSign rowIndex colIndex := by
  simp only [datumWitnessChart, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

theorem datumWitnessChart_diag (atomIndex : Fin 6) : datumWitnessChart atomIndex atomIndex = 1 / 2 := by
  rw [datumWitnessChart_apply, datumWitnessSign_diag]
  simp

/-- The chart is idempotent. -/
theorem datumWitnessChart_mul_self : datumWitnessChart * datumWitnessChart = datumWitnessChart := by
  have hsq := datumWitnessRoot_mul_self
  simp only [datumWitnessChart, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, datumWitnessSign_mul_self, smul_smul]
  ext rowIndex colIndex
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> linarith [hsq]

/-- The trace of the chart is three. -/
theorem datumWitnessChart_trace : Matrix.trace datumWitnessChart = 3 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, datumWitnessChart_diag]
  norm_num

/-! ### The chart point, the weights, and the value -/

/-- The weights of the witness, all equal to one sixth. -/
noncomputable def datumWitnessWeight : Fin 6 → ℝ := fun _ => 1 / 6

/-- The value of the witness, `1/3 - r/4`, which is negative. -/
noncomputable def datumWitnessValue : ℝ := 1 / 3 - datumWitnessRoot / 4

theorem datumWitnessValue_neg : datumWitnessValue < 0 := by
  unfold datumWitnessValue
  linarith [four_thirds_lt_datumWitnessRoot]

theorem datumWitnessWeight_sum_one : ∑ atomIndex : Fin 6, datumWitnessWeight atomIndex = 1 := by
  simp only [datumWitnessWeight, Fin.sum_univ_six]
  norm_num

/-- The witness as a chart point of size six and rank three. -/
noncomputable def datumWitnessPoint : ChartPoint 6 3 where
  chart := datumWitnessChart
  weight := datumWitnessWeight
  isSymmetric := datumWitnessChart_transpose
  isIdempotent := datumWitnessChart_mul_self
  hasTraceRank := by rw [datumWitnessChart_trace]; norm_num
  weight_nonneg := fun _ => by norm_num [datumWitnessWeight]
  weight_sum_one := datumWitnessWeight_sum_one

@[simp] theorem datumWitnessPoint_chart : datumWitnessPoint.chart = datumWitnessChart := rfl

@[simp] theorem datumWitnessPoint_weight : datumWitnessPoint.weight = datumWitnessWeight := rfl

/-! ### The active family -/

/-- The seven active triples. -/
def datumWitnessSubset : Fin 7 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {0, 1, 4}, {0, 3, 5}, {2, 4, 5}]

/-- The seven multipliers, four of `1/8` and three of `1/6`. -/
noncomputable def datumWitnessMultiplier : Fin 7 → ℝ :=
  ![1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 6, 1 / 6, 1 / 6]

/-- The integer parts of the seven tight directions. Each is a null vector of
`S[T] + 2 • 1` on its triple, padded by zeros. -/
noncomputable def datumWitnessDirCore : Fin 7 → Fin 6 → ℝ :=
  ![![1, 1, 1, 0, 0, 0], ![1, 0, 0, 0, -1, -1], ![0, 1, 0, -1, 0, 1], ![0, 0, 1, 1, 1, 0],
    ![0, 1, 0, 0, 1, 0], ![1, 0, 0, -1, 0, 0], ![0, 0, 1, 0, 0, -1]]

/-- The scale of each tight direction, which makes it a unit vector. -/
noncomputable def datumWitnessScale : Fin 7 → ℝ :=
  ![datumInvRootThree, datumInvRootThree, datumInvRootThree, datumInvRootThree, datumInvRootTwo, datumInvRootTwo, datumInvRootTwo]

/-- The seven unit tight directions. -/
noncomputable def datumWitnessDir (activeLabel : Fin 7) (atomIndex : Fin 6) : ℝ :=
  datumWitnessScale activeLabel * datumWitnessDirCore activeLabel atomIndex

theorem datumWitnessMultiplier_sum_one :
    ∑ activeLabel : Fin 7, datumWitnessMultiplier activeLabel = 1 := by
  simp [datumWitnessMultiplier, Fin.sum_univ_seven]
  norm_num

theorem datumWitnessSubset_card (activeLabel : Fin 7) : (datumWitnessSubset activeLabel).card = 3 := by
  fin_cases activeLabel <;> decide

theorem datumWitnessDir_unit (activeLabel : Fin 7) :
    datumWitnessDir activeLabel ⬝ᵥ datumWitnessDir activeLabel = 1 := by
  have h3 := datumInvRootThree_mul_self
  have h2 := datumInvRootTwo_mul_self
  fin_cases activeLabel <;>
    simp [dotProduct, Fin.sum_univ_six, datumWitnessDir, datumWitnessScale, datumWitnessDirCore] <;>
    nlinarith [h3, h2]

theorem datumWitnessDir_support (activeLabel : Fin 7) (atomIndex : Fin 6)
    (hout : atomIndex ∉ datumWitnessSubset activeLabel) : datumWitnessDir activeLabel atomIndex = 0 := by
  fin_cases activeLabel <;> fin_cases atomIndex <;>
    simp +decide at hout <;>
    simp [datumWitnessDir, datumWitnessScale, datumWitnessDirCore]

/-- Tightness: on its own triple, each direction is an eigenvector of the stationary gap
with eigenvalue the value. -/
theorem datumWitnessDir_isTight (activeLabel : Fin 7) (atomIndex : Fin 6)
    (hmem : atomIndex ∈ datumWitnessSubset activeLabel) :
    (chartStationaryGap datumWitnessChart datumWitnessWeight *ᵥ datumWitnessDir activeLabel) atomIndex
      = datumWitnessValue * datumWitnessDir activeLabel atomIndex := by
  fin_cases activeLabel <;> fin_cases atomIndex <;>
    simp +decide at hmem <;>
    simp [chartStationaryGap, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.sub_apply,
      Matrix.diagonal_apply, datumWitnessChart_apply, datumWitnessWeight, datumWitnessValue, datumWitnessDir,
      datumWitnessScale, datumWitnessDirCore, datumWitnessSign] <;>
    ring

/-! ### The assembled multiplier matrix -/

/-- The assembly is the polynomial `(1/6) • 1 - (1/24) • S` in the sign matrix. -/
theorem datumWitnessAssembly_eq :
    chartMultiplierAssembly Finset.univ datumWitnessMultiplier datumWitnessDir
      = (1 / 6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - (1 / 24 : ℝ) • datumWitnessSign := by
  have h3 := datumInvRootThree_mul_self
  have h2 := datumInvRootTwo_mul_self
  ext rowIndex colIndex
  simp only [chartMultiplierAssembly_apply, Fin.sum_univ_seven, datumWitnessDir, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [datumWitnessMultiplier, datumWitnessScale, datumWitnessDirCore, datumWitnessSign] <;>
    nlinarith [h3, h2]

theorem datumWitnessAssembly_diagonal (atomIndex : Fin 6) :
    chartMultiplierAssembly Finset.univ datumWitnessMultiplier datumWitnessDir atomIndex atomIndex
      = ((6 : ℕ) : ℝ)⁻¹ := by
  rw [datumWitnessAssembly_eq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    datumWitnessSign_diag]
  norm_num

/-- The assembly commutes with the chart: the two are polynomials in the sign matrix. -/
theorem datumWitnessChart_commute_assembly :
    datumWitnessChart * chartMultiplierAssembly Finset.univ datumWitnessMultiplier datumWitnessDir
      = chartMultiplierAssembly Finset.univ datumWitnessMultiplier datumWitnessDir * datumWitnessChart := by
  rw [datumWitnessAssembly_eq, datumWitnessChart]
  have hleft : Commute ((1 / 2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ))
      ((1 / 6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - (1 / 24 : ℝ) • datumWitnessSign) :=
    ((Commute.one_left _).smul_left _).sub_right ((Commute.one_left _).smul_left _)
  have hright : Commute ((datumWitnessRoot / 8) • datumWitnessSign)
      ((1 / 6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - (1 / 24 : ℝ) • datumWitnessSign) :=
    ((Commute.one_right _).smul_right _).sub_right
      (((Commute.refl datumWitnessSign).smul_left _).smul_right _)
  exact hleft.add_left hright

/-- **The full first-order datum at the witness.** -/
theorem datumWitness_isChartStationaryData :
    IsChartStationaryData 3 datumWitnessChart datumWitnessWeight datumWitnessValue Finset.univ datumWitnessSubset
      datumWitnessMultiplier datumWitnessDir where
  isSymmetric := datumWitnessChart_transpose
  isIdempotent := datumWitnessChart_mul_self
  hasTraceRank := by rw [datumWitnessChart_trace]; norm_num
  weight_pos := fun _ => by norm_num [datumWitnessWeight]
  weight_sum_one := datumWitnessWeight_sum_one
  activeWeight_nonneg := fun activeLabel _ => by
    fin_cases activeLabel <;> simp [datumWitnessMultiplier]
  activeWeight_sum_one := datumWitnessMultiplier_sum_one
  activeSubset_card := fun activeLabel _ => datumWitnessSubset_card activeLabel
  tightDir_unit := fun activeLabel _ => datumWitnessDir_unit activeLabel
  tightDir_support := fun activeLabel _ atomIndex hout => datumWitnessDir_support activeLabel atomIndex hout
  tightDir_isTight := fun activeLabel _ atomIndex hmem => datumWitnessDir_isTight activeLabel atomIndex hmem
  assembly_diagonal := datumWitnessAssembly_diagonal
  assembly_commutes := datumWitnessChart_commute_assembly

/-! ### The closed laws at the witness -/

/-- The strict floor holds. -/
theorem datumWitness_floor (atomIndex : Fin 6) : 0 < datumWitnessWeight atomIndex + datumWitnessValue := by
  simp only [datumWitnessWeight, datumWitnessValue]
  linarith [datumWitnessRoot_lt_three_halves]

/-- The heavy law holds. -/
theorem datumWitness_heavy (atomIndex : Fin 6) :
    datumWitnessWeight atomIndex < datumWitnessChart atomIndex atomIndex := by
  rw [datumWitnessChart_diag]
  norm_num [datumWitnessWeight]

/-- The corner slack of `Gtz.SixThreeCrux.corner_slack_nonneg` holds, with the
slack `(r - 1) / 8`. -/
theorem datumWitness_corner_slack (atomIndex : Fin 6) :
    (datumWitnessChart atomIndex atomIndex - datumWitnessWeight atomIndex - datumWitnessValue)
        * (datumWitnessWeight atomIndex - 5 * datumWitnessValue)
      ≤ 2 * (datumWitnessWeight atomIndex + datumWitnessValue)
        * (1 - datumWitnessChart atomIndex atomIndex) := by
  rw [datumWitnessChart_diag]
  simp only [datumWitnessWeight, datumWitnessValue]
  nlinarith [datumWitnessRoot_mul_self, four_thirds_lt_datumWitnessRoot]

/-- The pair averaging bound of `Gtz.SixThreeCrux.outsideMinorSum_nonpos` holds at
every pair, with the outside sum `-r/64` at a pair of sign one and `-r/16` at a pair
of sign two. -/
theorem datumWitness_outsideMinorSum_nonpos {left right : Fin 6} (hne : left ≠ right) :
    outsideMinorSum datumWitnessPoint datumWitnessValue left right ≤ 0 := by
  have hsq := datumWitnessRoot_mul_self
  have hcube := datumWitnessRoot_cube
  have hgt := four_thirds_lt_datumWitnessRoot
  rw [outsideMinorSum_eq datumWitnessPoint datumWitnessValue hne]
  simp only [levelPairMinor, levelDiag, datumWitnessPoint_chart, datumWitnessPoint_weight,
    datumWitnessChart_apply, datumWitnessWeight, datumWitnessValue]
  fin_cases left <;> fin_cases right <;> simp [datumWitnessSign] at hne ⊢ <;>
    nlinarith [hsq, hcube, hgt]

/-! ### The witness is not a crux -/

theorem datumWitness_levelDiag_zero_pos : 0 < levelDiag datumWitnessPoint datumWitnessValue 0 := by
  simp only [levelDiag, datumWitnessPoint_chart, datumWitnessPoint_weight, datumWitnessChart_diag,
    datumWitnessWeight, datumWitnessValue]
  linarith [four_thirds_lt_datumWitnessRoot]

theorem datumWitness_levelPairMinor_zero_one_pos :
    0 < levelPairMinor datumWitnessPoint datumWitnessValue 0 1 := by
  have hsq := datumWitnessRoot_mul_self
  simp only [levelPairMinor, levelDiag, datumWitnessPoint_chart, datumWitnessPoint_weight,
    datumWitnessChart_apply, datumWitnessWeight, datumWitnessValue]
  simp [datumWitnessSign]
  nlinarith [hsq]

theorem datumWitness_levelTripleMinor_pos :
    0 < levelTripleMinor datumWitnessPoint datumWitnessValue 0 1 5 := by
  have hsq := datumWitnessRoot_mul_self
  have hcube := datumWitnessRoot_cube
  have hgt := four_thirds_lt_datumWitnessRoot
  simp only [levelTripleMinor, levelDiag, datumWitnessPoint_chart, datumWitnessPoint_weight,
    datumWitnessChart_apply, datumWitnessWeight, datumWitnessValue]
  simp [datumWitnessSign]
  nlinarith [hsq, hcube, hgt]

/-- The level block of the triple `{0, 1, 5}` is positive definite, so the value is
strictly below the chart objective. The witness is not a crux. -/
theorem datumWitnessValue_lt_chartObjective : datumWitnessValue < chartObjective datumWitnessPoint := by
  have hpd := posDef_levelBlock_of_levelTripleMinor_pos datumWitnessPoint datumWitnessValue
    (left := 0) (right := 1) (outside := 5) (by decide) (by decide) (by decide)
    datumWitness_levelDiag_zero_pos datumWitness_levelPairMinor_zero_one_pos datumWitness_levelTripleMinor_pos
  exact value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective datumWitnessPoint
    (pick := ![0, 1, 5]) (by decide) hpd

/-! ### The closed door -/

/-- **The first-order datum and the closed laws do not exclude a negative value.**
There is a chart point with a full stationary datum at a negative value, at which
the strict floor, the heavy law, the corner slack, and the pair averaging bound all
hold, and whose chart objective is strictly above the value. A kill of a crux must
consume the argmax condition. -/
theorem datum_and_closed_laws_do_not_exclude_negative_value :
    ∃ (point : ChartPoint 6 3) (value : ℝ) (activeSubset : Fin 7 → Finset (Fin 6))
      (activeWeight : Fin 7 → ℝ) (tightDir : Fin 7 → Fin 6 → ℝ),
      IsChartStationaryData 3 point.chart point.weight value Finset.univ activeSubset
          activeWeight tightDir
        ∧ value < 0
        ∧ (∀ atomIndex, 0 < point.weight atomIndex + value)
        ∧ (∀ atomIndex, point.weight atomIndex < point.chart atomIndex atomIndex)
        ∧ (∀ atomIndex,
            (point.chart atomIndex atomIndex - point.weight atomIndex - value)
                * (point.weight atomIndex - 5 * value)
              ≤ 2 * (point.weight atomIndex + value) * (1 - point.chart atomIndex atomIndex))
        ∧ (∀ left right, left ≠ right → outsideMinorSum point value left right ≤ 0)
        ∧ value < chartObjective point :=
  ⟨datumWitnessPoint, datumWitnessValue, datumWitnessSubset, datumWitnessMultiplier, datumWitnessDir,
    datumWitness_isChartStationaryData, datumWitnessValue_neg, datumWitness_floor, datumWitness_heavy,
    datumWitness_corner_slack, fun _ _ hne => datumWitness_outsideMinorSum_nonpos hne,
    datumWitnessValue_lt_chartObjective⟩

end Gtz
