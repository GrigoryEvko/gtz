/-
# The icosahedral fake crux: every closed law at a negative level

This module puts the exact record of the closed-law scoreboard into the kernel.
The record is the chart point of the six icosahedral lines with the uniform
weights, at the level `v* = (17 − 3√41)/60 < 0`. At that level the strict floor,
the heavy law, the corner slack law (with equality), the pair averaging bound,
the five-atom frame law of `Gtz/Wave/FiveAtomFrameLaw.lean`, and the planar
frame law of ledger addendum forty-six all hold. But the chart objective is
strictly above the level: the block of a triple with positive cyclic sign is
positive definite. So the closed laws together do not exclude a negative level,
and a kill of a crux must consume more than these laws.

## The witness

Let `S` be the Seidel matrix of the icosahedron, a symmetric matrix with zero
diagonal and entries `±1` with `S * S = 5 • 1`. Write `r` for the square root of
five. The chart is `P = (1/2) • 1 + (r/10) • S`, an idempotent of trace three
whose off-diagonal entries all square to `1/20`. The weights are `1/6`.

Write `w` for the square root of forty-one. The level `v* = (17 − 3w)/60` is the
negative root of `90 v² − 51 v − 2 = 0`, which is the corner slack equality
`(s − t − v)(t − 5v) = 2 (t + v)(1 − s)` at `t = 1/6`, `s = 1/2`. The level
diagonal is `q = 1/3 − v* = (1 + w)/20`, the outside sum of every pair is
`(4 − w)/125 < 0`, and the level triple minor of the triple `{0, 1, 2}` is
`(4 − w + 5 r)/500 > 0`.

## The two frame laws through trace certificates

The five-atom frame law of an atom `d` is transported to the chart: the frame
`F − θ • 1` is positive definite iff `Σ_c ν_c y_c² > θ |y|²` for every nonzero
`y` in the range of `P` (`fiveFrame_not_posDef_of_rangeForm`). The column
`y = P e_d` of the chart is in the range, and at the witness
`Σ_c ν_c y_c² = Σ_c ν_c / 20 ≤ θ / 2` because `1/10 < 1/6 + v*`.

The planar frame law of an atom `c` lives on the plane orthogonal to the row
`v_c`, whose vectors are the `y` in the range of `P` with `y_c = 0`. The
projector on that subspace of `ℝ⁶` is `Q = P − (1/P_cc) (P e_c)(P e_c)ᵀ`
(`planeProjector`), a symmetric idempotent of trace two. The planar frame minus
its level is positive definite on the plane iff the matrix
`Q (diag ν − θ₂ • 1) Q + (1 − Q)` is positive definite on `ℝ⁶`
(`planarRangeGap`). The trace certificate `Q/2` shows that it is not
(`not_posDef_of_trace_certificate`): the trace of `Q` times that matrix is
`Σ_e (ν_e − θ₂) Q_ee = (2/5) Σ_e ν_e − 2 θ₂`, and the padded weights are all
`1/5` at `v*`, so the trace is zero. A nonzero vector of the plane with a
nonpositive form then exists (`exists_planeVector_of_not_posDef`).

## Provenance

Fork C of the session of 2026-09-02 found the record by descent on the level
with all laws as constraints, and re-decided it at 256 bits
(`scratchpad/fakecrux/qscore_exact.log`).
-/
import Gtz.Wave.FiveAtomFrameLaw
import Gtz.Wave.LevelDeterminantSum
import Gtz.Reduction.ChartPointFactorisation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ### The scalars -/

/-- The square root of five. -/
noncomputable def icoRoot : ℝ := Real.sqrt 5

theorem icoRoot_mul_self : icoRoot * icoRoot = 5 :=
  Real.mul_self_sqrt (by norm_num)

theorem icoRoot_cube : icoRoot * icoRoot * icoRoot = 5 * icoRoot := by
  rw [icoRoot_mul_self]

theorem two_lt_icoRoot : 2 < icoRoot := by
  unfold icoRoot
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem icoRoot_lt_three : icoRoot < 3 := by
  unfold icoRoot
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The square root of forty-one. -/
noncomputable def icoRootB : ℝ := Real.sqrt 41

theorem icoRootB_mul_self : icoRootB * icoRootB = 41 :=
  Real.mul_self_sqrt (by norm_num)

theorem icoRootB_cube : icoRootB * icoRootB * icoRootB = 41 * icoRootB := by
  rw [icoRootB_mul_self]

theorem six_lt_icoRootB : 6 < icoRootB := by
  unfold icoRootB
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem icoRootB_lt_seven : icoRootB < 7 := by
  unfold icoRootB
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ### The Seidel matrix and the chart -/

/-- The Seidel matrix of the six icosahedral lines. -/
noncomputable def icoSeidel : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 1, 1, 1, 1;
     1, 0, 1, -1, -1, 1;
     1, 1, 0, 1, -1, -1;
     1, -1, 1, 0, 1, -1;
     1, -1, -1, 1, 0, 1;
     1, 1, -1, -1, 1, 0]

theorem icoSeidel_transpose : icoSeidelᵀ = icoSeidel := by
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;> rfl

theorem icoSeidel_diag (atomIndex : Fin 6) : icoSeidel atomIndex atomIndex = 0 := by
  fin_cases atomIndex <;> rfl

theorem icoSeidel_sq_eq_one {rowIndex colIndex : Fin 6} (hne : rowIndex ≠ colIndex) :
    icoSeidel rowIndex colIndex ^ 2 = 1 := by
  fin_cases rowIndex <;> fin_cases colIndex <;> simp [icoSeidel] at hne ⊢

/-- The Seidel matrix squares to five times the identity. -/
theorem icoSeidel_mul_self : icoSeidel * icoSeidel = (5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  ext rowIndex colIndex
  simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  fin_cases rowIndex <;> fin_cases colIndex <;> simp [icoSeidel] <;> norm_num

/-- The chart of the witness, `(1/2) • 1 + (r/10) • S`. -/
noncomputable def icoChart : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + (icoRoot / 10) • icoSeidel

theorem icoChart_transpose : icoChartᵀ = icoChart := by
  rw [icoChart, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, icoSeidel_transpose]

theorem icoChart_apply (rowIndex colIndex : Fin 6) :
    icoChart rowIndex colIndex
      = 1 / 2 * (if rowIndex = colIndex then 1 else 0)
        + icoRoot / 10 * icoSeidel rowIndex colIndex := by
  simp only [icoChart, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

theorem icoChart_diag (atomIndex : Fin 6) : icoChart atomIndex atomIndex = 1 / 2 := by
  rw [icoChart_apply, icoSeidel_diag]
  simp

theorem icoChart_comm (rowIndex colIndex : Fin 6) :
    icoChart colIndex rowIndex = icoChart rowIndex colIndex := by
  have h := congrFun (congrFun icoChart_transpose rowIndex) colIndex
  rw [Matrix.transpose_apply] at h
  exact h

/-- Every off-diagonal entry of the chart squares to `1/20`. -/
theorem icoChart_sq_eq {rowIndex colIndex : Fin 6} (hne : rowIndex ≠ colIndex) :
    icoChart rowIndex colIndex ^ 2 = 1 / 20 := by
  rw [icoChart_apply]
  simp only [hne, ↓reduceIte, mul_zero, zero_add]
  rw [mul_pow, icoSeidel_sq_eq_one hne, mul_one, div_pow, sq, icoRoot_mul_self]
  norm_num

/-- The chart is idempotent. -/
theorem icoChart_mul_self : icoChart * icoChart = icoChart := by
  have hsq := icoRoot_mul_self
  simp only [icoChart, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, icoSeidel_mul_self, smul_smul]
  ext rowIndex colIndex
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> nlinarith [hsq]

/-- The trace of the chart is three. -/
theorem icoChart_trace : Matrix.trace icoChart = 3 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_six, icoChart_diag]
  norm_num

/-! ### The chart point, the weights, and the level -/

/-- The uniform weights. -/
noncomputable def icoWeight : Fin 6 → ℝ := fun _ => 1 / 6

/-- The level `(17 − 3 w)/60`, the negative root of the corner slack equality. -/
noncomputable def icoValue : ℝ := (17 - 3 * icoRootB) / 60

theorem icoValue_neg : icoValue < 0 := by
  unfold icoValue
  linarith [six_lt_icoRootB]

theorem neg_fifteenth_lt_icoValue : -(1 / 15) < icoValue := by
  unfold icoValue
  linarith [icoRootB_lt_seven]

/-- The level is a root of `90 v² − 51 v − 2`. -/
theorem icoValue_quadratic : 90 * icoValue ^ 2 - 51 * icoValue - 2 = 0 := by
  unfold icoValue
  linear_combination (9 / 40 : ℝ) * icoRootB_mul_self

theorem third_sub_icoValue : 1 / 3 - icoValue = (1 + icoRootB) / 20 := by
  unfold icoValue
  ring

theorem icoWeight_sum_one : ∑ atomIndex : Fin 6, icoWeight atomIndex = 1 := by
  simp only [icoWeight, Fin.sum_univ_six]
  norm_num

/-- The icosahedral chart point of size six and rank three. -/
noncomputable def icoPoint : ChartPoint 6 3 where
  chart := icoChart
  weight := icoWeight
  isSymmetric := icoChart_transpose
  isIdempotent := icoChart_mul_self
  hasTraceRank := by rw [icoChart_trace]; norm_num
  weight_nonneg := fun _ => by norm_num [icoWeight]
  weight_sum_one := icoWeight_sum_one

@[simp] theorem icoPoint_chart : icoPoint.chart = icoChart := rfl

@[simp] theorem icoPoint_weight : icoPoint.weight = icoWeight := rfl

theorem icoPoint_weight_pos (atomIndex : Fin 6) : 0 < icoPoint.weight atomIndex := by
  norm_num [icoWeight]

/-- The chart point has a design (`chartPointHasDesign`). -/
theorem ico_exists_design : ∃ design : WeightedDesign 6 3, chartPointOfDesign design = icoPoint :=
  chartPointHasDesign 6 3 icoPoint icoPoint_weight_pos

/-! ### The closed laws at the level -/

/-- The strict floor holds. -/
theorem ico_floor (atomIndex : Fin 6) : 0 < icoWeight atomIndex + icoValue := by
  simp only [icoWeight]
  linarith [neg_fifteenth_lt_icoValue]

/-- The heavy law holds. -/
theorem ico_heavy (atomIndex : Fin 6) : icoWeight atomIndex < icoChart atomIndex atomIndex := by
  rw [icoChart_diag]
  norm_num [icoWeight]

/-- The corner slack law holds with equality at every atom. -/
theorem ico_corner_slack (atomIndex : Fin 6) :
    (icoChart atomIndex atomIndex - icoWeight atomIndex - icoValue)
        * (icoWeight atomIndex - 5 * icoValue)
      ≤ 2 * (icoWeight atomIndex + icoValue) * (1 - icoChart atomIndex atomIndex) := by
  rw [icoChart_diag]
  simp only [icoWeight]
  nlinarith [icoValue_quadratic]

/-- The outside sum of every pair is `(4 − w)/125`. -/
theorem ico_outsideMinorSum_eq {left right : Fin 6} (hne : left ≠ right) :
    outsideMinorSum icoPoint icoValue left right = (4 - icoRootB) / 125 := by
  rw [outsideMinorSum_eq icoPoint icoValue hne]
  simp only [levelPairMinor, levelDiag, icoPoint_chart, icoPoint_weight, icoChart_diag,
    icoChart_sq_eq hne, icoWeight]
  unfold icoValue
  linear_combination ((icoRootB + 3) / 2000 : ℝ) * icoRootB_mul_self

/-- The pair averaging bound holds at every pair. -/
theorem ico_outsideMinorSum_nonpos {left right : Fin 6} (hne : left ≠ right) :
    outsideMinorSum icoPoint icoValue left right ≤ 0 := by
  rw [ico_outsideMinorSum_eq hne]
  linarith [six_lt_icoRootB]

/-! ### The trace certificate -/

/-- **A trace certificate forbids positive definiteness.** If `B` is nonzero and the trace
of `Bᵀ B M` is nonpositive, then `M` is not positive definite, because that trace is the
sum of the quadratic forms of `M` at the rows of `B`. -/
theorem not_posDef_of_trace_certificate {n : Type*} [Fintype n] [DecidableEq n]
    (M B : Matrix n n ℝ) (hB : B ≠ 0) (htrace : (Bᵀ * B * M).trace ≤ 0) : ¬ M.PosDef := by
  intro hM
  have hrows : (Bᵀ * B * M).trace = ∑ rowIndex, B rowIndex ⬝ᵥ (M *ᵥ B rowIndex) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun rowIndex _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun first _ => Finset.sum_congr rfl fun second _ => ?_
    ring
  obtain ⟨rowIndex, hrow⟩ : ∃ rowIndex, B rowIndex ≠ 0 := by
    by_contra hall
    refine hB (Matrix.ext fun first second => ?_)
    have hfirst : B first = 0 := by
      by_contra hfirst
      exact hall ⟨first, hfirst⟩
    simpa using congrFun hfirst second
  have hpos : 0 < B rowIndex ⬝ᵥ (M *ᵥ B rowIndex) := by
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hrow
  have hnonneg : ∀ other, 0 ≤ B other ⬝ᵥ (M *ᵥ B other) := by
    intro other
    by_cases hother : B other = 0
    · rw [hother]
      simp
    · exact le_of_lt (by simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hother)
  have hsum : 0 < ∑ other, B other ⬝ᵥ (M *ᵥ B other) :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (fun other _ => hnonneg other) (Finset.mem_univ rowIndex))
  rw [hrows] at htrace
  linarith

/-! ### The five-atom frame law, transported to the chart -/

/-- **The range form of the five-atom frame.** If a nonzero vector `y` of the range of the
chart satisfies `Σ_c ν_c y_c² ≤ θ |y|²`, the frame `F − θ • 1` of the design is not
positive definite. The vector `x = Vᵀ y` of `ℝ³` has `V x = y` and `|x| = |y|`, and the
frame form at `x` is `Σ_c ν_c y_c²`. -/
theorem fiveFrame_not_posDef_of_rangeForm (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ)
    (level : ℝ) (y : Fin 6 → ℝ) (hy : y ≠ 0) (hrange : projectionOfDesign design *ᵥ y = y)
    (hform : ∑ atomIndex, nu atomIndex * y atomIndex ^ 2 ≤ level * ∑ atomIndex, y atomIndex ^ 2) :
    ¬ (fiveFrame design nu - level • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  intro hpd
  set frame := scaledAtomRows design with hframe
  set x : Fin 3 → ℝ := frameᵀ *ᵥ y with hx
  have hVx : frame *ᵥ x = y := by
    rw [hx, Matrix.mulVec_mulVec]
    exact hrange
  have hxne : x ≠ 0 := by
    intro h
    apply hy
    rw [← hVx, h, Matrix.mulVec_zero]
  have hnorm : x ⬝ᵥ x = ∑ atomIndex, y atomIndex ^ 2 := by
    calc x ⬝ᵥ x = (frameᵀ *ᵥ y) ⬝ᵥ x := by rw [← hx]
      _ = (y ᵥ* frame) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (frame *ᵥ x) := (Matrix.dotProduct_mulVec y frame x).symm
      _ = ∑ atomIndex, y atomIndex ^ 2 := by
          rw [hVx]
          simp [dotProduct, sq]
  have hrow : ∀ atomIndex, y atomIndex
      = Real.sqrt (design.weight atomIndex) * (design.atom atomIndex ⬝ᵥ x) := by
    intro atomIndex
    rw [← hVx]
    simp only [Matrix.mulVec, dotProduct, hframe, scaledAtomRows, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun coord _ => ?_
    ring
  have hquad : x ⬝ᵥ ((fiveFrame design nu - level • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x)
      = ∑ atomIndex, nu atomIndex * y atomIndex ^ 2 - level * ∑ atomIndex, y atomIndex ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hnorm]
    congr 1
    simp only [fiveFrame, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_atomMatrix_mulVec]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [hrow atomIndex, mul_pow, Real.sq_sqrt (design.weight_pos atomIndex).le]
    ring
  have hform' := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hxne
  simp only [star_trivial] at hform'
  rw [hquad] at hform'
  linarith

/-- A column of the chart is in its range. -/
theorem icoChart_mulVec_col (atomIndex : Fin 6) :
    icoChart *ᵥ (fun other => icoChart other atomIndex) = fun other => icoChart other atomIndex := by
  funext rowIndex
  have h := congrFun (congrFun icoChart_mul_self rowIndex) atomIndex
  rw [Matrix.mul_apply] at h
  simpa [Matrix.mulVec, dotProduct] using h

/-- The squares of a column of the chart sum to `1/2`. -/
theorem icoChart_col_sq_sum (atomIndex : Fin 6) :
    ∑ other, icoChart other atomIndex ^ 2 = 1 / 2 := by
  have h := sum_chart_sq icoPoint atomIndex
  simp only [icoPoint_chart, icoChart_diag] at h
  rw [← h]
  exact Finset.sum_congr rfl fun other _ => by rw [icoChart_comm other atomIndex]

/-- **The five-atom frame law at the witness, range form.** For every atom `d` and every
nonnegative `ν` with `ν_d = 0`, the column `P e_d` of the chart is a nonzero vector of the
range with `Σ_c ν_c y_c² ≤ θ |y|²` at the level `θ = Σ_c ν_c (t_c + v*)`. -/
theorem ico_fiveFrame_rangeForm (dropIndex : Fin 6) (nu : Fin 6 → ℝ)
    (hnu : ∀ atomIndex, 0 ≤ nu atomIndex) (hdrop : nu dropIndex = 0) :
    ∃ y : Fin 6 → ℝ, y ≠ 0 ∧ icoChart *ᵥ y = y ∧
      ∑ atomIndex, nu atomIndex * y atomIndex ^ 2
        ≤ (∑ atomIndex, nu atomIndex * (icoWeight atomIndex + icoValue))
          * ∑ atomIndex, y atomIndex ^ 2 := by
  refine ⟨fun other => icoChart other dropIndex, ?_, icoChart_mulVec_col dropIndex, ?_⟩
  · intro h
    have := congrFun h dropIndex
    simp [icoChart_diag] at this
  · have hterm : ∀ atomIndex, nu atomIndex * icoChart atomIndex dropIndex ^ 2
        = nu atomIndex / 20 := by
      intro atomIndex
      by_cases h : atomIndex = dropIndex
      · subst h
        rw [hdrop]
        ring
      · rw [icoChart_sq_eq h]
        ring
    have hsum : 0 ≤ ∑ atomIndex, nu atomIndex := Finset.sum_nonneg fun atomIndex _ => hnu atomIndex
    simp only [hterm, icoChart_col_sq_sum, icoWeight]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    nlinarith [neg_fifteenth_lt_icoValue]

/-- **The five-atom frame law at the witness, design form.** For every design over the
icosahedral chart point, every atom `d`, and every nonnegative `ν` with `ν_d = 0`, the
frame minus its level at `v*` is not positive definite. -/
theorem ico_fiveFrame_not_posDef (design : WeightedDesign 6 3)
    (hdesign : chartPointOfDesign design = icoPoint) (dropIndex : Fin 6) (nu : Fin 6 → ℝ)
    (hnu : ∀ atomIndex, 0 ≤ nu atomIndex) (hdrop : nu dropIndex = 0) :
    ¬ (fiveFrame design nu
        - fiveFrameLevel design nu icoValue • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  obtain ⟨y, hy, hrange, hform⟩ := ico_fiveFrame_rangeForm dropIndex nu hnu hdrop
  have hchart : projectionOfDesign design = icoChart := congrArg ChartPoint.chart hdesign
  have hweight : design.weight = icoWeight := congrArg ChartPoint.weight hdesign
  refine fiveFrame_not_posDef_of_rangeForm design nu _ y hy (by rw [hchart]; exact hrange) ?_
  simpa [fiveFrameLevel, hweight] using hform

/-! ### The plane projector and the planar frame -/

/-- A column of the chart, as a vector of the index space. -/
def chartCol (point : ChartPoint 6 3) (atomIndex : Fin 6) : Fin 6 → ℝ :=
  fun other => point.chart other atomIndex

theorem chartCol_apply (point : ChartPoint 6 3) (atomIndex other : Fin 6) :
    chartCol point atomIndex other = point.chart other atomIndex := rfl

theorem chart_mulVec_chartCol (point : ChartPoint 6 3) (atomIndex : Fin 6) :
    point.chart *ᵥ chartCol point atomIndex = chartCol point atomIndex := by
  funext rowIndex
  have h := congrFun (congrFun point.isIdempotent rowIndex) atomIndex
  rw [Matrix.mul_apply] at h
  simpa [Matrix.mulVec, dotProduct, chartCol] using h

theorem chartCol_vecMul (point : ChartPoint 6 3) (atomIndex : Fin 6) :
    chartCol point atomIndex ᵥ* point.chart = chartCol point atomIndex := by
  rw [← Matrix.mulVec_transpose, point.isSymmetric]
  exact chart_mulVec_chartCol point atomIndex

theorem chartCol_dotProduct_self (point : ChartPoint 6 3) (atomIndex : Fin 6) :
    chartCol point atomIndex ⬝ᵥ chartCol point atomIndex = point.chart atomIndex atomIndex := by
  have h := sum_chart_sq point atomIndex
  rw [← h]
  simp only [dotProduct, sq, chartCol]
  exact Finset.sum_congr rfl fun other _ => by rw [chart_apply_comm point atomIndex other]

/-- The projector of `ℝ⁶` on the vectors of the range of the chart that vanish at an atom:
the plane orthogonal to that atom, transported to the index space. -/
noncomputable def planeProjector (point : ChartPoint 6 3) (atomIndex : Fin 6) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  point.chart - (1 / point.chart atomIndex atomIndex)
    • Matrix.vecMulVec (chartCol point atomIndex) (chartCol point atomIndex)

/-- The padded weight `t_e + v + 2 (t_c + v) P_ec² / (P_cc (P_cc − t_c − v))` of the planar
frame law at the atom `c`. -/
noncomputable def planarPaddedWeight (point : ChartPoint 6 3) (atomIndex other : Fin 6) (value : ℝ) :
    ℝ :=
  point.weight other + value
    + 2 * (point.weight atomIndex + value) * point.chart other atomIndex ^ 2
      / (point.chart atomIndex atomIndex * (point.chart atomIndex atomIndex
          - point.weight atomIndex - value))

/-- The planar frame minus its level, as a matrix on `ℝ⁶`: it is positive definite iff the
frame form `Σ_e ν_e z_e²` exceeds `level · |z|²` on every nonzero vector `z` of the plane. -/
noncomputable def planarRangeGap (point : ChartPoint 6 3) (atomIndex : Fin 6) (nu : Fin 6 → ℝ)
    (level : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  planeProjector point atomIndex * Matrix.diagonal (fun other => nu other - level)
      * planeProjector point atomIndex
    + (1 - planeProjector point atomIndex)

theorem planeProjector_transpose (point : ChartPoint 6 3) (atomIndex : Fin 6) :
    (planeProjector point atomIndex)ᵀ = planeProjector point atomIndex := by
  rw [planeProjector, Matrix.transpose_sub, point.isSymmetric, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

theorem planeProjector_mul_self (point : ChartPoint 6 3) (atomIndex : Fin 6)
    (hc : point.chart atomIndex atomIndex ≠ 0) :
    planeProjector point atomIndex * planeProjector point atomIndex
      = planeProjector point atomIndex := by
  unfold planeProjector
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, point.isIdempotent, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, chart_mulVec_chartCol,
    Matrix.vecMulVec_mul, chartCol_vecMul, Matrix.vecMulVec_mul_vecMulVec,
    chartCol_dotProduct_self, Matrix.vecMulVec_smul, smul_smul, smul_smul]
  ext rowIndex colIndex
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem planeProjector_trace (point : ChartPoint 6 3) (atomIndex : Fin 6)
    (hc : point.chart atomIndex atomIndex ≠ 0) :
    (planeProjector point atomIndex).trace = 2 := by
  rw [planeProjector, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec,
    chartCol_dotProduct_self, point.hasTraceRank, smul_eq_mul]
  field_simp
  norm_num

theorem planeProjector_ne_zero (point : ChartPoint 6 3) (atomIndex : Fin 6)
    (hc : point.chart atomIndex atomIndex ≠ 0) : planeProjector point atomIndex ≠ 0 := by
  intro h
  have := planeProjector_trace point atomIndex hc
  rw [h, Matrix.trace_zero] at this
  norm_num at this

theorem planeProjector_diag (point : ChartPoint 6 3) (atomIndex other : Fin 6) :
    planeProjector point atomIndex other other
      = point.chart other other
        - point.chart other atomIndex ^ 2 / point.chart atomIndex atomIndex := by
  simp only [planeProjector, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    chartCol_apply, smul_eq_mul, sq]
  ring

/-- The trace of the projector times the planar gap is `Σ_e (ν_e − level) Q_ee`. -/
theorem trace_planeProjector_mul_planarRangeGap (point : ChartPoint 6 3) (atomIndex : Fin 6)
    (nu : Fin 6 → ℝ) (level : ℝ) (hc : point.chart atomIndex atomIndex ≠ 0) :
    (planeProjector point atomIndex * planarRangeGap point atomIndex nu level).trace
      = ∑ other, (nu other - level) * planeProjector point atomIndex other other := by
  have hQQ := planeProjector_mul_self point atomIndex hc
  unfold planarRangeGap
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self, add_zero,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ, Matrix.trace_mul_cycle, hQQ,
    Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]

/-- **A nonpositive form on the plane from a failed positive definiteness.** If the planar gap
matrix is not positive definite, some nonzero vector of the plane has
`Σ_e ν_e z_e² ≤ level · |z|²`. -/
theorem exists_planeVector_of_not_posDef (point : ChartPoint 6 3) (atomIndex : Fin 6)
    (nu : Fin 6 → ℝ) (level : ℝ) (hc : point.chart atomIndex atomIndex ≠ 0)
    (hnot : ¬ (planarRangeGap point atomIndex nu level).PosDef) :
    ∃ z : Fin 6 → ℝ, z ≠ 0 ∧ planeProjector point atomIndex *ᵥ z = z ∧
      ∑ other, nu other * z other ^ 2 ≤ level * ∑ other, z other ^ 2 := by
  have hQT := planeProjector_transpose point atomIndex
  have hQQ := planeProjector_mul_self point atomIndex hc
  have hherm : (planarRangeGap point atomIndex nu level).IsHermitian := by
    apply isHermitian_of_transpose_eq
    simp only [planarRangeGap, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, hQT, Matrix.diagonal_transpose, Matrix.mul_assoc]
  obtain ⟨y, hy, hle⟩ : ∃ y : Fin 6 → ℝ, y ≠ 0
      ∧ y ⬝ᵥ (planarRangeGap point atomIndex nu level *ᵥ y) ≤ 0 := by
    by_contra hall
    apply hnot
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun y hy => ?_⟩
    simp only [star_trivial]
    exact lt_of_not_ge fun h => hall ⟨y, hy, h⟩
  have hcompl : (1 - planeProjector point atomIndex) * (1 - planeProjector point atomIndex)
      = 1 - planeProjector point atomIndex := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hQQ, sub_self, sub_zero]
  have hcomplT : (1 - planeProjector point atomIndex)ᵀ = 1 - planeProjector point atomIndex := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hQT]
  set z := planeProjector point atomIndex *ᵥ y with hz
  have hsplit : y ⬝ᵥ (planarRangeGap point atomIndex nu level *ᵥ y)
      = z ⬝ᵥ (Matrix.diagonal (fun other => nu other - level) *ᵥ z)
        + ((1 - planeProjector point atomIndex) *ᵥ y)
          ⬝ᵥ ((1 - planeProjector point atomIndex) *ᵥ y) := by
    rw [planarRangeGap, Matrix.add_mulVec, dotProduct_add]
    congr 1
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hQT, hz]
    · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hcomplT]
      conv_lhs => rw [← hcompl, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hcomplT]
  have hrest : 0 ≤ ((1 - planeProjector point atomIndex) *ᵥ y)
      ⬝ᵥ ((1 - planeProjector point atomIndex) *ᵥ y) :=
    Finset.sum_nonneg fun other _ => mul_self_nonneg _
  have hdiag : z ⬝ᵥ (Matrix.diagonal (fun other => nu other - level) *ᵥ z)
      = ∑ other, nu other * z other ^ 2 - level * ∑ other, z other ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun other _ => by ring
  refine ⟨z, ?_, ?_, ?_⟩
  · intro hzero
    have hyz : y ⬝ᵥ ((1 - planeProjector point atomIndex) *ᵥ y) = y ⬝ᵥ y := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← hz, hzero, dotProduct_zero,
        sub_zero]
    have hyy : 0 < y ⬝ᵥ y := by
      have hne : y ⬝ᵥ y ≠ 0 := by
        intro h
        exact hy (dotProduct_self_eq_zero.mp h)
      exact lt_of_le_of_ne (Finset.sum_nonneg fun other _ => mul_self_nonneg _) (Ne.symm hne)
    have hform : y ⬝ᵥ (planarRangeGap point atomIndex nu level *ᵥ y) = y ⬝ᵥ y := by
      rw [planarRangeGap, Matrix.add_mulVec, dotProduct_add, hyz, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← hz, hzero, Matrix.mulVec_zero, Matrix.mulVec_zero,
        dotProduct_zero, zero_add]
    linarith
  · rw [hz, Matrix.mulVec_mulVec, hQQ]
  · rw [hsplit, hdiag] at hle
    linarith

/-! ### The planar frame law at the witness -/

theorem icoChart_diag_ne_zero (atomIndex : Fin 6) : icoChart atomIndex atomIndex ≠ 0 := by
  rw [icoChart_diag]
  norm_num

/-- The diagonal of the plane projector at the witness: zero at the atom, `2/5` elsewhere. -/
theorem ico_planeProjector_diag (atomIndex other : Fin 6) :
    planeProjector icoPoint atomIndex other other = if other = atomIndex then 0 else 2 / 5 := by
  rw [planeProjector_diag]
  simp only [icoPoint_chart, icoChart_diag]
  by_cases h : other = atomIndex
  · subst h
    norm_num [icoChart_diag]
  · rw [icoChart_sq_eq h]
    norm_num [h]

/-- The padded weights at the witness are all `1/5` at the level `v*`. -/
theorem ico_planarPaddedWeight {atomIndex other : Fin 6} (hne : other ≠ atomIndex) :
    planarPaddedWeight icoPoint atomIndex other icoValue = 1 / 5 := by
  simp only [planarPaddedWeight, icoPoint_chart, icoPoint_weight, icoChart_diag, icoChart_sq_eq hne,
    icoWeight]
  have hden : (1 / 2 : ℝ) * (1 / 2 - 1 / 6 - icoValue) ≠ 0 :=
    mul_ne_zero (by norm_num) (by linarith [icoValue_neg])
  have key : 2 * (1 / 6 + icoValue) * (1 / 20) / (1 / 2 * (1 / 2 - 1 / 6 - icoValue))
      = 1 / 5 - 1 / 6 - icoValue := by
    rw [div_eq_iff hden]
    linear_combination (-1 / 180 : ℝ) * icoValue_quadratic
  linarith [key]

/-- The trace certificate of the planar law at the witness vanishes. -/
theorem ico_planar_trace_zero (atomIndex : Fin 6) (nu : Fin 6 → ℝ) (hself : nu atomIndex = 0) :
    (planeProjector icoPoint atomIndex
      * planarRangeGap icoPoint atomIndex nu
          (∑ other, nu other * planarPaddedWeight icoPoint atomIndex other icoValue)).trace = 0 := by
  rw [trace_planeProjector_mul_planarRangeGap _ _ _ _ (icoChart_diag_ne_zero atomIndex)]
  have hdiag : ∀ other, nu other * planeProjector icoPoint atomIndex other other
      = 2 / 5 * nu other := by
    intro other
    rw [ico_planeProjector_diag]
    by_cases h : other = atomIndex
    · subst h
      rw [hself]
      simp
    · simp [h]
      ring
  have hpad : ∀ other, nu other * planarPaddedWeight icoPoint atomIndex other icoValue
      = 1 / 5 * nu other := by
    intro other
    by_cases h : other = atomIndex
    · subst h
      rw [hself]
      ring
    · rw [ico_planarPaddedWeight h]
      ring
  have htrace : ∑ other, planeProjector icoPoint atomIndex other other = 2 := by
    have h := planeProjector_trace icoPoint atomIndex (icoChart_diag_ne_zero atomIndex)
    simpa only [Matrix.trace, Matrix.diag] using h
  simp only [sub_mul, Finset.sum_sub_distrib, hdiag, hpad, ← Finset.mul_sum, htrace]
  ring

/-- **The planar frame law at the witness.** For every atom `c` and every `ν` with `ν_c = 0`,
the planar gap at the level `Σ_e ν_e σ_e(v*)` is not positive definite. -/
theorem ico_planar_not_posDef (atomIndex : Fin 6) (nu : Fin 6 → ℝ) (hself : nu atomIndex = 0) :
    ¬ (planarRangeGap icoPoint atomIndex nu
        (∑ other, nu other * planarPaddedWeight icoPoint atomIndex other icoValue)).PosDef := by
  refine not_posDef_of_trace_certificate _ (planeProjector icoPoint atomIndex)
    (planeProjector_ne_zero icoPoint atomIndex (icoChart_diag_ne_zero atomIndex)) ?_
  rw [planeProjector_transpose, planeProjector_mul_self _ _ (icoChart_diag_ne_zero atomIndex),
    ico_planar_trace_zero atomIndex nu hself]

/-- **The planar frame law at the witness, vector form.** Some nonzero vector of the plane
orthogonal to the atom has `Σ_e ν_e z_e² ≤ (Σ_e ν_e σ_e(v*)) |z|²`. -/
theorem ico_planar_exists_vector (atomIndex : Fin 6) (nu : Fin 6 → ℝ) (hself : nu atomIndex = 0) :
    ∃ z : Fin 6 → ℝ, z ≠ 0 ∧ planeProjector icoPoint atomIndex *ᵥ z = z ∧
      ∑ other, nu other * z other ^ 2
        ≤ (∑ other, nu other * planarPaddedWeight icoPoint atomIndex other icoValue)
          * ∑ other, z other ^ 2 :=
  exists_planeVector_of_not_posDef icoPoint atomIndex nu _ (icoChart_diag_ne_zero atomIndex)
    (ico_planar_not_posDef atomIndex nu hself)

/-! ### The chart objective is above the level -/

theorem ico_levelDiag_pos (atomIndex : Fin 6) : 0 < levelDiag icoPoint icoValue atomIndex := by
  simp only [levelDiag, icoPoint_chart, icoPoint_weight, icoChart_diag, icoWeight]
  linarith [icoValue_neg]

theorem ico_levelPairMinor_pos {left right : Fin 6} (hne : left ≠ right) :
    0 < levelPairMinor icoPoint icoValue left right := by
  simp only [levelPairMinor, levelDiag, icoPoint_chart, icoPoint_weight, icoChart_diag,
    icoChart_sq_eq hne, icoWeight]
  nlinarith [icoValue_neg]

/-- The level triple minor of the triple `{0, 1, 2}` is `(4 − w + 5 r)/500`. -/
theorem ico_levelTripleMinor_eq :
    levelTripleMinor icoPoint icoValue 0 1 2 = (4 - icoRootB + 5 * icoRoot) / 500 := by
  simp only [levelTripleMinor, levelDiag, icoPoint_chart, icoPoint_weight, icoChart_diag,
    icoWeight, icoChart_apply]
  simp [icoSeidel]
  unfold icoValue
  linear_combination (icoRoot / 500 - 3 * (1 + icoRootB) / 2000 : ℝ) * icoRoot_mul_self
    + ((icoRootB + 3) / 8000 : ℝ) * icoRootB_mul_self

theorem ico_levelTripleMinor_pos : 0 < levelTripleMinor icoPoint icoValue 0 1 2 := by
  rw [ico_levelTripleMinor_eq]
  linarith [two_lt_icoRoot, icoRootB_lt_seven]

/-- The level block of the triple `{0, 1, 2}` is positive definite, so the level is strictly
below the chart objective: the witness is not a crux. -/
theorem icoValue_lt_chartObjective : icoValue < chartObjective icoPoint := by
  have hpd := posDef_levelBlock_of_levelTripleMinor_pos icoPoint icoValue
    (left := 0) (right := 1) (outside := 2) (by decide) (by decide) (by decide)
    (ico_levelDiag_pos 0) (ico_levelPairMinor_pos (by decide)) ico_levelTripleMinor_pos
  exact value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective icoPoint
    (pick := ![0, 1, 2]) (by decide) hpd

/-! ### The closed door -/

/-- **The closed laws with the two frame laws do not exclude a negative level.** There is a
chart point of size six and rank three and a negative level at which the strict floor, the
heavy law, the corner slack law, the pair averaging bound, the five-atom frame law (for
every design over the point, which exists), and the planar frame law all hold, while the
chart objective is strictly above the level. -/
theorem closed_laws_do_not_exclude_negative_value :
    ∃ (point : ChartPoint 6 3) (value : ℝ),
      value < 0
        ∧ (∀ atomIndex, 0 < point.weight atomIndex + value)
        ∧ (∀ atomIndex, point.weight atomIndex < point.chart atomIndex atomIndex)
        ∧ (∀ atomIndex,
            (point.chart atomIndex atomIndex - point.weight atomIndex - value)
                * (point.weight atomIndex - 5 * value)
              ≤ 2 * (point.weight atomIndex + value) * (1 - point.chart atomIndex atomIndex))
        ∧ (∀ left right, left ≠ right → outsideMinorSum point value left right ≤ 0)
        ∧ (∃ design : WeightedDesign 6 3, chartPointOfDesign design = point)
        ∧ (∀ design : WeightedDesign 6 3, chartPointOfDesign design = point →
            ∀ (dropIndex : Fin 6) (nu : Fin 6 → ℝ), (∀ atomIndex, 0 ≤ nu atomIndex) →
              nu dropIndex = 0 →
              ¬ (fiveFrame design nu
                  - fiveFrameLevel design nu value • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
        ∧ (∀ (atomIndex : Fin 6) (nu : Fin 6 → ℝ), nu atomIndex = 0 →
            ∃ z : Fin 6 → ℝ, z ≠ 0 ∧ planeProjector point atomIndex *ᵥ z = z ∧
              ∑ other, nu other * z other ^ 2
                ≤ (∑ other, nu other * planarPaddedWeight point atomIndex other value)
                  * ∑ other, z other ^ 2)
        ∧ value < chartObjective point :=
  ⟨icoPoint, icoValue, icoValue_neg, ico_floor, ico_heavy, ico_corner_slack,
    fun _ _ hne => ico_outsideMinorSum_nonpos hne, ico_exists_design,
    fun design hdesign dropIndex nu hnu hdrop =>
      ico_fiveFrame_not_posDef design hdesign dropIndex nu hnu hdrop,
    fun atomIndex nu hself => ico_planar_exists_vector atomIndex nu hself,
    icoValue_lt_chartObjective⟩

end Gtz
