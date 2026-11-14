/-
# The lever: a crux has the least weight sum among the configurations with no triple above

A configuration is six vectors `a_c` of `ℝ³` and six weights `s_c > 0` with the Parseval
identity `Σ s_c a_c a_cᵀ = 1`.  A triple is ABOVE when its gap
`a_i a_iᵀ + a_j a_jᵀ + a_k a_kᵀ - 1` is positive definite.

THE LEVER.  A crux has the chart value `v`.  Each configuration with no triple above has the
weight sum `Σ s_c ≥ 1 + 6 v`.  The scaled configuration of the crux has the weight sum
`1 + 6 v` and no triple above.  So the crux has the least weight sum.

The proof.  Put `W := Σ s_c`.  If `1 ≤ W`, the bound is `v < 0`.  If `W < 1`, put
`level := (W - 1) / 6`, `t_c := s_c - level` and `P := D^(1/2) R D^(1/2)` with `R` the Gram
matrix of the vectors and `D := diag s`.  Then `(P, t)` is a chart point.  The block of a
triple `C` is `D_C^(1/2) (R[C] - 1) D_C^(1/2) + level`.  So a block with the least eigenvalue
above `level` gives a triple above.  The chart objective of the point is `≤ level`, and the
crux minimises the chart objective.

The file has these parts.

* The Gram form.  A Gram configuration is a symmetric matrix `R` and weights `s_c > 0` with
  `R diag(s) R = R` and `Σ s_c R_cc = 3`.  The lever needs only the Gram matrix.  A Gram
  configuration is the Gram matrix of a configuration of vectors
  (`Gtz.CruxLever.IsGramConfiguration.exists_vectors`).
* The dictionary in the two directions: the least eigenvalue of a block and the Gram gap of
  the triple, the bound and the value of the chart objective.
* The integer trace: the weighted trace `Σ s_c R_cc` is a natural number.
* The gauge change `(R, q) → (Λ R Λ, q / lam²)`, the cosine gauge of the angle model, and
  the Parseval identity of the cosine gauge as 21 scalar equations.
* The vector form (L1, L2) and the lever (L3).  The hypothesis "no triple above" is
  necessary only for the triples `i < j < k`.  The round trip: the chart point of the scaled
  configuration of a crux is the chart point of the crux.
* Persistence (L4), the trace law of a family, and the local form of the lever on a family
  of configurations (L5), in the vector form, the Gram form and the cosine gauge.
* The scaled configuration of a crux in the cosine gauge, and the chart form of the lever.
* One-variable calculus (L6), the lines of a sheet, and the corollaries for a curve (G1).

Kernel lemmas that the file uses: `Gtz.le_lambdaMinMat_iff_posSemidef_sub_smul_one`,
`Gtz.exists_unit_eigenvector_lambdaMinMat`, `Gtz.lambdaMinMat_submatrix_eq_of_range_eq`,
`Gtz.lambdaMinMat_gap_submatrix_le_chartObjective`, `Gtz.chartGapRaw_chartConfig`,
`Gtz.chartBlockValue_chartConfig`, `Gtz.mem_chartCandidates_iff`,
`Gtz.chartCandidates_nonempty`, `Gtz.rank_le_size_of_chartPoint`,
`Gtz.chartPointGap_transpose`, `Gtz.chartPoint_eq_of_chart_eq_of_weight_eq`,
`Gtz.projectionOfDesign_apply`, `Gtz.posDef_transpose_mul_sub_one_comm`,
`Gtz.posSemidef_transpose_mul_sub_one_comm`, `Gtz.det_transpose_mul_sub_one_comm`,
`Gtz.transpose_mul_self_eq_sum_rows`, `Gtz.trace_atomMatrix`, `Gtz.atomMatrix_smul`,
`Gtz.leverageOf_eq_dotProduct`, `Gtz.exists_orthonormalFrame_of_symmetric_idempotent`,
`Gtz.LightAtom.quad_gap`, `Gtz.LightAtom.gap_transpose`, `Gtz.LightAtom.vec3_injective`,
`Gtz.SixThreeCrux.sum_weight_add_value`, `Gtz.SixThreeCrux.weight_add_value_pos`,
`Gtz.SixThreeCrux.sum_smul_atomMatrix_cruxScaledAtom`,
`Gtz.SixThreeCrux.one_lt_cruxScaledAtom_dot`, `Gtz.SixThreeCrux.isTightGap_cruxScaledAtom`,
`Gtz.SixThreeCrux.not_posDef_cruxScaledGap` and
`Gtz.SixThreeCrux.not_posSemidef_cruxScaledGap_of_notMem`.
-/
import Mathlib
import Gtz.Reduction.ChartPointFactorisation
import Gtz.Wave.TightFourSet
import Gtz.Wave.LightNineMatching

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

namespace CruxLever

/-! ## Triples of labels in the increasing sequence -/

/-- A property of each vector of labels `![i, j, k]` with `i < j < k` is a property of each
strictly increasing vector of three labels. -/
theorem forall_strictMono_pick {P : (Fin 3 → Fin 6) → Prop}
    (h : ∀ i j k : Fin 6, i < j → j < k → P ![i, j, k]) {pick : Fin 3 → Fin 6}
    (hpick : StrictMono pick) : P pick := by
  have hp : pick = ![pick 0, pick 1, pick 2] := by
    funext m
    fin_cases m <;> rfl
  rw [hp]
  exact h _ _ _ (hpick (by decide)) (hpick (by decide))

/-! ## The square root diagonal -/

/-- The diagonal matrix of the square roots of a list of weights. -/
noncomputable def sqrtDiag {size : ℕ} (s : Fin size → ℝ) : Matrix (Fin size) (Fin size) ℝ :=
  Matrix.diagonal fun c => Real.sqrt (s c)

/-- The square of the square root diagonal is the diagonal of the weights. -/
theorem sqrtDiag_mul_self {size : ℕ} {s : Fin size → ℝ} (hs : ∀ c, 0 ≤ s c) :
    sqrtDiag s * sqrtDiag s = Matrix.diagonal s := by
  rw [sqrtDiag, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun c => Real.mul_self_sqrt (hs c))

/-- The square root diagonal is symmetric. -/
theorem sqrtDiag_transpose {size : ℕ} (s : Fin size → ℝ) : (sqrtDiag s)ᵀ = sqrtDiag s :=
  Matrix.diagonal_transpose _

/-- The square root diagonal of positive weights is invertible. -/
theorem isUnit_sqrtDiag {size : ℕ} {s : Fin size → ℝ} (hs : ∀ c, 0 < s c) :
    IsUnit (sqrtDiag s) := by
  rw [Matrix.isUnit_iff_isUnit_det, sqrtDiag, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun c _ => (Real.sqrt_pos.mpr (hs c)).ne'

/-! ## The Gram form of a configuration -/

/-- A Gram configuration.  The matrix `R` is symmetric.  The weights are positive.  The
Parseval identity has the form `R diag(s) R = R`, and the weighted trace is three.  The Gram
matrix `R_cd = a_c · a_d` of a configuration of vectors has these properties
(`Gtz.CruxLever.isGramConfiguration_configGram`). -/
structure IsGramConfiguration (R : Matrix (Fin 6) (Fin 6) ℝ) (s : Fin 6 → ℝ) : Prop where
  /-- Each weight is positive. -/
  weight_pos : ∀ c, 0 < s c
  /-- The Gram matrix is symmetric. -/
  isSymm : Rᵀ = R
  /-- The Parseval identity in the Gram form. -/
  mul_diagonal_mul : R * Matrix.diagonal s * R = R
  /-- The weighted trace is the rank three. -/
  sum_mul_diag : ∑ c, s c * R c c = 3

/-- The matrix `D^(1/2) R D^(1/2)` is idempotent when `R diag(s) R = R`. -/
theorem gramChart_mul_self {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 ≤ s c) (hidem : R * Matrix.diagonal s * R = R) :
    sqrtDiag s * R * sqrtDiag s * (sqrtDiag s * R * sqrtDiag s)
      = sqrtDiag s * R * sqrtDiag s := by
  calc sqrtDiag s * R * sqrtDiag s * (sqrtDiag s * R * sqrtDiag s)
      = sqrtDiag s * (R * (sqrtDiag s * sqrtDiag s) * R) * sqrtDiag s := by
        simp only [Matrix.mul_assoc]
    _ = sqrtDiag s * R * sqrtDiag s := by rw [sqrtDiag_mul_self hs, hidem]

/-- The trace of `D^(1/2) R D^(1/2)` is the weighted trace `Σ s_c R_cc`. -/
theorem trace_gramChart (R : Matrix (Fin 6) (Fin 6) ℝ) {s : Fin 6 → ℝ} (hs : ∀ c, 0 ≤ s c) :
    Matrix.trace (sqrtDiag s * R * sqrtDiag s) = ∑ c, s c * R c c := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sqrtDiag_mul_self hs, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]

/-- The matrix of a Gram configuration is positive semidefinite: `R = Rᵀ diag(s) R`. -/
theorem IsGramConfiguration.posSemidef {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (h : IsGramConfiguration R s) : R.PosSemidef := by
  have hD : (Matrix.diagonal s).PosSemidef :=
    Matrix.PosSemidef.diagonal fun c => (h.weight_pos c).le
  have h1 := hD.conjTranspose_mul_mul_same R
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, h.isSymm, h.mul_diagonal_mul] at h1
  exact h1

/-- The chart point of a Gram configuration with a weight sum that is not above one.  The
chart is `D^(1/2) R D^(1/2)` with `D := diag s`.  The weights are `s_c - level` with
`level := (Σ s_c - 1) / 6`. -/
noncomputable def gramChartPoint (R : Matrix (Fin 6) (Fin 6) ℝ) (s : Fin 6 → ℝ)
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1) : ChartPoint 6 3 where
  chart := sqrtDiag s * R * sqrtDiag s
  weight := fun c => s c - (∑ c', s c' - 1) / 6
  isSymmetric := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, sqrtDiag_transpose, hconfig.isSymm,
      Matrix.mul_assoc]
  isIdempotent :=
    gramChart_mul_self (fun c => (hconfig.weight_pos c).le) hconfig.mul_diagonal_mul
  hasTraceRank := by
    rw [trace_gramChart R fun c => (hconfig.weight_pos c).le, hconfig.sum_mul_diag]
    norm_num
  weight_nonneg := fun c => by
    have hc := hconfig.weight_pos c
    linarith
  weight_sum_one := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

/-- The weights of the chart point of a Gram configuration. -/
theorem gramChartPoint_weight {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1) (c : Fin 6) :
    (gramChartPoint R s hconfig hW).weight c = s c - (∑ c', s c' - 1) / 6 := rfl

/-- The entries of the chart of the chart point of a Gram configuration. -/
theorem gramChartPoint_chart_apply {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1) (c d : Fin 6) :
    (gramChartPoint R s hconfig hW).chart c d = Real.sqrt (s c) * R c d * Real.sqrt (s d) := by
  simp only [gramChartPoint, sqrtDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- **THE BLOCK FORM.**  The block of a triple in the gap of the chart point is
`D_C^(1/2) (R[C] - 1) D_C^(1/2) + level` with `level := (Σ s_c - 1) / 6`. -/
theorem gap_submatrix_gramChartPoint {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1) {pick : Fin 3 → Fin 6}
    (hpick : Function.Injective pick) :
    (chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick
      = sqrtDiag (fun i => s (pick i)) * (R.submatrix pick pick - 1)
          * sqrtDiag (fun i => s (pick i))
        + ((∑ c, s c - 1) / 6) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  have hσ := Real.mul_self_sqrt (hconfig.weight_pos (pick i)).le
  rw [Matrix.submatrix_apply, chartPointGap, Matrix.sub_apply, gramChartPoint_chart_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [sqrtDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply,
    Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, gramChartPoint_weight]
    linear_combination hσ
  · rw [Matrix.diagonal_apply_ne _ (fun h => hij (hpick h)), Matrix.one_apply_ne hij]
    ring

/-- A block with the least eigenvalue above the level gives a Gram block above one. -/
theorem posDef_gramBlock_of_lt_lambdaMinMat {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1) {pick : Fin 3 → Fin 6}
    (hpick : Function.Injective pick)
    (hlt : (∑ c, s c - 1) / 6
      < lambdaMinMat ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick)) :
    (R.submatrix pick pick - 1).PosDef := by
  have hsym : ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick)ᵀ
      = (chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick := by
    rw [Matrix.transpose_submatrix, chartPointGap_transpose]
  have hpsd := (le_lambdaMinMat_iff_posSemidef_sub_smul_one _ hsym
    (lambdaMinMat ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick))).mp
    le_rfl
  have hone : ((lambdaMinMat ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix
      pick pick) - (∑ c, s c - 1) / 6) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sub_pos.mpr hlt)
  have hpd := Matrix.PosDef.posSemidef_add hpsd hone
  have hident : (chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick
        - lambdaMinMat ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick)
          • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        + (lambdaMinMat ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick)
          - (∑ c, s c - 1) / 6) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = sqrtDiag (fun i => s (pick i)) * (R.submatrix pick pick - 1)
          * star (sqrtDiag fun i => s (pick i)) := by
    rw [gap_submatrix_gramChartPoint hconfig hW hpick, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, sqrtDiag_transpose, sub_smul]
    abel
  rw [hident] at hpd
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (isUnit_sqrtDiag fun i => hconfig.weight_pos (pick i))).mp hpd

/-- **THE CHART OBJECTIVE OF A GRAM CONFIGURATION WITH NO TRIPLE ABOVE.**  If no Gram block
of a strictly increasing triple is above one, the chart objective of the chart point is
`≤ (Σ s_c - 1) / 6`.  The chart objective reads each triple in its increasing sequence. -/
theorem chartObjective_gramChartPoint_le {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1)
    (hnot : ∀ pick : Fin 3 → Fin 6, StrictMono pick →
      ¬ (R.submatrix pick pick - 1).PosDef) :
    chartObjective (gramChartPoint R s hconfig hW) ≤ (∑ c, s c - 1) / 6 := by
  rw [chartObjective, chartObjectiveRaw]
  refine Finset.sup'_le _ _ fun selected hmem => ?_
  have hcard := (mem_chartCandidates_iff 6 3 selected).mp hmem
  rw [chartBlockValue_chartConfig _ hcard]
  by_contra hcon
  rw [not_le] at hcon
  exact hnot _ (selected.orderEmbOfFin hcard).strictMono
    (posDef_gramBlock_of_lt_lambdaMinMat hconfig hW (selected.orderEmbOfFin hcard).injective
      hcon)

/-! ## The dictionary in the two directions -/

/-- **THE DICTIONARY, THE SEMIDEFINITE PART.**  The block of a triple has the least
eigenvalue `≥ level` iff the Gram block of the triple minus one is positive semidefinite. -/
theorem le_lambdaMinMat_gap_gramChartPoint_iff {R : Matrix (Fin 6) (Fin 6) ℝ}
    {s : Fin 6 → ℝ} (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1)
    {pick : Fin 3 → Fin 6} (hpick : Function.Injective pick) :
    (∑ c, s c - 1) / 6
        ≤ lambdaMinMat ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick)
      ↔ (R.submatrix pick pick - 1).PosSemidef := by
  have hsym : ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick)ᵀ
      = (chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick := by
    rw [Matrix.transpose_submatrix, chartPointGap_transpose]
  rw [le_lambdaMinMat_iff_posSemidef_sub_smul_one _ hsym,
    gap_submatrix_gramChartPoint hconfig hW hpick, add_sub_cancel_right]
  have h := Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (x := R.submatrix pick pick - 1) (isUnit_sqrtDiag fun i => hconfig.weight_pos (pick i))
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    sqrtDiag_transpose] at h
  exact h

/-- **THE DICTIONARY, THE DEFINITE PART.**  The block of a triple has the least eigenvalue
`> level` iff the Gram block of the triple is above one.  For the direction from the Gram
block: a unit eigenvector of the least eigenvalue has a positive form. -/
theorem lt_lambdaMinMat_gap_gramChartPoint_iff {R : Matrix (Fin 6) (Fin 6) ℝ}
    {s : Fin 6 → ℝ} (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1)
    {pick : Fin 3 → Fin 6} (hpick : Function.Injective pick) :
    (∑ c, s c - 1) / 6
        < lambdaMinMat ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick)
      ↔ (R.submatrix pick pick - 1).PosDef := by
  refine ⟨posDef_gramBlock_of_lt_lambdaMinMat hconfig hW hpick, fun hpd => ?_⟩
  have hsym : ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick)ᵀ
      = (chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick := by
    rw [Matrix.transpose_submatrix, chartPointGap_transpose]
  have hherm : ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick
      pick).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
  obtain ⟨eigenVec, hunit, heigen⟩ := exists_unit_eigenvector_lambdaMinMat _ hherm
  have hne : eigenVec ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hunit
    exact zero_ne_one hunit
  have hconj := (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (isUnit_sqrtDiag fun i => hconfig.weight_pos (pick i))).mpr hpd
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    sqrtDiag_transpose] at hconj
  have hblock : sqrtDiag (fun i => s (pick i)) * (R.submatrix pick pick - 1)
        * sqrtDiag (fun i => s (pick i))
      = (chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick
        - ((∑ c, s c - 1) / 6) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [gap_submatrix_gramChartPoint hconfig hW hpick, add_sub_cancel_right]
  have heig : (chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick *ᵥ eigenVec
      = lambdaMinMat ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix pick pick)
        • eigenVec := funext fun i => by
    rw [heigen i, Pi.smul_apply, smul_eq_mul]
  have hpos := hconj.dotProduct_mulVec_pos hne
  rw [star_trivial, hblock, Matrix.sub_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, hunit, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at hpos
  linarith

/-- The least eigenvalue of the block of an injective triple is not above the chart
objective. -/
theorem lambdaMinMat_gap_submatrix_le_chartObjective_of_injective (point : ChartPoint 6 3)
    {pick : Fin 3 → Fin 6} (hpick : Function.Injective pick) :
    lambdaMinMat ((chartPointGap point).submatrix pick pick) ≤ chartObjective point := by
  have hcard : (Finset.image pick Finset.univ).card = 3 := by
    rw [Finset.card_image_of_injective _ hpick, Finset.card_univ, Fintype.card_fin]
  have hrange : Set.range ((Finset.image pick Finset.univ).orderEmbOfFin hcard)
      = Set.range pick := by
    rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hceil := lambdaMinMat_gap_submatrix_le_chartObjective point hcard
  rw [chartGapRaw_chartConfig, lambdaMinMat_submatrix_eq_of_range_eq _ _ _
    ((Finset.image pick Finset.univ).orderEmbOfFin hcard).injective hpick hrange] at hceil
  exact hceil

/-- A triple with a positive semidefinite Gram gap puts the level at or below the chart
objective. -/
theorem le_chartObjective_gramChartPoint {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1) {pick : Fin 3 → Fin 6}
    (hpick : Function.Injective pick) (hpsd : (R.submatrix pick pick - 1).PosSemidef) :
    (∑ c, s c - 1) / 6 ≤ chartObjective (gramChartPoint R s hconfig hW) :=
  ((le_lambdaMinMat_gap_gramChartPoint_iff hconfig hW hpick).mpr hpsd).trans
    (lambdaMinMat_gap_submatrix_le_chartObjective_of_injective _ hpick)

/-- A triple above puts the level below the chart objective. -/
theorem lt_chartObjective_gramChartPoint {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1) {pick : Fin 3 → Fin 6}
    (hpick : Function.Injective pick) (hpd : (R.submatrix pick pick - 1).PosDef) :
    (∑ c, s c - 1) / 6 < chartObjective (gramChartPoint R s hconfig hW) :=
  ((lt_lambdaMinMat_gap_gramChartPoint_iff hconfig hW hpick).mpr hpd).trans_le
    (lambdaMinMat_gap_submatrix_le_chartObjective_of_injective _ hpick)

/-- **THE DICTIONARY FOR THE CHART OBJECTIVE, THE BOUND.**  The chart objective of the chart
point is `≤ level` iff no strictly increasing triple is above. -/
theorem chartObjective_gramChartPoint_le_iff {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1) :
    chartObjective (gramChartPoint R s hconfig hW) ≤ (∑ c, s c - 1) / 6
      ↔ ∀ pick : Fin 3 → Fin 6, StrictMono pick → ¬ (R.submatrix pick pick - 1).PosDef :=
  ⟨fun hle _ hpick hpd =>
    not_le.mpr (lt_chartObjective_gramChartPoint hconfig hW hpick.injective hpd) hle,
    chartObjective_gramChartPoint_le hconfig hW⟩

/-- **THE DICTIONARY FOR THE CHART OBJECTIVE, THE VALUE.**  The chart objective of the chart
point is the level iff no strictly increasing triple is above and one strictly increasing
triple has a positive semidefinite Gram gap.  Such a triple is tight. -/
theorem chartObjective_gramChartPoint_eq_iff {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hconfig : IsGramConfiguration R s) (hW : ∑ c, s c ≤ 1) :
    chartObjective (gramChartPoint R s hconfig hW) = (∑ c, s c - 1) / 6
      ↔ (∀ pick : Fin 3 → Fin 6, StrictMono pick → ¬ (R.submatrix pick pick - 1).PosDef) ∧
        ∃ pick : Fin 3 → Fin 6, StrictMono pick ∧ (R.submatrix pick pick - 1).PosSemidef := by
  constructor
  · intro heq
    refine ⟨(chartObjective_gramChartPoint_le_iff hconfig hW).mp heq.le, ?_⟩
    obtain ⟨selected, hmem, hsup⟩ := Finset.exists_mem_eq_sup'
      (chartCandidates_nonempty (rank_le_size_of_chartPoint (gramChartPoint R s hconfig hW)))
      fun selected => chartBlockValue 3
        (((gramChartPoint R s hconfig hW).chart, (gramChartPoint R s hconfig hW).weight) :
          (Fin 6 → Fin 6 → ℝ) × (Fin 6 → ℝ)) selected
    have hcard := (mem_chartCandidates_iff 6 3 selected).mp hmem
    have hvalue : chartObjective (gramChartPoint R s hconfig hW)
        = lambdaMinMat ((chartPointGap (gramChartPoint R s hconfig hW)).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)) := by
      rw [← chartBlockValue_chartConfig _ hcard]
      exact hsup
    refine ⟨selected.orderEmbOfFin hcard, (selected.orderEmbOfFin hcard).strictMono, ?_⟩
    rw [← le_lambdaMinMat_gap_gramChartPoint_iff hconfig hW
      (selected.orderEmbOfFin hcard).injective, ← hvalue, heq]
  · rintro ⟨hnot, pick, hpick, hpsd⟩
    exact le_antisymm (chartObjective_gramChartPoint_le hconfig hW hnot)
      (le_chartObjective_gramChartPoint hconfig hW hpick.injective hpsd)

/-! ## The weighted trace is an integer -/

/-- The trace of an idempotent real matrix is a natural number: it is the dimension of the
range. -/
theorem exists_nat_trace_of_mul_self {size : ℕ} {P : Matrix (Fin size) (Fin size) ℝ}
    (hP : P * P = P) : ∃ count : ℕ, P.trace = count := by
  have hidem : IsIdempotentElem (Matrix.toLin' P) := by
    show Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  refine ⟨Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)), ?_⟩
  rw [← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace

/-- **THE WEIGHTED TRACE IS AN INTEGER.**  If `R diag(s) R = R` with weights `s_c ≥ 0`, the
weighted trace `Σ s_c R_cc` is a natural number: it is the trace of the idempotent matrix
`D^(1/2) R D^(1/2)`. -/
theorem exists_nat_sum_mul_diag {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 ≤ s c) (hidem : R * Matrix.diagonal s * R = R) :
    ∃ count : ℕ, ∑ c, s c * R c c = count := by
  obtain ⟨count, hcount⟩ := exists_nat_trace_of_mul_self (gramChart_mul_self hs hidem)
  exact ⟨count, by rw [← hcount, trace_gramChart R hs]⟩

/-! ## A gauge change of a Gram configuration -/

/-- **A GAUGE CHANGE OF A GRAM CONFIGURATION.**  Let `(R, q)` be a Gram configuration and let
`lam_c > 0`.  Then `(Λ R Λ, q_c / lam_c²)` with `Λ := diag lam` is a Gram configuration.  In
the vector form the vectors are `lam_c y_c`. -/
theorem IsGramConfiguration.gauge {R : Matrix (Fin 6) (Fin 6) ℝ} {q : Fin 6 → ℝ}
    (h : IsGramConfiguration R q) {lam : Fin 6 → ℝ} (hlam : ∀ c, 0 < lam c) :
    IsGramConfiguration (Matrix.diagonal lam * R * Matrix.diagonal lam)
      (fun c => q c / lam c ^ 2) where
  weight_pos := fun c => div_pos (h.weight_pos c) (pow_pos (hlam c) 2)
  isSymm := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, h.isSymm,
      Matrix.mul_assoc]
  mul_diagonal_mul := by
    have hmid : Matrix.diagonal lam * Matrix.diagonal (fun c => q c / lam c ^ 2)
        * Matrix.diagonal lam = Matrix.diagonal q := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun c => ?_)
      have hne := (hlam c).ne'
      field_simp
    calc Matrix.diagonal lam * R * Matrix.diagonal lam
          * Matrix.diagonal (fun c => q c / lam c ^ 2)
          * (Matrix.diagonal lam * R * Matrix.diagonal lam)
        = Matrix.diagonal lam * (R * (Matrix.diagonal lam
            * Matrix.diagonal (fun c => q c / lam c ^ 2) * Matrix.diagonal lam) * R)
            * Matrix.diagonal lam := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam * R * Matrix.diagonal lam := by rw [hmid, h.mul_diagonal_mul]
  sum_mul_diag := by
    rw [← h.sum_mul_diag]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hne := (hlam c).ne'
    field_simp

/-- The block of a triple in a gauge: `(Λ R Λ)[C] - 1 = Λ_C (R[C] - Λ_C⁻²) Λ_C`. -/
theorem gauge_submatrix_sub_one (R : Matrix (Fin 6) (Fin 6) ℝ) {lam : Fin 6 → ℝ}
    (hlam : ∀ c, lam c ≠ 0) (pick : Fin 3 → Fin 6) :
    (Matrix.diagonal lam * R * Matrix.diagonal lam).submatrix pick pick - 1
      = Matrix.diagonal (fun i => lam (pick i))
          * (R.submatrix pick pick - Matrix.diagonal fun i => (lam (pick i) ^ 2)⁻¹)
          * Matrix.diagonal (fun i => lam (pick i)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    have hne := hlam (pick i)
    field_simp
  · rw [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    ring

/-- A diagonal matrix with nonzero entries is invertible. -/
theorem isUnit_diagonal_of_ne_zero {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

/-- A real diagonal matrix is its own star. -/
theorem star_diagonal_real (d : Fin 3 → ℝ) : star (Matrix.diagonal d) = Matrix.diagonal d := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.diagonal_transpose]

/-- A triple is above in a gauge iff `R[C] - Λ_C⁻²` is positive definite. -/
theorem posDef_gauge_iff (R : Matrix (Fin 6) (Fin 6) ℝ) {lam : Fin 6 → ℝ}
    (hlam : ∀ c, 0 < lam c) (pick : Fin 3 → Fin 6) :
    ((Matrix.diagonal lam * R * Matrix.diagonal lam).submatrix pick pick - 1).PosDef
      ↔ (R.submatrix pick pick - Matrix.diagonal fun i => (lam (pick i) ^ 2)⁻¹).PosDef := by
  rw [gauge_submatrix_sub_one R (fun c => (hlam c).ne') pick]
  have h := Matrix.IsUnit.posDef_star_right_conjugate_iff
    (x := R.submatrix pick pick - Matrix.diagonal fun i => (lam (pick i) ^ 2)⁻¹)
    (isUnit_diagonal_of_ne_zero fun i => (hlam (pick i)).ne')
  rw [star_diagonal_real] at h
  exact h

/-- The gap of a triple in a gauge is positive semidefinite iff `R[C] - Λ_C⁻²` is. -/
theorem posSemidef_gauge_iff (R : Matrix (Fin 6) (Fin 6) ℝ) {lam : Fin 6 → ℝ}
    (hlam : ∀ c, 0 < lam c) (pick : Fin 3 → Fin 6) :
    ((Matrix.diagonal lam * R * Matrix.diagonal lam).submatrix pick pick - 1).PosSemidef
      ↔ (R.submatrix pick pick
          - Matrix.diagonal fun i => (lam (pick i) ^ 2)⁻¹).PosSemidef := by
  rw [gauge_submatrix_sub_one R (fun c => (hlam c).ne') pick]
  have h := Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (x := R.submatrix pick pick - Matrix.diagonal fun i => (lam (pick i) ^ 2)⁻¹)
    (isUnit_diagonal_of_ne_zero fun i => (hlam (pick i)).ne')
  rw [star_diagonal_real] at h
  exact h

/-- A product `d * x * d` with `d ≠ 0` is zero iff `x` is zero. -/
theorem mul_mul_self_eq_zero_iff {d x : ℝ} (hd : d ≠ 0) : d * x * d = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hd
      · exact h''
    · exact absurd h' hd
  · intro h
    rw [h, mul_zero, zero_mul]

/-- The gap of a triple in a gauge is singular iff `R[C] - Λ_C⁻²` is singular. -/
theorem det_gauge_eq_zero_iff (R : Matrix (Fin 6) (Fin 6) ℝ) {lam : Fin 6 → ℝ}
    (hlam : ∀ c, 0 < lam c) (pick : Fin 3 → Fin 6) :
    ((Matrix.diagonal lam * R * Matrix.diagonal lam).submatrix pick pick - 1).det = 0
      ↔ (R.submatrix pick pick - Matrix.diagonal fun i => (lam (pick i) ^ 2)⁻¹).det = 0 := by
  have hdet : (Matrix.diagonal fun i => lam (pick i)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hlam (pick i)).ne'
  rw [gauge_submatrix_sub_one R (fun c => (hlam c).ne') pick, Matrix.det_mul, Matrix.det_mul]
  exact mul_mul_self_eq_zero_iff hdet

/-- The block of a triple of `C + diag(s / q)` minus the gauge diagonal is the block of
`C`.  The gauge is `lam_c := √(q_c / s_c)`. -/
theorem cosine_submatrix_sub_diagonal (C : Matrix (Fin 6) (Fin 6) ℝ) {q s : Fin 6 → ℝ}
    (hq : ∀ c, 0 < q c) (hs : ∀ c, 0 < s c) {pick : Fin 3 → Fin 6}
    (hpick : Function.Injective pick) :
    (C + Matrix.diagonal fun c => s c / q c).submatrix pick pick
        - Matrix.diagonal (fun i => (Real.sqrt (q (pick i) / s (pick i)) ^ 2)⁻¹)
      = C.submatrix pick pick := by
  ext i j
  rw [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      Real.sq_sqrt (div_pos (hq (pick i)) (hs (pick i))).le, inv_div]
    ring
  · rw [Matrix.diagonal_apply_ne _ (fun h => hij (hpick h)), Matrix.diagonal_apply_ne _ hij]
    ring

/-! ## The cosine gauge: the Parseval identity as 21 scalar equations -/

/-- The diagonal entry of `R diag(q) R` for `R := C + diag(s / q)`, with `C` symmetric of
the unit diagonal. -/
theorem cosine_mul_diagonal_mul_apply_self {C : Matrix (Fin 6) (Fin 6) ℝ} {q s : Fin 6 → ℝ}
    (hsymm : Cᵀ = C) (hdiag : ∀ c, C c c = 1) (c : Fin 6) :
    ((C + Matrix.diagonal fun c => s c / q c) * Matrix.diagonal q
        * (C + Matrix.diagonal fun c => s c / q c)) c c
      = (1 + s c / q c) * q c * (1 + s c / q c)
        + ∑ d ∈ Finset.univ.erase c, q d * C c d ^ 2 := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
  have hrest : ∀ d ∈ Finset.univ.erase c,
      ((C + Matrix.diagonal fun c => s c / q c) * Matrix.diagonal q) c d
          * (C + Matrix.diagonal fun c => s c / q c) d c
        = q d * C c d ^ 2 := by
    intro d hd
    have hdc : d ≠ c := Finset.ne_of_mem_erase hd
    have hsym : C d c = C c d := by
      have h := congrFun (congrFun hsymm c) d
      rwa [Matrix.transpose_apply] at h
    rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ (Ne.symm hdc), Matrix.diagonal_apply_ne _ hdc, add_zero,
      add_zero, hsym]
    ring
  rw [Finset.sum_congr rfl hrest, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.diagonal_apply_eq, hdiag]

/-- The entry of two distinct labels of `R diag(q) R` for `R := C + diag(s / q)`, with `C`
of the unit diagonal. -/
theorem cosine_mul_diagonal_mul_apply_of_ne {C : Matrix (Fin 6) (Fin 6) ℝ} {q s : Fin 6 → ℝ}
    (hq : ∀ c, q c ≠ 0) (hdiag : ∀ c, C c c = 1) {c d : Fin 6} (hcd : c ≠ d) :
    ((C + Matrix.diagonal fun c => s c / q c) * Matrix.diagonal q
        * (C + Matrix.diagonal fun c => s c / q c)) c d
      = C c d * (q c + s c + q d + s d)
        + ∑ g ∈ (Finset.univ.erase c).erase d, q g * C c g * C g d := by
  have hdmem : d ∈ Finset.univ.erase c :=
    Finset.mem_erase.mpr ⟨Ne.symm hcd, Finset.mem_univ d⟩
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase (Finset.univ.erase c) _ hdmem]
  have hrest : ∀ g ∈ (Finset.univ.erase c).erase d,
      ((C + Matrix.diagonal fun c => s c / q c) * Matrix.diagonal q) c g
          * (C + Matrix.diagonal fun c => s c / q c) g d
        = q g * C c g * C g d := by
    intro g hg
    have hgd : g ≠ d := Finset.ne_of_mem_erase hg
    have hgc : g ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)
    rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ (Ne.symm hgc), Matrix.diagonal_apply_ne _ hgd, add_zero,
      add_zero]
    ring
  rw [Finset.sum_congr rfl hrest]
  have hc := hq c
  have hd := hq d
  simp only [Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ hcd, hdiag, add_zero]
  field_simp
  ring

/-- **THE PARSEVAL IDENTITY IN THE COSINE GAUGE IS 21 SCALAR EQUATIONS.**  Let `C` be a
symmetric matrix with a unit diagonal and let each `q_c` be nonzero.  The identity
`R diag(q) R = R` for `R := C + diag(s / q)` holds iff these equations hold: the six
diagonal equations `(q_c + s_c)(1 - q_c - s_c) = q_c Σ_(d ≠ c) q_d C_cd²`, and for each two
distinct labels the equation
`C_cd (q_c + s_c + q_d + s_d - 1) + Σ_(g ≠ c, d) q_g C_cg C_gd = 0`.  The second family is
symmetric in `c, d`, so it is 15 equations. -/
theorem cosine_mul_diagonal_mul_iff {C : Matrix (Fin 6) (Fin 6) ℝ} {q s : Fin 6 → ℝ}
    (hq : ∀ c, q c ≠ 0) (hsymm : Cᵀ = C) (hdiag : ∀ c, C c c = 1) :
    (C + Matrix.diagonal fun c => s c / q c) * Matrix.diagonal q
          * (C + Matrix.diagonal fun c => s c / q c)
        = C + Matrix.diagonal (fun c => s c / q c)
      ↔ (∀ c, (q c + s c) * (1 - q c - s c)
            = q c * ∑ d ∈ Finset.univ.erase c, q d * C c d ^ 2) ∧
        ∀ c d, c ≠ d → C c d * (q c + s c + q d + s d - 1)
          + ∑ g ∈ (Finset.univ.erase c).erase d, q g * C c g * C g d = 0 := by
  constructor
  · intro h
    refine ⟨fun c => ?_, fun c d hcd => ?_⟩
    · have hentry := congrFun (congrFun h c) c
      rw [cosine_mul_diagonal_mul_apply_self hsymm hdiag, Matrix.add_apply,
        Matrix.diagonal_apply_eq, hdiag] at hentry
      have hqc := hq c
      have hrest : ∑ d ∈ Finset.univ.erase c, q d * C c d ^ 2
          = (1 + s c / q c) - (1 + s c / q c) * q c * (1 + s c / q c) := by linarith
      rw [hrest]
      field_simp
      ring
    · have hentry := congrFun (congrFun h c) d
      rw [cosine_mul_diagonal_mul_apply_of_ne hq hdiag hcd, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ hcd, add_zero] at hentry
      linarith
  · rintro ⟨hdiagEq, hoffEq⟩
    ext c d
    by_cases hcd : c = d
    · subst hcd
      rw [cosine_mul_diagonal_mul_apply_self hsymm hdiag, Matrix.add_apply,
        Matrix.diagonal_apply_eq, hdiag]
      have hqc := hq c
      have hrest : ∑ d ∈ Finset.univ.erase c, q d * C c d ^ 2
          = (q c + s c) * (1 - q c - s c) / q c := by
        rw [eq_div_iff hqc, hdiagEq c]
        ring
      rw [hrest]
      field_simp
      ring
    · rw [cosine_mul_diagonal_mul_apply_of_ne hq hdiag hcd, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ hcd, add_zero]
      linarith [hoffEq c d hcd]

/-- The equation of two distinct labels of the cosine gauge is symmetric in the two labels,
for a symmetric matrix `C`. -/
theorem cosine_offDiag_symm {C : Matrix (Fin 6) (Fin 6) ℝ} {q s : Fin 6 → ℝ}
    (hsymm : Cᵀ = C) {c d : Fin 6}
    (h : C d c * (q d + s d + q c + s c - 1)
      + ∑ g ∈ (Finset.univ.erase d).erase c, q g * C d g * C g c = 0) :
    C c d * (q c + s c + q d + s d - 1)
      + ∑ g ∈ (Finset.univ.erase c).erase d, q g * C c g * C g d = 0 := by
  have hflip : ∀ i j, C i j = C j i := fun i j => by
    have hij := congrFun (congrFun hsymm i) j
    rw [Matrix.transpose_apply] at hij
    exact hij.symm
  have hsum : ∑ g ∈ (Finset.univ.erase d).erase c, q g * C c g * C g d
      = ∑ g ∈ (Finset.univ.erase d).erase c, q g * C d g * C g c :=
    Finset.sum_congr rfl fun g _ => by
      rw [hflip c g, hflip g d]
      ring
  rw [Finset.erase_right_comm, hsum, hflip c d]
  linarith

/-! ## The vector form of a configuration -/

/-- The Gram matrix of six vectors of `ℝ³`: the entry `(c, d)` is `a_c · a_d`. -/
def configGram (a : Fin 6 → Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of a * (Matrix.of a)ᵀ

/-- The entries of the Gram matrix of six vectors. -/
theorem configGram_apply (a : Fin 6 → Fin 3 → ℝ) (c d : Fin 6) :
    configGram a c d = a c ⬝ᵥ a d := rfl

/-- The weighted frame operator in the matrix form: `Aᵀ diag(s) A = Σ s_c a_c a_cᵀ`. -/
theorem transpose_mul_diagonal_mul_of (a : Fin 6 → Fin 3 → ℝ) (s : Fin 6 → ℝ) :
    (Matrix.of a)ᵀ * Matrix.diagonal s * Matrix.of a = ∑ c, s c • atomMatrix (a c) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply,
    Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- **THE GRAM MATRIX OF A CONFIGURATION OF VECTORS IS A GRAM CONFIGURATION.**  The Parseval
identity `Σ s_c a_c a_cᵀ = 1` gives `R diag(s) R = R` and `Σ s_c R_cc = 3`. -/
theorem isGramConfiguration_configGram {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hpars : ∑ c, s c • atomMatrix (a c) = 1) :
    IsGramConfiguration (configGram a) s where
  weight_pos := hs
  isSymm := by rw [configGram, Matrix.transpose_mul, Matrix.transpose_transpose]
  mul_diagonal_mul := by
    have h := transpose_mul_diagonal_mul_of a s
    rw [hpars] at h
    calc configGram a * Matrix.diagonal s * configGram a
        = Matrix.of a * ((Matrix.of a)ᵀ * Matrix.diagonal s * Matrix.of a)
            * (Matrix.of a)ᵀ := by
          simp only [configGram, Matrix.mul_assoc]
      _ = configGram a := by rw [h, Matrix.mul_one, configGram]
  sum_mul_diag := by
    have h := congrArg Matrix.trace hpars
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
    have e : ∀ c, s c * configGram a c c = Matrix.trace (s c • atomMatrix (a c)) := by
      intro c
      rw [Matrix.trace_smul, trace_atomMatrix, leverageOf_eq_dotProduct, smul_eq_mul,
        configGram_apply]
    rw [Finset.sum_congr rfl fun c _ => e c, h]
    norm_num

/-- **A GRAM CONFIGURATION IS THE GRAM MATRIX OF A CONFIGURATION OF VECTORS.**  The matrix
`D^(1/2) R D^(1/2)` is a symmetric idempotent matrix of the trace three.  It is `V Vᵀ` with
`Vᵀ V = 1` (`Gtz.exists_orthonormalFrame_of_symmetric_idempotent`).  The vectors
`a_c := v_c / √s_c` have the Gram matrix `R` and the Parseval identity.  So the Gram form
and the vector form of a configuration are the same object. -/
theorem IsGramConfiguration.exists_vectors {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ}
    (h : IsGramConfiguration R s) :
    ∃ a : Fin 6 → Fin 3 → ℝ, configGram a = R ∧ ∑ c, s c • atomMatrix (a c) = 1 := by
  have hs : ∀ c, 0 ≤ s c := fun c => (h.weight_pos c).le
  have hsym : (sqrtDiag s * R * sqrtDiag s)ᵀ = sqrtDiag s * R * sqrtDiag s := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, sqrtDiag_transpose, h.isSymm,
      Matrix.mul_assoc]
  have htrace : Matrix.trace (sqrtDiag s * R * sqrtDiag s) = ((3 : ℕ) : ℝ) := by
    rw [trace_gramChart R hs, h.sum_mul_diag]
    norm_num
  obtain ⟨frame, hortho, hframe⟩ := exists_orthonormalFrame_of_symmetric_idempotent _ hsym
    (gramChart_mul_self hs h.mul_diagonal_mul) htrace
  refine ⟨fun c => (Real.sqrt (s c))⁻¹ • frame c, ?_, ?_⟩
  · ext c d
    have hcd : frame c ⬝ᵥ frame d = (sqrtDiag s * R * sqrtDiag s) c d := by
      rw [← hframe]
      rfl
    rw [configGram_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hcd,
      sqrtDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hc := (Real.sqrt_pos.mpr (h.weight_pos c)).ne'
    have hd := (Real.sqrt_pos.mpr (h.weight_pos d)).ne'
    field_simp
  · rw [← hortho, transpose_mul_self_eq_sum_rows]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [atomMatrix_smul, smul_smul, inv_pow, Real.sq_sqrt (hs c),
      mul_inv_cancel₀ (h.weight_pos c).ne', one_smul]

/-- The square matrix with the three rows `a (pick i)`. -/
def pickRows (a : Fin 6 → Fin 3 → ℝ) (pick : Fin 3 → Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i => a (pick i)

/-- The Gram block of a triple is the product of the row matrix and its transpose. -/
theorem configGram_submatrix (a : Fin 6 → Fin 3 → ℝ) (pick : Fin 3 → Fin 6) :
    (configGram a).submatrix pick pick = pickRows a pick * (pickRows a pick)ᵀ := by
  ext i j
  rfl

/-- The gap of a triple of vectors is the transpose product of the row matrix minus one. -/
theorem transpose_mul_pickRows_sub_one (a : Fin 6 → Fin 3 → ℝ) (pick : Fin 3 → Fin 6) :
    (pickRows a pick)ᵀ * pickRows a pick - 1
      = lightTripleGap (a (pick 0)) (a (pick 1)) (a (pick 2)) := by
  rw [transpose_mul_self_eq_sum_rows, Fin.sum_univ_three, lightTripleGap]
  rfl

/-- The Gram block of a triple is above one iff the gap of the triple is positive
definite. -/
theorem posDef_gramBlock_iff (a : Fin 6 → Fin 3 → ℝ) (pick : Fin 3 → Fin 6) :
    ((configGram a).submatrix pick pick - 1).PosDef
      ↔ (lightTripleGap (a (pick 0)) (a (pick 1)) (a (pick 2))).PosDef := by
  rw [configGram_submatrix, ← transpose_mul_pickRows_sub_one]
  exact (posDef_transpose_mul_sub_one_comm _).symm

/-- The Gram block of a triple minus one is positive semidefinite iff the gap of the triple
is positive semidefinite. -/
theorem posSemidef_gramBlock_iff (a : Fin 6 → Fin 3 → ℝ) (pick : Fin 3 → Fin 6) :
    ((configGram a).submatrix pick pick - 1).PosSemidef
      ↔ (lightTripleGap (a (pick 0)) (a (pick 1)) (a (pick 2))).PosSemidef := by
  rw [configGram_submatrix, ← transpose_mul_pickRows_sub_one]
  exact (posSemidef_transpose_mul_sub_one_comm _).symm

/-- The Gram block of a triple minus one and the gap of the triple have the same
determinant. -/
theorem det_gramBlock_sub_one (a : Fin 6 → Fin 3 → ℝ) (pick : Fin 3 → Fin 6) :
    ((configGram a).submatrix pick pick - 1).det
      = (lightTripleGap (a (pick 0)) (a (pick 1)) (a (pick 2))).det := by
  rw [configGram_submatrix, ← transpose_mul_pickRows_sub_one, det_transpose_mul_sub_one_comm]

/-- The chart point of a configuration of vectors with a weight sum that is not above one:
the chart point of its Gram matrix (`Gtz.CruxLever.gramChartPoint`). -/
noncomputable def configChartPoint (a : Fin 6 → Fin 3 → ℝ) (s : Fin 6 → ℝ)
    (hs : ∀ c, 0 < s c) (hpars : ∑ c, s c • atomMatrix (a c) = 1) (hW : ∑ c, s c ≤ 1) :
    ChartPoint 6 3 :=
  gramChartPoint (configGram a) s (isGramConfiguration_configGram hs hpars) hW

/-- **L1: THE CHART POINT OF A CONFIGURATION.**  Six vectors `a_c` and weights `s_c > 0` with
the Parseval identity and `Σ s_c ≤ 1` give a chart point.  Its weights are `s_c - level` with
`level := (Σ s_c - 1) / 6`.  Its chart has the entries `√s_c (a_c · a_d) √s_d`.  The block of
a triple `C` in its gap is `D_C^(1/2) (A_C A_Cᵀ - 1) D_C^(1/2) + level`.  The witness is
`Gtz.CruxLever.configChartPoint`. -/
theorem exists_chartPoint_of_config {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hpars : ∑ c, s c • atomMatrix (a c) = 1) (hW : ∑ c, s c ≤ 1) :
    ∃ point : ChartPoint 6 3,
      (∀ c, point.weight c = s c - (∑ c', s c' - 1) / 6) ∧
      (∀ c d, point.chart c d = Real.sqrt (s c) * (a c ⬝ᵥ a d) * Real.sqrt (s d)) ∧
      ∀ pick : Fin 3 → Fin 6, Function.Injective pick →
        (chartPointGap point).submatrix pick pick
          = sqrtDiag (fun i => s (pick i)) * (pickRows a pick * (pickRows a pick)ᵀ - 1)
              * sqrtDiag (fun i => s (pick i))
            + ((∑ c, s c - 1) / 6) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨configChartPoint a s hs hpars hW, fun _ => rfl,
    fun c d => gramChartPoint_chart_apply _ hW c d, fun pick hpick => ?_⟩
  rw [← configGram_submatrix]
  exact gap_submatrix_gramChartPoint _ hW hpick

/-- **L2 FOR THE TRIPLES IN THE INCREASING SEQUENCE.**  If no triple `i < j < k` has a
positive definite gap, the chart objective of the chart point of the configuration is
`≤ (Σ s_c - 1) / 6`. -/
theorem chartObjective_le_of_no_triple_above_of_lt {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hpars : ∑ c, s c • atomMatrix (a c) = 1) (hW : ∑ c, s c ≤ 1)
    (hnot : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a i) (a j) (a k)).PosDef) :
    chartObjective (configChartPoint a s hs hpars hW) ≤ (∑ c, s c - 1) / 6 :=
  chartObjective_gramChartPoint_le _ hW fun pick hpick hpd =>
    hnot (pick 0) (pick 1) (pick 2) (hpick (by decide)) (hpick (by decide))
      ((posDef_gramBlock_iff a pick).mp hpd)

/-- **L2: THE CHART OBJECTIVE OF A CONFIGURATION WITH NO TRIPLE ABOVE.**  If no triple of
distinct labels has a positive definite gap, the chart objective of the chart point of the
configuration is `≤ (Σ s_c - 1) / 6`. -/
theorem chartObjective_le_of_no_triple_above {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hpars : ∑ c, s c • atomMatrix (a c) = 1) (hW : ∑ c, s c ≤ 1)
    (hnot : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      ¬ (lightTripleGap (a i) (a j) (a k)).PosDef) :
    chartObjective (configChartPoint a s hs hpars hW) ≤ (∑ c, s c - 1) / 6 :=
  chartObjective_le_of_no_triple_above_of_lt hs hpars hW fun i j k hij hjk =>
    hnot i j k hij.ne (hij.trans hjk).ne hjk.ne

/-- **THE DICTIONARY FOR A CONFIGURATION OF VECTORS, THE BOUND.**  The chart objective of the
chart point of a configuration is `≤ (Σ s_c - 1) / 6` iff no triple `i < j < k` has a
positive definite gap. -/
theorem chartObjective_configChartPoint_le_iff {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hpars : ∑ c, s c • atomMatrix (a c) = 1) (hW : ∑ c, s c ≤ 1) :
    chartObjective (configChartPoint a s hs hpars hW) ≤ (∑ c, s c - 1) / 6
      ↔ ∀ i j k : Fin 6, i < j → j < k → ¬ (lightTripleGap (a i) (a j) (a k)).PosDef := by
  refine ⟨fun hle i j k hij hjk hpd => ?_,
    chartObjective_le_of_no_triple_above_of_lt hs hpars hW⟩
  exact not_le.mpr (lt_chartObjective_gramChartPoint (isGramConfiguration_configGram hs hpars)
    hW (LightAtom.vec3_injective hij.ne (hij.trans hjk).ne hjk.ne)
    ((posDef_gramBlock_iff a ![i, j, k]).mpr hpd)) hle

/-- **THE DICTIONARY FOR A CONFIGURATION OF VECTORS, THE VALUE.**  If no triple `i < j < k`
has a positive definite gap and one triple of distinct labels has a positive semidefinite
gap, the chart objective of the chart point of the configuration is `(Σ s_c - 1) / 6`. -/
theorem chartObjective_configChartPoint_eq {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hpars : ∑ c, s c • atomMatrix (a c) = 1) (hW : ∑ c, s c ≤ 1)
    (hnot : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a i) (a j) (a k)).PosDef)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hpsd : (lightTripleGap (a x) (a y) (a z)).PosSemidef) :
    chartObjective (configChartPoint a s hs hpars hW) = (∑ c, s c - 1) / 6 :=
  le_antisymm (chartObjective_le_of_no_triple_above_of_lt hs hpars hW hnot)
    (le_chartObjective_gramChartPoint (isGramConfiguration_configGram hs hpars) hW
      (LightAtom.vec3_injective hxy hxz hyz) ((posSemidef_gramBlock_iff a ![x, y, z]).mpr hpsd))

/-! ## The cosine gauge of a configuration of vectors -/

/-- The cosine matrix of six vectors with the square norms above one:
`C := Λ⁻¹ (R - 1) Λ⁻¹` with `R` the Gram matrix and `Λ := diag ρ`, `ρ_c := √(|a_c|² - 1)`.
The entry of two distinct labels is `a_c · a_d / (ρ_c ρ_d)`.  This is the cosine of the angle
model (`Gtz.AngleModel.IsUnitHub` has the same numbers `ρ`). -/
noncomputable def cosineMatrix (a : Fin 6 → Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal (fun c => (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹) * (configGram a - 1)
    * Matrix.diagonal (fun c => (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹)

/-- The weights of the cosine gauge: `q_c := s_c (|a_c|² - 1)`. -/
def cosineWeight (a : Fin 6 → Fin 3 → ℝ) (s : Fin 6 → ℝ) (c : Fin 6) : ℝ :=
  s c * (a c ⬝ᵥ a c - 1)

/-- The entries of the cosine matrix. -/
theorem cosineMatrix_apply (a : Fin 6 → Fin 3 → ℝ) (c d : Fin 6) :
    cosineMatrix a c d = (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹
      * (a c ⬝ᵥ a d - (1 : Matrix (Fin 6) (Fin 6) ℝ) c d)
      * (Real.sqrt (a d ⬝ᵥ a d - 1))⁻¹ := by
  rw [cosineMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply,
    configGram_apply]

/-- The cosine matrix has a unit diagonal. -/
theorem cosineMatrix_apply_self {a : Fin 6 → Fin 3 → ℝ} {c : Fin 6} (hn : 1 < a c ⬝ᵥ a c) :
    cosineMatrix a c c = 1 := by
  rw [cosineMatrix_apply, Matrix.one_apply_eq]
  have hpos := sub_pos.mpr hn
  have hne := (Real.sqrt_pos.mpr hpos).ne'
  have hr := Real.mul_self_sqrt hpos.le
  set r := Real.sqrt (a c ⬝ᵥ a c - 1) with hrdef
  rw [← hr]
  field_simp

/-- The entry of two distinct labels of the cosine matrix is `a_c · a_d / (ρ_c ρ_d)`. -/
theorem cosineMatrix_apply_of_ne (a : Fin 6 → Fin 3 → ℝ) {c d : Fin 6} (hcd : c ≠ d) :
    cosineMatrix a c d = a c ⬝ᵥ a d
      / (Real.sqrt (a c ⬝ᵥ a c - 1) * Real.sqrt (a d ⬝ᵥ a d - 1)) := by
  rw [cosineMatrix_apply, Matrix.one_apply_ne hcd, sub_zero, div_eq_mul_inv, mul_inv]
  ring

/-- The cosine weights have the sum `3 - Σ s_c`. -/
theorem sum_cosineWeight {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ} (hs : ∀ c, 0 < s c)
    (hpars : ∑ c, s c • atomMatrix (a c) = 1) :
    ∑ c, cosineWeight a s c = 3 - ∑ c, s c := by
  have h := (isGramConfiguration_configGram hs hpars).sum_mul_diag
  simp only [configGram_apply] at h
  simp only [cosineWeight, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [h]

/-- **THE COSINE GAUGE OF A CONFIGURATION IS A GRAM CONFIGURATION.**  Let `(a, s)` be a
configuration with each square norm above one.  With `C` the cosine matrix and `q` the
cosine weights, `(C + diag(s / q), q)` is a Gram configuration.  This is the gauge
`lam_c = 1 / ρ_c` of the Gram matrix of the vectors. -/
theorem isGramConfiguration_cosine {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hn : ∀ c, 1 < a c ⬝ᵥ a c) :
    IsGramConfiguration (cosineMatrix a + Matrix.diagonal fun c => s c / cosineWeight a s c)
      (cosineWeight a s) := by
  have hpos : ∀ c, 0 < a c ⬝ᵥ a c - 1 := fun c => sub_pos.mpr (hn c)
  have hμ : ∀ c, 0 < (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹ := fun c =>
    inv_pos.mpr (Real.sqrt_pos.mpr (hpos c))
  have hμsq : ∀ c, (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹ ^ 2 = (a c ⬝ᵥ a c - 1)⁻¹ := fun c => by
    rw [inv_pow, Real.sq_sqrt (hpos c).le]
  have hg := (isGramConfiguration_configGram hs hpars).gauge hμ
  have hw : (fun c => s c / (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹ ^ 2) = cosineWeight a s := by
    funext c
    rw [hμsq c, div_inv_eq_mul, cosineWeight]
  have hd : (Matrix.diagonal fun c => s c / cosineWeight a s c)
      = Matrix.diagonal fun c => (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹
        * (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹ := by
    refine congrArg Matrix.diagonal (funext fun c => ?_)
    rw [← pow_two, hμsq c, cosineWeight]
    have hsne := (hs c).ne'
    have hne := (hpos c).ne'
    field_simp
  have hm : Matrix.diagonal (fun c => (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹) * configGram a
        * Matrix.diagonal (fun c => (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹)
      = cosineMatrix a + Matrix.diagonal fun c => s c / cosineWeight a s c := by
    rw [cosineMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.diagonal_mul_diagonal, hd, sub_add_cancel]
  rw [hw, hm] at hg
  exact hg

/-- The block of a triple of the cosine matrix is `Λ_C⁻¹ (R[C] - 1) Λ_C⁻¹`. -/
theorem cosineMatrix_submatrix (a : Fin 6 → Fin 3 → ℝ) {pick : Fin 3 → Fin 6}
    (hpick : Function.Injective pick) :
    (cosineMatrix a).submatrix pick pick
      = Matrix.diagonal (fun i => (Real.sqrt (a (pick i) ⬝ᵥ a (pick i) - 1))⁻¹)
          * ((configGram a).submatrix pick pick - 1)
          * Matrix.diagonal (fun i => (Real.sqrt (a (pick i) ⬝ᵥ a (pick i) - 1))⁻¹) := by
  ext i j
  rw [Matrix.submatrix_apply, cosineMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.sub_apply, Matrix.submatrix_apply, configGram_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne fun h => hij (hpick h)]

/-- The block of a triple of the cosine matrix is positive semidefinite iff the gap of the
triple is positive semidefinite. -/
theorem posSemidef_cosineBlock_iff {a : Fin 6 → Fin 3 → ℝ} (hn : ∀ c, 1 < a c ⬝ᵥ a c)
    {pick : Fin 3 → Fin 6} (hpick : Function.Injective pick) :
    ((cosineMatrix a).submatrix pick pick).PosSemidef
      ↔ (lightTripleGap (a (pick 0)) (a (pick 1)) (a (pick 2))).PosSemidef := by
  rw [cosineMatrix_submatrix a hpick, ← posSemidef_gramBlock_iff]
  have h := Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (x := (configGram a).submatrix pick pick - 1)
    (isUnit_diagonal_of_ne_zero (d := fun i => (Real.sqrt (a (pick i) ⬝ᵥ a (pick i) - 1))⁻¹)
      fun i => inv_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr (hn (pick i)))).ne')
  rw [star_diagonal_real] at h
  exact h

/-- The block of a triple of the cosine matrix is positive definite iff the gap of the
triple is positive definite. -/
theorem posDef_cosineBlock_iff {a : Fin 6 → Fin 3 → ℝ} (hn : ∀ c, 1 < a c ⬝ᵥ a c)
    {pick : Fin 3 → Fin 6} (hpick : Function.Injective pick) :
    ((cosineMatrix a).submatrix pick pick).PosDef
      ↔ (lightTripleGap (a (pick 0)) (a (pick 1)) (a (pick 2))).PosDef := by
  rw [cosineMatrix_submatrix a hpick, ← posDef_gramBlock_iff]
  have h := Matrix.IsUnit.posDef_star_right_conjugate_iff
    (x := (configGram a).submatrix pick pick - 1)
    (isUnit_diagonal_of_ne_zero (d := fun i => (Real.sqrt (a (pick i) ⬝ᵥ a (pick i) - 1))⁻¹)
      fun i => inv_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr (hn (pick i)))).ne')
  rw [star_diagonal_real] at h
  exact h

/-- The block of a triple of the cosine matrix is singular iff the gap of the triple is
singular. -/
theorem det_cosineBlock_eq_zero_iff {a : Fin 6 → Fin 3 → ℝ} (hn : ∀ c, 1 < a c ⬝ᵥ a c)
    {pick : Fin 3 → Fin 6} (hpick : Function.Injective pick) :
    ((cosineMatrix a).submatrix pick pick).det = 0
      ↔ (lightTripleGap (a (pick 0)) (a (pick 1)) (a (pick 2))).det = 0 := by
  have hdet : (Matrix.diagonal fun i =>
      (Real.sqrt (a (pick i) ⬝ᵥ a (pick i) - 1))⁻¹).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      inv_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr (hn (pick i)))).ne'
  rw [cosineMatrix_submatrix a hpick, Matrix.det_mul, Matrix.det_mul, det_gramBlock_sub_one]
  exact mul_mul_self_eq_zero_iff hdet

/-- The block of a triple of the cosine matrix is tight iff the gap of the triple is
tight. -/
theorem isTightGap_cosineBlock_iff {a : Fin 6 → Fin 3 → ℝ} (hn : ∀ c, 1 < a c ⬝ᵥ a c)
    {pick : Fin 3 → Fin 6} (hpick : Function.Injective pick) :
    IsTightGap ((cosineMatrix a).submatrix pick pick)
      ↔ IsTightGap (lightTripleGap (a (pick 0)) (a (pick 1)) (a (pick 2))) := by
  rw [IsTightGap, IsTightGap, posSemidef_cosineBlock_iff hn hpick,
    det_cosineBlock_eq_zero_iff hn hpick]

/-! ## The cosine gauge is an involution -/

/-- The vectors of the cosine gauge: `b_c := a_c / ρ_c` with `ρ_c := √(|a_c|² - 1)`.  With
the cosine weights `q` they are the objects `(b_c, q_c)` of the charts of the classes: the
dot product of two distinct vectors is the cosine, and `s_c = q_c (|b_c|² - 1)`. -/
noncomputable def cosineVector (a : Fin 6 → Fin 3 → ℝ) (c : Fin 6) : Fin 3 → ℝ :=
  (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹ • a c

/-- The dot products of the vectors of the cosine gauge. -/
theorem cosineVector_dot (a : Fin 6 → Fin 3 → ℝ) (c d : Fin 6) :
    cosineVector a c ⬝ᵥ cosineVector a d
      = (Real.sqrt (a c ⬝ᵥ a c - 1))⁻¹ * (a c ⬝ᵥ a d) * (Real.sqrt (a d ⬝ᵥ a d - 1))⁻¹ := by
  rw [cosineVector, cosineVector, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The dot product of two distinct vectors of the cosine gauge is the entry of the cosine
matrix. -/
theorem cosineVector_dot_of_ne (a : Fin 6 → Fin 3 → ℝ) {c d : Fin 6} (hcd : c ≠ d) :
    cosineVector a c ⬝ᵥ cosineVector a d = cosineMatrix a c d := by
  rw [cosineVector_dot, cosineMatrix_apply, Matrix.one_apply_ne hcd, sub_zero]

/-- The square norm of a vector of the cosine gauge is `n / (n - 1)` with `n := |a_c|²`. -/
theorem cosineVector_dot_self {a : Fin 6 → Fin 3 → ℝ} {c : Fin 6} (hn : 1 < a c ⬝ᵥ a c) :
    cosineVector a c ⬝ᵥ cosineVector a c = a c ⬝ᵥ a c / (a c ⬝ᵥ a c - 1) := by
  rw [cosineVector_dot]
  have hpos := sub_pos.mpr hn
  have hne := (Real.sqrt_pos.mpr hpos).ne'
  have hr := Real.mul_self_sqrt hpos.le
  set r := Real.sqrt (a c ⬝ᵥ a c - 1) with hrdef
  rw [← hr]
  field_simp

/-- A vector of the cosine gauge has a square norm above one. -/
theorem one_lt_cosineVector_dot {a : Fin 6 → Fin 3 → ℝ} {c : Fin 6} (hn : 1 < a c ⬝ᵥ a c) :
    1 < cosineVector a c ⬝ᵥ cosineVector a c := by
  rw [cosineVector_dot_self hn, lt_div_iff₀ (sub_pos.mpr hn)]
  linarith

/-- **THE COSINE GAUGE OF A CONFIGURATION IS A CONFIGURATION.**  The vectors `b_c` with the
cosine weights `q_c` have the Parseval identity `Σ q_c b_c b_cᵀ = 1`. -/
theorem sum_cosineWeight_smul_atomMatrix_cosineVector {a : Fin 6 → Fin 3 → ℝ}
    {s : Fin 6 → ℝ} (hpars : ∑ c, s c • atomMatrix (a c) = 1) (hn : ∀ c, 1 < a c ⬝ᵥ a c) :
    ∑ c, cosineWeight a s c • atomMatrix (cosineVector a c) = 1 := by
  rw [← hpars]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hpos := sub_pos.mpr (hn c)
  rw [cosineVector, atomMatrix_smul, smul_smul, cosineWeight, inv_pow, Real.sq_sqrt hpos.le,
    mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

/-- **THE COSINE GAUGE IS AN INVOLUTION ON THE WEIGHTS.**  The cosine weights of the cosine
gauge `(b, q)` are the weights `s`: `q_c (|b_c|² - 1) = s_c`. -/
theorem cosineWeight_cosineVector {a : Fin 6 → Fin 3 → ℝ} (s : Fin 6 → ℝ) {c : Fin 6}
    (hn : 1 < a c ⬝ᵥ a c) :
    cosineWeight (cosineVector a) (cosineWeight a s) c = s c := by
  have hne := (sub_pos.mpr hn).ne'
  rw [cosineWeight, cosineVector_dot_self hn, cosineWeight]
  field_simp
  ring

/-- **THE COSINE GAUGE IS AN INVOLUTION ON THE VECTORS.**  The vectors of the cosine gauge of
the cosine gauge are the vectors `a`. -/
theorem cosineVector_cosineVector {a : Fin 6 → Fin 3 → ℝ} {c : Fin 6}
    (hn : 1 < a c ⬝ᵥ a c) : cosineVector (cosineVector a) c = a c := by
  have hpos := sub_pos.mpr hn
  have hne := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : cosineVector a c ⬝ᵥ cosineVector a c - 1 = (a c ⬝ᵥ a c - 1)⁻¹ := by
    rw [cosineVector_dot_self hn]
    field_simp
    ring
  have h2 : cosineVector (cosineVector a) c
      = (Real.sqrt (cosineVector a c ⬝ᵥ cosineVector a c - 1))⁻¹ • cosineVector a c := rfl
  rw [h2, h1, Real.sqrt_inv, inv_inv, cosineVector, smul_smul, mul_inv_cancel₀ hne, one_smul]

end CruxLever

open CruxLever

/-! ## The lever -/

/-- **THE LEVER IN THE GRAM FORM.**  A Gram configuration with no Gram block of a triple
`i < j < k` above one has the weight sum `≥ 1 + 6 v`, with `v` the chart value of a crux.
If the weight sum is below one, the chart point of the configuration has the chart objective
`≤ (Σ s_c - 1) / 6`, and the crux minimises the chart objective.  If not, `v < 0` gives the
bound. -/
theorem SixThreeCrux.one_add_six_mul_chartObjective_le_sum_of_gram (crux : SixThreeCrux)
    {R : Matrix (Fin 6) (Fin 6) ℝ} {s : Fin 6 → ℝ} (hconfig : IsGramConfiguration R s)
    (hnot : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (R.submatrix ![i, j, k] ![i, j, k] - 1).PosDef) :
    1 + 6 * chartObjective (chartPointOfDesign crux.design) ≤ ∑ c, s c := by
  rcases lt_or_ge (∑ c, s c) 1 with hW | hW
  · have hmin := crux.isChartMinimiser (gramChartPoint R s hconfig hW.le)
    have hle := chartObjective_gramChartPoint_le hconfig hW.le fun pick hpick =>
      forall_strictMono_pick (P := fun pick => ¬ (R.submatrix pick pick - 1).PosDef) hnot
        hpick
    linarith
  · have hneg := crux.hasNegativeChartValue
    linarith

/-- **L3 FOR THE TRIPLES IN THE INCREASING SEQUENCE.**  Let six vectors `a_c` of `ℝ³` and
weights `s_c > 0` have the Parseval identity, and let no triple `i < j < k` have a positive
definite gap.  Then `1 + 6 v ≤ Σ s_c`, with `v` the chart value of a crux. -/
theorem SixThreeCrux.one_add_six_mul_chartObjective_le_sum_of_lt (crux : SixThreeCrux)
    {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ} (hs : ∀ c, 0 < s c)
    (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hnot : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a i) (a j) (a k)).PosDef) :
    1 + 6 * chartObjective (chartPointOfDesign crux.design) ≤ ∑ c, s c :=
  crux.one_add_six_mul_chartObjective_le_sum_of_gram (isGramConfiguration_configGram hs hpars)
    fun i j k hij hjk hpd => hnot i j k hij hjk ((posDef_gramBlock_iff a ![i, j, k]).mp hpd)

/-- **L3: THE LEVER.**  Let six vectors `a_c` of `ℝ³` and weights `s_c > 0` have the Parseval
identity `Σ s_c a_c a_cᵀ = 1`, and let no triple of distinct labels have a positive definite
gap.  Then `1 + 6 v ≤ Σ s_c`, with `v` the chart value of a crux.  The statement has no
hypothesis on the weight sum.  Real-only. -/
theorem SixThreeCrux.one_add_six_mul_chartObjective_le_sum (crux : SixThreeCrux)
    {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ} (hs : ∀ c, 0 < s c)
    (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hnot : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      ¬ (lightTripleGap (a i) (a j) (a k)).PosDef) :
    1 + 6 * chartObjective (chartPointOfDesign crux.design) ≤ ∑ c, s c :=
  crux.one_add_six_mul_chartObjective_le_sum_of_lt hs hpars fun i j k hij hjk =>
    hnot i j k hij.ne (hij.trans hjk).ne hjk.ne

/-- **L3, THE FORM WITH THE SCALED WEIGHTS OF THE CRUX.**  The weight sum of the scaled
configuration of a crux is not above the weight sum of a configuration with no triple
above. -/
theorem SixThreeCrux.sum_weight_add_value_le_sum (crux : SixThreeCrux)
    {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ} (hs : ∀ c, 0 < s c)
    (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hnot : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      ¬ (lightTripleGap (a i) (a j) (a k)).PosDef) :
    ∑ c, (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      ≤ ∑ c, s c := by
  rw [crux.sum_weight_add_value]
  exact crux.one_add_six_mul_chartObjective_le_sum hs hpars hnot

/-- **A CRUX HAS THE LEAST WEIGHT SUM.**  The set of the weight sums of the configurations
with no triple above has the least element `1 + 6 v`.  The scaled configuration of the crux
is a member of the set (`Gtz.SixThreeCrux.not_posDef_cruxScaledGap`), and the lever gives the
lower bound. -/
theorem SixThreeCrux.isLeast_weightSum (crux : SixThreeCrux) :
    IsLeast {W : ℝ | ∃ (a : Fin 6 → Fin 3 → ℝ) (s : Fin 6 → ℝ), (∀ c, 0 < s c) ∧
        ∑ c, s c • atomMatrix (a c) = 1 ∧
        (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
          ¬ (lightTripleGap (a i) (a j) (a k)).PosDef) ∧
        ∑ c, s c = W}
      (1 + 6 * chartObjective (chartPointOfDesign crux.design)) := by
  constructor
  · obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
    exact ⟨cruxScaledAtom crux,
      fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design),
      fun c => crux.weight_add_value_pos hdata c, crux.sum_smul_atomMatrix_cruxScaledAtom,
      fun i j k hij hik hjk => crux.not_posDef_cruxScaledGap hij hik hjk,
      crux.sum_weight_add_value⟩
  · rintro W ⟨a, s, hs, hpars, hnot, rfl⟩
    exact crux.one_add_six_mul_chartObjective_le_sum hs hpars hnot

/-- **THE ROUND TRIP.**  The chart point of the scaled configuration of a crux is the chart
point of the crux.  So the construction of L1 is the inverse of the scaling of the kernel:
the level of the scaled configuration is `v`, the weights `s_c - v` are `t_c`, and the chart
entries `√s_c (a_c · a_d) √s_d` are `√t_c √t_d (g_c · g_d)`. -/
theorem SixThreeCrux.configChartPoint_cruxScaledAtom (crux : SixThreeCrux)
    (hs : ∀ c, 0 < crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
    (hW : ∑ c, (crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) ≤ 1) :
    configChartPoint (cruxScaledAtom crux)
        (fun c => crux.design.weight c + chartObjective (chartPointOfDesign crux.design)) hs
        crux.sum_smul_atomMatrix_cruxScaledAtom hW
      = chartPointOfDesign crux.design := by
  refine chartPoint_eq_of_chart_eq_of_weight_eq _ _ ?_ ?_
  · ext c d
    have hσ := (Real.sqrt_pos.mpr (hs c)).ne'
    have hσ' := (Real.sqrt_pos.mpr (hs d)).ne'
    have hright : (chartPointOfDesign crux.design).chart c d
        = projectionOfDesign crux.design c d := rfl
    rw [hright, projectionOfDesign_apply]
    simp only [configChartPoint, gramChartPoint_chart_apply, configGram_apply, cruxScaledAtom,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
  · funext c
    have hright : (chartPointOfDesign crux.design).weight c = crux.design.weight c := rfl
    rw [hright, configChartPoint, gramChartPoint_weight, crux.sum_weight_add_value]
    ring

/-- **G2: THE LEVER IN A GAUGE.**  Let `(R, q)` be a Gram configuration and let `lam_c > 0`.
The configuration in the gauge `lam` has the Gram matrix `Λ R Λ` and the weights
`q_c / lam_c²`.  If no triple `i < j < k` has `R[C] - Λ_C⁻²` positive definite, then
`1 + 6 v ≤ Σ q_c / lam_c²`. -/
theorem SixThreeCrux.one_add_six_mul_chartObjective_le_sum_of_gauge (crux : SixThreeCrux)
    {R : Matrix (Fin 6) (Fin 6) ℝ} {q lam : Fin 6 → ℝ} (hconfig : IsGramConfiguration R q)
    (hlam : ∀ c, 0 < lam c)
    (hnot : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (R.submatrix ![i, j, k] ![i, j, k]
        - Matrix.diagonal fun m => (lam (![i, j, k] m) ^ 2)⁻¹).PosDef) :
    1 + 6 * chartObjective (chartPointOfDesign crux.design) ≤ ∑ c, q c / lam c ^ 2 :=
  crux.one_add_six_mul_chartObjective_le_sum_of_gram (hconfig.gauge hlam)
    fun i j k hij hjk hpd => hnot i j k hij hjk ((posDef_gauge_iff R hlam ![i, j, k]).mp hpd)

/-- **G2: THE LEVER IN THE COSINE GAUGE.**  Let `C` be a matrix and let `q_c > 0`, `s_c > 0`
be two lists of weights such that `(C + diag(s / q), q)` is a Gram configuration.  In the
vector form: `y_c` are vectors with `Σ q_c y_c y_cᵀ = 1`, `y_c · y_d = C_cd` for `c ≠ d` and
`y_c · y_c = C_cc + s_c / q_c`.  The configuration `a_c := √(q_c / s_c) y_c` has the weights
`s_c`, and the gap of a triple `T` is congruent to the block `C[T]`.  If no block `C[T]` of a
triple `i < j < k` is positive definite, then `1 + 6 v ≤ Σ s_c`.  For a configuration with
the square norms above one, `C` is the cosine matrix and `q` the cosine weights
(`Gtz.CruxLever.isGramConfiguration_cosine`). -/
theorem SixThreeCrux.one_add_six_mul_chartObjective_le_sum_of_cosine (crux : SixThreeCrux)
    {C : Matrix (Fin 6) (Fin 6) ℝ} {q s : Fin 6 → ℝ} (hs : ∀ c, 0 < s c)
    (hconfig : IsGramConfiguration (C + Matrix.diagonal fun c => s c / q c) q)
    (hnot : ∀ i j k : Fin 6, i < j → j < k → ¬ (C.submatrix ![i, j, k] ![i, j, k]).PosDef) :
    1 + 6 * chartObjective (chartPointOfDesign crux.design) ≤ ∑ c, s c := by
  have hq := hconfig.weight_pos
  have hlam : ∀ c, 0 < Real.sqrt (q c / s c) := fun c =>
    Real.sqrt_pos.mpr (div_pos (hq c) (hs c))
  have hnot' : ∀ i j k : Fin 6, i < j → j < k →
      ¬ ((C + Matrix.diagonal fun c => s c / q c).submatrix ![i, j, k] ![i, j, k]
        - Matrix.diagonal fun m =>
          (Real.sqrt (q (![i, j, k] m) / s (![i, j, k] m)) ^ 2)⁻¹).PosDef := by
    intro i j k hij hjk
    rw [cosine_submatrix_sub_diagonal C hq hs
      (LightAtom.vec3_injective hij.ne (hij.trans hjk).ne hjk.ne)]
    exact hnot i j k hij hjk
  have h := crux.one_add_six_mul_chartObjective_le_sum_of_gauge hconfig hlam hnot'
  have e : ∀ c, q c / Real.sqrt (q c / s c) ^ 2 = s c := fun c => by
    rw [Real.sq_sqrt (div_pos (hq c) (hs c)).le]
    have hqne := (hq c).ne'
    have hsne := (hs c).ne'
    field_simp
  rw [Finset.sum_congr rfl fun c _ => e c] at h
  exact h

/-! ## Persistence on a family of configurations -/

namespace CruxLever

section Persistence

variable {X : Type*} [TopologicalSpace X]

/-- The dot product of a vector of a continuous family with a fixed vector is continuous. -/
theorem continuousAt_dotProduct_const {a : X → Fin 6 → Fin 3 → ℝ} {x₀ : X}
    (ha : ContinuousAt a x₀) (c : Fin 6) (probe : Fin 3 → ℝ) :
    ContinuousAt (fun x => a x c ⬝ᵥ probe) x₀ := by
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin 3)),
      Tendsto (fun x => a x c m * probe m) (𝓝 x₀) (𝓝 (a x₀ c m * probe m)) := fun m _ =>
    (continuousAt_pi.mp (continuousAt_pi.mp ha c) m).mul continuousAt_const
  exact tendsto_finsetSum Finset.univ hterm

/-- The weight sum of a family that is continuous at a point is continuous at the point. -/
theorem continuousAt_sum_weight {s : X → Fin 6 → ℝ} {x₀ : X} (hs : ContinuousAt s x₀) :
    ContinuousAt (fun x => ∑ c, s x c) x₀ :=
  tendsto_finsetSum Finset.univ fun c _ => continuousAt_pi.mp hs c

/-- **L4 (i): A GAP THAT IS NOT POSITIVE SEMIDEFINITE STAYS SO.**  Let the family `a` be
continuous at `x₀`.  If the gap of a triple is not positive semidefinite at `x₀`, it is not
positive semidefinite near `x₀`.  A probe with a negative form at `x₀` has a negative form
near `x₀`. -/
theorem eventually_not_posSemidef_gap {a : X → Fin 6 → Fin 3 → ℝ} {x₀ : X}
    (ha : ContinuousAt a x₀) {i j k : Fin 6}
    (hnot : ¬ (lightTripleGap (a x₀ i) (a x₀ j) (a x₀ k)).PosSemidef) :
    ∀ᶠ x in 𝓝 x₀, ¬ (lightTripleGap (a x i) (a x j) (a x k)).PosSemidef := by
  have hherm : (lightTripleGap (a x₀ i) (a x₀ j) (a x₀ k)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      LightAtom.gap_transpose]
  obtain ⟨probe, hprobe⟩ : ∃ probe : Fin 3 → ℝ,
      probe ⬝ᵥ (lightTripleGap (a x₀ i) (a x₀ j) (a x₀ k) *ᵥ probe) < 0 := by
    by_contra hcon
    push Not at hcon
    exact hnot (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun probe => by
      rw [star_trivial]
      exact hcon probe⟩)
  have hcont : ContinuousAt
      (fun x => probe ⬝ᵥ (lightTripleGap (a x i) (a x j) (a x k) *ᵥ probe)) x₀ := by
    simp only [LightAtom.quad_gap]
    exact ((((continuousAt_dotProduct_const ha i probe).pow 2).add
      ((continuousAt_dotProduct_const ha j probe).pow 2)).add
      ((continuousAt_dotProduct_const ha k probe).pow 2)).sub continuousAt_const
  filter_upwards [hcont.eventually (gt_mem_nhds hprobe)] with x hx hpsd
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 probe
  rw [star_trivial] at h
  linarith

/-- **L4 (i), THE FORM OF THE BRIEF.**  If the gap of a triple is not positive semidefinite
at `x₀`, it is not positive definite near `x₀`. -/
theorem eventually_not_posDef_gap {a : X → Fin 6 → Fin 3 → ℝ} {x₀ : X}
    (ha : ContinuousAt a x₀) {i j k : Fin 6}
    (hnot : ¬ (lightTripleGap (a x₀ i) (a x₀ j) (a x₀ k)).PosSemidef) :
    ∀ᶠ x in 𝓝 x₀, ¬ (lightTripleGap (a x i) (a x j) (a x k)).PosDef :=
  (eventually_not_posSemidef_gap ha hnot).mono fun _ hx hpd => hx hpd.posSemidef

/-- **L4 (ii): A SINGULAR GAP IS NOT POSITIVE DEFINITE.**  A matrix with the determinant
zero is not positive definite. -/
theorem not_posDef_of_det_eq_zero {gap : Matrix (Fin 3) (Fin 3) ℝ} (hdet : gap.det = 0) :
    ¬ gap.PosDef := fun hpd => hpd.det_pos.ne' hdet

/-- **L4 (iii): A POSITIVE WEIGHT STAYS POSITIVE.**  Let the family `s` be continuous at
`x₀`.  A weight that is positive at `x₀` is positive near `x₀`. -/
theorem eventually_pos_of_pos {s : X → Fin 6 → ℝ} {x₀ : X} (hs : ContinuousAt s x₀)
    {c : Fin 6} (hpos : 0 < s x₀ c) : ∀ᶠ x in 𝓝 x₀, 0 < s x c :=
  (continuousAt_pi.mp hs c).eventually (lt_mem_nhds hpos)

/-- **L4 (iii), ALL THE WEIGHTS.**  If each weight is positive at `x₀`, each weight is
positive near `x₀`. -/
theorem eventually_weight_pos {s : X → Fin 6 → ℝ} {x₀ : X} (hs : ContinuousAt s x₀)
    (hpos : ∀ c, 0 < s x₀ c) : ∀ᶠ x in 𝓝 x₀, ∀ c, 0 < s x c :=
  eventually_all.mpr fun c => eventually_pos_of_pos hs (hpos c)

/-- **NO TRIPLE ABOVE NEAR THE BASE POINT.**  Let each triple `i < j < k` be in one of two
cases: (i) its gap is not positive semidefinite at `x₀`, (ii) its gap has the determinant
zero near `x₀`.  Then no triple `i < j < k` has a positive definite gap near `x₀`. -/
theorem eventually_no_triple_above {a : X → Fin 6 → Fin 3 → ℝ} {x₀ : X}
    (ha : ContinuousAt a x₀)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a x₀ i) (a x₀ j) (a x₀ k)).PosSemidef ∨
        ∀ᶠ x in 𝓝 x₀, (lightTripleGap (a x i) (a x j) (a x k)).det = 0) :
    ∀ᶠ x in 𝓝 x₀, ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a x i) (a x j) (a x k)).PosDef := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  refine eventually_imp_distrib_left.mpr fun hij => eventually_imp_distrib_left.mpr fun hjk =>
    ?_
  rcases htriple i j k hij hjk with h | h
  · exact eventually_not_posDef_gap ha h
  · exact h.mono fun _ hx => not_posDef_of_det_eq_zero hx

/-- **L4 (i) FOR A FAMILY OF MATRICES.**  Let each entry of a family `M` of `3 × 3` matrices
be continuous at `x₀`, and let `M x₀` be symmetric.  If `M x₀` is not positive semidefinite,
`M x` is not positive semidefinite near `x₀`. -/
theorem eventually_not_posSemidef_of_continuousAt {M : X → Matrix (Fin 3) (Fin 3) ℝ} {x₀ : X}
    (hM : ∀ m n, ContinuousAt (fun x => M x m n) x₀) (hherm : (M x₀).IsHermitian)
    (hnot : ¬ (M x₀).PosSemidef) : ∀ᶠ x in 𝓝 x₀, ¬ (M x).PosSemidef := by
  obtain ⟨probe, hprobe⟩ : ∃ probe : Fin 3 → ℝ, probe ⬝ᵥ (M x₀ *ᵥ probe) < 0 := by
    by_contra hcon
    push Not at hcon
    exact hnot (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun probe => by
      rw [star_trivial]
      exact hcon probe⟩)
  have hcont : ContinuousAt (fun x => probe ⬝ᵥ (M x *ᵥ probe)) x₀ := by
    have hinner : ∀ m, ContinuousAt (fun x => (M x *ᵥ probe) m) x₀ := by
      intro m
      have hterm : ∀ n ∈ (Finset.univ : Finset (Fin 3)),
          Tendsto (fun x => M x m n * probe n) (𝓝 x₀) (𝓝 (M x₀ m n * probe n)) :=
        fun n _ => (hM m n).mul continuousAt_const
      exact tendsto_finsetSum Finset.univ hterm
    have houter : ∀ m ∈ (Finset.univ : Finset (Fin 3)),
        Tendsto (fun x => probe m * (M x *ᵥ probe) m) (𝓝 x₀)
          (𝓝 (probe m * (M x₀ *ᵥ probe) m)) :=
      fun m _ => continuousAt_const.mul (hinner m)
    exact tendsto_finsetSum Finset.univ houter
  filter_upwards [hcont.eventually (gt_mem_nhds hprobe)] with x hx hpsd
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 probe
  rw [star_trivial] at h
  linarith

/-- **L4 (i) IN THE GRAM FORM.**  Let each entry of the family `R` be continuous at `x₀`,
and let `R x₀` be symmetric.  If the Gram block of a triple minus one is not positive
semidefinite at `x₀`, it is not positive semidefinite near `x₀`. -/
theorem eventually_not_posSemidef_gramBlock {R : X → Matrix (Fin 6) (Fin 6) ℝ} {x₀ : X}
    (hR : ∀ c d, ContinuousAt (fun x => R x c d) x₀) (hsymm : (R x₀)ᵀ = R x₀)
    {pick : Fin 3 → Fin 6} (hnot : ¬ ((R x₀).submatrix pick pick - 1).PosSemidef) :
    ∀ᶠ x in 𝓝 x₀, ¬ ((R x).submatrix pick pick - 1).PosSemidef := by
  have hherm : ((R x₀).submatrix pick pick - 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_submatrix, hsymm, Matrix.transpose_one]
  have hM : ∀ m n, ContinuousAt (fun x => ((R x).submatrix pick pick - 1) m n) x₀ := by
    intro m n
    simp only [Matrix.sub_apply, Matrix.submatrix_apply]
    exact (hR (pick m) (pick n)).sub continuousAt_const
  exact eventually_not_posSemidef_of_continuousAt hM hherm hnot

/-- **L4 (i) FOR A BLOCK OF A SYMMETRIC FAMILY.**  Let each entry of the family `C` be
continuous at `x₀`, and let `C x₀` be symmetric.  If the block of a triple is not positive
semidefinite at `x₀`, it is not positive semidefinite near `x₀`. -/
theorem eventually_not_posSemidef_block {C : X → Matrix (Fin 6) (Fin 6) ℝ} {x₀ : X}
    (hC : ∀ c d, ContinuousAt (fun x => C x c d) x₀) (hsymm : (C x₀)ᵀ = C x₀)
    {pick : Fin 3 → Fin 6} (hnot : ¬ ((C x₀).submatrix pick pick).PosSemidef) :
    ∀ᶠ x in 𝓝 x₀, ¬ ((C x).submatrix pick pick).PosSemidef := by
  have hherm : ((C x₀).submatrix pick pick).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_submatrix, hsymm]
  exact eventually_not_posSemidef_of_continuousAt (M := fun x => (C x).submatrix pick pick)
    (fun m n => hC (pick m) (pick n)) hherm hnot

/-- **THE TRACE LAW OF A FAMILY.**  Let `(R, q)` be a family with `R` symmetric and
`R diag(q) R = R` near `x₀`.  Let the weights `q` and the diagonal entries of `R` be
continuous at `x₀`.  Let each weight be positive at `x₀`, and let the weighted trace be three
at `x₀`.  Then `(R, q)` is a Gram configuration near `x₀`.  The weighted trace is an integer
(`Gtz.CruxLever.exists_nat_sum_mul_diag`) and it is continuous, so it is constant near
`x₀`. -/
theorem eventually_isGramConfiguration {R : X → Matrix (Fin 6) (Fin 6) ℝ}
    {q : X → Fin 6 → ℝ} {x₀ : X} (hR : ∀ c, ContinuousAt (fun x => R x c c) x₀)
    (hq : ContinuousAt q x₀) (hpos : ∀ c, 0 < q x₀ c)
    (hsymm : ∀ᶠ x in 𝓝 x₀, (R x)ᵀ = R x)
    (hidem : ∀ᶠ x in 𝓝 x₀, R x * Matrix.diagonal (q x) * R x = R x)
    (htrace : ∑ c, q x₀ c * R x₀ c c = 3) :
    ∀ᶠ x in 𝓝 x₀, IsGramConfiguration (R x) (q x) := by
  have hcont : ContinuousAt (fun x => ∑ c, q x c * R x c c) x₀ :=
    tendsto_finsetSum Finset.univ fun c _ => (continuousAt_pi.mp hq c).mul (hR c)
  have h2 : (2 : ℝ) < ∑ c, q x₀ c * R x₀ c c := by
    rw [htrace]
    norm_num
  have h4 : ∑ c, q x₀ c * R x₀ c c < (4 : ℝ) := by
    rw [htrace]
    norm_num
  filter_upwards [eventually_weight_pos hq hpos, hsymm, hidem,
    hcont.eventually (lt_mem_nhds h2), hcont.eventually (gt_mem_nhds h4)]
    with x hx₁ hx₂ hx₃ hx₄ hx₅
  obtain ⟨count, hcount⟩ := exists_nat_sum_mul_diag (fun c => (hx₁ c).le) hx₃
  refine ⟨hx₁, hx₂, hx₃, ?_⟩
  rw [hcount] at hx₄ hx₅ ⊢
  have hlow : 2 < count := by exact_mod_cast hx₄
  have hhigh : count < 4 := by exact_mod_cast hx₅
  have hthree : count = 3 := by omega
  rw [hthree]
  norm_num

/-- **THE TRACE LAW IN THE COSINE GAUGE.**  Let `C`, `q`, `s` be families with `C` symmetric
and the identity `R diag(q) R = R` for `R := C + diag(s / q)` near `x₀`.  Let `q`, `s` and
the diagonal entries of `C` be continuous at `x₀`.  Let each `q_c` be positive at `x₀`, and
let `Σ (q_c C_cc + s_c) = 3` at `x₀`.  Then `(C + diag(s / q), q)` is a Gram configuration
near `x₀`.  For a unit diagonal the last condition is `Σ q_c + Σ s_c = 3`. -/
theorem eventually_isGramConfiguration_cosine {C : X → Matrix (Fin 6) (Fin 6) ℝ}
    {q s : X → Fin 6 → ℝ} {x₀ : X} (hC : ∀ c, ContinuousAt (fun x => C x c c) x₀)
    (hq : ContinuousAt q x₀) (hs : ContinuousAt s x₀) (hpos : ∀ c, 0 < q x₀ c)
    (hsymm : ∀ᶠ x in 𝓝 x₀, (C x)ᵀ = C x)
    (hidem : ∀ᶠ x in 𝓝 x₀, (C x + Matrix.diagonal fun c => s x c / q x c)
      * Matrix.diagonal (q x) * (C x + Matrix.diagonal fun c => s x c / q x c)
        = C x + Matrix.diagonal fun c => s x c / q x c)
    (htrace : ∑ c, (q x₀ c * C x₀ c c + s x₀ c) = 3) :
    ∀ᶠ x in 𝓝 x₀,
      IsGramConfiguration (C x + Matrix.diagonal fun c => s x c / q x c) (q x) := by
  refine eventually_isGramConfiguration
    (R := fun x => C x + Matrix.diagonal fun c => s x c / q x c) ?_ hq hpos ?_ hidem ?_
  · intro c
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    exact (hC c).add ((continuousAt_pi.mp hs c).div (continuousAt_pi.mp hq c) (hpos c).ne')
  · exact hsymm.mono fun x hx => by
      rw [Matrix.transpose_add, Matrix.diagonal_transpose, hx]
  · rw [← htrace]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq]
    have hne := (hpos c).ne'
    field_simp

end Persistence

end CruxLever

/-! ## The local form of the lever on a family of configurations -/

/-- **THE LEVER NEAR THE BASE POINT OF A FAMILY.**  Let `(a, s)` be a family of
configurations on a topological space, continuous at `x₀`.  Let each weight be positive at
`x₀`, let the Parseval identity hold near `x₀`, and let each triple `i < j < k` be in case
(i) or case (ii) of `Gtz.CruxLever.eventually_no_triple_above`.  Then `1 + 6 v ≤ Σ s_c` near
`x₀`, with `v` the chart value of a crux. -/
theorem SixThreeCrux.eventually_one_add_six_mul_chartObjective_le_sum (crux : SixThreeCrux)
    {X : Type*} [TopologicalSpace X] {a : X → Fin 6 → Fin 3 → ℝ} {s : X → Fin 6 → ℝ} {x₀ : X}
    (ha : ContinuousAt a x₀) (hs : ContinuousAt s x₀) (hpos : ∀ c, 0 < s x₀ c)
    (hpars : ∀ᶠ x in 𝓝 x₀, ∑ c, s x c • atomMatrix (a x c) = 1)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a x₀ i) (a x₀ j) (a x₀ k)).PosSemidef ∨
        ∀ᶠ x in 𝓝 x₀, (lightTripleGap (a x i) (a x j) (a x k)).det = 0) :
    ∀ᶠ x in 𝓝 x₀, 1 + 6 * chartObjective (chartPointOfDesign crux.design) ≤ ∑ c, s x c := by
  filter_upwards [eventually_weight_pos hs hpos, hpars, eventually_no_triple_above ha htriple]
    with x hx₁ hx₂ hx₃
  exact crux.one_add_six_mul_chartObjective_le_sum_of_lt hx₁ hx₂ hx₃

/-- **THE LEVER NEAR THE BASE POINT OF A GRAM FAMILY.**  Let `(R, s)` be a family of Gram
configurations near `x₀`, with each entry of `R` continuous at `x₀`.  Let each triple
`i < j < k` be in one of two cases: (i) its Gram block minus one is not positive
semidefinite at `x₀`, (ii) its Gram block minus one has the determinant zero near `x₀`.
Then `1 + 6 v ≤ Σ s_c` near `x₀`.  The statement needs no family of vectors. -/
theorem SixThreeCrux.eventually_one_add_six_mul_chartObjective_le_sum_of_gram
    (crux : SixThreeCrux) {X : Type*} [TopologicalSpace X]
    {R : X → Matrix (Fin 6) (Fin 6) ℝ} {s : X → Fin 6 → ℝ} {x₀ : X}
    (hR : ∀ c d, ContinuousAt (fun x => R x c d) x₀)
    (hconfig : ∀ᶠ x in 𝓝 x₀, IsGramConfiguration (R x) (s x))
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ ((R x₀).submatrix ![i, j, k] ![i, j, k] - 1).PosSemidef ∨
        ∀ᶠ x in 𝓝 x₀, ((R x).submatrix ![i, j, k] ![i, j, k] - 1).det = 0) :
    ∀ᶠ x in 𝓝 x₀, 1 + 6 * chartObjective (chartPointOfDesign crux.design) ≤ ∑ c, s x c := by
  have hsymm : (R x₀)ᵀ = R x₀ := hconfig.self_of_nhds.isSymm
  have hnot : ∀ᶠ x in 𝓝 x₀, ∀ i j k : Fin 6, i < j → j < k →
      ¬ ((R x).submatrix ![i, j, k] ![i, j, k] - 1).PosDef := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr
      fun k => ?_
    refine eventually_imp_distrib_left.mpr fun hij => eventually_imp_distrib_left.mpr
      fun hjk => ?_
    rcases htriple i j k hij hjk with h | h
    · exact (eventually_not_posSemidef_gramBlock hR hsymm h).mono fun _ hx hpd =>
        hx hpd.posSemidef
    · exact h.mono fun _ hx => not_posDef_of_det_eq_zero hx
  filter_upwards [hconfig, hnot] with x hx₁ hx₂
  exact crux.one_add_six_mul_chartObjective_le_sum_of_gram hx₁ hx₂

/-- The scaled weights of a crux in the labels of an injective map have the sum
`1 + 6 v`. -/
theorem SixThreeCrux.sum_weight_add_value_labels (crux : SixThreeCrux) {b : Fin 6 → Fin 6}
    (hb : Function.Injective b) :
    ∑ i, (crux.design.weight (b i) + chartObjective (chartPointOfDesign crux.design))
      = 1 + 6 * chartObjective (chartPointOfDesign crux.design) := by
  rw [← crux.sum_weight_add_value]
  exact hb.bijective_of_finite.sum_comp fun c =>
    crux.design.weight c + chartObjective (chartPointOfDesign crux.design)

/-- The scaled Parseval identity of a crux in the labels of an injective map. -/
theorem SixThreeCrux.sum_smul_atomMatrix_cruxScaledAtom_labels (crux : SixThreeCrux)
    {b : Fin 6 → Fin 6} (hb : Function.Injective b) :
    ∑ i, (crux.design.weight (b i) + chartObjective (chartPointOfDesign crux.design))
      • atomMatrix (cruxScaledAtom crux (b i)) = 1 := by
  rw [← crux.sum_smul_atomMatrix_cruxScaledAtom]
  exact hb.bijective_of_finite.sum_comp fun c =>
    (crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
      • atomMatrix (cruxScaledAtom crux c)

/-- **THE WEIGHT SUM HAS A LOCAL MINIMUM AT A CRUX (the family form of the lever).**  Let
`(a, s)` be a family of configurations on a topological space, continuous at `x₀`, with the
Parseval identity near `x₀`.  Let the weights at `x₀` be the scaled weights `t_(b i) + v` of
a crux, for an injective map `b` of the labels.  Let each triple `i < j < k` be in case (i)
or case (ii) of `Gtz.CruxLever.eventually_no_triple_above`.  Then the weight sum `Σ s_c` has
a local minimum at `x₀`. -/
theorem SixThreeCrux.isLocalMin_sum_of_family (crux : SixThreeCrux) {X : Type*}
    [TopologicalSpace X] {a : X → Fin 6 → Fin 3 → ℝ} {s : X → Fin 6 → ℝ} {x₀ : X}
    {b : Fin 6 → Fin 6} (hb : Function.Injective b)
    (ha : ContinuousAt a x₀) (hs : ContinuousAt s x₀)
    (hs₀ : ∀ i, s x₀ i
      = crux.design.weight (b i) + chartObjective (chartPointOfDesign crux.design))
    (hpars : ∀ᶠ x in 𝓝 x₀, ∑ c, s x c • atomMatrix (a x c) = 1)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a x₀ i) (a x₀ j) (a x₀ k)).PosSemidef ∨
        ∀ᶠ x in 𝓝 x₀, (lightTripleGap (a x i) (a x j) (a x k)).det = 0) :
    IsLocalMin (fun x => ∑ c, s x c) x₀ := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hpos : ∀ i, 0 < s x₀ i := fun i => by
    rw [hs₀ i]
    exact crux.weight_add_value_pos hdata (b i)
  have hsum : ∑ i, s x₀ i = 1 + 6 * chartObjective (chartPointOfDesign crux.design) := by
    rw [← crux.sum_weight_add_value_labels hb]
    exact Finset.sum_congr rfl fun i _ => hs₀ i
  have h := crux.eventually_one_add_six_mul_chartObjective_le_sum ha hs hpos hpars htriple
  show ∀ᶠ x in 𝓝 x₀, ∑ c, s x₀ c ≤ ∑ c, s x c
  rw [hsum]
  exact h

/-- **THE FAMILY FORM OF THE LEVER FOR A CLASS TEXT.**  Let `(a, s)` be a family of
configurations, continuous at `x₀`, with the Parseval identity near `x₀`.  Let the
configuration at `x₀` be the scaled configuration of a crux in the labels `b`.  Let each
triple `i < j < k` be in one of two cases: (i) the triple of the labels is not in the argmax
family of the crux, (ii) the gap of the triple has the determinant zero near `x₀`.  Then the
weight sum has a local minimum at `x₀`.  Case (i) uses
`Gtz.SixThreeCrux.not_posSemidef_cruxScaledGap_of_notMem`. -/
theorem SixThreeCrux.isLocalMin_sum_of_family_of_argmax (crux : SixThreeCrux) {X : Type*}
    [TopologicalSpace X] {a : X → Fin 6 → Fin 3 → ℝ} {s : X → Fin 6 → ℝ} {x₀ : X}
    {b : Fin 6 → Fin 6} (hb : Function.Injective b)
    (ha : ContinuousAt a x₀) (hs : ContinuousAt s x₀)
    (ha₀ : ∀ i, a x₀ i = cruxScaledAtom crux (b i))
    (hs₀ : ∀ i, s x₀ i
      = crux.design.weight (b i) + chartObjective (chartPointOfDesign crux.design))
    (hpars : ∀ᶠ x in 𝓝 x₀, ∑ c, s x c • atomMatrix (a x c) = 1)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ({b i, b j, b k} : Finset (Fin 6)) ∉ chartArgmaxFamily (chartPointOfDesign crux.design) ∨
        ∀ᶠ x in 𝓝 x₀, (lightTripleGap (a x i) (a x j) (a x k)).det = 0) :
    IsLocalMin (fun x => ∑ c, s x c) x₀ := by
  refine crux.isLocalMin_sum_of_family hb ha hs hs₀ hpars fun i j k hij hjk => ?_
  rcases htriple i j k hij hjk with h | h
  · left
    rw [ha₀ i, ha₀ j, ha₀ k]
    exact crux.not_posSemidef_cruxScaledGap_of_notMem (hb.ne hij.ne)
      (hb.ne (hij.trans hjk).ne) (hb.ne hjk.ne) h
  · exact Or.inr h

/-- **THE WEIGHT SUM OF A GRAM FAMILY HAS A LOCAL MINIMUM AT A CRUX.**  Let `(R, s)` be a
family of Gram configurations near `x₀`, with each entry of `R` continuous at `x₀`.  Let the
weight sum at `x₀` be `1 + 6 v`, the weight sum of the scaled configuration of a crux.  Let
each triple `i < j < k` be in case (i) or case (ii) of
`Gtz.SixThreeCrux.eventually_one_add_six_mul_chartObjective_le_sum_of_gram`.  Then the weight
sum has a local minimum at `x₀`. -/
theorem SixThreeCrux.isLocalMin_sum_of_gramFamily (crux : SixThreeCrux) {X : Type*}
    [TopologicalSpace X] {R : X → Matrix (Fin 6) (Fin 6) ℝ} {s : X → Fin 6 → ℝ} {x₀ : X}
    (hR : ∀ c d, ContinuousAt (fun x => R x c d) x₀)
    (hconfig : ∀ᶠ x in 𝓝 x₀, IsGramConfiguration (R x) (s x))
    (hsum : ∑ c, s x₀ c = 1 + 6 * chartObjective (chartPointOfDesign crux.design))
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ ((R x₀).submatrix ![i, j, k] ![i, j, k] - 1).PosSemidef ∨
        ∀ᶠ x in 𝓝 x₀, ((R x).submatrix ![i, j, k] ![i, j, k] - 1).det = 0) :
    IsLocalMin (fun x => ∑ c, s x c) x₀ := by
  have h := crux.eventually_one_add_six_mul_chartObjective_le_sum_of_gram hR hconfig htriple
  show ∀ᶠ x in 𝓝 x₀, ∑ c, s x₀ c ≤ ∑ c, s x c
  rw [hsum]
  exact h

/-- **G2: THE LEVER NEAR THE BASE POINT OF A FAMILY IN THE COSINE GAUGE.**  Let `C`, `q`, `s`
be families such that `(C + diag(s / q), q)` is a Gram configuration and each `s_c` is
positive near `x₀`.  Let each entry of `C` be continuous at `x₀`.  Let each triple
`i < j < k` be in one of two cases: (i) the block `C[T]` is not positive semidefinite at
`x₀`, (ii) the block `C[T]` has the determinant zero near `x₀`.  Then `1 + 6 v ≤ Σ s_c` near
`x₀`. -/
theorem SixThreeCrux.eventually_one_add_six_mul_chartObjective_le_sum_of_cosine
    (crux : SixThreeCrux) {X : Type*} [TopologicalSpace X]
    {C : X → Matrix (Fin 6) (Fin 6) ℝ} {q s : X → Fin 6 → ℝ} {x₀ : X}
    (hC : ∀ c d, ContinuousAt (fun x => C x c d) x₀)
    (hs : ∀ᶠ x in 𝓝 x₀, ∀ c, 0 < s x c)
    (hconfig : ∀ᶠ x in 𝓝 x₀,
      IsGramConfiguration (C x + Matrix.diagonal fun c => s x c / q x c) (q x))
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ ((C x₀).submatrix ![i, j, k] ![i, j, k]).PosSemidef ∨
        ∀ᶠ x in 𝓝 x₀, ((C x).submatrix ![i, j, k] ![i, j, k]).det = 0) :
    ∀ᶠ x in 𝓝 x₀, 1 + 6 * chartObjective (chartPointOfDesign crux.design) ≤ ∑ c, s x c := by
  have hsymm : (C x₀)ᵀ = C x₀ := by
    have h := hconfig.self_of_nhds.isSymm
    rw [Matrix.transpose_add, Matrix.diagonal_transpose] at h
    exact add_right_cancel h
  have hnot : ∀ᶠ x in 𝓝 x₀, ∀ i j k : Fin 6, i < j → j < k →
      ¬ ((C x).submatrix ![i, j, k] ![i, j, k]).PosDef := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr
      fun k => ?_
    refine eventually_imp_distrib_left.mpr fun hij => eventually_imp_distrib_left.mpr
      fun hjk => ?_
    rcases htriple i j k hij hjk with h | h
    · exact (eventually_not_posSemidef_block hC hsymm h).mono fun _ hx hpd =>
        hx hpd.posSemidef
    · exact h.mono fun _ hx => not_posDef_of_det_eq_zero hx
  filter_upwards [hs, hconfig, hnot] with x hx₁ hx₂ hx₃
  exact crux.one_add_six_mul_chartObjective_le_sum_of_cosine hx₁ hx₂ hx₃

/-- **G2: THE WEIGHT SUM OF A FAMILY IN THE COSINE GAUGE HAS A LOCAL MINIMUM AT A CRUX.**  The
hypotheses are those of
`Gtz.SixThreeCrux.eventually_one_add_six_mul_chartObjective_le_sum_of_cosine`, and the weight
sum `Σ s_c` at `x₀` is `1 + 6 v`.  No family of vectors is necessary. -/
theorem SixThreeCrux.isLocalMin_sum_of_cosineFamily (crux : SixThreeCrux) {X : Type*}
    [TopologicalSpace X] {C : X → Matrix (Fin 6) (Fin 6) ℝ} {q s : X → Fin 6 → ℝ} {x₀ : X}
    (hC : ∀ c d, ContinuousAt (fun x => C x c d) x₀)
    (hs : ∀ᶠ x in 𝓝 x₀, ∀ c, 0 < s x c)
    (hconfig : ∀ᶠ x in 𝓝 x₀,
      IsGramConfiguration (C x + Matrix.diagonal fun c => s x c / q x c) (q x))
    (hsum : ∑ c, s x₀ c = 1 + 6 * chartObjective (chartPointOfDesign crux.design))
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ ((C x₀).submatrix ![i, j, k] ![i, j, k]).PosSemidef ∨
        ∀ᶠ x in 𝓝 x₀, ((C x).submatrix ![i, j, k] ![i, j, k]).det = 0) :
    IsLocalMin (fun x => ∑ c, s x c) x₀ := by
  have h := crux.eventually_one_add_six_mul_chartObjective_le_sum_of_cosine hC hs hconfig
    htriple
  show ∀ᶠ x in 𝓝 x₀, ∑ c, s x₀ c ≤ ∑ c, s x c
  rw [hsum]
  exact h

/-- **L5: THE CURVE FORM OF THE LEVER.**  Let `(a τ, s τ)` be a curve of configurations,
continuous at `τ = 0`, with the Parseval identity at each `τ`.  Let the weights at `τ = 0`
be the scaled weights `t_c + v` of a crux.  Let each triple `i < j < k` be in one of two
cases: (i) its gap is not positive semidefinite at `τ = 0`, (ii) its gap has the determinant
zero at each `τ`.  Then there is `δ > 0` with `Σ s_c(0) ≤ Σ s_c(τ)` for `|τ| < δ`.  The
proof does not use the vectors at `τ = 0`: in a class text they give the cases (i) and (ii).
`Gtz.SixThreeCrux.isLocalMin_sum_of_family` is the form with the hypotheses near the base
point only. -/
theorem SixThreeCrux.sum_le_sum_of_curve (crux : SixThreeCrux)
    {a : ℝ → Fin 6 → Fin 3 → ℝ} {s : ℝ → Fin 6 → ℝ}
    (ha : ContinuousAt a 0) (hs : ContinuousAt s 0)
    (hs₀ : ∀ c, s 0 c
      = crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
    (hpars : ∀ τ, ∑ c, s τ c • atomMatrix (a τ c) = 1)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a 0 i) (a 0 j) (a 0 k)).PosSemidef ∨
        ∀ τ, (lightTripleGap (a τ i) (a τ j) (a τ k)).det = 0) :
    ∃ δ > 0, ∀ τ, |τ| < δ → ∑ c, s 0 c ≤ ∑ c, s τ c := by
  have hmin : IsLocalMin (fun τ => ∑ c, s τ c) 0 :=
    crux.isLocalMin_sum_of_family (b := id) Function.injective_id ha hs hs₀
      (Eventually.of_forall hpars) fun i j k hij hjk =>
        (htriple i j k hij hjk).imp id Eventually.of_forall
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  exact ⟨δ, hδ, fun τ hτ => hball (by rwa [Real.dist_eq, sub_zero])⟩

/-! ## The scaled configuration of a crux in the cosine gauge, and the chart form -/

/-- **THE SCALED CONFIGURATION OF A CRUX IN THE COSINE GAUGE IS A GRAM CONFIGURATION.**  The
scaled atoms of a crux have the square norms above one
(`Gtz.SixThreeCrux.one_lt_cruxScaledAtom_dot`).  So the cosine matrix `C` and the cosine
weights `q` of the scaled configuration, in the labels of an injective map `b`, give the
Gram configuration `(C + diag(s / q), q)`. -/
theorem SixThreeCrux.isGramConfiguration_cosine_cruxScaledAtom (crux : SixThreeCrux)
    {b : Fin 6 → Fin 6} (hb : Function.Injective b) :
    IsGramConfiguration
      (cosineMatrix (fun i => cruxScaledAtom crux (b i))
        + Matrix.diagonal fun i =>
          (crux.design.weight (b i) + chartObjective (chartPointOfDesign crux.design))
            / cosineWeight (fun i => cruxScaledAtom crux (b i))
              (fun i => crux.design.weight (b i)
                + chartObjective (chartPointOfDesign crux.design)) i)
      (cosineWeight (fun i => cruxScaledAtom crux (b i))
        fun i => crux.design.weight (b i)
          + chartObjective (chartPointOfDesign crux.design)) := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  exact CruxLever.isGramConfiguration_cosine
    (fun i => crux.weight_add_value_pos hdata (b i))
    (crux.sum_smul_atomMatrix_cruxScaledAtom_labels hb)
    fun i => crux.one_lt_cruxScaledAtom_dot (b i)

/-- **AN ARGMAX TRIPLE OF A CRUX HAS A TIGHT BLOCK OF THE COSINE MATRIX.**  The block is
positive semidefinite and its determinant is zero. -/
theorem SixThreeCrux.isTightGap_cosineBlock_of_mem (crux : SixThreeCrux) {b : Fin 6 → Fin 6}
    (hb : Function.Injective b) {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hmem : ({b i, b j, b k} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    IsTightGap ((cosineMatrix fun i => cruxScaledAtom crux (b i)).submatrix ![i, j, k]
      ![i, j, k]) :=
  (isTightGap_cosineBlock_iff (fun i => crux.one_lt_cruxScaledAtom_dot (b i))
    (LightAtom.vec3_injective hij hik hjk)).mpr
    (crux.isTightGap_cruxScaledAtom (hb.ne hij) (hb.ne hik) (hb.ne hjk) hmem)

/-- **A TRIPLE OUTSIDE THE ARGMAX FAMILY OF A CRUX HAS A BLOCK OF THE COSINE MATRIX THAT IS
NOT POSITIVE SEMIDEFINITE.** -/
theorem SixThreeCrux.not_posSemidef_cosineBlock_of_notMem (crux : SixThreeCrux)
    {b : Fin 6 → Fin 6} (hb : Function.Injective b) {i j k : Fin 6} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k)
    (hnot : ({b i, b j, b k} : Finset (Fin 6))
      ∉ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    ¬ ((cosineMatrix fun i => cruxScaledAtom crux (b i)).submatrix ![i, j, k]
      ![i, j, k]).PosSemidef := fun hpsd =>
  crux.not_posSemidef_cruxScaledGap_of_notMem (hb.ne hij) (hb.ne hik) (hb.ne hjk) hnot
    ((posSemidef_cosineBlock_iff (fun i => crux.one_lt_cruxScaledAtom_dot (b i))
      (LightAtom.vec3_injective hij hik hjk)).mp hpsd)

/-- **THE FACTS AT THE BASE POINT OF A CHART.**  Let `s₀` be the scaled weights of a crux in
the labels `b` and let `q₀` be its cosine weights.  Then each `q₀_c` and each `s₀_c` is
positive, `Σ s₀_c = 1 + 6 v` and `Σ q₀_c = 2 - 6 v`. -/
theorem SixThreeCrux.cosine_base_facts (crux : SixThreeCrux) {b : Fin 6 → Fin 6}
    (hb : Function.Injective b) {s₀ q₀ : Fin 6 → ℝ}
    (hs₀ : ∀ i, s₀ i
      = crux.design.weight (b i) + chartObjective (chartPointOfDesign crux.design))
    (hq₀ : ∀ i, q₀ i
      = s₀ i * (cruxScaledAtom crux (b i) ⬝ᵥ cruxScaledAtom crux (b i) - 1)) :
    (∀ c, 0 < q₀ c) ∧ (∀ c, 0 < s₀ c) ∧
      ∑ c, s₀ c = 1 + 6 * chartObjective (chartPointOfDesign crux.design) ∧
      ∑ c, q₀ c = 2 - 6 * chartObjective (chartPointOfDesign crux.design) := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hspos : ∀ i, 0 < s₀ i := fun i => by
    rw [hs₀ i]
    exact crux.weight_add_value_pos hdata (b i)
  have hsum : ∑ i, s₀ i = 1 + 6 * chartObjective (chartPointOfDesign crux.design) := by
    rw [← crux.sum_weight_add_value_labels hb]
    exact Finset.sum_congr rfl fun i _ => hs₀ i
  have hsfun : s₀ = fun i => crux.design.weight (b i)
      + chartObjective (chartPointOfDesign crux.design) := funext hs₀
  refine ⟨fun i => ?_, hspos, hsum, ?_⟩
  · rw [hq₀ i]
    exact mul_pos (hspos i) (sub_pos.mpr (crux.one_lt_cruxScaledAtom_dot (b i)))
  · have hcos := sum_cosineWeight (a := fun i => cruxScaledAtom crux (b i)) (s := s₀) hspos
      (by rw [hsfun]; exact crux.sum_smul_atomMatrix_cruxScaledAtom_labels hb)
    have hq : ∑ c, q₀ c
        = ∑ c, cosineWeight (fun i => cruxScaledAtom crux (b i)) s₀ c :=
      Finset.sum_congr rfl fun i _ => hq₀ i
    rw [hq, hcos, hsum]
    ring

/-- **THE CHART FORM OF THE LEVER WITH THE LEAST HYPOTHESES AT THE BASE POINT.**  Let `C`,
`q`, `s` be the functions of a chart of a class on a topological space, continuous at the
chart point `x₀` of a crux.  At `x₀` let `C` be the cosine matrix of the scaled
configuration of the crux in the labels `b`, let each `q_c` and each `s_c` be positive, let
`Σ s_c = 1 + 6 v` and `Σ q_c = 2 - 6 v`.  Near `x₀` let `C` be symmetric with the identity
`R diag(q) R = R` for `R := C + diag(s / q)`.  Let each triple `i < j < k` be in one of two
cases: (i) the triple of the labels is not in the argmax family of the crux, (ii) the block
`C[T]` has the determinant zero near `x₀`.  Then the chart function `Σ s_c` has a local
minimum at `x₀`.  The numbers `s_c` and `q_c` of the chart at `x₀` are not necessarily those
of the crux: only the two sums are. -/
theorem SixThreeCrux.isLocalMin_sum_of_cosineChart_of_pos (crux : SixThreeCrux) {X : Type*}
    [TopologicalSpace X] {C : X → Matrix (Fin 6) (Fin 6) ℝ} {q s : X → Fin 6 → ℝ} {x₀ : X}
    {b : Fin 6 → Fin 6} (hb : Function.Injective b)
    (hC : ∀ c d, ContinuousAt (fun x => C x c d) x₀)
    (hq : ContinuousAt q x₀) (hs : ContinuousAt s x₀)
    (hC₀ : C x₀ = cosineMatrix fun i => cruxScaledAtom crux (b i))
    (hqpos : ∀ c, 0 < q x₀ c) (hspos : ∀ c, 0 < s x₀ c)
    (hsum : ∑ c, s x₀ c = 1 + 6 * chartObjective (chartPointOfDesign crux.design))
    (hqsum : ∑ c, q x₀ c = 2 - 6 * chartObjective (chartPointOfDesign crux.design))
    (hsymm : ∀ᶠ x in 𝓝 x₀, (C x)ᵀ = C x)
    (hidem : ∀ᶠ x in 𝓝 x₀, (C x + Matrix.diagonal fun c => s x c / q x c)
      * Matrix.diagonal (q x) * (C x + Matrix.diagonal fun c => s x c / q x c)
        = C x + Matrix.diagonal fun c => s x c / q x c)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ({b i, b j, b k} : Finset (Fin 6)) ∉ chartArgmaxFamily (chartPointOfDesign crux.design) ∨
        ∀ᶠ x in 𝓝 x₀, ((C x).submatrix ![i, j, k] ![i, j, k]).det = 0) :
    IsLocalMin (fun x => ∑ c, s x c) x₀ := by
  have htrace : ∑ c, (q x₀ c * C x₀ c c + s x₀ c) = 3 := by
    have hone : ∀ c, q x₀ c * C x₀ c c + s x₀ c = q x₀ c + s x₀ c := fun c => by
      rw [hC₀, cosineMatrix_apply_self (a := fun i => cruxScaledAtom crux (b i)) (c := c)
        (crux.one_lt_cruxScaledAtom_dot (b c)), mul_one]
    rw [Finset.sum_congr rfl fun c _ => hone c, Finset.sum_add_distrib, hsum, hqsum]
    ring
  have hconfig := eventually_isGramConfiguration_cosine (fun c => hC c c) hq hs hqpos hsymm
    hidem htrace
  refine crux.isLocalMin_sum_of_cosineFamily hC (eventually_weight_pos hs hspos) hconfig hsum
    fun i j k hij hjk => ?_
  rcases htriple i j k hij hjk with h | h
  · left
    rw [hC₀]
    exact crux.not_posSemidef_cosineBlock_of_notMem hb hij.ne (hij.trans hjk).ne hjk.ne h
  · exact Or.inr h

/-- **THE CHART FORM OF THE LEVER.**  Let `C`, `q`, `s` be the functions of a chart of a
class on a topological space, continuous at the chart point `x₀` of a crux.  At `x₀` let `C`
be the cosine matrix of the scaled configuration of the crux in the labels `b`, let `s` be
its scaled weights and `q` its cosine weights.  Near `x₀` let `C` be symmetric with the
identity `R diag(q) R = R` for `R := C + diag(s / q)`.  Let each triple `i < j < k` be in one
of two cases: (i) the triple of the labels is not in the argmax family of the crux, (ii) the
block `C[T]` has the determinant zero near `x₀`.  Then the chart function `Σ s_c` has a local
minimum at `x₀`.

The proof.  The crux gives a Gram configuration at `x₀`
(`Gtz.SixThreeCrux.isGramConfiguration_cosine_cruxScaledAtom`).  The trace law
(`Gtz.CruxLever.eventually_isGramConfiguration_cosine`) gives a Gram configuration near
`x₀`.  The weights `s_c` are positive near `x₀`.  A triple outside the argmax family has a
block that is not positive semidefinite at `x₀`.  Then
`Gtz.SixThreeCrux.isLocalMin_sum_of_cosineFamily` gives the minimum.  No family of vectors
and no rank statement is necessary. -/
theorem SixThreeCrux.isLocalMin_sum_of_cosineChart (crux : SixThreeCrux) {X : Type*}
    [TopologicalSpace X] {C : X → Matrix (Fin 6) (Fin 6) ℝ} {q s : X → Fin 6 → ℝ} {x₀ : X}
    {b : Fin 6 → Fin 6} (hb : Function.Injective b)
    (hC : ∀ c d, ContinuousAt (fun x => C x c d) x₀)
    (hq : ContinuousAt q x₀) (hs : ContinuousAt s x₀)
    (hC₀ : C x₀ = cosineMatrix fun i => cruxScaledAtom crux (b i))
    (hs₀ : ∀ i, s x₀ i
      = crux.design.weight (b i) + chartObjective (chartPointOfDesign crux.design))
    (hq₀ : ∀ i, q x₀ i
      = s x₀ i * (cruxScaledAtom crux (b i) ⬝ᵥ cruxScaledAtom crux (b i) - 1))
    (hsymm : ∀ᶠ x in 𝓝 x₀, (C x)ᵀ = C x)
    (hidem : ∀ᶠ x in 𝓝 x₀, (C x + Matrix.diagonal fun c => s x c / q x c)
      * Matrix.diagonal (q x) * (C x + Matrix.diagonal fun c => s x c / q x c)
        = C x + Matrix.diagonal fun c => s x c / q x c)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ({b i, b j, b k} : Finset (Fin 6)) ∉ chartArgmaxFamily (chartPointOfDesign crux.design) ∨
        ∀ᶠ x in 𝓝 x₀, ((C x).submatrix ![i, j, k] ![i, j, k]).det = 0) :
    IsLocalMin (fun x => ∑ c, s x c) x₀ := by
  obtain ⟨hqpos, hspos, hsum, hqsum⟩ := crux.cosine_base_facts hb hs₀ hq₀
  exact crux.isLocalMin_sum_of_cosineChart_of_pos hb hC hq hs hC₀ hqpos hspos hsum hqsum hsymm
    hidem htriple

/-- **THE CHART FORM OF THE LEVER WITH THE 21 SCALAR EQUATIONS.**  This is
`Gtz.SixThreeCrux.isLocalMin_sum_of_cosineChart_of_pos` with the identity `R diag(q) R = R`
in the form of the equations of a chart: near `x₀` the matrix `C` is symmetric with a unit
diagonal, the six diagonal equations hold, and the equation of each two labels `c < d`
holds (`Gtz.CruxLever.cosine_mul_diagonal_mul_iff`). -/
theorem SixThreeCrux.isLocalMin_sum_of_cosineChart_of_equations (crux : SixThreeCrux)
    {X : Type*} [TopologicalSpace X] {C : X → Matrix (Fin 6) (Fin 6) ℝ}
    {q s : X → Fin 6 → ℝ} {x₀ : X} {b : Fin 6 → Fin 6} (hb : Function.Injective b)
    (hC : ∀ c d, ContinuousAt (fun x => C x c d) x₀)
    (hq : ContinuousAt q x₀) (hs : ContinuousAt s x₀)
    (hC₀ : C x₀ = cosineMatrix fun i => cruxScaledAtom crux (b i))
    (hqpos : ∀ c, 0 < q x₀ c) (hspos : ∀ c, 0 < s x₀ c)
    (hsum : ∑ c, s x₀ c = 1 + 6 * chartObjective (chartPointOfDesign crux.design))
    (hqsum : ∑ c, q x₀ c = 2 - 6 * chartObjective (chartPointOfDesign crux.design))
    (hsymm : ∀ᶠ x in 𝓝 x₀, (C x)ᵀ = C x)
    (hunit : ∀ᶠ x in 𝓝 x₀, ∀ c, C x c c = 1)
    (hdiagEq : ∀ᶠ x in 𝓝 x₀, ∀ c, (q x c + s x c) * (1 - q x c - s x c)
      = q x c * ∑ d ∈ Finset.univ.erase c, q x d * C x c d ^ 2)
    (hoffEq : ∀ᶠ x in 𝓝 x₀, ∀ c d, c < d → C x c d * (q x c + s x c + q x d + s x d - 1)
      + ∑ g ∈ (Finset.univ.erase c).erase d, q x g * C x c g * C x g d = 0)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ({b i, b j, b k} : Finset (Fin 6)) ∉ chartArgmaxFamily (chartPointOfDesign crux.design) ∨
        ∀ᶠ x in 𝓝 x₀, ((C x).submatrix ![i, j, k] ![i, j, k]).det = 0) :
    IsLocalMin (fun x => ∑ c, s x c) x₀ := by
  have hidem : ∀ᶠ x in 𝓝 x₀, (C x + Matrix.diagonal fun c => s x c / q x c)
      * Matrix.diagonal (q x) * (C x + Matrix.diagonal fun c => s x c / q x c)
        = C x + Matrix.diagonal fun c => s x c / q x c := by
    filter_upwards [eventually_weight_pos hq hqpos, hsymm, hunit, hdiagEq, hoffEq]
      with x hx₁ hx₂ hx₃ hx₄ hx₅
    refine (cosine_mul_diagonal_mul_iff (fun c => (hx₁ c).ne') hx₂ hx₃).mpr
      ⟨hx₄, fun c d hcd => ?_⟩
    rcases lt_or_gt_of_ne hcd with hlt | hgt
    · exact hx₅ c d hlt
    · exact cosine_offDiag_symm hx₂ (hx₅ d c hgt)
  exact crux.isLocalMin_sum_of_cosineChart_of_pos hb hC hq hs hC₀ hqpos hspos hsum hqsum hsymm
    hidem htriple

/-! ## One-variable calculus -/

namespace CruxLever

/-- **L6: THE NECESSARY CONDITIONS AT A LOCAL MINIMUM.**  Let `f : ℝ → ℝ` have a local
minimum at `x₀` and be continuous at `x₀`.  Then `deriv f x₀ = 0` and
`0 ≤ deriv (deriv f) x₀`.  The first part is the theorem of Fermat
(`IsLocalMin.deriv_eq_zero`).  For the second part: a negative second derivative gives a
local maximum (`isLocalMax_of_deriv_deriv_neg`), so `f` is constant near `x₀`, and its
second derivative is zero.  For a function with no derivative `deriv` is zero, so the
statement needs no hypothesis on the derivatives. -/
theorem deriv_eq_zero_and_second_nonneg {f : ℝ → ℝ} {x₀ : ℝ} (hmin : IsLocalMin f x₀)
    (hcont : ContinuousAt f x₀) : deriv f x₀ = 0 ∧ 0 ≤ deriv (deriv f) x₀ := by
  have hd := hmin.deriv_eq_zero
  refine ⟨hd, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hd hcont
  have hconst : f =ᶠ[𝓝 x₀] fun _ => f x₀ := by
    filter_upwards [hmin, hmax] with x h₁ h₂
    exact le_antisymm h₂ h₁
  have hsecond : deriv (deriv f) x₀ = deriv (deriv fun _ : ℝ => f x₀) x₀ :=
    hconst.deriv.deriv_eq
  rw [hsecond, deriv_const', deriv_const] at hneg
  exact lt_irrefl _ hneg

/-- **THE CONTINUITY HYPOTHESIS OF L6 IS NECESSARY.**  The function with the value `-1` at
zero and `-x²` at each other point has a local minimum at zero, and `deriv (deriv f) 0 = -2`.
It is not continuous at zero, so `deriv f 0 = 0`, and `deriv f x = -2 x` at each point. -/
theorem exists_isLocalMin_and_deriv_deriv_neg :
    ∃ f : ℝ → ℝ, IsLocalMin f 0 ∧ deriv (deriv f) 0 < 0 := by
  refine ⟨Function.update (fun x : ℝ => -x ^ 2) 0 (-1), ?_, ?_⟩
  · have hball : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    filter_upwards [hball] with x hx
    rw [Function.update_self]
    by_cases hx0 : x = 0
    · rw [hx0, Function.update_self]
    · rw [Function.update_of_ne hx0]
      have h := abs_lt.mp hx
      have hprod : 0 < (1 - x) * (1 + x) := mul_pos (by linarith) (by linarith)
      nlinarith
  · have hd : deriv (Function.update (fun x : ℝ => -x ^ 2) 0 (-1)) = fun x => -(2 * x) := by
      funext x
      by_cases hx0 : x = 0
      · rw [hx0, mul_zero, neg_zero]
        apply deriv_zero_of_not_differentiableAt
        intro hdiff
        have hcont := hdiff.continuousAt
        have h0 : Function.update (fun x : ℝ => -x ^ 2) 0 (-1) 0 < -(1 / 2) := by
          rw [Function.update_self]
          norm_num
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
          (hcont.eventually (gt_mem_nhds h0))
        have hypos : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
        have hyδ : min (δ / 2) (1 / 2) < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hyhalf : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
        have hlt := hball (y := min (δ / 2) (1 / 2)) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hypos]
          exact hyδ)
        rw [Function.update_of_ne hypos.ne'] at hlt
        nlinarith [mul_nonneg (sub_nonneg.mpr hyhalf) hypos.le]
      · have heq : Function.update (fun y : ℝ => -y ^ 2) 0 (-1) =ᶠ[𝓝 x] fun y => -y ^ 2 := by
          filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
          exact Function.update_of_ne hy _ _
        have hpow : HasDerivAt (-fun y : ℝ => y ^ 2) (-(2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).neg
        have hpow' : HasDerivAt (fun y : ℝ => -y ^ 2) (-(2 * x)) x := hpow
        rw [heq.deriv_eq, hpow'.deriv]
    have hlin : HasDerivAt (-fun y : ℝ => 2 * y) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).neg
    have hlin' : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) 0 := hlin
    rw [hd, hlin'.deriv]
    norm_num

/-- **L6': A NEGATIVE WEIGHTED SECOND-ORDER FORM GIVES NO LOCAL MINIMUM.**  Let `f` be
continuous at `z₀` and let `z₀ + c > 0`.  If `(z₀ + c) f''(z₀) + κ f'(z₀) < 0`, then `f` has
no local minimum at `z₀`.  The form needs no sign of `f'`. -/
theorem not_isLocalMin_of_second_order_neg {f : ℝ → ℝ} {z₀ c κ : ℝ}
    (hcont : ContinuousAt f z₀) (hpos : 0 < z₀ + c)
    (hlt : (z₀ + c) * deriv (deriv f) z₀ + κ * deriv f z₀ < 0) : ¬ IsLocalMin f z₀ := by
  intro hmin
  obtain ⟨h₁, h₂⟩ := deriv_eq_zero_and_second_nonneg hmin hcont
  rw [h₁, mul_zero, add_zero] at hlt
  exact absurd (mul_nonneg hpos.le h₂) (not_le.mpr hlt)

/-- **L6' WITH EXPLICIT DERIVATIVES.**  Let `f` have the derivative `f' z` at each `z` near
`z₀`, and let `f'` have the derivative `f''` at `z₀`.  Let `z₀ + c > 0`.  If
`(z₀ + c) f'' + κ f'(z₀) < 0`, then `f` has no local minimum at `z₀`. -/
theorem not_isLocalMin_of_hasDerivAt {f f' : ℝ → ℝ} {f'' z₀ c κ : ℝ}
    (hf : ∀ᶠ z in 𝓝 z₀, HasDerivAt f (f' z) z) (hf' : HasDerivAt f' f'' z₀)
    (hpos : 0 < z₀ + c) (hlt : (z₀ + c) * f'' + κ * f' z₀ < 0) : ¬ IsLocalMin f z₀ := by
  have hderiv : deriv f =ᶠ[𝓝 z₀] f' := hf.mono fun _ hz => hz.deriv
  have h₁ : deriv f z₀ = f' z₀ := hderiv.eq_of_nhds
  have h₂ : deriv (deriv f) z₀ = f'' := by
    rw [hderiv.deriv_eq]
    exact hf'.deriv
  refine not_isLocalMin_of_second_order_neg (κ := κ) hf.self_of_nhds.continuousAt hpos ?_
  rw [h₁, h₂]
  exact hlt

/-- **A LOCAL MINIMUM GOES THROUGH A STRICTLY INCREASING FUNCTION.**  Let `w = F ∘ ψ` near
`x₀`, with `F` strictly increasing on a set that holds the values of `ψ` near `x₀`.  If `w`
has a local minimum at `x₀`, then `ψ` has a local minimum at `x₀`. -/
theorem isLocalMin_of_strictMonoOn_comp {X : Type*} [TopologicalSpace X] {w ψ : X → ℝ}
    {F : ℝ → ℝ} {S : Set ℝ} {x₀ : X} (hF : StrictMonoOn F S)
    (hmem : ∀ᶠ x in 𝓝 x₀, ψ x ∈ S) (hw : ∀ᶠ x in 𝓝 x₀, w x = F (ψ x))
    (hmin : IsLocalMin w x₀) : IsLocalMin ψ x₀ := by
  have h₀ := hw.self_of_nhds
  have hmem₀ := hmem.self_of_nhds
  filter_upwards [hmin, hw, hmem] with x hx hwx hxS
  rw [hwx, h₀] at hx
  exact (hF.le_iff_le hmem₀ hxS).mp hx

/-- A local minimum on a normed space is a local minimum on each line through the point. -/
theorem isLocalMin_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x₀ : E} (hmin : IsLocalMin w x₀) (d : E) :
    IsLocalMin (fun τ : ℝ => w (x₀ + τ • d)) 0 := by
  have hline : ContinuousAt (fun τ : ℝ => x₀ + τ • d) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hmin' : IsLocalMin w ((fun τ : ℝ => x₀ + τ • d) 0) := by
    show IsLocalMin w (x₀ + (0 : ℝ) • d)
    rw [zero_smul, add_zero]
    exact hmin
  exact IsLocalMin.comp_continuous (g := fun τ : ℝ => x₀ + τ • d) (b := 0) hmin' hline

/-- **THE NECESSARY CONDITIONS ON EACH LINE OF A SHEET.**  Let `w` have a local minimum at a
point `x₀` of a normed space and be continuous at `x₀`.  On each line through `x₀` the first
derivative is zero and the second derivative is not negative.  This is "the gradient is zero
and the Hessian is positive semidefinite" with no hypothesis on the derivatives. -/
theorem deriv_line_eq_zero_and_second_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : E → ℝ} {x₀ : E} (hmin : IsLocalMin w x₀)
    (hcont : ContinuousAt w x₀) (d : E) :
    deriv (fun τ : ℝ => w (x₀ + τ • d)) 0 = 0
      ∧ 0 ≤ deriv (deriv fun τ : ℝ => w (x₀ + τ • d)) 0 := by
  have hline : ContinuousAt (fun τ : ℝ => x₀ + τ • d) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have h0 : x₀ + (0 : ℝ) • d = x₀ := by rw [zero_smul, add_zero]
  exact deriv_eq_zero_and_second_nonneg (isLocalMin_comp_line hmin d)
    (hcont.comp_of_eq hline h0)

end CruxLever

/-! ## The first-order and the second-order corollaries on a curve -/

/-- **G1: THE WEIGHT SUM OF A CURVE HAS A LOCAL MINIMUM AT A CRUX.**  The hypotheses are
those of `Gtz.SixThreeCrux.sum_le_sum_of_curve`. -/
theorem SixThreeCrux.isLocalMin_sum_of_curve (crux : SixThreeCrux)
    {a : ℝ → Fin 6 → Fin 3 → ℝ} {s : ℝ → Fin 6 → ℝ}
    (ha : ContinuousAt a 0) (hs : ContinuousAt s 0)
    (hs₀ : ∀ c, s 0 c
      = crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
    (hpars : ∀ τ, ∑ c, s τ c • atomMatrix (a τ c) = 1)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a 0 i) (a 0 j) (a 0 k)).PosSemidef ∨
        ∀ τ, (lightTripleGap (a τ i) (a τ j) (a τ k)).det = 0) :
    IsLocalMin (fun τ => ∑ c, s τ c) 0 :=
  crux.isLocalMin_sum_of_family (b := id) Function.injective_id ha hs hs₀
    (Eventually.of_forall hpars) fun i j k hij hjk =>
      (htriple i j k hij hjk).imp id Eventually.of_forall

/-- **G1, FIRST ORDER: THE DERIVATIVE OF THE WEIGHT SUM OF A CURVE IS ZERO AT A CRUX.**  The
hypotheses are those of `Gtz.SixThreeCrux.sum_le_sum_of_curve`. -/
theorem SixThreeCrux.deriv_sum_eq_zero_of_curve (crux : SixThreeCrux)
    {a : ℝ → Fin 6 → Fin 3 → ℝ} {s : ℝ → Fin 6 → ℝ}
    (ha : ContinuousAt a 0) (hs : ContinuousAt s 0)
    (hs₀ : ∀ c, s 0 c
      = crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
    (hpars : ∀ τ, ∑ c, s τ c • atomMatrix (a τ c) = 1)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a 0 i) (a 0 j) (a 0 k)).PosSemidef ∨
        ∀ τ, (lightTripleGap (a τ i) (a τ j) (a τ k)).det = 0) :
    deriv (fun τ => ∑ c, s τ c) 0 = 0 :=
  (crux.isLocalMin_sum_of_curve ha hs hs₀ hpars htriple).deriv_eq_zero

/-- **G1, SECOND ORDER: THE SECOND DERIVATIVE OF THE WEIGHT SUM OF A CURVE IS NOT NEGATIVE AT
A CRUX.**  The hypotheses are those of `Gtz.SixThreeCrux.sum_le_sum_of_curve`. -/
theorem SixThreeCrux.deriv_deriv_sum_nonneg_of_curve (crux : SixThreeCrux)
    {a : ℝ → Fin 6 → Fin 3 → ℝ} {s : ℝ → Fin 6 → ℝ}
    (ha : ContinuousAt a 0) (hs : ContinuousAt s 0)
    (hs₀ : ∀ c, s 0 c
      = crux.design.weight c + chartObjective (chartPointOfDesign crux.design))
    (hpars : ∀ τ, ∑ c, s τ c • atomMatrix (a τ c) = 1)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ¬ (lightTripleGap (a 0 i) (a 0 j) (a 0 k)).PosSemidef ∨
        ∀ τ, (lightTripleGap (a τ i) (a τ j) (a τ k)).det = 0) :
    0 ≤ deriv (deriv fun τ => ∑ c, s τ c) 0 :=
  (deriv_eq_zero_and_second_nonneg (crux.isLocalMin_sum_of_curve ha hs hs₀ hpars htriple)
    (continuousAt_sum_weight hs)).2

/-- **G1, THE FORM FOR A CLASS TEXT: NO CRUX ON A LINE WITH A NEGATIVE WEIGHTED SECOND-ORDER
FORM.**  Let `(a z, s z)` be a family of configurations on the real line, continuous at
`z₀`, with the Parseval identity near `z₀`.  Let the configuration at `z₀` be the scaled
configuration of a crux in the labels `b`.  Let each triple `i < j < k` be in one of two
cases: (i) the triple of the labels is not in the argmax family of the crux, (ii) the gap of
the triple has the determinant zero near `z₀`.  Let `w z := Σ s_c(z)` and `z₀ + c > 0`.  Then
`(z₀ + c) w''(z₀) + κ w'(z₀) < 0` is not possible. -/
theorem SixThreeCrux.false_of_line_of_second_order_neg (crux : SixThreeCrux)
    {a : ℝ → Fin 6 → Fin 3 → ℝ} {s : ℝ → Fin 6 → ℝ} {z₀ c κ : ℝ}
    {b : Fin 6 → Fin 6} (hb : Function.Injective b)
    (ha : ContinuousAt a z₀) (hs : ContinuousAt s z₀)
    (ha₀ : ∀ i, a z₀ i = cruxScaledAtom crux (b i))
    (hs₀ : ∀ i, s z₀ i
      = crux.design.weight (b i) + chartObjective (chartPointOfDesign crux.design))
    (hpars : ∀ᶠ z in 𝓝 z₀, ∑ i, s z i • atomMatrix (a z i) = 1)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ({b i, b j, b k} : Finset (Fin 6)) ∉ chartArgmaxFamily (chartPointOfDesign crux.design) ∨
        ∀ᶠ z in 𝓝 z₀, (lightTripleGap (a z i) (a z j) (a z k)).det = 0)
    (hpos : 0 < z₀ + c)
    (hlt : (z₀ + c) * deriv (deriv fun z => ∑ i, s z i) z₀
      + κ * deriv (fun z => ∑ i, s z i) z₀ < 0) : False :=
  not_isLocalMin_of_second_order_neg (continuousAt_sum_weight hs) hpos hlt
    (crux.isLocalMin_sum_of_family_of_argmax hb ha hs ha₀ hs₀ hpars htriple)

/-- **THE CHART LINE FORM: NO CRUX ON A CHART LINE WITH A DERIVATIVE THAT IS NOT ZERO.**  Let
`C`, `q`, `s` be the functions of a chart of a class on a line of the chart, with the
hypotheses of `Gtz.SixThreeCrux.isLocalMin_sum_of_cosineChart_of_pos` at the point `z₀`.
Near `z₀` let the weight sum be `F (χ z)` with `F` strictly increasing on a set that holds
the values of `χ`.  Then `deriv χ z₀ ≠ 0` is not possible. -/
theorem SixThreeCrux.false_of_cosineLine_of_deriv_ne_zero (crux : SixThreeCrux)
    {C : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {q s : ℝ → Fin 6 → ℝ} {z₀ : ℝ}
    {b : Fin 6 → Fin 6} (hb : Function.Injective b)
    (hC : ∀ c d, ContinuousAt (fun z => C z c d) z₀)
    (hq : ContinuousAt q z₀) (hs : ContinuousAt s z₀)
    (hC₀ : C z₀ = cosineMatrix fun i => cruxScaledAtom crux (b i))
    (hqpos : ∀ c, 0 < q z₀ c) (hspos : ∀ c, 0 < s z₀ c)
    (hsum : ∑ c, s z₀ c = 1 + 6 * chartObjective (chartPointOfDesign crux.design))
    (hqsum : ∑ c, q z₀ c = 2 - 6 * chartObjective (chartPointOfDesign crux.design))
    (hsymm : ∀ᶠ z in 𝓝 z₀, (C z)ᵀ = C z)
    (hidem : ∀ᶠ z in 𝓝 z₀, (C z + Matrix.diagonal fun c => s z c / q z c)
      * Matrix.diagonal (q z) * (C z + Matrix.diagonal fun c => s z c / q z c)
        = C z + Matrix.diagonal fun c => s z c / q z c)
    (htriple : ∀ i j k : Fin 6, i < j → j < k →
      ({b i, b j, b k} : Finset (Fin 6)) ∉ chartArgmaxFamily (chartPointOfDesign crux.design) ∨
        ∀ᶠ z in 𝓝 z₀, ((C z).submatrix ![i, j, k] ![i, j, k]).det = 0)
    {χ F : ℝ → ℝ} {S : Set ℝ} (hF : StrictMonoOn F S) (hmem : ∀ᶠ z in 𝓝 z₀, χ z ∈ S)
    (hw : ∀ᶠ z in 𝓝 z₀, ∑ c, s z c = F (χ z)) (hderiv : deriv χ z₀ ≠ 0) : False :=
  hderiv (isLocalMin_of_strictMonoOn_comp hF hmem hw
    (crux.isLocalMin_sum_of_cosineChart_of_pos hb hC hq hs hC₀ hqpos hspos hsum hqsum hsymm
      hidem htriple)).deriv_eq_zero

end Gtz
