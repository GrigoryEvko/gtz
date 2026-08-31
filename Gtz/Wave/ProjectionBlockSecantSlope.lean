/-
# First-order determinant slopes of projection blocks

The corrected-merge blow-up is naturally compact in projection/weight chart
coordinates, while the lifted triples are naturally described by physical
gap matrices.  Determinants remove the orthogonal gauge between these two
descriptions.

This module proves three unconditional facts:

* a convergent matrix secant gives the exact first-order determinant;
* projection-block secants are the corresponding compressed chart tangent;
* at a chart-tight row, the determinant coefficient is its tangent slope
  multiplied by the positive transverse second invariant.
-/
import Gtz.Wave.CorrectedMergeSubsetTransport
import Gtz.Wave.DesignSplitChartBlowup
import Gtz.Wave.ProjectionBlockObjective
import Gtz.Wave.FiveThreeChartDesignNullTransport
import Gtz.Wave.FunnelSpectralPinch
import Gtz.Wave.KirchhoffSignTower

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset Filter Topology

/-- The normalized secant of a three-by-three matrix path. -/
noncomputable def matrixSecant (base : Matrix (Fin 3) (Fin 3) ℝ)
    (next : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (scale : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (scale n)⁻¹ • (next n - base)

/-- **THE FIRST-ORDER DETERMINANT OF AN ARBITRARY MATRIX SECANT.** -/
theorem tendsto_det_div_scale_of_matrixSecant
    (base : Matrix (Fin 3) (Fin 3) ℝ)
    (next : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : Matrix (Fin 3) (Fin 3) ℝ}
    (hsecant : Tendsto (matrixSecant base next scale) atTop (nhds direction))
    (hdet : base.det = 0) :
    Tendsto (fun n => (next n).det / scale n) atTop
      (nhds (Matrix.trace (base.adjugate * direction))) := by
  have hnext : ∀ n, next n = base + scale n • matrixSecant base next scale n := by
    intro n
    rw [matrixSecant, smul_smul, mul_inv_cancel₀ (hscalePos n).ne', one_smul]
    abel
  have hquot : ∀ n, (next n).det / scale n
      = Matrix.trace (base.adjugate * matrixSecant base next scale n)
        + scale n * Matrix.trace
            ((matrixSecant base next scale n).adjugate * base)
        + (scale n)^2 * (matrixSecant base next scale n).det := by
    intro n
    rw [hnext n, det_add_smul_fin_three, hdet]
    field_simp [(hscalePos n).ne']
    ring
  have hfirst : Tendsto
      (fun n => Matrix.trace (base.adjugate * matrixSecant base next scale n))
      atTop (nhds (Matrix.trace (base.adjugate * direction))) :=
    (((continuous_const.matrix_mul continuous_id).matrix_trace).tendsto direction).comp
      hsecant
  have hsecond : Tendsto
      (fun n => Matrix.trace ((matrixSecant base next scale n).adjugate * base))
      atTop (nhds (Matrix.trace (direction.adjugate * base))) :=
    (((continuous_id.matrix_adjugate.matrix_mul continuous_const).matrix_trace).tendsto
      direction).comp hsecant
  have hthird : Tendsto
      (fun n => (matrixSecant base next scale n).det)
      atTop (nhds direction.det) :=
    (continuous_id.matrix_det.tendsto direction).comp hsecant
  have htotal := hfirst.add ((hscale.mul hsecond).add ((hscale.pow 2).mul hthird))
  have htotal0 : Tendsto
      (fun n => Matrix.trace (base.adjugate * matrixSecant base next scale n)
        + (scale n * Matrix.trace ((matrixSecant base next scale n).adjugate * base)
          + (scale n)^2 * (matrixSecant base next scale n).det))
      atTop (nhds (Matrix.trace (base.adjugate * direction))) := by
    convert htotal using 1 <;> norm_num
  have htotal' : Tendsto
      (fun n => Matrix.trace (base.adjugate * matrixSecant base next scale n)
        + scale n * Matrix.trace ((matrixSecant base next scale n).adjugate * base)
        + (scale n)^2 * (matrixSecant base next scale n).det)
      atTop (nhds (Matrix.trace (base.adjugate * direction))) := by
    exact htotal0.congr' (Filter.Eventually.of_forall fun _ => by ring)
  exact htotal'.congr' (Filter.Eventually.of_forall fun n => (hquot n).symm)

/-- The compressed tangent direction of a selected projection block. -/
def projectionBlockGapDirection
    {size rank : ℕ} (selected : Finset (Fin size))
    (hcard : selected.card = rank)
    (directionMatrix : Matrix (Fin size) (Fin size) ℝ)
    (directionWeight : Fin size → ℝ) : Matrix (Fin rank) (Fin rank) ℝ :=
  (chartStationaryGap directionMatrix directionWeight).submatrix
    (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)

/-- **PROJECTION-BLOCK SECANTS ARE COMPRESSED CHART TANGENTS.** -/
theorem tendsto_projectionBlockGap_secant
    {size rank : ℕ} (base : WeightedDesign size rank)
    (next : ℕ → WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    {scale : ℕ → ℝ}
    {directionMatrix : Matrix (Fin size) (Fin size) ℝ}
    {directionWeight : Fin size → ℝ}
    (hprojection : Tendsto
      (fun n => (scale n)⁻¹ •
        (projectionOfDesign (next n) - projectionOfDesign base))
      atTop (nhds directionMatrix))
    (hweight : Tendsto
      (fun n label => ((next n).weight label - base.weight label) / scale n)
      atTop (nhds directionWeight)) :
    Tendsto
      (fun n => (scale n)⁻¹ •
        (projectionBlockGap (next n) selected hcard
          - projectionBlockGap base selected hcard))
      atTop (nhds (projectionBlockGapDirection selected hcard
        directionMatrix directionWeight)) := by
  apply tendsto_pi_nhds.mpr
  intro left
  apply tendsto_pi_nhds.mpr
  intro right
  have hp := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hprojection
    (selected.orderEmbOfFin hcard left)) (selected.orderEmbOfFin hcard right)
  by_cases heq : left = right
  · subst right
    have hw := tendsto_pi_nhds.mp hweight (selected.orderEmbOfFin hcard left)
    have hcombined := hp.sub hw
    have hcombined' : Tendsto
        (fun n => (scale n)⁻¹ *
            (projectionOfDesign (next n) (selected.orderEmbOfFin hcard left)
              (selected.orderEmbOfFin hcard left)
              - projectionOfDesign base (selected.orderEmbOfFin hcard left)
                (selected.orderEmbOfFin hcard left))
          - (scale n)⁻¹ * ((next n).weight (selected.orderEmbOfFin hcard left)
              - base.weight (selected.orderEmbOfFin hcard left)))
        atTop (nhds (projectionBlockGapDirection selected hcard
          directionMatrix directionWeight left left)) := by
      simpa only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        projectionBlockGapDirection, Matrix.submatrix_apply,
        chartStationaryGap, Matrix.diagonal_apply, if_pos,
        div_eq_inv_mul, Function.comp_apply] using hcombined
    refine hcombined'.congr' (Filter.Eventually.of_forall fun n => ?_)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      projectionBlockGap_apply, if_pos, projectionBlockGapDirection,
      Matrix.submatrix_apply, chartStationaryGap, Matrix.diagonal_apply,
      div_eq_inv_mul, Function.comp_apply]
    ring
  · have hpickNe : selected.orderEmbOfFin hcard left
        ≠ selected.orderEmbOfFin hcard right :=
      (selected.orderEmbOfFin hcard).injective.ne heq
    have hp' : Tendsto
        (fun n => (scale n)⁻¹ *
          (projectionOfDesign (next n) (selected.orderEmbOfFin hcard left)
              (selected.orderEmbOfFin hcard right)
            - projectionOfDesign base (selected.orderEmbOfFin hcard left)
              (selected.orderEmbOfFin hcard right)))
        atTop (nhds (projectionBlockGapDirection selected hcard
          directionMatrix directionWeight left right)) := by
      simpa only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        projectionBlockGapDirection, Matrix.submatrix_apply,
        chartStationaryGap, Matrix.diagonal_apply, if_neg hpickNe,
        sub_zero, Function.comp_apply] using hp
    refine hp'.congr' (Filter.Eventually.of_forall fun n => ?_)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      projectionBlockGap_apply, if_neg heq, projectionBlockGapDirection,
      Matrix.submatrix_apply, chartStationaryGap, Matrix.diagonal_apply,
      if_neg hpickNe, div_eq_inv_mul, Function.comp_apply]
    ring

/-- The local compression reads the same quadratic form as its supported
ambient chart row. -/
theorem chartTangentSlope_eq_localBlockDirection
    {size rank : ℕ} (selected : Finset (Fin size))
    (hcard : selected.card = rank) (tightRow : Fin size → ℝ)
    (hsupport : ∀ label, label ∉ selected → tightRow label = 0)
    (directionMatrix : Matrix (Fin size) (Fin size) ℝ)
    (directionWeight : Fin size → ℝ) :
    chartTangentSlope tightRow directionMatrix directionWeight
      = chartTightLocalRow selected hcard tightRow ⬝ᵥ
          (projectionBlockGapDirection selected hcard
            directionMatrix directionWeight *ᵥ
              chartTightLocalRow selected hcard tightRow) := by
  let pick := selected.orderEmbOfFin hcard
  have himage : Finset.image pick Finset.univ = selected := image_orderEmbOfFin hcard
  have htransport := dotProduct_mulVec_submatrix_pick_eq_of_support
    (chartStationaryGap directionMatrix directionWeight) pick pick.injective
      himage hsupport
  change (fun index => tightRow (pick index)) ⬝ᵥ
      ((chartStationaryGap directionMatrix directionWeight).submatrix pick pick *ᵥ
        fun index => tightRow (pick index))
    = tightRow ⬝ᵥ
        (chartStationaryGap directionMatrix directionWeight *ᵥ tightRow) at htransport
  change chartTangentSlope tightRow directionMatrix directionWeight
      = (fun index => tightRow (pick index)) ⬝ᵥ
          ((chartStationaryGap directionMatrix directionWeight).submatrix pick pick *ᵥ
            fun index => tightRow (pick index))
  rw [chartTangentSlope]
  exact htransport.symm

/-- **THE ADJUGATE COEFFICIENT OF A TIGHT BLOCK IS ITS CHART SLOPE.** -/
theorem trace_adjugate_projectionBlockGapDirection_eq
    {size : ℕ} (design : WeightedDesign size 3)
    (selected : Finset (Fin size)) (hcard : selected.card = 3)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign design)
      design.weight 0 selected tightRow)
    (directionMatrix : Matrix (Fin size) (Fin size) ℝ)
    (directionWeight : Fin size → ℝ)
    (hsymmetric : directionMatrixᵀ = directionMatrix) :
    Matrix.trace ((projectionBlockGap design selected hcard).adjugate
        * projectionBlockGapDirection selected hcard
            directionMatrix directionWeight)
      = secondInvariantOfThree (projectionBlockGap design selected hcard)
          * chartTangentSlope tightRow directionMatrix directionWeight := by
  let localRow := chartTightLocalRow selected hcard tightRow
  have hlocalUnit : localRow ⬝ᵥ localRow = 1 := by
    have hlength := dotProduct_self_pick_eq_of_support
      (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard).injective
      (image_orderEmbOfFin hcard) htight.hasSupport
    change localRow ⬝ᵥ localRow = tightRow ⬝ᵥ tightRow at hlength
    rw [htight.isUnit] at hlength
    exact hlength
  have hnull : projectionBlockGap design selected hcard *ᵥ localRow = 0 := by
    simpa only [projectionBlockGap, localRow] using
      projectionBlock_mulVec_chartTightLocalRow_eq_zero
        design selected hcard tightRow htight
  have hbaseSymm : (projectionBlockGap design selected hcard)ᵀ
      = projectionBlockGap design selected hcard := by
    rw [projectionBlockGap, Matrix.transpose_sub, Matrix.diagonal_transpose,
      Matrix.transpose_submatrix, projectionOfDesign_transpose]
  have hdirectionSymm :
      (projectionBlockGapDirection selected hcard directionMatrix directionWeight)ᵀ
        = projectionBlockGapDirection selected hcard directionMatrix directionWeight := by
    rw [projectionBlockGapDirection, Matrix.transpose_submatrix,
      chartStationaryGap_transpose hsymmetric]
  rw [adjugate_eq_smul_atomMatrix_of_unit_null
      hbaseSymm hnull hlocalUnit,
    Matrix.smul_mul, Matrix.trace_smul,
    trace_atomMatrix_mul_of_symmetric localRow hdirectionSymm, smul_eq_mul]
  rw [chartTangentSlope_eq_localBlockDirection selected hcard tightRow
    htight.hasSupport directionMatrix directionWeight]

/-- **THE DETERMINANT SECANT OF A TIGHT PROJECTION BLOCK.** -/
theorem tendsto_det_projectionBlockGap_div_scale
    {size : ℕ} (base : WeightedDesign size 3)
    (next : ℕ → WeightedDesign size 3)
    (selected : Finset (Fin size)) (hcard : selected.card = 3)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign base)
      base.weight 0 selected tightRow)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {directionMatrix : Matrix (Fin size) (Fin size) ℝ}
    {directionWeight : Fin size → ℝ}
    (hprojection : Tendsto
      (fun n => (scale n)⁻¹ •
        (projectionOfDesign (next n) - projectionOfDesign base))
      atTop (nhds directionMatrix))
    (hweight : Tendsto
      (fun n label => ((next n).weight label - base.weight label) / scale n)
      atTop (nhds directionWeight))
    (hsymmetric : directionMatrixᵀ = directionMatrix) :
    Tendsto (fun n => (projectionBlockGap (next n) selected hcard).det / scale n)
      atTop (nhds
        (secondInvariantOfThree (projectionBlockGap base selected hcard)
          * chartTangentSlope tightRow directionMatrix directionWeight)) := by
  let localRow := chartTightLocalRow selected hcard tightRow
  have hlocalUnit : localRow ⬝ᵥ localRow = 1 := by
    have hlength := dotProduct_self_pick_eq_of_support
      (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard).injective
      (image_orderEmbOfFin hcard) htight.hasSupport
    change localRow ⬝ᵥ localRow = tightRow ⬝ᵥ tightRow at hlength
    rw [htight.isUnit] at hlength
    exact hlength
  have hnull : projectionBlockGap base selected hcard *ᵥ localRow = 0 := by
    simpa only [projectionBlockGap, localRow] using
      projectionBlock_mulVec_chartTightLocalRow_eq_zero
        base selected hcard tightRow htight
  have hdet : (projectionBlockGap base selected hcard).det = 0 :=
    det_eq_zero_of_unit_null hnull hlocalUnit
  have hblockSecant := tendsto_projectionBlockGap_secant
    base next selected hcard hprojection hweight
  have hdetLimit := tendsto_det_div_scale_of_matrixSecant
    (projectionBlockGap base selected hcard)
    (fun n => projectionBlockGap (next n) selected hcard)
    hscalePos hscale hblockSecant hdet
  simpa only [trace_adjugate_projectionBlockGapDirection_eq
    base selected hcard tightRow htight directionMatrix directionWeight hsymmetric]
    using hdetLimit

/-- **THE FINSET-INDEXED DETERMINANT BRIDGE.**  A selected projection-block
determinant is the physical gap determinant times the product of its positive
weights. -/
theorem det_projectionBlockGap_eq_weightProduct_mul_gapDet
    {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank) :
    (projectionBlockGap design selected hcard).det
      = (∏ label ∈ selected, design.weight label)
          * (subsetSum design selected - 1).det := by
  let pick := selected.orderEmbOfFin hcard
  have hbridge := det_projectionBlock_sub_weightDiagonal design pick
  have himage : Finset.image pick Finset.univ = selected := image_orderEmbOfFin hcard
  have hproduct : (∏ slot, design.weight (pick slot))
      = ∏ label ∈ selected, design.weight label := by
    conv_rhs => rw [← himage]
    rw [Finset.prod_image pick.injective.injOn]
  rw [det_mul_transpose_sub_one_comm,
    transpose_mul_selectedAtomRows design pick pick.injective, himage,
    hproduct] at hbridge
  simpa only [projectionBlockGap, pick] using hbridge

/-- A convergent scaled weight secant makes the weights themselves converge. -/
theorem tendsto_weight_of_tendsto_div_scale
    {size rank : ℕ} (base : WeightedDesign size rank)
    (next : ℕ → WeightedDesign size rank)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {directionWeight : Fin size → ℝ}
    (hweight : Tendsto
      (fun n label => ((next n).weight label - base.weight label) / scale n)
      atTop (nhds directionWeight)) (label : Fin size) :
    Tendsto (fun n => (next n).weight label) atTop (nhds (base.weight label)) := by
  have hquot := tendsto_pi_nhds.mp hweight label
  have hdiff0 : Tendsto
      (fun n => (next n).weight label - base.weight label)
      atTop (nhds 0) := by
    have hproduct := hscale.mul hquot
    have hproduct' : Tendsto
        (fun n => scale n * (((next n).weight label - base.weight label) / scale n))
        atTop (nhds 0) := by simpa using hproduct
    refine hproduct'.congr' (Filter.Eventually.of_forall fun n => ?_)
    field_simp [(hscalePos n).ne']
  have hadd : Tendsto
      (fun n => base.weight label
        + ((next n).weight label - base.weight label))
      atTop (nhds (base.weight label + 0)) :=
    tendsto_const_nhds.add hdiff0
  convert hadd using 1 <;> ring

/-- **THE PHYSICAL GAP DETERMINANT HAS THE SAME TANGENT SLOPE.**  The only
conversion factor is the positive product of the selected base weights. -/
theorem tendsto_gapDet_div_scale_of_chartTangent
    {size : ℕ} (base : WeightedDesign size 3)
    (next : ℕ → WeightedDesign size 3)
    (selected : Finset (Fin size)) (hcard : selected.card = 3)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign base)
      base.weight 0 selected tightRow)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {directionMatrix : Matrix (Fin size) (Fin size) ℝ}
    {directionWeight : Fin size → ℝ}
    (hprojection : Tendsto
      (fun n => (scale n)⁻¹ •
        (projectionOfDesign (next n) - projectionOfDesign base))
      atTop (nhds directionMatrix))
    (hweight : Tendsto
      (fun n label => ((next n).weight label - base.weight label) / scale n)
      atTop (nhds directionWeight))
    (hsymmetric : directionMatrixᵀ = directionMatrix) :
    Tendsto (fun n => (subsetSum (next n) selected - 1).det / scale n)
      atTop (nhds
        ((secondInvariantOfThree (projectionBlockGap base selected hcard)
            * chartTangentSlope tightRow directionMatrix directionWeight)
          / (∏ label ∈ selected, base.weight label))) := by
  have hchart := tendsto_det_projectionBlockGap_div_scale
    base next selected hcard tightRow htight hscalePos hscale
      hprojection hweight hsymmetric
  have hweights : Tendsto
      (fun n => ∏ label ∈ selected, (next n).weight label)
      atTop (nhds (∏ label ∈ selected, base.weight label)) := by
    exact tendsto_finset_prod selected fun label _ =>
      tendsto_weight_of_tendsto_div_scale
        base next hscalePos hscale hweight label
  have hbaseProductPos : 0 < ∏ label ∈ selected, base.weight label :=
    Finset.prod_pos fun label _ => base.weight_pos label
  have hquotient := hchart.div hweights hbaseProductPos.ne'
  refine hquotient.congr' (Filter.Eventually.of_forall fun n => ?_)
  change ((projectionBlockGap (next n) selected hcard).det / scale n)
      / (∏ label ∈ selected, (next n).weight label)
    = (subsetSum (next n) selected - 1).det / scale n
  rw [det_projectionBlockGap_eq_weightProduct_mul_gapDet
    (next n) selected hcard]
  field_simp [Finset.prod_ne_zero_iff.mpr
    (fun label _ => (next n).weight_pos label |>.ne')]

end Gtz
