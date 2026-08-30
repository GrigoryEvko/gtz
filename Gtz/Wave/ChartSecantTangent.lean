/-
# Secants of chart points converge to chart tangents

The chart of a weighted design is an orthogonal projection together with a
simplex weight vector.  This module proves the exact sequential bridge needed
at a boundary: if positive rescaled secants of projection/simplex points
converge, their limit satisfies `IsChartTangent`.
-/
import Gtz.Quantitative.ChartStrongStationary
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- The exact quadratic identity obeyed by a rescaled secant between two
idempotents. -/
theorem projector_secant_identity
    {size : ℕ} {projection next direction : Matrix (Fin size) (Fin size) ℝ}
    {scale : ℝ} (hscale : scale ≠ 0)
    (hprojection : projection * projection = projection)
    (hnext : next * next = next)
    (hsecant : next = projection + scale • direction) :
    projection * direction + direction * projection - direction
        + scale • (direction * direction) = 0 := by
  rw [hsecant] at hnext
  have hnextExpanded := hnext
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hprojection] at hnextExpanded
  have hscaled : scale •
      (projection * direction + direction * projection - direction
        + scale • (direction * direction)) = 0 := by
    rw [smul_add, smul_sub, smul_add, smul_smul]
    calc
      scale • (projection * direction) + scale • (direction * projection)
            - scale • direction + (scale * scale) • (direction * direction)
          = (projection + scale • (direction * projection)
              + scale • (projection * direction
                + scale • (direction * direction)))
            - (projection + scale • direction) := by module
      _ = 0 := sub_eq_zero.mpr hnextExpanded
  exact (smul_eq_zero.mp hscaled).resolve_left hscale

/-- The range block of a projector secant is quadratic in the scale. -/
theorem projector_mul_secant_mul_projector
    {size : ℕ} {projection direction : Matrix (Fin size) (Fin size) ℝ}
    {scale : ℝ}
    (hprojection : projection * projection = projection)
    (hidentity : projection * direction + direction * projection - direction
        + scale • (direction * direction) = 0) :
    projection * direction * projection
      = (-scale) • (projection * (direction * direction) * projection) := by
  have hzero := congrArg (fun matrix => projection * matrix * projection) hidentity
  simp only [Matrix.mul_zero] at hzero
  have hfirst : projection * (projection * direction) * projection
      = projection * direction * projection := by
    rw [← Matrix.mul_assoc projection projection direction, hprojection]
  have hsecond : projection * (direction * projection) * projection
      = projection * direction * projection := by
    rw [← Matrix.mul_assoc projection direction projection,
      Matrix.mul_assoc (projection * direction) projection projection,
      hprojection]
  have hscaled : projection * (scale • (direction * direction)) * projection
      = scale • (projection * (direction * direction) * projection) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hzero' : projection * direction * projection
      + scale • (projection * (direction * direction) * projection) = 0 := by
    have hzeroExpanded : projection * direction * projection
        + projection * direction * projection - projection * direction * projection
        + scale • (projection * (direction * direction) * projection) = 0 := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        hfirst, hsecond, hscaled, Matrix.zero_mul] using hzero
    abel_nf at hzeroExpanded
    exact hzeroExpanded
  simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hzero'

/-- The complementary block of a projector secant is likewise quadratic. -/
theorem complProjection_mul_secant_mul_complProjection
    {size : ℕ} {projection direction : Matrix (Fin size) (Fin size) ℝ}
    {scale : ℝ}
    (hprojection : projection * projection = projection)
    (hidentity : projection * direction + direction * projection - direction
        + scale • (direction * direction) = 0) :
    (1 - projection) * direction * (1 - projection)
      = scale • ((1 - projection) * (direction * direction) * (1 - projection)) := by
  let compl : Matrix (Fin size) (Fin size) ℝ := 1 - projection
  change compl * direction * compl
    = scale • (compl * (direction * direction) * compl)
  have hcomplProjection : compl * projection = 0 := by
    dsimp only [compl]
    rw [Matrix.sub_mul, Matrix.one_mul, hprojection, sub_self]
  have hprojectionCompl : projection * compl = 0 := by
    dsimp only [compl]
    rw [Matrix.mul_sub, Matrix.mul_one, hprojection, sub_self]
  have hzero := congrArg
    (fun matrix => compl * matrix * compl) hidentity
  simp only [Matrix.mul_zero] at hzero
  have hfirst : compl * (projection * direction) * compl = 0 := by
    rw [← Matrix.mul_assoc compl projection direction, hcomplProjection,
      Matrix.zero_mul, Matrix.zero_mul]
  have hsecond : compl * (direction * projection) * compl = 0 := by
    rw [← Matrix.mul_assoc compl direction projection,
      Matrix.mul_assoc (compl * direction) projection compl,
      hprojectionCompl, Matrix.mul_zero]
  have hscaled : compl * (scale • (direction * direction)) * compl
      = scale • (compl * (direction * direction) * compl) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hzeroExpanded : 0 + 0 - compl * direction * compl
      + scale • (compl * (direction * direction) * compl) = 0 := by
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      hfirst, hsecond, hscaled, Matrix.zero_mul] using hzero
  have hzero' : -(compl * direction * compl)
      + scale • (compl * (direction * direction) * compl) = 0 := by
    simpa only [zero_add, zero_sub] using hzeroExpanded
  simpa only [neg_neg] using (eq_neg_of_add_eq_zero_right hzero').symm

/-- **CONVERGENT PROJECTOR/SIMPLEX SECANTS ARE CHART TANGENTS.** -/
theorem isChartTangent_of_projector_simplex_secants
    {size : ℕ}
    {projection : Matrix (Fin size) (Fin size) ℝ}
    (hprojectionSymm : projectionᵀ = projection)
    (hprojectionIdem : projection * projection = projection)
    {nextProjection : ℕ → Matrix (Fin size) (Fin size) ℝ}
    (hnextSymm : ∀ n, (nextProjection n)ᵀ = nextProjection n)
    (hnextIdem : ∀ n, nextProjection n * nextProjection n = nextProjection n)
    {weight : Fin size → ℝ} (hweightSum : ∑ label, weight label = 1)
    {nextWeight : ℕ → Fin size → ℝ}
    (hnextWeightSum : ∀ n, ∑ label, nextWeight n label = 1)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {directionMatrix : Matrix (Fin size) (Fin size) ℝ}
    (hdirectionMatrix : Tendsto
      (fun n => (scale n)⁻¹ • (nextProjection n - projection)) atTop
      (nhds directionMatrix))
    {directionWeight : Fin size → ℝ}
    (hdirectionWeight : Tendsto
      (fun n label => (nextWeight n label - weight label) / scale n) atTop
      (nhds directionWeight)) :
    IsChartTangent projection directionMatrix directionWeight := by
  let secant : ℕ → Matrix (Fin size) (Fin size) ℝ := fun n =>
    (scale n)⁻¹ • (nextProjection n - projection)
  have hsecant : Tendsto secant atTop (nhds directionMatrix) :=
    hdirectionMatrix
  have hnextEq : ∀ n, nextProjection n = projection + scale n • secant n := by
    intro n
    dsimp only [secant]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hscalePos n)), one_smul]
    abel
  have hidentity : ∀ n,
      projection * secant n + secant n * projection - secant n
        + scale n • (secant n * secant n) = 0 := by
    intro n
    exact projector_secant_identity (ne_of_gt (hscalePos n))
      hprojectionIdem (hnextIdem n) (hnextEq n)
  refine
    { isSymmetric := ?_
      rangeBlock_eq_zero := ?_
      kernelBlock_eq_zero := ?_
      weight_sum_zero := ?_ }
  · have hsecantSymm : ∀ n, (secant n)ᵀ = secant n := by
      intro n
      dsimp only [secant]
      rw [Matrix.transpose_smul, Matrix.transpose_sub,
        hnextSymm n, hprojectionSymm]
    ext row column
    change directionMatrix column row = directionMatrix row column
    have hrowColumn := tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp hsecant row) column
    have hcolumnRow := tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp hsecant column) row
    have hfun : (fun n => secant n column row)
        = fun n => secant n row column := by
      funext n
      have hentry := congrArg (fun matrix => matrix row column) (hsecantSymm n)
      simpa only [Matrix.transpose_apply] using hentry
    rw [hfun] at hcolumnRow
    exact tendsto_nhds_unique hcolumnRow hrowColumn
  · have hleft : Tendsto (fun n => projection * secant n * projection) atTop
        (nhds (projection * directionMatrix * projection)) :=
      (tendsto_const_nhds.mul hsecant).mul tendsto_const_nhds
    have hright : Tendsto
        (fun n => (-scale n) •
          (projection * (secant n * secant n) * projection)) atTop
        (nhds 0) := by
      have hscaleNeg : Tendsto (fun n => -scale n) atTop (nhds 0) := by
        simpa using hscale.neg
      have hquad : Tendsto
          (fun n => projection * (secant n * secant n) * projection) atTop
          (nhds (projection * (directionMatrix * directionMatrix) * projection)) :=
        (tendsto_const_nhds.mul (hsecant.mul hsecant)).mul tendsto_const_nhds
      simpa only [zero_smul] using hscaleNeg.smul hquad
    have heq : (fun n => projection * secant n * projection)
        = fun n => (-scale n) •
          (projection * (secant n * secant n) * projection) := by
      funext n
      exact projector_mul_secant_mul_projector hprojectionIdem (hidentity n)
    rw [heq] at hleft
    exact tendsto_nhds_unique hleft hright
  · have hleft : Tendsto
        (fun n => (1 - projection) * secant n * (1 - projection)) atTop
        (nhds ((1 - projection) * directionMatrix * (1 - projection))) :=
      (tendsto_const_nhds.mul hsecant).mul tendsto_const_nhds
    have hright : Tendsto
        (fun n => scale n •
          ((1 - projection) * (secant n * secant n) * (1 - projection))) atTop
        (nhds 0) := by
      have hquad : Tendsto
          (fun n => (1 - projection) * (secant n * secant n)
            * (1 - projection)) atTop
          (nhds ((1 - projection) * (directionMatrix * directionMatrix)
            * (1 - projection))) :=
        (tendsto_const_nhds.mul (hsecant.mul hsecant)).mul tendsto_const_nhds
      simpa only [zero_smul] using hscale.smul hquad
    have heq : (fun n => (1 - projection) * secant n * (1 - projection))
        = fun n => scale n •
          ((1 - projection) * (secant n * secant n) * (1 - projection)) := by
      funext n
      exact complProjection_mul_secant_mul_complProjection
        hprojectionIdem (hidentity n)
    rw [heq] at hleft
    exact tendsto_nhds_unique hleft hright
  · have hsumSecant : ∀ n,
        ∑ label : Fin size,
          (nextWeight n label - weight label) / scale n = 0 := by
      intro n
      rw [← Finset.sum_div, Finset.sum_sub_distrib,
        hnextWeightSum n, hweightSum, sub_self, zero_div]
    have hsumLimit : Tendsto
        (fun n => ∑ label : Fin size,
          (nextWeight n label - weight label) / scale n) atTop
        (nhds (∑ label : Fin size, directionWeight label)) := by
      exact tendsto_finsetSum Finset.univ fun label _ =>
        (tendsto_pi_nhds.mp hdirectionWeight label)
    have hzero : Tendsto
        (fun n => ∑ label : Fin size,
          (nextWeight n label - weight label) / scale n) atTop (nhds 0) := by
      simpa only [hsumSecant] using tendsto_const_nhds
    exact tendsto_nhds_unique hsumLimit hzero

/-- **DESIGN CHART SECANTS SPECIALIZE TO A CHART TANGENT.**

All algebraic hypotheses of the preceding theorem are automatic for weighted
designs.  A caller only supplies the positive scale and convergence of the two
rescaled chart coordinates. -/
theorem isChartTangent_of_design_secants
    {size rank : ℕ} (design : WeightedDesign size rank)
    (nextDesign : ℕ → WeightedDesign size rank)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {directionMatrix : Matrix (Fin size) (Fin size) ℝ}
    (hdirectionMatrix : Tendsto
      (fun n => (scale n)⁻¹ •
        (projectionOfDesign (nextDesign n) - projectionOfDesign design)) atTop
      (nhds directionMatrix))
    {directionWeight : Fin size → ℝ}
    (hdirectionWeight : Tendsto
      (fun n label => ((nextDesign n).weight label - design.weight label) / scale n)
      atTop (nhds directionWeight)) :
    IsChartTangent (projectionOfDesign design)
      directionMatrix directionWeight := by
  exact isChartTangent_of_projector_simplex_secants
    (projectionOfDesign_transpose design)
    (projectionOfDesign_mul_self design)
    (fun n => projectionOfDesign_transpose (nextDesign n))
    (fun n => projectionOfDesign_mul_self (nextDesign n))
    design.weight_sum_one (fun n => (nextDesign n).weight_sum_one)
    hscalePos hscale hdirectionMatrix hdirectionWeight

end Gtz
