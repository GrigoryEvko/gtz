/-
# Determinant increments along a moving singular base

The corrected merged triple may move in an arbitrary orthogonal gauge.  Its
determinant slope is nevertheless known from the projection chart.  Adding a
split perturbation of order `scale` changes that slope by the adjugate pairing
at the limiting base, independently of the gauge and independently of the
rate at which the base matrix itself converges.
-/
import Gtz.Wave.ProjectionBlockSecantSlope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Filter Topology

/-- **THE FIRST-ORDER DETERMINANT INCREMENT ALONG A MOVING BASE.** -/
theorem tendsto_det_increment_div_scale
    (basePath : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    {base : Matrix (Fin 3) (Fin 3) ℝ}
    (hbase : Tendsto basePath atTop (nhds base))
    (directionPath : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    {direction : Matrix (Fin 3) (Fin 3) ℝ}
    (hdirection : Tendsto directionPath atTop (nhds direction))
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0)) :
    Tendsto (fun n =>
        ((basePath n + scale n • directionPath n).det - (basePath n).det)
          / scale n)
      atTop (nhds (Matrix.trace (base.adjugate * direction))) := by
  have hquot : ∀ n,
      ((basePath n + scale n • directionPath n).det - (basePath n).det)
          / scale n
        = Matrix.trace ((basePath n).adjugate * directionPath n)
          + scale n * Matrix.trace ((directionPath n).adjugate * basePath n)
          + (scale n)^2 * (directionPath n).det := by
    intro n
    rw [det_add_smul_fin_three]
    field_simp [(hscalePos n).ne']
    ring
  have hfirst : Tendsto
      (fun n => Matrix.trace ((basePath n).adjugate * directionPath n))
      atTop (nhds (Matrix.trace (base.adjugate * direction))) := by
    have hadj : Tendsto (fun n => (basePath n).adjugate)
        atTop (nhds base.adjugate) :=
      (continuous_id.matrix_adjugate.tendsto base).comp hbase
    have hpair : Tendsto
        (fun n => (basePath n).adjugate * directionPath n)
        atTop (nhds (base.adjugate * direction)) :=
      ((continuous_fst.matrix_mul continuous_snd).tendsto
        (base.adjugate, direction)).comp (hadj.prodMk_nhds hdirection)
    exact (continuous_id.matrix_trace.tendsto (base.adjugate * direction)).comp hpair
  have hsecond : Tendsto
      (fun n => Matrix.trace ((directionPath n).adjugate * basePath n))
      atTop (nhds (Matrix.trace (direction.adjugate * base))) := by
    have hadj : Tendsto (fun n => (directionPath n).adjugate)
        atTop (nhds direction.adjugate) :=
      (continuous_id.matrix_adjugate.tendsto direction).comp hdirection
    have hpair : Tendsto
        (fun n => (directionPath n).adjugate * basePath n)
        atTop (nhds (direction.adjugate * base)) :=
      ((continuous_fst.matrix_mul continuous_snd).tendsto
        (direction.adjugate, base)).comp (hadj.prodMk_nhds hbase)
    exact (continuous_id.matrix_trace.tendsto (direction.adjugate * base)).comp hpair
  have hthird : Tendsto (fun n => (directionPath n).det)
      atTop (nhds direction.det) :=
    (continuous_id.matrix_det.tendsto direction).comp hdirection
  have htotal := hfirst.add ((hscale.mul hsecond).add ((hscale.pow 2).mul hthird))
  have htotal0 : Tendsto
      (fun n => Matrix.trace ((basePath n).adjugate * directionPath n)
        + (scale n * Matrix.trace ((directionPath n).adjugate * basePath n)
          + (scale n)^2 * (directionPath n).det))
      atTop (nhds (Matrix.trace (base.adjugate * direction))) := by
    convert htotal using 1 <;> norm_num
  have htotal' : Tendsto
      (fun n => Matrix.trace ((basePath n).adjugate * directionPath n)
        + scale n * Matrix.trace ((directionPath n).adjugate * basePath n)
        + (scale n)^2 * (directionPath n).det)
      atTop (nhds (Matrix.trace (base.adjugate * direction))) :=
    htotal0.congr' (Filter.Eventually.of_forall fun _ => by ring)
  exact htotal'.congr' (Filter.Eventually.of_forall fun n => (hquot n).symm)

/-- **ADD THE KNOWN BASE DETERMINANT SLOPE.** -/
theorem tendsto_det_add_scaledDirection_div_scale
    (basePath : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    {base : Matrix (Fin 3) (Fin 3) ℝ}
    (hbase : Tendsto basePath atTop (nhds base))
    (directionPath : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    {direction : Matrix (Fin 3) (Fin 3) ℝ}
    (hdirection : Tendsto directionPath atTop (nhds direction))
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {baseSlope : ℝ}
    (hbaseSlope : Tendsto (fun n => (basePath n).det / scale n)
      atTop (nhds baseSlope)) :
    Tendsto (fun n => (basePath n + scale n • directionPath n).det / scale n)
      atTop (nhds (baseSlope + Matrix.trace (base.adjugate * direction))) := by
  have hincrement := tendsto_det_increment_div_scale
    basePath hbase directionPath hdirection hscalePos hscale
  have hsum := hbaseSlope.add hincrement
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
  field_simp [(hscalePos n).ne']
  ring

/-- **THE LINE-PAIR ADJUGATE COEFFICIENT.**  At a singular symmetric base its
mixed determinant coefficient is the transverse second invariant times the
usual split null reading. -/
theorem trace_adjugate_mul_linePairForm_eq
    {base : Matrix (Fin 3) (Fin 3) ℝ}
    (hbaseSymm : baseᵀ = base)
    {nullProbe : Fin 3 → ℝ} (hnull : base *ᵥ nullProbe = 0)
    (hunit : nullProbe ⬝ᵥ nullProbe = 1)
    (atom velocity : Fin 3 → ℝ) :
    Matrix.trace (base.adjugate * linePairForm atom velocity)
      = 2 * secondInvariantOfThree base
          * (atom ⬝ᵥ nullProbe) * (velocity ⬝ᵥ nullProbe) := by
  rw [adjugate_eq_smul_atomMatrix_of_unit_null hbaseSymm hnull hunit,
    Matrix.smul_mul, Matrix.trace_smul,
    trace_atomMatrix_mul_of_symmetric nullProbe
      (transpose_linePairForm atom velocity),
    quadForm_linePairForm, smul_eq_mul]
  ring

/-- Nonzero atom and velocity readings make the line-pair determinant
coefficient nonzero whenever the transverse invariant is positive. -/
theorem trace_adjugate_mul_linePairForm_ne_zero
    {base : Matrix (Fin 3) (Fin 3) ℝ}
    (hbaseSymm : baseᵀ = base)
    {nullProbe : Fin 3 → ℝ} (hnull : base *ᵥ nullProbe = 0)
    (hunit : nullProbe ⬝ᵥ nullProbe = 1)
    (hsecond : 0 < secondInvariantOfThree base)
    {atom velocity : Fin 3 → ℝ}
    (hatom : atom ⬝ᵥ nullProbe ≠ 0)
    (hvelocity : velocity ⬝ᵥ nullProbe ≠ 0) :
    Matrix.trace (base.adjugate * linePairForm atom velocity) ≠ 0 := by
  rw [trace_adjugate_mul_linePairForm_eq
    hbaseSymm hnull hunit atom velocity]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsecond.ne') hatom) hvelocity

end Gtz
