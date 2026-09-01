/-
# The determinant slope after two corrected merges

The exact nested-merge gap is a moving final gap plus the second merge
perturbation plus the first perturbation conjugated through the second
whitener.  The previous module proves that the two normalized perturbations
add at first order.  This module feeds that sum into the determinant derivative
of a moving singular base.

The result removes the last generic analytic composition from the
double-collision face.  A later semantic module only has to identify the
moving-base slope and the two adjugate line-pair traces with the explicit
four-three chart/split profiles.
-/
import Gtz.Wave.MergeChoicePerturbationLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- The adjugate reading of a sum is the sum of its two readings. -/
theorem trace_adjugate_mul_add
    (base first second : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (base.adjugate * (second + first))
      = Matrix.trace (base.adjugate * second)
        + Matrix.trace (base.adjugate * first) := by
  rw [Matrix.mul_add, Matrix.trace_add]

/-- **THE NESTED DETERMINANT-SLOPE LIMIT.**  Add two normalized perturbation
limits to a known determinant slope of a moving singular base, allowing the
earlier perturbation to be conjugated by a later frame tending to the
identity. -/
theorem tendsto_det_add_nestedPerturbations_div_scale
    (basePath : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    {base : Matrix (Fin 3) (Fin 3) ℝ}
    (hbase : Tendsto basePath atTop (nhds base))
    {commonScale : ℕ → ℝ}
    (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    {frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : Tendsto frame atTop (nhds 1))
    {firstPerturbation secondPerturbation :
      ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    {firstLimit secondLimit : Matrix (Fin 3) (Fin 3) ℝ}
    (hfirst : Tendsto
      (fun n => (commonScale n)⁻¹ • firstPerturbation n)
      atTop (nhds firstLimit))
    (hsecond : Tendsto
      (fun n => (commonScale n)⁻¹ • secondPerturbation n)
      atTop (nhds secondLimit))
    {baseSlope : ℝ}
    (hbaseSlope : Tendsto (fun n => (basePath n).det / commonScale n)
      atTop (nhds baseSlope)) :
    Tendsto (fun n =>
        (basePath n + secondPerturbation n
          + (frame n)ᵀ * firstPerturbation n * frame n).det / commonScale n)
      atTop (nhds
        (baseSlope + Matrix.trace (base.adjugate * (secondLimit + firstLimit)))) := by
  let perturbation : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    secondPerturbation n + (frame n)ᵀ * firstPerturbation n * frame n
  have hperturbation : Tendsto
      (fun n => (commonScale n)⁻¹ • perturbation n)
      atTop (nhds (secondLimit + firstLimit)) := by
    simpa only [perturbation] using
      tendsto_inv_scale_smul_add_congruent_perturbations
        hframe hfirst hsecond
  have hdet := tendsto_det_add_perturbation_div_scale
    basePath perturbation hbase hscalePos hscale hperturbation hbaseSlope
  refine hdet.congr' (Filter.Eventually.of_forall fun n => ?_)
  congr 2
  dsimp only [perturbation]
  abel

/-- The same limit with its two adjugate profile readings displayed
separately. -/
theorem tendsto_det_add_nestedPerturbations_div_scale_split
    (basePath : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    {base : Matrix (Fin 3) (Fin 3) ℝ}
    (hbase : Tendsto basePath atTop (nhds base))
    {commonScale : ℕ → ℝ}
    (hscalePos : ∀ n, 0 < commonScale n)
    (hscale : Tendsto commonScale atTop (nhds 0))
    {frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : Tendsto frame atTop (nhds 1))
    {firstPerturbation secondPerturbation :
      ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    {firstLimit secondLimit : Matrix (Fin 3) (Fin 3) ℝ}
    (hfirst : Tendsto
      (fun n => (commonScale n)⁻¹ • firstPerturbation n)
      atTop (nhds firstLimit))
    (hsecond : Tendsto
      (fun n => (commonScale n)⁻¹ • secondPerturbation n)
      atTop (nhds secondLimit))
    {baseSlope : ℝ}
    (hbaseSlope : Tendsto (fun n => (basePath n).det / commonScale n)
      atTop (nhds baseSlope)) :
    Tendsto (fun n =>
        (basePath n + secondPerturbation n
          + (frame n)ᵀ * firstPerturbation n * frame n).det / commonScale n)
      atTop (nhds
        (baseSlope + Matrix.trace (base.adjugate * secondLimit)
          + Matrix.trace (base.adjugate * firstLimit))) := by
  have hlimit := tendsto_det_add_nestedPerturbations_div_scale
    basePath hbase hscalePos hscale hframe hfirst hsecond hbaseSlope
  rw [trace_adjugate_mul_add] at hlimit
  convert hlimit using 1 <;> ring

end Gtz
