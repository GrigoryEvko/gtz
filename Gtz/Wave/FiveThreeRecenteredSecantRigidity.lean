/-
# Rigidity of recentered projector secants

The difference of two nearby orthogonal projections has no simplex-weight
component.  If the normalized difference converges, subtracting the two
idempotence equations shows directly that its limit is a Grassmannian
tangent at the common limiting projection.  This remains true even when
either path moves much faster than their difference.

At a primitive `(5,3)` tie, the zero-weight tangent rigidity theorem then
kills every such limit whose eight active slopes are nonpositive.
-/
import Gtz.Wave.FiveThreeZeroWeightTangentRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Filter Topology

/-- The normalized difference of two projector paths. -/
noncomputable def projectorPairSecant
    {size : ℕ} (first second : Matrix (Fin size) (Fin size) ℝ)
    (scale : ℝ) : Matrix (Fin size) (Fin size) ℝ :=
  scale⁻¹ • (first-second)

/-- Subtracting two idempotence equations gives the exact linear secant
identity, with no assumption on the scale. -/
theorem projectorPairSecant_identity
    {size : ℕ} (first second : Matrix (Fin size) (Fin size) ℝ)
    (scale : ℝ) (hfirst : first*first = first)
    (hsecond : second*second = second) :
    first * projectorPairSecant first second scale
      + projectorPairSecant first second scale * second
      - projectorPairSecant first second scale = 0 := by
  rw [projectorPairSecant, Matrix.mul_smul, Matrix.smul_mul]
  calc
    scale⁻¹ • (first*(first-second))
          + scale⁻¹ • ((first-second)*second)
          - scale⁻¹ • (first-second)
        = scale⁻¹ •
            (first*(first-second)+(first-second)*second-(first-second)) := by
              module
    _ = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hfirst, hsecond]
      simp

/-- **A NORMALIZED DIFFERENCE OF TWO PROJECTOR PATHS IS A TANGENT.**

Only the difference needs a first-order limit.  The individual paths merely
converge to their common projector and may have arbitrarily larger secants. -/
theorem isChartTangent_zeroWeight_of_projectorPairSecants
    {size : ℕ}
    (projection : Matrix (Fin size) (Fin size) ℝ)
    (hprojectionIdem : projection*projection = projection)
    (first second : ℕ → Matrix (Fin size) (Fin size) ℝ)
    (hfirstSymm : ∀ n, (first n)ᵀ = first n)
    (hsecondSymm : ∀ n, (second n)ᵀ = second n)
    (hfirstIdem : ∀ n, first n * first n = first n)
    (hsecondIdem : ∀ n, second n * second n = second n)
    (hfirst : Tendsto first atTop (nhds projection))
    (hsecond : Tendsto second atTop (nhds projection))
    (scale : ℕ → ℝ)
    {direction : Matrix (Fin size) (Fin size) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant (first n) (second n) (scale n))
      atTop (nhds direction)) :
    IsChartTangent projection direction 0 := by
  let secant : ℕ → Matrix (Fin size) (Fin size) ℝ := fun n =>
    projectorPairSecant (first n) (second n) (scale n)
  have hsecant' : Tendsto secant atTop (nhds direction) := hsecant
  have hidentity : ∀ n,
      first n * secant n + secant n * second n - secant n = 0 := by
    intro n
    exact projectorPairSecant_identity (first n) (second n) (scale n)
      (hfirstIdem n) (hsecondIdem n)
  have hrelationLimit : Tendsto
      (fun n => first n * secant n + secant n * second n - secant n)
      atTop (nhds (projection*direction+direction*projection-direction)) :=
    ((hfirst.mul hsecant').add (hsecant'.mul hsecond)).sub hsecant'
  have hrelationZero : Tendsto
      (fun n => first n * secant n + secant n * second n - secant n)
      atTop (nhds 0) := by
    simpa only [hidentity] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        (0 : Matrix (Fin size) (Fin size) ℝ)) atTop (nhds 0))
  have hrelation : projection*direction+direction*projection-direction = 0 :=
    tendsto_nhds_unique hrelationLimit hrelationZero
  have hsecantSymm : ∀ n, (secant n)ᵀ = secant n := by
    intro n
    simp only [secant, projectorPairSecant, Matrix.transpose_smul,
      Matrix.transpose_sub, hfirstSymm n, hsecondSymm n]
  have htransposeLimit : Tendsto (fun n => (secant n)ᵀ)
      atTop (nhds directionᵀ) :=
    (continuous_id.matrix_transpose.tendsto direction).comp hsecant'
  have htransposeSame : (fun n => (secant n)ᵀ) = secant := by
    funext n
    exact hsecantSymm n
  rw [htransposeSame] at htransposeLimit
  have hdirectionSymm : directionᵀ = direction :=
    tendsto_nhds_unique htransposeLimit hsecant'
  have hdirection : projection*direction+direction*projection = direction :=
    sub_eq_zero.mp hrelation
  have hrange : projection*direction*projection = 0 := by
    have hmul := congrArg
      (fun matrix => projection*matrix*projection) hdirection
    simp only [Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_assoc, hprojectionIdem] at hmul
    rw [Matrix.mul_assoc (projection*direction) projection projection,
      hprojectionIdem] at hmul
    have hdouble : projection*direction*projection
          + projection*direction*projection
        = projection*direction*projection := by
      exact hmul
    have hcancel := congrArg
      (fun matrix => matrix - projection*direction*projection) hdouble
    simpa only [add_sub_cancel_right, sub_self] using hcancel
  have hkernel : (1-projection)*direction*(1-projection) = 0 := by
    have hleftZero : (1-projection)*projection = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hprojectionIdem, sub_self]
    have hrightZero : projection*(1-projection) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hprojectionIdem, sub_self]
    calc
      (1-projection)*direction*(1-projection)
          = (1-projection)
              * (projection*direction+direction*projection)
              * (1-projection) := by rw [hdirection]
      _ = (1-projection)*projection*direction*(1-projection)
          + (1-projection)*direction*projection*(1-projection) := by
            noncomm_ring
      _ = 0 := by
        rw [hleftZero, Matrix.zero_mul, Matrix.zero_mul, zero_add,
          Matrix.mul_assoc, hrightZero, Matrix.mul_zero]
  exact {
    isSymmetric := hdirectionSymm
    rangeBlock_eq_zero := hrange
    kernelBlock_eq_zero := hkernel
    weight_sum_zero := by simp }

/-- Design projections supply all projector hypotheses automatically. -/
theorem isChartTangent_zeroWeight_of_designProjectionPairSecants
    {size rank : ℕ} (base : WeightedDesign size rank)
    (first second : ℕ → WeightedDesign size rank)
    (hfirst : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecond : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (scale : ℕ → ℝ)
    {direction : Matrix (Fin size) (Fin size) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction)) :
    IsChartTangent (projectionOfDesign base) direction 0 :=
  isChartTangent_zeroWeight_of_projectorPairSecants
    (projectionOfDesign base) (projectionOfDesign_mul_self base)
    (fun n => projectionOfDesign (first n))
    (fun n => projectionOfDesign (second n))
    (fun n => projectionOfDesign_transpose (first n))
    (fun n => projectionOfDesign_transpose (second n))
    (fun n => projectionOfDesign_mul_self (first n))
    (fun n => projectionOfDesign_mul_self (second n))
    hfirst hsecond scale hsecant

/-- **RECENTERED FIRST-ORDER RIGIDITY AT A FIVE-THREE TIE.** -/
theorem FiveThreeOrientedCheckerboardData.recenteredDirection_eq_zero_of_allSlope_nonpos
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base)
    (first second : ℕ → WeightedDesign 5 3)
    (hfirst : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecond : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (scale : ℕ → ℝ)
    (direction : Matrix (Fin 5) (Fin 5) ℝ)
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction))
    (hnonpos : ∀ active, chartTangentSlope (data.tightRow active)
      direction 0 ≤ 0) :
    direction = 0 := by
  have htangent := isChartTangent_zeroWeight_of_designProjectionPairSecants
    base first second hfirst hsecond scale hsecant
  exact data.directionMatrix_eq_zero_of_zeroWeight_of_allSlope_nonpos
    direction htangent hnonpos

end Gtz
