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

/-! ## Determinant signs on a moving same-weight tie baseline -/

/-- Projection and weight convergence imply convergence of every selected
projection-block gap. -/
theorem tendsto_projectionBlockGap_of_projection_weight
    {size rank : ℕ} (base : WeightedDesign size rank)
    (next : ℕ → WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (hprojection : Tendsto (fun n => projectionOfDesign (next n))
      atTop (nhds (projectionOfDesign base)))
    (hweight : Tendsto (fun n => (next n).weight)
      atTop (nhds base.weight)) :
    Tendsto (fun n => projectionBlockGap (next n) selected hcard)
      atTop (nhds (projectionBlockGap base selected hcard)) := by
  apply tendsto_pi_nhds.mpr
  intro left
  apply tendsto_pi_nhds.mpr
  intro right
  have hp := tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp hprojection (selected.orderEmbOfFin hcard left))
    (selected.orderEmbOfFin hcard right)
  by_cases heq : left = right
  · subst right
    have hw := tendsto_pi_nhds.mp hweight
      (selected.orderEmbOfFin hcard left)
    simpa [projectionBlockGap_apply] using hp.sub hw
  · simpa [projectionBlockGap_apply, heq] using hp

/-- Equal weights make the block-gap difference exactly the selected
submatrix of the projector difference. -/
theorem projectionBlockGap_sub_eq_projection_submatrix_of_weight_eq
    {size rank : ℕ} (first second : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank)
    (hweight : first.weight = second.weight) :
    projectionBlockGap first selected hcard
        - projectionBlockGap second selected hcard
      = (projectionOfDesign first-projectionOfDesign second).submatrix
          (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) := by
  ext left right
  rw [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.sub_apply]
  by_cases heq : left = right
  · subst right
    simp only [projectionBlockGap_apply, if_pos rfl]
    rw [congrFun hweight (selected.orderEmbOfFin hcard left)]
    ring
  · simp only [projectionBlockGap_apply, if_neg heq, sub_zero]

/-- A recentered projector secant compresses to the corresponding moving
block-gap secant. -/
theorem tendsto_projectionBlockGap_pairSecant
    {size : ℕ} (first second : ℕ → WeightedDesign size 3)
    (selected : Finset (Fin size)) (hcard : selected.card = 3)
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    (scale : ℕ → ℝ)
    {direction : Matrix (Fin size) (Fin size) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction)) :
    Tendsto
      (fun n => matrixSecant
        (projectionBlockGap (second n) selected hcard)
        (fun m => projectionBlockGap (first m) selected hcard)
        scale n)
      atTop (nhds (direction.submatrix
        (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard))) := by
  have heq : (fun n => matrixSecant
      (projectionBlockGap (second n) selected hcard)
      (fun m => projectionBlockGap (first m) selected hcard)
      scale n)
      = fun n => (projectorPairSecant
          (projectionOfDesign (first n)) (projectionOfDesign (second n))
          (scale n)).submatrix
            (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard) := by
    funext n
    rw [matrixSecant, projectorPairSecant,
      projectionBlockGap_sub_eq_projection_submatrix_of_weight_eq
        (first n) (second n) selected hcard (hsameWeight n)]
    ext left right
    simp only [Matrix.smul_apply, Matrix.submatrix_apply]
  rw [heq]
  apply tendsto_pi_nhds.mpr
  intro left
  apply tendsto_pi_nhds.mpr
  intro right
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hsecant
    (selected.orderEmbOfFin hcard left))
      (selected.orderEmbOfFin hcard right)

/-- **THE PHYSICAL GAP-DETERMINANT DIFFERENCE ALONG A RECENTERED SECANT.**

For same-weight paths, the moving baseline cancels exactly.  The coefficient
is the usual block second invariant divided by the positive base weight
product, times the zero-weight tangent slope. -/
theorem tendsto_gapDet_sub_gapDet_div_scale_of_recentered
    {size : ℕ} (base : WeightedDesign size 3)
    (first second : ℕ → WeightedDesign size 3)
    (selected : Finset (Fin size)) (hcard : selected.card = 3)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign base)
      base.weight 0 selected tightRow)
    (hfirstProjection : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondProjection : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondWeight : Tendsto (fun n => (second n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : Matrix (Fin size) (Fin size) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction)) :
    Tendsto (fun n =>
        ((subsetSum (first n) selected-1).det
          -(subsetSum (second n) selected-1).det) / scale n)
      atTop (nhds
        ((secondInvariantOfThree (projectionBlockGap base selected hcard)
            * chartTangentSlope tightRow direction 0)
          / (∏ label ∈ selected, base.weight label))) := by
  let baseBlock := projectionBlockGap base selected hcard
  let secondBlock : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    projectionBlockGap (second n) selected hcard
  let firstBlock : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    projectionBlockGap (first n) selected hcard
  let blockDirection := direction.submatrix
    (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
  have hbaseBlock : Tendsto secondBlock atTop (nhds baseBlock) := by
    simpa only [secondBlock, baseBlock] using
      tendsto_projectionBlockGap_of_projection_weight
        base second selected hcard hsecondProjection hsecondWeight
  have hblockDirection : Tendsto
      (fun n => matrixSecant (secondBlock n) firstBlock scale n)
      atTop (nhds blockDirection) := by
    simpa only [secondBlock, firstBlock, blockDirection] using
      tendsto_projectionBlockGap_pairSecant first second selected hcard
        hsameWeight scale hsecant
  have hincrement := tendsto_det_increment_div_scale
    secondBlock hbaseBlock
    (fun n => matrixSecant (secondBlock n) firstBlock scale n)
    hblockDirection hscalePos hscale
  have hfirstEq (n : ℕ) : secondBlock n
      + scale n • matrixSecant (secondBlock n) firstBlock scale n
      = firstBlock n := by
    rw [matrixSecant, smul_smul,
      mul_inv_cancel₀ (hscalePos n).ne', one_smul]
    abel
  have hblockLimit : Tendsto
      (fun n => ((firstBlock n).det-(secondBlock n).det)/scale n)
      atTop (nhds (Matrix.trace (baseBlock.adjugate*blockDirection))) := by
    exact hincrement.congr' (Filter.Eventually.of_forall fun n => by
      rw [hfirstEq n])
  have hdirectionSymm : directionᵀ = direction :=
    (isChartTangent_zeroWeight_of_designProjectionPairSecants
      base first second hfirstProjection hsecondProjection scale hsecant).isSymmetric
  have hblockDirectionEq : blockDirection
      = projectionBlockGapDirection selected hcard direction 0 := by
    ext left right
    simp [blockDirection, projectionBlockGapDirection,
      chartStationaryGap]
  have hcoefficient : Matrix.trace (baseBlock.adjugate*blockDirection)
      = secondInvariantOfThree baseBlock
          * chartTangentSlope tightRow direction 0 := by
    dsimp only [baseBlock]
    rw [hblockDirectionEq]
    exact trace_adjugate_projectionBlockGapDirection_eq
      base selected hcard tightRow htight direction 0 hdirectionSymm
  rw [hcoefficient] at hblockLimit
  have hweights : Tendsto
      (fun n => ∏ label ∈ selected, (second n).weight label)
      atTop (nhds (∏ label ∈ selected, base.weight label)) :=
    tendsto_finset_prod selected fun label _ => hsecondWeight.apply_nhds label
  have hbaseProductPos : 0 < ∏ label ∈ selected, base.weight label :=
    Finset.prod_pos fun label _ => base.weight_pos label
  have hquotient := hblockLimit.div hweights hbaseProductPos.ne'
  refine hquotient.congr' (Filter.Eventually.of_forall fun n => ?_)
  dsimp only [firstBlock, secondBlock]
  change (((projectionBlockGap (first n) selected hcard).det
        -(projectionBlockGap (second n) selected hcard).det) / scale n)
      / (∏ label ∈ selected, (second n).weight label)
    = ((subsetSum (first n) selected-1).det
        -(subsetSum (second n) selected-1).det) / scale n
  rw [det_projectionBlockGap_eq_weightProduct_mul_gapDet,
    det_projectionBlockGap_eq_weightProduct_mul_gapDet,
    hsameWeight n]
  field_simp [Finset.prod_ne_zero_iff.mpr
    (fun label _ => (second n).weight_pos label |>.ne'),
    (hscalePos n).ne']

/-- **A NONPOSITIVE DETERMINANT AGAINST A MOVING SAME-WEIGHT SINGULAR
BASELINE HAS NONPOSITIVE RECENTERED SLOPE.** -/
theorem chartTangentSlope_nonpos_of_recentered_blockDet
    {size : ℕ} (base : WeightedDesign size 3)
    (first second : ℕ → WeightedDesign size 3)
    (selected : Finset (Fin size)) (hcard : selected.card = 3)
    (tightRow : Fin size → ℝ)
    (htight : IsChartTightDirection (projectionOfDesign base)
      base.weight 0 selected tightRow)
    (hsecondInvariant : 0 < secondInvariantOfThree
      (projectionBlockGap base selected hcard))
    (hfirstProjection : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondProjection : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondWeight : Tendsto (fun n => (second n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    {direction : Matrix (Fin size) (Fin size) ℝ}
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction))
    (hfirstDet : ∀ n,
      (projectionBlockGap (first n) selected hcard).det ≤ 0)
    (hsecondDet : ∀ n,
      (projectionBlockGap (second n) selected hcard).det = 0) :
    chartTangentSlope tightRow direction 0 ≤ 0 := by
  let baseBlock := projectionBlockGap base selected hcard
  let secondBlock : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    projectionBlockGap (second n) selected hcard
  let firstBlock : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    projectionBlockGap (first n) selected hcard
  let blockDirection := direction.submatrix
    (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)
  have hbaseBlock : Tendsto secondBlock atTop (nhds baseBlock) := by
    simpa only [secondBlock, baseBlock] using
      tendsto_projectionBlockGap_of_projection_weight
        base second selected hcard hsecondProjection hsecondWeight
  have hblockDirection : Tendsto
      (fun n => matrixSecant (secondBlock n) firstBlock scale n)
      atTop (nhds blockDirection) := by
    simpa only [secondBlock, firstBlock, blockDirection] using
      tendsto_projectionBlockGap_pairSecant first second selected hcard
        hsameWeight scale hsecant
  have hincrement := tendsto_det_increment_div_scale
    secondBlock hbaseBlock
    (fun n => matrixSecant (secondBlock n) firstBlock scale n)
    hblockDirection hscalePos hscale
  have hfirstEq (n : ℕ) : secondBlock n
      + scale n • matrixSecant (secondBlock n) firstBlock scale n
      = firstBlock n := by
    rw [matrixSecant, smul_smul,
      mul_inv_cancel₀ (hscalePos n).ne', one_smul]
    abel
  have hdetLimit : Tendsto
      (fun n => ((firstBlock n).det-(secondBlock n).det)/scale n)
      atTop (nhds (Matrix.trace (baseBlock.adjugate*blockDirection))) := by
    exact hincrement.congr' (Filter.Eventually.of_forall fun n => by
      rw [hfirstEq n])
  have hdirectionSymm : directionᵀ = direction :=
    (isChartTangent_zeroWeight_of_designProjectionPairSecants
      base first second hfirstProjection hsecondProjection scale hsecant).isSymmetric
  have hblockDirectionEq : blockDirection
      = projectionBlockGapDirection selected hcard direction 0 := by
    ext left right
    simp [blockDirection, projectionBlockGapDirection,
      chartStationaryGap]
  have hcoefficient : Matrix.trace (baseBlock.adjugate*blockDirection)
      = secondInvariantOfThree baseBlock
          * chartTangentSlope tightRow direction 0 := by
    dsimp only [baseBlock]
    rw [hblockDirectionEq]
    exact trace_adjugate_projectionBlockGapDirection_eq
      base selected hcard tightRow htight direction 0 hdirectionSymm
  rw [hcoefficient] at hdetLimit
  have hcoefficientNonpos : secondInvariantOfThree baseBlock
      * chartTangentSlope tightRow direction 0 ≤ 0 := by
    apply le_of_tendsto hdetLimit
    filter_upwards [] with n
    rw [hsecondDet n, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hfirstDet n) (hscalePos n).le
  nlinarith

/-- **ACTIVE GAP SIGNS KILL EVERY RECENTERED FIRST-ORDER DIRECTION.**

The first path may be any same-weight perturbation whose eight canonical
active gap determinants are nonpositive.  The second path is a moving
singular baseline on those eight triples.  Their normalized projector
difference has only the zero cluster point. -/
theorem FiveThreeOrientedCheckerboardData.recenteredDirection_eq_zero_of_activeGapDets
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base)
    (first second : ℕ → WeightedDesign 5 3)
    (hfirstProjection : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondProjection : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondWeight : Tendsto (fun n => (second n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (hscale : Tendsto scale atTop (nhds 0))
    (direction : Matrix (Fin 5) (Fin 5) ℝ)
    (hsecant : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (first n)) (projectionOfDesign (second n))
        (scale n)) atTop (nhds direction))
    (hfirstGap : ∀ n active,
      (subsetSum (first n)
        (relabeledFiveThreeActiveTriple data.relabel active)-1).det ≤ 0)
    (hsecondGap : ∀ n active,
      (subsetSum (second n)
        (relabeledFiveThreeActiveTriple data.relabel active)-1).det = 0) :
    direction = 0 := by
  have hnonpos : ∀ active,
      chartTangentSlope (data.tightRow active) direction 0 ≤ 0 := by
    intro active
    let selected := relabeledFiveThreeActiveTriple data.relabel active
    let hcard := relabeledFiveThreeActiveTriple_card_three data.relabel active
    have htight : IsChartTightDirection (projectionOfDesign base)
        base.weight 0 selected (data.tightRow active) := {
      isUnit := data.stationary.tightDir_unit active (Finset.mem_univ _)
      hasSupport := data.stationary.tightDir_support active (Finset.mem_univ _)
      isTight := data.stationary.tightDir_isTight active (Finset.mem_univ _) }
    have he2 : 0 < secondInvariantOfThree
        (projectionBlockGap base selected hcard) :=
      secondInvariant_relabeledFiveThreeActiveTriple_pos
        base data.isTie data.isPrimitive data.relabel
          data.canonicalPattern active
    have hfirstBlock (n : ℕ) :
        (projectionBlockGap (first n) selected hcard).det ≤ 0 := by
      rw [det_projectionBlockGap_eq_weightProduct_mul_gapDet]
      exact mul_nonpos_of_nonneg_of_nonpos
        (Finset.prod_nonneg fun label _ => (first n).weight_pos label |>.le)
        (by simpa only [selected] using hfirstGap n active)
    have hsecondBlock (n : ℕ) :
        (projectionBlockGap (second n) selected hcard).det = 0 := by
      rw [det_projectionBlockGap_eq_weightProduct_mul_gapDet]
      rw [show (subsetSum (second n) selected-1).det = 0 by
        simpa only [selected] using hsecondGap n active, mul_zero]
    exact chartTangentSlope_nonpos_of_recentered_blockDet
      base first second selected hcard (data.tightRow active) htight he2
      hfirstProjection hsecondProjection hsecondWeight hsameWeight
      hscalePos hscale hsecant hfirstBlock hsecondBlock
  exact data.recenteredDirection_eq_zero_of_allSlope_nonpos
    first second hfirstProjection hsecondProjection scale direction
      hsecant hnonpos

/-- **LOCAL SEQUENTIAL UNIQUENESS OF THE FIVE-THREE TIE SECTION.**

Under the eight one-sided active determinant constraints, a same-weight path
and a moving exact-tie baseline through a primitive `(5,3)` tie have identical
projection charts eventually.  Thus there is no square-root or higher-order
escape hidden beyond the first-order theorem. -/
theorem FiveThreeOrientedCheckerboardData.eventually_projection_eq_of_activeGapDets
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base)
    (first second : ℕ → WeightedDesign 5 3)
    (hfirstProjection : Tendsto (fun n => projectionOfDesign (first n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondProjection : Tendsto (fun n => projectionOfDesign (second n))
      atTop (nhds (projectionOfDesign base)))
    (hsecondWeight : Tendsto (fun n => (second n).weight)
      atTop (nhds base.weight))
    (hsameWeight : ∀ n, (first n).weight = (second n).weight)
    (hfirstGap : ∀ n active,
      (subsetSum (first n)
        (relabeledFiveThreeActiveTriple data.relabel active)-1).det ≤ 0)
    (hsecondGap : ∀ n active,
      (subsetSum (second n)
        (relabeledFiveThreeActiveTriple data.relabel active)-1).det = 0) :
    ∀ᶠ n in atTop,
      projectionOfDesign (first n) = projectionOfDesign (second n) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ψ, hψ, hne⟩ := extraction_of_frequently_atTop hnot
  let residual : ℕ → Matrix (Fin 5) (Fin 5) ℝ := fun n =>
    projectionOfDesign (first (ψ n))-projectionOfDesign (second (ψ n))
  let residualVec : ℕ → EuclideanSpace ℝ (Fin 5 × Fin 5) := fun n =>
    WithLp.toLp 2 (fun coordinate => residual n coordinate.1 coordinate.2)
  let scale : ℕ → ℝ := fun n => ‖residualVec n‖
  let secantVec : ℕ → EuclideanSpace ℝ (Fin 5 × Fin 5) := fun n =>
    (scale n)⁻¹ • residualVec n
  have hresidualNe : ∀ n, residual n ≠ 0 := by
    intro n
    exact sub_ne_zero.mpr (hne n)
  have hresidualVecNe : ∀ n, residualVec n ≠ 0 := by
    intro n hzero
    apply hresidualNe n
    ext row column
    have hentry := congrArg
      (fun vector => vector.ofLp (row, column)) hzero
    simpa only [residualVec, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply,
      Matrix.zero_apply] using hentry
  have hscalePos : ∀ n, 0 < scale n := by
    intro n
    exact norm_pos_iff.mpr (hresidualVecNe n)
  have hresidualZero : Tendsto residual atTop (nhds 0) := by
    have hraw := (hfirstProjection.sub hsecondProjection).comp
      hψ.tendsto_atTop
    simpa only [residual, Function.comp_def, sub_self] using hraw
  have hresidualFlatZero : Tendsto
      (fun n (coordinate : Fin 5 × Fin 5) =>
        residual n coordinate.1 coordinate.2)
      atTop (nhds (0 : (Fin 5 × Fin 5) → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro coordinate
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hresidualZero
      coordinate.1) coordinate.2
  have hresidualVecZero : Tendsto residualVec atTop (nhds 0) := by
    have hcontinuous : Continuous
        ((WithLp.linearEquiv 2 ℝ ((Fin 5 × Fin 5) → ℝ)).symm) :=
      (WithLp.linearEquiv 2 ℝ
        ((Fin 5 × Fin 5) → ℝ)).symm.toLinearMap
          |>.continuous_of_finiteDimensional
    have hlift := (hcontinuous.tendsto 0).comp hresidualFlatZero
    have hpath :
        ((WithLp.linearEquiv 2 ℝ ((Fin 5 × Fin 5) → ℝ)).symm ∘
          fun n coordinate => residual n coordinate.1 coordinate.2)
          = residualVec := by
      funext n
      rfl
    rw [hpath] at hlift
    simpa only [map_zero] using hlift
  have hscaleZero : Tendsto scale atTop (nhds 0) := by
    simpa only [scale, Function.comp_def, norm_zero] using
      (continuous_norm.tendsto 0).comp hresidualVecZero
  have hsecantNorm (n : ℕ) : ‖secantVec n‖ = 1 := by
    have hnormNe : ‖residualVec n‖ ≠ 0 := (hscalePos n).ne'
    change ‖(‖residualVec n‖)⁻¹ • residualVec n‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnormNe]
  have hsecantMem : ∀ n, secantVec n ∈ Metric.closedBall 0 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, hsecantNorm]
  obtain ⟨directionVec, _hdirectionMem, φ, hφ, hdirectionVec⟩ :=
    (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin 5 × Fin 5)) 1).tendsto_subseq
      hsecantMem
  let direction : Matrix (Fin 5) (Fin 5) ℝ := fun row column =>
    directionVec.ofLp (row, column)
  let firstSub : ℕ → WeightedDesign 5 3 := fun n => first (ψ (φ n))
  let secondSub : ℕ → WeightedDesign 5 3 := fun n => second (ψ (φ n))
  let scaleSub : ℕ → ℝ := fun n => scale (φ n)
  have hfirstSub : Tendsto (fun n => projectionOfDesign (firstSub n))
      atTop (nhds (projectionOfDesign base)) := by
    exact hfirstProjection.comp (hψ.comp hφ).tendsto_atTop
  have hsecondSub : Tendsto (fun n => projectionOfDesign (secondSub n))
      atTop (nhds (projectionOfDesign base)) := by
    exact hsecondProjection.comp (hψ.comp hφ).tendsto_atTop
  have hsecondWeightSub : Tendsto (fun n => (secondSub n).weight)
      atTop (nhds base.weight) := by
    exact hsecondWeight.comp (hψ.comp hφ).tendsto_atTop
  have hsecantSub : Tendsto
      (fun n => projectorPairSecant
        (projectionOfDesign (firstSub n)) (projectionOfDesign (secondSub n))
        (scaleSub n)) atTop (nhds direction) := by
    apply tendsto_pi_nhds.mpr
    intro row
    apply tendsto_pi_nhds.mpr
    intro column
    have hcoordinate :=
      ((PiLp.continuous_apply 2
        (fun _ : Fin 5 × Fin 5 => ℝ) (row, column)).tendsto directionVec).comp
          hdirectionVec
    simpa only [Function.comp_def, secantVec, residualVec,
      WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul,
      projectorPairSecant, Matrix.smul_apply, Matrix.sub_apply,
      firstSub, secondSub, scaleSub, scale, residual, direction,
      div_eq_inv_mul] using hcoordinate
  have hdirectionZero := data.recenteredDirection_eq_zero_of_activeGapDets
    firstSub secondSub hfirstSub hsecondSub hsecondWeightSub
    (fun n => hsameWeight (ψ (φ n)))
    (fun n => hscalePos (φ n)) (hscaleZero.comp hφ.tendsto_atTop)
    direction hsecantSub
    (fun n active => hfirstGap (ψ (φ n)) active)
    (fun n active => hsecondGap (ψ (φ n)) active)
  have hnormLimit : Tendsto (fun n => ‖secantVec (φ n)‖)
      atTop (nhds ‖directionVec‖) :=
    (continuous_norm.tendsto directionVec).comp hdirectionVec
  have honeLimit : Tendsto (fun n => ‖secantVec (φ n)‖)
      atTop (nhds 1) := by
    simpa only [hsecantNorm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
  have hnormDirection : ‖directionVec‖ = 1 :=
    tendsto_nhds_unique hnormLimit honeLimit
  have hdirectionVecZero : directionVec = 0 := by
    apply WithLp.ofLp_injective
    funext coordinate
    have hentry := congrArg
      (fun matrix => matrix coordinate.1 coordinate.2) hdirectionZero
    simpa only [direction, WithLp.ofLp_zero, Pi.zero_apply,
      Matrix.zero_apply] using hentry
  rw [hdirectionVecZero, norm_zero] at hnormDirection
  norm_num at hnormDirection


end Gtz
