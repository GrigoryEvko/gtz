/-
# First-order limits of the corrected-merge correction terms

After normalization by the joint chart/full-split scale, the exact lifted
triple expansion has only one surviving copy-dependent term.  The rank-one
whitening metric and the quadratic atom remainder vanish; the conjugated
line-pair term converges to the line-pair form of the limiting merged atom and
normalized full split velocity.
-/
import Gtz.Wave.FullSplitExtraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Filter Topology

/-- Pull one scalar normalization into one leg of a rank-one matrix. -/
theorem inv_scale_smul_atomMatrix_eq_vecMulVec
    {dim : ℕ} (scale : ℝ) (vector : Fin dim → ℝ) :
    scale⁻¹ • atomMatrix vector
      = Matrix.vecMulVec (scale⁻¹ • vector) vector := by
  ext row column
  simp only [atomMatrix, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- A quadratic rank-one term is little-o of a scale whenever the vector
itself tends to zero and its normalized version has a finite limit. -/
theorem tendsto_inv_scale_smul_atomMatrix_zero
    {dim : ℕ} {scale : ℕ → ℝ}
    {vector : ℕ → Fin dim → ℝ} (hvector : Tendsto vector atTop (nhds 0))
    {normalizedLimit : Fin dim → ℝ}
    (hnormalized : Tendsto (fun n => (scale n)⁻¹ • vector n)
      atTop (nhds normalizedLimit)) :
    Tendsto (fun n => (scale n)⁻¹ • atomMatrix (vector n))
      atTop (nhds 0) := by
  have hpair : Tendsto
      (fun n => Matrix.vecMulVec ((scale n)⁻¹ • vector n) (vector n))
      atTop (nhds (Matrix.vecMulVec normalizedLimit 0)) :=
    ((continuous_fst.matrix_vecMulVec continuous_snd).tendsto
      (normalizedLimit, 0)).comp (hnormalized.prodMk_nhds hvector)
  simpa only [Matrix.vecMulVec_zero,
    inv_scale_smul_atomMatrix_eq_vecMulVec (scale _) (vector _)] using hpair

/-- Congruence by matrices tending to the identity preserves that vanishing
quadratic remainder. -/
theorem tendsto_inv_scale_smul_congruent_atomMatrix_zero
    {scale : ℕ → ℝ}
    {vector : ℕ → Fin 3 → ℝ} (hvector : Tendsto vector atTop (nhds 0))
    {normalizedLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto (fun n => (scale n)⁻¹ • vector n)
      atTop (nhds normalizedLimit))
    {frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : Tendsto frame atTop (nhds 1)) :
    Tendsto (fun n => (scale n)⁻¹ •
        ((frame n)ᵀ * atomMatrix (vector n) * frame n))
      atTop (nhds 0) := by
  have hatom := tendsto_inv_scale_smul_atomMatrix_zero
    hvector hnormalized
  have htranspose : Tendsto (fun n => (frame n)ᵀ) atTop (nhds 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.transpose_one] using
      (continuous_id.matrix_transpose.tendsto (1 : Matrix (Fin 3) (Fin 3) ℝ)).comp
        hframe
  have hleft : Tendsto
      (fun n => (frame n)ᵀ * ((scale n)⁻¹ • atomMatrix (vector n)))
      atTop (nhds 0) :=
    by
      have hmul := ((continuous_fst.matrix_mul continuous_snd).tendsto
        ((1 : Matrix (Fin 3) (Fin 3) ℝ), 0)).comp
          (htranspose.prodMk_nhds hatom)
      simpa only [Function.comp_def, Matrix.one_mul] using hmul
  have hboth : Tendsto
      (fun n => ((frame n)ᵀ * ((scale n)⁻¹ • atomMatrix (vector n))) * frame n)
      atTop (nhds 0) :=
    by
      have hmul := ((continuous_fst.matrix_mul continuous_snd).tendsto
        ((0 : Matrix (Fin 3) (Fin 3) ℝ), 1)).comp
          (hleft.prodMk_nhds hframe)
      simpa only [Function.comp_def, Matrix.zero_mul] using hmul
  refine hboth.congr' (Filter.Eventually.of_forall fun n => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Line-pair forms preserve simultaneous vector limits. -/
theorem Tendsto.linePairForm_finThree
    {first second : ℕ → Fin 3 → ℝ} {firstLimit secondLimit : Fin 3 → ℝ}
    (hfirst : Tendsto first atTop (nhds firstLimit))
    (hsecond : Tendsto second atTop (nhds secondLimit)) :
    Tendsto (fun n => linePairForm (first n) (second n)) atTop
      (nhds (linePairForm firstLimit secondLimit)) := by
  have hforward : Tendsto
      (fun n => Matrix.vecMulVec (first n) (second n)) atTop
      (nhds (Matrix.vecMulVec firstLimit secondLimit)) :=
    ((continuous_fst.matrix_vecMulVec continuous_snd).tendsto
      (firstLimit, secondLimit)).comp (hfirst.prodMk_nhds hsecond)
  have hbackward : Tendsto
      (fun n => Matrix.vecMulVec (second n) (first n)) atTop
      (nhds (Matrix.vecMulVec secondLimit firstLimit)) :=
    ((continuous_fst.matrix_vecMulVec continuous_snd).tendsto
      (secondLimit, firstLimit)).comp (hsecond.prodMk_nhds hfirst)
  simpa only [linePairForm] using hforward.add hbackward

/-- The normalized, conjugated line-pair term has its expected full-split
limit. -/
theorem tendsto_inv_scale_smul_congruent_linePairForm
    {scale : ℕ → ℝ}
    {center : ℕ → Fin 3 → ℝ} {centerLimit : Fin 3 → ℝ}
    (hcenter : Tendsto center atTop (nhds centerLimit))
    {difference : ℕ → Fin 3 → ℝ} {differenceLimit : Fin 3 → ℝ}
    (hdifference : Tendsto (fun n => (scale n)⁻¹ • difference n)
      atTop (nhds differenceLimit))
    {frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : Tendsto frame atTop (nhds 1)) :
    Tendsto (fun n => (scale n)⁻¹ •
        ((frame n)ᵀ * linePairForm (center n) (difference n) * frame n))
      atTop (nhds (linePairForm centerLimit differenceLimit)) := by
  have hline := Gtz.Tendsto.linePairForm_finThree hcenter hdifference
  have htranspose : Tendsto (fun n => (frame n)ᵀ) atTop (nhds 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.transpose_one] using
      (continuous_id.matrix_transpose.tendsto (1 : Matrix (Fin 3) (Fin 3) ℝ)).comp
        hframe
  have hleft : Tendsto
      (fun n => (frame n)ᵀ * linePairForm (center n)
        ((scale n)⁻¹ • difference n))
      atTop (nhds (linePairForm centerLimit differenceLimit)) := by
    have hmul := ((continuous_fst.matrix_mul continuous_snd).tendsto
      ((1 : Matrix (Fin 3) (Fin 3) ℝ), linePairForm centerLimit differenceLimit)).comp
        (htranspose.prodMk_nhds hline)
    simpa only [Function.comp_def, Matrix.one_mul] using hmul
  have hboth : Tendsto
      (fun n => ((frame n)ᵀ * linePairForm (center n)
        ((scale n)⁻¹ • difference n)) * frame n)
      atTop (nhds (linePairForm centerLimit differenceLimit)) := by
    have hmul := ((continuous_fst.matrix_mul continuous_snd).tendsto
      (linePairForm centerLimit differenceLimit,
        (1 : Matrix (Fin 3) (Fin 3) ℝ))).comp (hleft.prodMk_nhds hframe)
    simpa only [Function.comp_def, Matrix.mul_one] using hmul
  refine hboth.congr' (Filter.Eventually.of_forall fun n => ?_)
  calc
    (frame n)ᵀ * linePairForm (center n) ((scale n)⁻¹ • difference n) * frame n
        = (frame n)ᵀ * ((scale n)⁻¹ •
            linePairForm (center n) (difference n)) * frame n := by
              congr 2
              ext row column
              simp only [linePairForm, Matrix.add_apply, Matrix.smul_apply,
                Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
              ring
    _ = (scale n)⁻¹ •
        ((frame n)ᵀ * linePairForm (center n) (difference n) * frame n) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

/-- A matrix correction that is little-o of the scale contributes no metric
term `1 - RᵀR` at first order. -/
theorem tendsto_inv_scale_smul_one_sub_transpose_mul_zero
    {scale : ℕ → ℝ}
    {frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hframe : Tendsto frame atTop (nhds 1))
    (hframeSmall : Tendsto
      (fun n => (scale n)⁻¹ • (frame n - 1)) atTop (nhds 0)) :
    Tendsto (fun n => (scale n)⁻¹ • (1 - (frame n)ᵀ * frame n))
      atTop (nhds 0) := by
  have hnormalizedTranspose : Tendsto
      (fun n => ((scale n)⁻¹ • (frame n - 1))ᵀ) atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, Matrix.transpose_zero] using
      (continuous_id.matrix_transpose.tendsto (0 : Matrix (Fin 3) (Fin 3) ℝ)).comp
        hframeSmall
  have hproduct : Tendsto
      (fun n => ((scale n)⁻¹ • (frame n - 1))ᵀ * frame n)
      atTop (nhds 0) :=
    by
      have hmul := ((continuous_fst.matrix_mul continuous_snd).tendsto
        ((0 : Matrix (Fin 3) (Fin 3) ℝ), 1)).comp
          (hnormalizedTranspose.prodMk_nhds hframe)
      simpa only [Function.comp_def, Matrix.zero_mul] using hmul
  have hsum : Tendsto
      (fun n => -(((scale n)⁻¹ • (frame n - 1))ᵀ * frame n
        + (scale n)⁻¹ • (frame n - 1))) atTop (nhds 0) := by
    simpa only [add_zero, neg_zero] using (hproduct.add hframeSmall).neg
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
  have htranspose : (((scale n)⁻¹ • (frame n - 1))ᵀ)
      = (scale n)⁻¹ • ((frame n)ᵀ - 1) := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one]
  rw [htranspose, Matrix.smul_mul, ← smul_add, ← smul_neg]
  congr 1
  noncomm_ring

/-- The arbitrary-merge shear differs from the identity only quadratically in
the pair difference, hence is little-o of every scale on which the normalized
difference has a finite limit. -/
theorem tendsto_inv_scale_smul_mergeShear_sub_one_zero
    {commonScale : ℕ → ℝ}
    {reducedMass : ℕ → ℝ} {reducedMassLimit : ℝ}
    (hmass : Tendsto reducedMass atTop (nhds reducedMassLimit))
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0))
    {normalizedLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto
      (fun n => (commonScale n)⁻¹ • difference n)
      atTop (nhds normalizedLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n => (commonScale n)⁻¹ •
        (shearMatrix (whitenGain (reducedMass n) (difference n))
          (difference n) - 1))
      atTop (nhds 0) := by
  have henergy : Tendsto (fun n => difference n ⬝ᵥ difference n)
      atTop (nhds 0) := by
    simpa only [dotProduct_zero] using
      Gtz.Tendsto.dotProduct_finThree hdifference hdifference
  have hdefect : Tendsto
      (fun n => reducedMass n * (difference n ⬝ᵥ difference n))
      atTop (nhds 0) := by
    simpa only [mul_zero] using hmass.mul henergy
  have hroot : Tendsto
      (fun n => Real.sqrt
        (1 - reducedMass n * (difference n ⬝ᵥ difference n)))
      atTop (nhds 1) := by
    have hinside : Tendsto
        (fun n => 1 - reducedMass n * (difference n ⬝ᵥ difference n))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hdefect
    simpa only [sub_zero, Real.sqrt_one] using hinside.sqrt
  have hdenominator : Tendsto
      (fun n => Real.sqrt
          (1 - reducedMass n * (difference n ⬝ᵥ difference n))
        * (1 + Real.sqrt
          (1 - reducedMass n * (difference n ⬝ᵥ difference n))))
      atTop (nhds 2) := by
    convert hroot.mul (tendsto_const_nhds.add hroot) using 1 <;> norm_num
  have hcoefficient : Tendsto
      (fun n => reducedMass n /
        (Real.sqrt (1 - reducedMass n * (difference n ⬝ᵥ difference n))
          * (1 + Real.sqrt
            (1 - reducedMass n * (difference n ⬝ᵥ difference n)))))
      atTop (nhds (reducedMassLimit / 2)) :=
    hmass.div hdenominator (by norm_num)
  have hatom := tendsto_inv_scale_smul_atomMatrix_zero
    hdifference hnormalized
  have hproduct := hcoefficient.smul hatom
  have hzero : Tendsto
      (fun n => (reducedMass n /
          (Real.sqrt (1 - reducedMass n * (difference n ⬝ᵥ difference n))
            * (1 + Real.sqrt
              (1 - reducedMass n * (difference n ⬝ᵥ difference n))))) •
        ((commonScale n)⁻¹ • atomMatrix (difference n)))
      atTop (nhds 0) := by
    simpa only [smul_zero] using hproduct
  refine hzero.congr' (Filter.Eventually.of_forall fun n => ?_)
  change _ = (commonScale n)⁻¹ •
    ((1 + whitenGain (reducedMass n) (difference n) •
      atomMatrix (difference n)) - 1)
  rw [add_sub_cancel_left,
    whitenGain_smul_atomMatrix_eq_rationalized (hunsat n)]
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- Consequently the exact merge metric correction vanishes at first order. -/
theorem tendsto_inv_scale_smul_mergeMetric_zero
    {commonScale : ℕ → ℝ}
    {reducedMass : ℕ → ℝ} {reducedMassLimit : ℝ}
    (hmass : Tendsto reducedMass atTop (nhds reducedMassLimit))
    {difference : ℕ → Fin 3 → ℝ}
    (hdifference : Tendsto difference atTop (nhds 0))
    {normalizedLimit : Fin 3 → ℝ}
    (hnormalized : Tendsto
      (fun n => (commonScale n)⁻¹ • difference n)
      atTop (nhds normalizedLimit))
    (hunsat : ∀ n,
      reducedMass n * (difference n ⬝ᵥ difference n) < 1) :
    Tendsto (fun n => (commonScale n)⁻¹ •
        (1 - (shearMatrix (whitenGain (reducedMass n) (difference n))
            (difference n))ᵀ
          * shearMatrix (whitenGain (reducedMass n) (difference n))
            (difference n)))
      atTop (nhds 0) := by
  let frame : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n =>
    shearMatrix (whitenGain (reducedMass n) (difference n)) (difference n)
  have hframe : Tendsto frame atTop (nhds 1) :=
    tendsto_shearMatrix_whitenGain_axis_zero hmass hdifference hunsat
  have hsmall : Tendsto
      (fun n => (commonScale n)⁻¹ • (frame n - 1)) atTop (nhds 0) :=
    tendsto_inv_scale_smul_mergeShear_sub_one_zero
      hmass hdifference hnormalized hunsat
  exact tendsto_inv_scale_smul_one_sub_transpose_mul_zero hframe hsmall

end Gtz
