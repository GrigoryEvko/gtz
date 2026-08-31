/-
# Actual zero-weight tangent rigidity at a primitive five-three tie

The scalar Jacobian and its canonical semantic realization use signed,
relabelled, co-root-descaled rows.  This module transports the actual design
tangent and actual normalized tight rows into that model.  The result is the
coordinate-free statement needed by the recentered split sequence: a
zero-weight chart tangent on which all active determinant slopes vanish is
itself zero.
-/
import Gtz.Wave.FiveThreeZeroWeightJacobianSemantic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

/-- Signed relabeling of an index-space vector. -/
noncomputable def signedRelabelVector
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (vector : Fin size → ℝ) : Fin size → ℝ :=
  fun label => sign label * vector (relabel label)

/-- A square-one signed relabeling preserves every quadratic reading. -/
theorem dotProduct_signedRelabelMatrix_mulVec_signedRelabelVector
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1)
    (matrix : Matrix (Fin size) (Fin size) ℝ) (vector : Fin size → ℝ) :
    signedRelabelVector relabel sign vector ⬝ᵥ
        (signedRelabelMatrix relabel sign matrix *ᵥ
          signedRelabelVector relabel sign vector)
      = vector ⬝ᵥ (matrix *ᵥ vector) := by
  simp only [dotProduct, Matrix.mulVec]
  calc
    ∑ first, signedRelabelVector relabel sign vector first
        * ∑ second, signedRelabelMatrix relabel sign matrix first second
          * signedRelabelVector relabel sign vector second
      = ∑ first, ∑ second,
          vector (relabel first)
            * (matrix (relabel first) (relabel second)
              * vector (relabel second)) := by
          apply Finset.sum_congr rfl
          intro first _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro second _
          have hfirst := hsign first
          have hsecond := hsign second
          rw [pow_two] at hfirst hsecond
          simp only [signedRelabelVector, signedRelabelMatrix]
          calc
            sign first * vector (relabel first) *
                  (sign first * sign second
                    * matrix (relabel first) (relabel second)
                    * (sign second * vector (relabel second)))
                = (sign first * sign first)
                    * (sign second * sign second)
                    * (vector (relabel first)
                      * (matrix (relabel first) (relabel second)
                        * vector (relabel second))) := by ring
            _ = _ := by simp [hfirst, hsecond]
    _ = ∑ first, ∑ second,
          vector first * (matrix first second * vector second) := by
          calc
            ∑ first, ∑ second,
                vector (relabel first)
                  * (matrix (relabel first) (relabel second)
                    * vector (relabel second))
              = ∑ first, ∑ second,
                  vector first
                    * (matrix first (relabel second)
                      * vector (relabel second)) :=
                Equiv.sum_comp relabel
                  (fun first => ∑ second,
                    vector first
                      * (matrix first (relabel second)
                        * vector (relabel second)))
            _ = _ := by
              apply Finset.sum_congr rfl
              intro first _
              exact Equiv.sum_comp relabel
                (fun second => vector first
                  * (matrix first second * vector second))
    _ = ∑ first, vector first
          * ∑ second, matrix first second * vector second := by
          apply Finset.sum_congr rfl
          intro first _
          rw [Finset.mul_sum]

/-- Square-one signed relabeling is faithful on matrices. -/
theorem signedRelabelMatrix_eq_zero_iff
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1)
    (matrix : Matrix (Fin size) (Fin size) ℝ) :
    signedRelabelMatrix relabel sign matrix = 0 ↔ matrix = 0 := by
  constructor
  · intro hzero
    ext first second
    have hentry := congrArg
      (fun candidate => candidate (relabel.symm first) (relabel.symm second)) hzero
    have hfirstSq := hsign (relabel.symm first)
    have hsecondSq := hsign (relabel.symm second)
    have hfirstNe : sign (relabel.symm first) ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at hfirstSq
      norm_num at hfirstSq
    have hsecondNe : sign (relabel.symm second) ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at hsecondSq
      norm_num at hsecondSq
    simp only [signedRelabelMatrix, Equiv.apply_symm_apply,
      Matrix.zero_apply] at hentry
    exact (mul_eq_zero.mp hentry).resolve_left (mul_ne_zero hfirstNe hsecondNe)
  · rintro rfl
    ext first second
    simp [signedRelabelMatrix]

/-- Signed relabeling transports chart tangents, including the simplex
weight component. -/
theorem IsChartTangent.signedRelabel
    {size : ℕ}
    {projection direction : Matrix (Fin size) (Fin size) ℝ}
    {directionWeight : Fin size → ℝ}
    (tangent : IsChartTangent projection direction directionWeight)
    (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1) :
    IsChartTangent (signedRelabelMatrix relabel sign projection)
      (signedRelabelMatrix relabel sign direction)
      (directionWeight ∘ relabel) := by
  refine {
    isSymmetric := ?_
    rangeBlock_eq_zero := ?_
    kernelBlock_eq_zero := ?_
    weight_sum_zero := ?_ }
  · rw [signedRelabelMatrix_transpose, tangent.isSymmetric]
  · rw [← signedRelabelMatrix_mul relabel sign hsign,
      ← signedRelabelMatrix_mul relabel sign hsign,
      tangent.rangeBlock_eq_zero]
    ext first second
    simp [signedRelabelMatrix]
  · have hcomplement :
        signedRelabelMatrix relabel sign (1-projection)
          = 1-signedRelabelMatrix relabel sign projection := by
      rw [signedRelabelMatrix_sub, signedRelabelMatrix_one relabel sign hsign]
    rw [← hcomplement,
      ← signedRelabelMatrix_mul relabel sign hsign,
      ← signedRelabelMatrix_mul relabel sign hsign,
      tangent.kernelBlock_eq_zero]
    ext first second
    simp [signedRelabelMatrix]
  · calc
      ∑ label, (directionWeight ∘ relabel) label
          = ∑ label, directionWeight label := by
              simpa only [Function.comp_apply] using
                Equiv.sum_comp relabel directionWeight
      _ = 0 := tangent.weight_sum_zero

namespace FiveThreeOrientedCheckerboardData

/-- The actual design tangent in the classified canonical gauge. -/
noncomputable def canonicalDirection
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (direction : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  signedRelabelMatrix data.relabel (fiveThreeOrientation data.explicitRows)
    direction

/-- The signed/relabelled actual raw null row is exactly the canonical
co-root-descaled polynomial row. -/
theorem canonicalRawRow_eq_jacobianDescaledRow
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (active : Fin 8) :
    signedRelabelVector data.relabel (fiveThreeOrientation data.explicitRows)
        (data.rawRow active)
      = fiveThreeJacobianDescaledRow
          data.explicitRows.a data.explicitRows.b data.explicitRows.g
          (data.jacobianRoot 0) (data.jacobianRoot 1)
          (data.jacobianRoot 2) (data.jacobianRoot 3)
          (data.jacobianRoot 4) active := by
  funext slot
  have hsign := selectionClassOrientationFactor_sq
    data.explicitRows.signBeta_sq data.explicitRows.signGamma_sq
    data.explicitRows.betaMemberSign_sq
    data.explicitRows.gammaMemberSign_sq slot
  have hrow : fiveThreeCanonicalNullRow data.explicitRows active
      = fiveThreeCanonicalProductRow data.explicitRows.a
          data.explicitRows.b data.explicitRows.g active := by
    fin_cases active <;> rfl
  rw [signedRelabelVector, rawRow, fiveThreeExplicitRawRow,
    selectionRawTightRow, coRootDescale,
    selectionRelabeledOrientedVector, Equiv.symm_apply_apply, hrow,
    fiveThreeJacobianDescaledRow]
  have hroot : fiveThreeJacobianRoot (data.jacobianRoot 0)
      (data.jacobianRoot 1) (data.jacobianRoot 2)
      (data.jacobianRoot 3) (data.jacobianRoot 4) slot
        = data.jacobianRoot slot := by
    fin_cases slot <;> rfl
  rw [hroot]
  change fiveThreeOrientation data.explicitRows slot
        * (fiveThreeOrientation data.explicitRows slot
          * fiveThreeCanonicalProductRow data.explicitRows.a
              data.explicitRows.b data.explicitRows.g active slot
          / data.jacobianRoot slot)
      = fiveThreeCanonicalProductRow data.explicitRows.a
          data.explicitRows.b data.explicitRows.g active slot
          / data.jacobianRoot slot
  have hsignMul : fiveThreeOrientation data.explicitRows slot
      * fiveThreeOrientation data.explicitRows slot = 1 := by
    simpa only [fiveThreeOrientation, pow_two] using hsign
  calc
    fiveThreeOrientation data.explicitRows slot
          * (fiveThreeOrientation data.explicitRows slot
            * fiveThreeCanonicalProductRow data.explicitRows.a
                data.explicitRows.b data.explicitRows.g active slot
            / data.jacobianRoot slot)
        = (fiveThreeOrientation data.explicitRows slot
            * fiveThreeOrientation data.explicitRows slot)
          * fiveThreeCanonicalProductRow data.explicitRows.a
              data.explicitRows.b data.explicitRows.g active slot
          / data.jacobianRoot slot := by ring
    _ = _ := by rw [hsignMul, one_mul]

/-- **ACTUAL ZERO-WEIGHT TANGENT RIGIDITY.**

At every primitive `(5,3)` tie, a chart tangent with no weight motion and
zero slope on all eight weak dominators has zero projection motion. -/
theorem directionMatrix_eq_zero_of_zeroWeight_of_allSlope_zero
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix 0)
    (hslope : ∀ active, chartTangentSlope (data.tightRow active)
      directionMatrix 0 = 0) :
    directionMatrix = 0 := by
  let sign := fiveThreeOrientation data.explicitRows
  have hsign : ∀ label, sign label ^ 2 = 1 := by
    intro label
    exact selectionClassOrientationFactor_sq
      data.explicitRows.signBeta_sq data.explicitRows.signGamma_sq
      data.explicitRows.betaMemberSign_sq
      data.explicitRows.gammaMemberSign_sq label
  have hcanonicalTangent : IsChartTangent
      (fiveThreeCanonicalProjection data.explicitRows)
      (data.canonicalDirection directionMatrix) 0 := by
    have htransport := htangent.signedRelabel data.relabel sign hsign
    have hzeroComp : (0 : Fin 5 → ℝ) ∘ data.relabel = 0 := by
      funext label
      rfl
    rw [hzeroComp] at htransport
    simpa only [canonicalDirection, fiveThreeCanonicalProjection, sign]
      using htransport
  have hraw (active : Fin 8) :
      data.rawRow active ⬝ᵥ (directionMatrix *ᵥ data.rawRow active) = 0 := by
    have hnormalized := hslope active
    rw [data.tightRow_eq_explicit, fiveThreeExplicitTightRow,
      normalizedDirection, chartTangentSlope_smul] at hnormalized
    have hrawNe := data.rawRow_ne active
    have hnormPos : 0 < data.rawRow active ⬝ᵥ data.rawRow active :=
      dotProduct_self_pos hrawNe
    have hrootPos : 0 < Real.sqrt
        (data.rawRow active ⬝ᵥ data.rawRow active) :=
      Real.sqrt_pos.mpr hnormPos
    have hslopeRaw : chartTangentSlope (data.rawRow active)
        directionMatrix 0 = 0 := by
      exact (mul_eq_zero.mp hnormalized).resolve_left
        (pow_ne_zero 2 (inv_ne_zero hrootPos.ne'))
    rw [chartTangentSlope_eq_sub] at hslopeRaw
    simpa using hslopeRaw
  have hcanonicalReading (active : Fin 8) :
      let row := fiveThreeJacobianDescaledRow
        data.explicitRows.a data.explicitRows.b data.explicitRows.g
        (data.jacobianRoot 0) (data.jacobianRoot 1)
        (data.jacobianRoot 2) (data.jacobianRoot 3)
        (data.jacobianRoot 4) active
      row ⬝ᵥ (data.canonicalDirection directionMatrix *ᵥ row) = 0 := by
    rw [← data.canonicalRawRow_eq_jacobianDescaledRow]
    exact (dotProduct_signedRelabelMatrix_mulVec_signedRelabelVector
      data.relabel sign hsign directionMatrix (data.rawRow active)).trans
        (hraw active)
  have hcanonicalZero := data.direction_eq_zero_of_sixJacobianReadings
    (data.canonicalDirection directionMatrix) 0 hcanonicalTangent
      (fun active _ => hcanonicalReading active)
  exact (signedRelabelMatrix_eq_zero_iff data.relabel sign hsign
    directionMatrix).mp hcanonicalZero

/-- A one-sided zero-weight tangent is already zero: strict positive
stationarity first turns all eight nonpositive slopes into equalities, and
the six-row Jacobian then kills the projection motion. -/
theorem directionMatrix_eq_zero_of_zeroWeight_of_allSlope_nonpos
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix 0)
    (hnonpos : ∀ active, chartTangentSlope (data.tightRow active)
      directionMatrix 0 ≤ 0) :
    directionMatrix = 0 := by
  have hscaled : ∀ active,
      fiveThreeActiveDeterminantScale design data.relabel active
        * chartTangentSlope (data.tightRow active) directionMatrix 0 ≤ 0 := by
    intro active
    have hscale := fiveThreeActiveDeterminantScale_pos
      design data.isTie data.isPrimitive data.relabel
      data.canonicalPattern active
    exact mul_nonpos_of_nonneg_of_nonpos hscale.le (hnonpos active)
  have hzero := data.chartTangentSlope_eq_zero_of_nonpos
    directionMatrix 0 htangent hscaled
  exact data.directionMatrix_eq_zero_of_zeroWeight_of_allSlope_zero
    directionMatrix htangent hzero

end FiveThreeOrientedCheckerboardData

end Gtz
