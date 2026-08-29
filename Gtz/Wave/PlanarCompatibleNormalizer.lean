/-
# A symmetric planar normalizer from compatible forces

Two independent source vectors form a column matrix `X`; their two target
forces form `Y`.  The operator `Y X⁻¹` maps the first two sources to their
targets.  One cross-pairing equality makes it symmetric.  Two further
cross-pairing equalities then force it to map a third source to a third target.
-/
import Gtz.Wave.RankTwoClassForceCompatibility

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- A `2 x 2` matrix with the two supplied vectors as columns. -/
def planarColumnMatrix (first second : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![first 0, second 0; first 1, second 1]

theorem det_planarColumnMatrix (first second : Fin 2 → ℝ) :
    (planarColumnMatrix first second).det = planeWedge first second := by
  simp [planarColumnMatrix, Matrix.det_fin_two, planeWedge]
  ring

theorem planarColumnMatrix_mulVec_zero (first second : Fin 2 → ℝ) :
    planarColumnMatrix first second *ᵥ ![1, 0] = first := by
  funext coordinate
  fin_cases coordinate <;>
    simp [planarColumnMatrix, Matrix.mulVec]

theorem planarColumnMatrix_mulVec_one (first second : Fin 2 → ℝ) :
    planarColumnMatrix first second *ᵥ ![0, 1] = second := by
  funext coordinate
  fin_cases coordinate <;>
    simp [planarColumnMatrix, Matrix.mulVec]

/-- The operator determined by two source/target pairs. -/
noncomputable def planarCompatibleNormalizer
    (first second firstTarget secondTarget : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  planarColumnMatrix firstTarget secondTarget * (planarColumnMatrix first second)⁻¹

theorem planarCompatibleNormalizer_mulVec_first
    (first second firstTarget secondTarget : Fin 2 → ℝ)
    (hwedge : planeWedge first second ≠ 0) :
    planarCompatibleNormalizer first second firstTarget secondTarget *ᵥ first
      = firstTarget := by
  let source := planarColumnMatrix first second
  let target := planarColumnMatrix firstTarget secondTarget
  have hunit : IsUnit source.det := by
    dsimp only [source]
    rw [det_planarColumnMatrix]
    exact isUnit_iff_ne_zero.mpr hwedge
  have hproduct : (target * source⁻¹) * source = target := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul source hunit, Matrix.mul_one]
  calc
    planarCompatibleNormalizer first second firstTarget secondTarget *ᵥ first
        = (target * source⁻¹) *ᵥ (source *ᵥ ![1, 0]) := by
          dsimp only [source, target, planarCompatibleNormalizer]
          rw [planarColumnMatrix_mulVec_zero]
    _ = ((target * source⁻¹) * source) *ᵥ ![1, 0] := Matrix.mulVec_mulVec _ _ _
    _ = target *ᵥ ![1, 0] := by rw [hproduct]
    _ = firstTarget := planarColumnMatrix_mulVec_zero _ _

theorem planarCompatibleNormalizer_mulVec_second
    (first second firstTarget secondTarget : Fin 2 → ℝ)
    (hwedge : planeWedge first second ≠ 0) :
    planarCompatibleNormalizer first second firstTarget secondTarget *ᵥ second
      = secondTarget := by
  let source := planarColumnMatrix first second
  let target := planarColumnMatrix firstTarget secondTarget
  have hunit : IsUnit source.det := by
    dsimp only [source]
    rw [det_planarColumnMatrix]
    exact isUnit_iff_ne_zero.mpr hwedge
  have hproduct : (target * source⁻¹) * source = target := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul source hunit, Matrix.mul_one]
  calc
    planarCompatibleNormalizer first second firstTarget secondTarget *ᵥ second
        = (target * source⁻¹) *ᵥ (source *ᵥ ![0, 1]) := by
          dsimp only [source, target, planarCompatibleNormalizer]
          rw [planarColumnMatrix_mulVec_one]
    _ = ((target * source⁻¹) * source) *ᵥ ![0, 1] := Matrix.mulVec_mulVec _ _ _
    _ = target *ᵥ ![0, 1] := by rw [hproduct]
    _ = secondTarget := planarColumnMatrix_mulVec_one _ _

/-- One compatible cross pairing makes the basis-defined operator symmetric. -/
theorem planarCompatibleNormalizer_transpose
    (first second firstTarget secondTarget : Fin 2 → ℝ)
    (hwedge : planeWedge first second ≠ 0)
    (hcompat : first ⬝ᵥ secondTarget = second ⬝ᵥ firstTarget) :
    (planarCompatibleNormalizer first second firstTarget secondTarget)ᵀ
      = planarCompatibleNormalizer first second firstTarget secondTarget := by
  let source := planarColumnMatrix first second
  let target := planarColumnMatrix firstTarget secondTarget
  have hunit : IsUnit source.det := by
    dsimp only [source]
    rw [det_planarColumnMatrix]
    exact isUnit_iff_ne_zero.mpr hwedge
  have hunitT : IsUnit sourceᵀ.det := by
    rw [Matrix.det_transpose]
    exact hunit
  have hcompatCoord : first 0 * secondTarget 0 + first 1 * secondTarget 1
      = second 0 * firstTarget 0 + second 1 * firstTarget 1 := by
    simpa only [dotProduct, Fin.sum_univ_two] using hcompat
  have hcross : targetᵀ * source = sourceᵀ * target := by
    ext row column
    fin_cases row <;> fin_cases column
    · simp [source, target, planarColumnMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [source, target, planarColumnMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith [hcompatCoord]
    · simp [source, target, planarColumnMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith [hcompatCoord]
    · simp [source, target, planarColumnMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  rw [planarCompatibleNormalizer, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc
    sourceᵀ⁻¹ * targetᵀ
        = sourceᵀ⁻¹ * targetᵀ * (source * source⁻¹) := by
          rw [Matrix.mul_nonsing_inv source hunit, Matrix.mul_one]
    _ = sourceᵀ⁻¹ * (targetᵀ * source) * source⁻¹ := by
          noncomm_ring
    _ = sourceᵀ⁻¹ * (sourceᵀ * target) * source⁻¹ := by rw [hcross]
    _ = target * source⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul sourceᵀ hunitT,
            Matrix.one_mul]

/-- **THREE COMPATIBLE FORCE PAIRS HAVE ONE SYMMETRIC NORMALIZER.** -/
theorem exists_symmetric_planarNormalizer_of_cross_compatible
    (first second third firstTarget secondTarget thirdTarget : Fin 2 → ℝ)
    (hwedge : planeWedge first second ≠ 0)
    (hfirstSecond : first ⬝ᵥ secondTarget = second ⬝ᵥ firstTarget)
    (hfirstThird : first ⬝ᵥ thirdTarget = third ⬝ᵥ firstTarget)
    (hsecondThird : second ⬝ᵥ thirdTarget = third ⬝ᵥ secondTarget) :
    ∃ normalizer : Matrix (Fin 2) (Fin 2) ℝ,
      normalizerᵀ = normalizer
        ∧ normalizer *ᵥ first = firstTarget
        ∧ normalizer *ᵥ second = secondTarget
        ∧ normalizer *ᵥ third = thirdTarget := by
  let normalizer := planarCompatibleNormalizer first second firstTarget secondTarget
  have hsymm := planarCompatibleNormalizer_transpose
    first second firstTarget secondTarget hwedge hfirstSecond
  have hfirstMap := planarCompatibleNormalizer_mulVec_first
    first second firstTarget secondTarget hwedge
  have hsecondMap := planarCompatibleNormalizer_mulVec_second
    first second firstTarget secondTarget hwedge
  have hthirdMap : normalizer *ᵥ third = thirdTarget := by
    let difference := normalizer *ᵥ third - thirdTarget
    have hdotFirst : first ⬝ᵥ difference = 0 := by
      dsimp only [difference]
      rw [dotProduct_sub, dot_mulVec_comm hsymm first third, hfirstMap, hfirstThird,
        sub_self]
    have hdotSecond : second ⬝ᵥ difference = 0 := by
      dsimp only [difference]
      rw [dotProduct_sub, dot_mulVec_comm hsymm second third, hsecondMap, hsecondThird,
        sub_self]
    have hzero := eq_zero_of_two_dotProduct_eq_zero_of_planeWedge_ne_zero
      first second difference hwedge hdotFirst hdotSecond
    exact sub_eq_zero.mp hzero
  exact ⟨normalizer, hsymm, hfirstMap, hsecondMap, hthirdMap⟩

end Gtz
