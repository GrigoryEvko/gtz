/-
# The singleton-class active-null span

In canonical `(0)(12)(34)` coordinates, silence against the active rows
through the singleton slot `0` reduces a candidate reading to three scalars.
The projection-range equations on the beta and gamma class rows form an
explicit `3 x 3` system.  Its determinant is strictly positive on the sharp
class surface, so the candidate vanishes.
-/
import Gtz.Wave.TieSubsetSignTransport
import Gtz.Wave.FiveThreeProductCostExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix

noncomputable def targetZeroRangeMatrix (a b g : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2*a*b*g, g, b],
    ![selectionClassReadingAB a b g * (1 - 1/(2*a^2+1)),
      selectionClassReadingBB a b g * (2 - 1/(2*b^2+1)),
      selectionClassReadingBG a b g * (2 - 1/(2*g^2+1))],
    ![selectionClassReadingAG a b g * (1 - 1/(2*a^2+1)),
      selectionClassReadingBG a b g * (2 - 1/(2*b^2+1)),
      selectionClassReadingBB a b g * (2 - 1/(2*g^2+1))]]

noncomputable def targetZeroDetPositivePolynomial (a b g : ℝ) : ℝ :=
  18*a^4*b^2 + 18*a^4*g^2 + 18*a^4
    + 48*a^2*b^4 + 105*a^2*b^2
    + 48*a^2*g^4 + 105*a^2*g^2 + 81*a^2
    + 64*b^6*g^2 + 32*b^6
    + 128*b^4*g^4 + 224*b^4*g^2 + 104*b^4
    + 64*b^2*g^6 + 224*b^2*g^4 + 272*b^2*g^2 + 136*b^2
    + 32*g^6 + 104*g^4 + 136*g^2 + 64

noncomputable def targetZeroDetSurfaceQuotient (a b g : ℝ) : ℝ :=
  512*a^4*b^4*g^4 + 128*a^4*b^4*g^2 + 128*a^4*b^2*g^4
    - 8*a^4*b^2 - 8*a^4*g^2 - 2*a^4
    + 256*a^2*b^4*g^4 + 128*a^2*b^4*g^2
    + 128*a^2*b^2*g^4 + 96*a^2*b^2*g^2
    + 16*a^2*b^2 + 16*a^2*g^2 + 17*a^2
    + 64*b^4*g^2 + 32*b^4 + 64*b^2*g^4
    + 128*b^2*g^2 + 72*b^2 + 32*g^4 + 72*g^2 + 64

theorem targetZeroDetPositivePolynomial_pos
    {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    0 < targetZeroDetPositivePolynomial a b g := by
  rw [targetZeroDetPositivePolynomial]
  positivity

/-- **THE SINGLETON RANGE MATRIX HAS POSITIVE DETERMINANT.** -/
theorem targetZeroRangeMatrix_det_pos
    {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    0 < (targetZeroRangeMatrix a b g).det := by
  have hda : 0 < 2*a^2+1 := by positivity
  have hdb : 0 < 2*b^2+1 := by positivity
  have hdg : 0 < 2*g^2+1 := by positivity
  have hsurface : 4*a^2*b^2*g^2-a^2-b^2-g^2-1 = 0 := by
    linarith
  have hidentity :
      (2*a^2+1)*(2*b^2+1)*(2*g^2+1)
          * (targetZeroRangeMatrix a b g).det
        - 2*a*b*g*targetZeroDetPositivePolynomial a b g
      = 2*a*b*g*targetZeroDetSurfaceQuotient a b g
          * (4*a^2*b^2*g^2-a^2-b^2-g^2-1) := by
    rw [targetZeroRangeMatrix, Matrix.det_fin_three]
    simp only [targetZeroDetPositivePolynomial,
      targetZeroDetSurfaceQuotient, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hda.ne', hdb.ne', hdg.ne']
    ring
  rw [hsurface, mul_zero] at hidentity
  have hpoly := targetZeroDetPositivePolynomial_pos ha hb hg
  have hden : 0 < (2*a^2+1)*(2*b^2+1)*(2*g^2+1) := by positivity
  have hrhs : 0 < 2*a*b*g*targetZeroDetPositivePolynomial a b g := by
    positivity
  nlinarith

/-- The singleton range system has only the zero solution. -/
theorem eq_zero_of_targetZeroRangeMatrix_mulVec_eq_zero
    {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (reading : Fin 3 → ℝ)
    (hzero : targetZeroRangeMatrix a b g *ᵥ reading = 0) :
    reading = 0 := by
  have hdet : IsUnit (targetZeroRangeMatrix a b g).det :=
    isUnit_iff_ne_zero.mpr
      (targetZeroRangeMatrix_det_pos ha hb hg hclass).ne'
  have hunit : IsUnit (targetZeroRangeMatrix a b g) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  apply Matrix.mulVec_injective_of_isUnit hunit
  simpa only [Matrix.mulVec_zero] using hzero

/-- **SINGLETON ACTIVE-ROW SILENCE PLUS THE TWO RANGE ROWS FORCES EVERY
CANONICAL READING TO VANISH.** -/
theorem eq_zero_of_targetZero_activeRows_and_range
    {a b g y0 y1 y2 y3 y4 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (h013 : 2*a*b*g*y0 + g*y1 + b*y3 = 0)
    (h023 : 2*a*b*g*y0 + g*y2 + b*y3 = 0)
    (h024 : 2*a*b*g*y0 + g*y2 + b*y4 = 0)
    (hbeta : selectionClassReadingAB a b g * (1 - 1/(2*a^2+1))*y0
      + selectionClassReadingBB a b g * (2 - 1/(2*b^2+1))*y1
      + selectionClassReadingBG a b g * (2 - 1/(2*g^2+1))*y3 = 0)
    (hgamma : selectionClassReadingAG a b g * (1 - 1/(2*a^2+1))*y0
      + selectionClassReadingBG a b g * (2 - 1/(2*b^2+1))*y1
      + selectionClassReadingBB a b g * (2 - 1/(2*g^2+1))*y3 = 0) :
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧ y4 = 0 := by
  have hy12 : y1 = y2 := by
    nlinarith
  have hy34 : y3 = y4 := by
    nlinarith
  let reduced : Fin 3 → ℝ := ![y0, y1, y3]
  have hreduced : targetZeroRangeMatrix a b g *ᵥ reduced = 0 := by
    funext slot
    fin_cases slot
    · simpa [targetZeroRangeMatrix, reduced, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using h013
    · simpa [targetZeroRangeMatrix, reduced, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, div_eq_mul_inv] using hbeta
    · simpa [targetZeroRangeMatrix, reduced, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, div_eq_mul_inv] using hgamma
  have hzero := eq_zero_of_targetZeroRangeMatrix_mulVec_eq_zero
    ha hb hg hclass reduced hreduced
  have hz0 := congrFun hzero 0
  have hz1 := congrFun hzero 1
  have hz3 := congrFun hzero 2
  simp only [reduced, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Pi.zero_apply] at hz0 hz1 hz3
  exact ⟨hz0, hz1, hy12 ▸ hz1, hz3, hy34 ▸ hz3⟩

end Gtz
