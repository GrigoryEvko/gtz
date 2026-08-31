/-
# The beta-doubleton active-null span

For canonical target slot `1`, silence against rows `123`, `124`, and `134`
reduces the reading to `(y0, y1+y2)`.  The beta/gamma projection-range rows
form a `2 x 2` system whose determinant is a manifestly positive multiple of
the target member weight.  Swapping the two beta members gives slot `2`.
-/
import Gtz.Wave.FiveThreeTargetZeroNullSpan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix

noncomputable def targetOneBetaCoefficient (b g targetWeight : ℝ) : ℝ :=
  8*b^2*g^2*(1-targetWeight)
    + (1-8*b^2*g^2)*(1-(1/(2*b^2+1)-targetWeight))

noncomputable def targetOneGammaCoefficient (b g : ℝ) : ℝ :=
  2*b*g*(2-1/(2*g^2+1))

noncomputable def targetOneRangeMatrix (a b g targetWeight : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![
    ![selectionClassReadingAB a b g*(1-1/(2*a^2+1)),
      selectionClassReadingBB a b g*targetOneBetaCoefficient b g targetWeight
        + selectionClassReadingBG a b g*targetOneGammaCoefficient b g],
    ![selectionClassReadingAG a b g*(1-1/(2*a^2+1)),
      selectionClassReadingBG a b g*targetOneBetaCoefficient b g targetWeight
        + selectionClassReadingBB a b g*targetOneGammaCoefficient b g]]

/-- The doubleton determinant factorization is hypothesis-free. -/
theorem targetOneRangeMatrix_det_eq
    (a b g targetWeight : ℝ) :
    (targetOneRangeMatrix a b g targetWeight).det
      = 2*a^5*g*targetWeight*(2*b^2+1)*(16*b^2*g^2-1)^2/(2*a^2+1) := by
  have hda : 2*a^2+1 ≠ 0 := by nlinarith [sq_nonneg a]
  have hdb : 2*b^2+1 ≠ 0 := by nlinarith [sq_nonneg b]
  have hdg : 2*g^2+1 ≠ 0 := by nlinarith [sq_nonneg g]
  rw [targetOneRangeMatrix, Matrix.det_fin_two]
  simp only [targetOneBetaCoefficient, targetOneGammaCoefficient,
    selectionClassReadingAB, selectionClassReadingAG,
    selectionClassReadingBB, selectionClassReadingBG,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hda, hdb, hdg]
  ring

theorem targetOneRangeMatrix_det_pos
    {a b g targetWeight : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (htarget : 0 < targetWeight)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    0 < (targetOneRangeMatrix a b g targetWeight).det := by
  have hscale := selectionClassReadingScale_pos ha hb hg hclass
  have hfactor : 0 < 16*b^2*g^2-1 := by
    rw [selectionClassReadingScale] at hscale
    nlinarith [sq_pos_of_pos ha]
  rw [targetOneRangeMatrix_det_eq]
  positivity

theorem eq_zero_of_targetOneRangeMatrix_mulVec_eq_zero
    {a b g targetWeight : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (htarget : 0 < targetWeight)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (reading : Fin 2 → ℝ)
    (hzero : targetOneRangeMatrix a b g targetWeight *ᵥ reading = 0) :
    reading = 0 := by
  have hdet : IsUnit (targetOneRangeMatrix a b g targetWeight).det :=
    isUnit_iff_ne_zero.mpr
      (targetOneRangeMatrix_det_pos ha hb hg htarget hclass).ne'
  have hunit : IsUnit (targetOneRangeMatrix a b g targetWeight) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  apply Matrix.mulVec_injective_of_isUnit hunit
  simpa only [Matrix.mulVec_zero] using hzero

/-- **TARGET `1`: ACTIVE SILENCE AND RANGE FORCE ZERO.** -/
theorem eq_zero_of_targetOne_activeRows_and_range
    {a b g targetWeight y0 y1 y2 y3 y4 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (htarget : 0 < targetWeight)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (h123 : -(2*b*g)*y1 -(2*b*g)*y2 + y3 = 0)
    (h124 : -(2*b*g)*y1 -(2*b*g)*y2 + y4 = 0)
    (h134 : y1 -(2*b*g)*y3 -(2*b*g)*y4 = 0)
    (hbeta : selectionClassReadingAB a b g*(1-1/(2*a^2+1))*y0
      + (selectionClassReadingBB a b g*targetOneBetaCoefficient b g targetWeight
          + selectionClassReadingBG a b g*targetOneGammaCoefficient b g)
        *(y1+y2) = 0)
    (hgamma : selectionClassReadingAG a b g*(1-1/(2*a^2+1))*y0
      + (selectionClassReadingBG a b g*targetOneBetaCoefficient b g targetWeight
          + selectionClassReadingBB a b g*targetOneGammaCoefficient b g)
        *(y1+y2) = 0) :
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧ y4 = 0 := by
  let classSum := y1+y2
  have hy3 : y3 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy4 : y4 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy1 : y1 = 8*b^2*g^2*classSum := by
    dsimp only [classSum]
    rw [hy3, hy4] at h134
    nlinarith
  have hy2 : y2 = (1-8*b^2*g^2)*classSum := by
    dsimp only [classSum]
    linarith
  let reduced : Fin 2 → ℝ := ![y0, classSum]
  have hreduced : targetOneRangeMatrix a b g targetWeight *ᵥ reduced = 0 := by
    funext slot
    fin_cases slot
    · simpa [targetOneRangeMatrix, reduced, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hbeta
    · simpa [targetOneRangeMatrix, reduced, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using hgamma
  have hzero := eq_zero_of_targetOneRangeMatrix_mulVec_eq_zero
    ha hb hg htarget hclass reduced hreduced
  have hz0 := congrFun hzero 0
  have hzS := congrFun hzero 1
  simp only [reduced, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply] at hz0 hzS
  rw [hzS, mul_zero] at hy1 hy2 hy3 hy4
  exact ⟨hz0, hy1, hy2, hy3, hy4⟩

/-- **TARGET `2`**, by swapping the beta members. -/
theorem eq_zero_of_targetTwo_activeRows_and_range
    {a b g targetWeight y0 y1 y2 y3 y4 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (htarget : 0 < targetWeight)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (h123 : -(2*b*g)*y1 -(2*b*g)*y2 + y3 = 0)
    (h124 : -(2*b*g)*y1 -(2*b*g)*y2 + y4 = 0)
    (h234 : y2 -(2*b*g)*y3 -(2*b*g)*y4 = 0)
    (hbeta : selectionClassReadingAB a b g*(1-1/(2*a^2+1))*y0
      + (selectionClassReadingBB a b g*targetOneBetaCoefficient b g targetWeight
          + selectionClassReadingBG a b g*targetOneGammaCoefficient b g)
        *(y2+y1) = 0)
    (hgamma : selectionClassReadingAG a b g*(1-1/(2*a^2+1))*y0
      + (selectionClassReadingBG a b g*targetOneBetaCoefficient b g targetWeight
          + selectionClassReadingBB a b g*targetOneGammaCoefficient b g)
        *(y2+y1) = 0) :
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧ y4 = 0 := by
  have h123' : -(2*b*g)*y2 -(2*b*g)*y1 + y3 = 0 := by linarith
  have h124' : -(2*b*g)*y2 -(2*b*g)*y1 + y4 = 0 := by linarith
  obtain ⟨hz0, hz2, hz1, hz3, hz4⟩ :=
    eq_zero_of_targetOne_activeRows_and_range
      (y0 := y0) (y1 := y2) (y2 := y1) (y3 := y3) (y4 := y4)
      ha hb hg htarget hclass h123' h124' h234 hbeta hgamma
  exact ⟨hz0, hz1, hz2, hz3, hz4⟩

/-- **TARGET `3`**, by interchanging the beta and gamma classes. -/
theorem eq_zero_of_targetThree_activeRows_and_range
    {a b g targetWeight y0 y1 y2 y3 y4 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (htarget : 0 < targetWeight)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (h123 : -(2*b*g)*y1 -(2*b*g)*y2 + y3 = 0)
    (h134 : y1 -(2*b*g)*y3 -(2*b*g)*y4 = 0)
    (h234 : y2 -(2*b*g)*y3 -(2*b*g)*y4 = 0)
    (hgammaClass : selectionClassReadingAB a g b*(1-1/(2*a^2+1))*y0
      + (selectionClassReadingBB a g b*targetOneBetaCoefficient g b targetWeight
          + selectionClassReadingBG a g b*targetOneGammaCoefficient g b)
        *(y3+y4) = 0)
    (hbetaClass : selectionClassReadingAG a g b*(1-1/(2*a^2+1))*y0
      + (selectionClassReadingBG a g b*targetOneBetaCoefficient g b targetWeight
          + selectionClassReadingBB a g b*targetOneGammaCoefficient g b)
        *(y3+y4) = 0) :
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧ y4 = 0 := by
  have hclassSwap : a^2+g^2+b^2+1 = 4*a^2*g^2*b^2 := by
    nlinarith
  have hfirst : -(2*g*b)*y3 -(2*g*b)*y4 + y1 = 0 := by linarith
  have hsecond : -(2*g*b)*y3 -(2*g*b)*y4 + y2 = 0 := by linarith
  have hthird : y3 -(2*g*b)*y1 -(2*g*b)*y2 = 0 := by linarith
  obtain ⟨hz0, hz3, hz4, hz1, hz2⟩ :=
    eq_zero_of_targetOne_activeRows_and_range
      (b := g) (g := b) (y0 := y0) (y1 := y3) (y2 := y4)
      (y3 := y1) (y4 := y2) ha hg hb htarget hclassSwap
      hfirst hsecond hthird hgammaClass hbetaClass
  exact ⟨hz0, hz1, hz2, hz3, hz4⟩

/-- **TARGET `4`**, by the class interchange and gamma-member swap. -/
theorem eq_zero_of_targetFour_activeRows_and_range
    {a b g targetWeight y0 y1 y2 y3 y4 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (htarget : 0 < targetWeight)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (h124 : -(2*b*g)*y1 -(2*b*g)*y2 + y4 = 0)
    (h134 : y1 -(2*b*g)*y3 -(2*b*g)*y4 = 0)
    (h234 : y2 -(2*b*g)*y3 -(2*b*g)*y4 = 0)
    (hgammaClass : selectionClassReadingAB a g b*(1-1/(2*a^2+1))*y0
      + (selectionClassReadingBB a g b*targetOneBetaCoefficient g b targetWeight
          + selectionClassReadingBG a g b*targetOneGammaCoefficient g b)
        *(y4+y3) = 0)
    (hbetaClass : selectionClassReadingAG a g b*(1-1/(2*a^2+1))*y0
      + (selectionClassReadingBG a g b*targetOneBetaCoefficient g b targetWeight
          + selectionClassReadingBB a g b*targetOneGammaCoefficient g b)
        *(y4+y3) = 0) :
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧ y4 = 0 := by
  have hclassSwap : a^2+g^2+b^2+1 = 4*a^2*g^2*b^2 := by
    nlinarith
  have hfirst : -(2*g*b)*y4 -(2*g*b)*y3 + y1 = 0 := by linarith
  have hsecond : -(2*g*b)*y4 -(2*g*b)*y3 + y2 = 0 := by linarith
  have hthird : y4 -(2*g*b)*y1 -(2*g*b)*y2 = 0 := by linarith
  obtain ⟨hz0, hz4, hz3, hz1, hz2⟩ :=
    eq_zero_of_targetOne_activeRows_and_range
      (b := g) (g := b) (y0 := y0) (y1 := y4) (y2 := y3)
      (y3 := y1) (y4 := y2) ha hg hb htarget hclassSwap
      hfirst hsecond hthird hgammaClass hbetaClass
  exact ⟨hz0, hz1, hz2, hz3, hz4⟩

end Gtz
