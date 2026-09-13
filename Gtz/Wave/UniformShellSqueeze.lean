import Mathlib
import Gtz.Core.Basic
import Gtz.LinAlg.SchurRankOne
import Gtz.LinAlg.ProjectionForm
import Gtz.Reduction.BranchTransferConstants
import Gtz.Quantitative.WindowPolarity
import Gtz.Quantitative.TripleCubicCriterion
import Gtz.Quantitative.WeightedTripleCriterion
import Gtz.Quantitative.WeightProductFloor
import Gtz.Quantitative.EqualShareSixThree
import Gtz.Quantitative.EqualShareSixThreeMargin
import Gtz.Wave.TripleDeterminantCells
import Gtz.Wave.ProjectionMinorShift
import Gtz.Wave.GaleInvolution
import Gtz.Wave.SignedWedgeAdjugateLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The uniform shell squeeze

This module lands three field-blind facts about a real symmetric `3 x 3` block `M` inside
the box `0 <= M <= 1`, and one shell theorem at `(6,3)`.  Every statement is REAL and at
rank three.  Sections 1 to 6 see no design.  Section 10 targets `Gtz.GtzOriginal 6 3` on a
shell only: all six weights `1/6`, all six shares within `1/400` of `1/2`.

Write `N = M - 1/2`, `T = tr N`, `e_2 = secondInvariantOfThree N`, `x = T/9 + det N` and
`w = -(1 + 9 e_2)/27`.

## The two sharp sign-free split gates (sections 1 to 4)

* **T4**, `posSemidef_sixth_or_fiveSixths_of_secondInvariant`: `-1/12 <= e_2` forces
  `M >= 1/6` or `M <= 5/6`.  The constant is sharp.  The spectra `(1/6, 1, 1)` and
  `(0, 0, 5/6)` have `e_2 = -1/12` and sit on the boundary of one side each.  The spectrum
  `(1/6 - u, 1, 1)` has `e_2 = -1/12 - u` and fails both sides.  Uniform split-tie type C
  attains the two spectra.
* **T3**, `abs_trace_le_and_secondInvariant_le_of_split_fails`: if neither side holds then
  `|T| <= 2/3` and `e_2 <= (((|T| - 1/3) ⊔ 0)^2 - 4/9)/4`.  The spectrum `(1/6, 5/6, z)`
  has `e_2 = -1/9` for every `z`, which is the curve on `|T| <= 1/3`.  The spectrum
  `(1/6, 1, 1)` has `T = 2/3` and `e_2 = -1/12`, which is the curve at `|T| = 2/3`.
* **The box bound**, `neg_quarter_le_secondInvariant_half_shift`: `-1/4 <= e_2`, attained
  by the spectrum `(0, 0, 1)`.

The proofs read Mathlib's spectral theorem on the determinant
(`det_scalar_sub_eq_prod_eigenvalues`) and reduce to scalar inequalities in the three
eigenvalues (`shifted_secondInvariant_lt_of_extremes`,
`shifted_secondInvariant_le_curve_of_extremes`).

## The off-cell window (section 5)

`det(M - 1/6) = x - w` and `det(5/6 - M) = -x - w` (`det_add_third_smul_one`,
`det_third_smul_one_sub`).  The two box determinants are the even part
`(1 + 4 e_2)/8` plus and minus the odd part `det N + T/4`, so the box gives the bracket
`|det N + T/4| <= (1 + 4 e_2)/8` (`abs_det_add_quarter_trace_le_of_box`) and the cap

    `-4 e_2 + 8 |x| <= 1 + (10/9) |T|`

(`neg_four_secondInvariant_add_eight_abs_windowSignedPart_le_of_box`).  In the dictionary of
the U6 route this is `sigma_eff + 2 q_eff <= 1 + (10/9)|T|` with `sigma_eff = -4 e_2`,
`q_eff = 4 |x| = |G|/3` and `G = 12 x`.  The spectrum `(0, 1/2, 1)` attains the cap at
`T = 0`.  The bridge `slackDeterminantThree_eq_tripleDetForm` identifies the determinant
clause of `Gtz.posSemidef_slackHollowThree_iff` with the scalar third minor of
`Gtz.tripleDetForm`.  It is one `ring`.

## The semidefinite hinge (section 6)

Under `|T| <= 1/8` the trace and the second invariant of `M - 1/6` and of `5/6 - M` are
nonnegative (`trace_nonneg_and_secondInvariant_nonneg_sub_sixth_of_hinge` and its mirror),
so each side is positive semidefinite exactly when its determinant is nonnegative
(`posSemidef_sub_sixth_iff_det_nonneg_of_hinge` and its mirror, through
`Gtz.posSemidef_three_of_elementarySymmetric`), and the split is the one scalar inequality
`w <= |x|` (`split_iff_windowHalfWidth_le_abs_windowSignedPart`).  The constant `1/8` is
where the box bound and the trace bound meet: `-1/4 - 1/12 + 1/3 = 0`, attained by the
spectrum `(0, 3/8, 1)`.  Past it the equivalence fails: the spectrum `(0, 0, 1)` has
`T = -1/2`, `det(M - 1/6) = 5/216 > 0`, and `M - 1/6` is not positive semidefinite.  The
strict prior art is `Gtz.sylvesterMargin_sixth_nonneg_iff` at `tr M >= 11/8`, which is
`T >= -1/8` on one side.

## The shell theorem (sections 7 to 10)

`exists_dominating_triple_of_uniform_shell`: a `(6,3)` design with all weights `1/6` and
all shares within `δ <= 1/400` of `1/2` has a dominating triple.  The chart edge weights
are `4 P_ab^2` (`chartEdgeWeight`).  The Ramsey dichotomy of `Gtz.exists_lightTriple` and
`Gtz.exists_heavyTriple` at `m = maxMinWeight` gives a light triangle and a heavy triangle.
Below the seam `m <= 1/5` the light triangle's block splits by the shipped light branch
`Gtz.signFreeTripleResidual_le_max_of_lightTriangle` and `Gtz.lightBranch_le_two_fifths`
(`split_of_lightBlock`).  Above the seam the heavy triangle's block splits by the heavy
branch with the box cap `1 + excess`, `excess = 6 δ + 12 δ^2 + 8 δ^3 + 8 δ S`
(`sub_le_max_of_heavyBounds_cap`, `heavyBranch_le_two_fifths_add`, `split_of_heavyBlock`).
Both branches end in the scalar core
`windowHalfWidth_le_abs_windowSignedPart_of_shell_scalar`, which spends the margin
`4/9 - 2/5 = 2/45` on the shell corrections.  A split at three labels is a dominating
triple on one side (`exists_dominating_of_split_at_pick`), through
`Gtz.dominates_iff_posSemidef_projectionBlock`, `Gtz.posSemidef_projectionBlock_compl_iff`
and the transport `posSemidef_smul_one_sub_submatrix_of_image_eq`.

### The radius

The requested radius was `1/100`.  This accounting does not reach it.  The triangle
inequalities of sections 8 and 9 certify the radius `1/400`: at `δ = 1/400` the heavy
closing margin is `0.0065` and the light closing margin `0.0299` in the units of the
residual, and the largest radius they certify is `1/342` (`scratchpad/fakecrux/ws1_seam.jl`,
256-bit, informative).  At `δ = 1/100` the same accounting has margin `-0.112`.  The
sharper radius of the waK4 note came from an exact vertex enumeration, which this module
does not reproduce.

### What the gates cannot do

The waK4 note reports a hard ceiling of `0.0223` on the shell radius of the U6 shape, and
puts the four uniform split-tie types at share deviations `1/7`, `1/9`, `2/9`, `2/9`.  This
module does not recompute these numbers.  T3 and T4 fire at no split of the trine, of the
icosahedron, or of tie types A, B and D (waK4).  The shell theorem is
`Gtz.exists_dominating_triple_of_isEqualShare` (EqualShareSixThree) moved off the
equal-share cell by `1/400`.  It does not touch the four tie types.

## Prior art

`Gtz.exists_dominating_triple_of_isEqualShare` (the case `δ = 0`),
`Gtz.sylvesterMargin_sixth_nonneg_iff` (SylvesterReduction, the hinge at `11/8`),
`Gtz.dominates_or_dominates_compl_of_floors` (ComplementarySandwich, the two-floor law
that decides a complementary pair),
`Gtz.sum_sum_pairMinorAt_diagonalShift_erase_uniform` (OffsetMinorProduct, the total `11/6`
of the pair minors of the diagonal shift at a uniform weight),
`Gtz.signFreeTripleResidual_le_max_of_lightTriangle`
(EqualShareSixThree, the exact light branch), `Gtz.sub_le_max_of_heavyBounds`
(EqualShareSixThreeMargin, the exact heavy branch at cap one).
-/

namespace Gtz

open Matrix

/-! ## 1. The spectral toolkit of a real symmetric `3 x 3` block -/

/-- The characteristic cubic of a real symmetric `3 x 3` block factors over its three
eigenvalues.  This is Mathlib's spectral theorem read on the determinant. -/
theorem det_scalar_sub_eq_prod_eigenvalues {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hhermitian : form.IsHermitian) (point : ℝ) :
    (Matrix.scalar (Fin 3) point - form).det
      = ∏ index, (point - hhermitian.eigenvalues index) := by
  rw [← Matrix.eval_charpoly, hhermitian.charpoly_eq, Polynomial.eval_prod]
  simp

/-- The entry form of the characteristic cubic equals the product over the eigenvalues. -/
theorem characteristicCubic_eq_prod_eigenvalues {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hhermitian : form.IsHermitian) (point : ℝ) :
    point ^ 3 - Matrix.trace form * point ^ 2 + secondInvariantOfThree form * point
        - form.det
      = (point - hhermitian.eigenvalues 0) * (point - hhermitian.eigenvalues 1)
        * (point - hhermitian.eigenvalues 2) := by
  rw [← det_scalar_sub_eq_characteristicCubic, det_scalar_sub_eq_prod_eigenvalues hhermitian,
    Fin.prod_univ_three]

/-- The trace is the sum of the three eigenvalues. -/
theorem trace_eq_sum_eigenvalues_three {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hhermitian : form.IsHermitian) :
    Matrix.trace form
      = hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2 := by
  have h0 := characteristicCubic_eq_prod_eigenvalues hhermitian 0
  have h1 := characteristicCubic_eq_prod_eigenvalues hhermitian 1
  have hm := characteristicCubic_eq_prod_eigenvalues hhermitian (-1)
  linear_combination (-1 / 2 : ℝ) * h1 + (-1 / 2 : ℝ) * hm + h0

/-- The second invariant is the second elementary symmetric function of the eigenvalues. -/
theorem secondInvariantOfThree_eq_eigenvalues {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hhermitian : form.IsHermitian) :
    secondInvariantOfThree form
      = hhermitian.eigenvalues 0 * hhermitian.eigenvalues 1
        + hhermitian.eigenvalues 0 * hhermitian.eigenvalues 2
        + hhermitian.eigenvalues 1 * hhermitian.eigenvalues 2 := by
  have h1 := characteristicCubic_eq_prod_eigenvalues hhermitian 1
  have hm := characteristicCubic_eq_prod_eigenvalues hhermitian (-1)
  linear_combination (1 / 2 : ℝ) * h1 + (-1 / 2 : ℝ) * hm

/-- The determinant is the product of the three eigenvalues. -/
theorem det_eq_prod_eigenvalues_three {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hhermitian : form.IsHermitian) :
    form.det
      = hhermitian.eigenvalues 0 * hhermitian.eigenvalues 1 * hhermitian.eigenvalues 2 := by
  have h0 := characteristicCubic_eq_prod_eigenvalues hhermitian 0
  linear_combination (-1 : ℝ) * h0

/-- A block with `1 - M` positive semidefinite has every eigenvalue at most one.  The
eigenvalue `mu_j` of `M` makes `1 - mu_j` a root of the characteristic cubic of `1 - M`,
so it is one of the nonnegative eigenvalues of `1 - M`. -/
theorem eigenvalues_le_one_of_posSemidef_one_sub {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hhermitian : form.IsHermitian) (hbox : (1 - form).PosSemidef) (index : Fin 3) :
    hhermitian.eigenvalues index ≤ 1 := by
  have hcompl : (1 - form).IsHermitian := hbox.1
  have hflip : Matrix.scalar (Fin 3) (1 - hhermitian.eigenvalues index) - (1 - form)
      = -(Matrix.scalar (Fin 3) (hhermitian.eigenvalues index) - form) := by
    ext rowIndex colIndex
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.neg_apply]
    split_ifs <;> ring
  have hroot : (Matrix.scalar (Fin 3) (1 - hhermitian.eigenvalues index) - (1 - form)).det
      = 0 := by
    rw [hflip, Matrix.det_neg, det_scalar_sub_eq_prod_eigenvalues hhermitian,
      Finset.prod_eq_zero (Finset.mem_univ index) (sub_self _), mul_zero]
  rw [det_scalar_sub_eq_prod_eigenvalues hcompl] at hroot
  obtain ⟨other, -, hzero⟩ := Finset.prod_eq_zero_iff.mp hroot
  have hnonneg := hbox.eigenvalues_nonneg other
  linarith [sub_eq_zero.mp hzero]

/-- **The lower shift.**  If every eigenvalue is at least `level`, the block shifted down
by `level` is positive semidefinite.  Each eigenvalue of the shifted block is one of the
`mu_i - level`, read off the characteristic cubic. -/
theorem posSemidef_sub_smul_one_of_le_eigenvalues {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) {level : ℝ}
    (hle : ∀ index, level ≤ (isHermitian_of_transpose_eq hsymm).eigenvalues index) :
    (form - level • 1).PosSemidef := by
  have hhermitian := isHermitian_of_transpose_eq hsymm
  have hsymmShift : (form - level • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ = form - level • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hsymm]
  have hshiftHermitian := isHermitian_of_transpose_eq hsymmShift
  refine hshiftHermitian.posSemidef_iff_eigenvalues_nonneg.mpr fun eigenIndex => ?_
  show (0 : ℝ) ≤ hshiftHermitian.eigenvalues eigenIndex
  have hroot : (Matrix.scalar (Fin 3) (hshiftHermitian.eigenvalues eigenIndex)
      - (form - level • 1)).det = 0 := by
    rw [det_scalar_sub_eq_prod_eigenvalues hshiftHermitian,
      Finset.prod_eq_zero (Finset.mem_univ eigenIndex) (sub_self _)]
  have hshift : Matrix.scalar (Fin 3) (hshiftHermitian.eigenvalues eigenIndex)
      - (form - level • 1)
      = Matrix.scalar (Fin 3) (hshiftHermitian.eigenvalues eigenIndex + level) - form := by
    ext rowIndex colIndex
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hshift, det_scalar_sub_eq_prod_eigenvalues hhermitian] at hroot
  obtain ⟨other, -, hzero⟩ := Finset.prod_eq_zero_iff.mp hroot
  have hother : level ≤ hhermitian.eigenvalues other := hle other
  linarith [sub_eq_zero.mp hzero]

/-- **The upper shift.**  If every eigenvalue is at most `level`, the reflected block
`level . 1 - M` is positive semidefinite. -/
theorem posSemidef_smul_one_sub_of_eigenvalues_le {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) {level : ℝ}
    (hle : ∀ index, (isHermitian_of_transpose_eq hsymm).eigenvalues index ≤ level) :
    (level • 1 - form).PosSemidef := by
  have hhermitian := isHermitian_of_transpose_eq hsymm
  have hsymmShift : (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form)ᵀ = level • 1 - form := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hsymm]
  have hshiftHermitian := isHermitian_of_transpose_eq hsymmShift
  refine hshiftHermitian.posSemidef_iff_eigenvalues_nonneg.mpr fun eigenIndex => ?_
  show (0 : ℝ) ≤ hshiftHermitian.eigenvalues eigenIndex
  have hroot : (Matrix.scalar (Fin 3) (hshiftHermitian.eigenvalues eigenIndex)
      - (level • 1 - form)).det = 0 := by
    rw [det_scalar_sub_eq_prod_eigenvalues hshiftHermitian,
      Finset.prod_eq_zero (Finset.mem_univ eigenIndex) (sub_self _)]
  have hshift : Matrix.scalar (Fin 3) (hshiftHermitian.eigenvalues eigenIndex)
      - (level • 1 - form)
      = -(Matrix.scalar (Fin 3) (level - hshiftHermitian.eigenvalues eigenIndex) - form) := by
    ext rowIndex colIndex
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.neg_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hshift, Matrix.det_neg, det_scalar_sub_eq_prod_eigenvalues hhermitian, mul_eq_zero]
    at hroot
  rcases hroot with hsign | hroot
  · exfalso
    have : ((-1 : ℝ) ^ Fintype.card (Fin 3)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact this hsign
  obtain ⟨other, -, hzero⟩ := Finset.prod_eq_zero_iff.mp hroot
  have hother : hhermitian.eigenvalues other ≤ level := hle other
  linarith [sub_eq_zero.mp hzero]

/-! ## 2. The scalar cores of the two sharp gates -/

/-- **The T4 core.**  If one eigenvalue lies below `1/6` and another above `5/6`, the
second invariant of the half-shifted spectrum lies strictly below `-1/12`.  The variables
are the three eigenvalues in `[0, 1]`. -/
theorem shifted_secondInvariant_lt_of_extremes {x y z : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 6)
    (hy : 5 / 6 < y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (x * y + x * z + y * z) - (x + y + z) + 3 / 4 < -1 / 12 := by
  rcases le_or_gt 1 (x + y) with hsum | hsum
  · nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hsum),
      mul_nonneg hx0 (sub_nonneg.mpr hy1)]
  · nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hsum.le), mul_nonneg hx0 (sub_nonneg.mpr hy1)]

/-- **The T3 core, the trace half.**  With one eigenvalue below `1/6` and one above `5/6`
the half-shifted trace has modulus at most `2/3`. -/
theorem abs_shifted_trace_le_of_extremes {x y z : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 6)
    (hy : 5 / 6 < y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |x + y + z - 3 / 2| ≤ 2 / 3 :=
  abs_le.mpr ⟨by linarith [hx0, hy, hz0], by linarith [hx, hy1, hz1]⟩

/-- **The T3 core, the curve half.**  With one eigenvalue in `[0, 1/6)` and one above `5/6`
the second invariant of the half-shifted spectrum lies below the sharp curve
`(((|T| - 1/3) ⊔ 0)^2 - 4/9)/4` in the half-shifted trace `T`.  The curve half needs no
upper bound on the second eigenvalue and no bound at all on the third one. -/
theorem shifted_secondInvariant_le_curve_of_extremes {x y z : ℝ} (hx0 : 0 ≤ x)
    (hx : x < 1 / 6) (hy : 5 / 6 < y) :
    (x * y + x * z + y * z) - (x + y + z) + 3 / 4
      ≤ ((max (|x + y + z - 3 / 2| - 1 / 3) 0) ^ 2 - 4 / 9) / 4 := by
  set traceHalf : ℝ := x + y + z - 3 / 2 with htraceHalf
  have habsUpper : traceHalf ≤ |traceHalf| := le_abs_self _
  have habsLower : -|traceHalf| ≤ traceHalf := neg_abs_le _
  rcases le_or_gt 1 (x + y) with hsum | hsum
  · -- the gap `u = y - 1/2 - (1/2 - x) = x + y - 1` is nonnegative
    have hproduct : 0 ≤ (1 / 6 - x) * (y - 1 / 6) :=
      mul_nonneg (by linarith) (by linarith)
    rcases le_or_gt |traceHalf| (1 / 3) with hsmall | hlarge
    · rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hsum) (sub_nonneg.mpr hsmall),
        sq_nonneg (x + y - 1), hproduct, hx0]
    · rw [max_eq_left (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hsum) (sub_nonneg.mpr habsUpper),
        sq_nonneg (x + y - 1 - (|traceHalf| - 1 / 3) / 2), hproduct, hx0]
  · -- the gap is negative, so `v = 1 - x - y` is positive
    have hproduct : 0 ≤ (y - 5 / 6) * (5 / 6 - x) :=
      mul_nonneg (by linarith) (by linarith)
    rcases le_or_gt |traceHalf| (1 / 3) with hsmall | hlarge
    · rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hsum.le) (sub_nonneg.mpr hsmall),
        sq_nonneg (1 - x - y), hproduct, hx0]
    · rw [max_eq_left (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hsum.le) (neg_le_iff_add_nonneg.mp habsLower),
        sq_nonneg (1 - x - y - (|traceHalf| - 1 / 3) / 2), hproduct, hx0]

/-! ## 3. Shifts of the second invariant, as ring identities -/

/-- The second invariant of a downward scalar shift. -/
theorem secondInvariantOfThree_sub_smul_one (form : Matrix (Fin 3) (Fin 3) ℝ) (level : ℝ) :
    secondInvariantOfThree (form - level • 1)
      = secondInvariantOfThree form - 2 * level * Matrix.trace form + 3 * level ^ 2 := by
  simp [secondInvariantOfThree, Matrix.trace_fin_three]
  ring

/-- The second invariant of a reflected scalar shift. -/
theorem secondInvariantOfThree_smul_one_sub (form : Matrix (Fin 3) (Fin 3) ℝ) (level : ℝ) :
    secondInvariantOfThree (level • 1 - form)
      = secondInvariantOfThree form - 2 * level * Matrix.trace form + 3 * level ^ 2 := by
  simp [secondInvariantOfThree, Matrix.trace_fin_three]
  ring

/-- The half-shifted second invariant plus one quarter is the sum of the two box
determinants.  A ring identity of every `3 x 3` block, and the bracket at the shift `1/2`
in disguise. -/
theorem secondInvariantOfThree_half_shift_add_quarter (form : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvariantOfThree (form - (1 / 2 : ℝ) • 1) + 1 / 4 = form.det + (1 - form).det := by
  have hone := det_scalar_sub_eq_characteristicCubic form 1
  rw [map_one] at hone
  rw [secondInvariantOfThree_sub_smul_one, hone]
  ring

/-- **The box bound.**  Inside the box `0 <= M <= 1` the half-shifted second invariant is at
least `-1/4`, because both box determinants are nonnegative. -/
theorem neg_quarter_le_secondInvariant_half_shift {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef) :
    -1 / 4 ≤ secondInvariantOfThree (form - (1 / 2 : ℝ) • 1) := by
  have hidentity := secondInvariantOfThree_half_shift_add_quarter form
  have hdet := hpsd.det_nonneg
  have hdetBox := hbox.det_nonneg
  linarith

/-! ## 4. The two sharp sign-free split gates -/

/-- **T4, THE SHARP ONE-VARIABLE SPLIT GATE.**  Inside the box `0 <= M <= 1`, a half-shifted
second invariant of at least `-1/12` forces `M >= 1/6` or `M <= 5/6`.  The constant is
sharp: the complementary spectra `(1/6, 1, 1)` and `(0, 0, 5/6)` give exactly `-1/12`, and
uniform split-tie type C attains them. -/
theorem posSemidef_sixth_or_fiveSixths_of_secondInvariant {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef)
    (hgate : -1 / 12 ≤ secondInvariantOfThree (form - (1 / 2 : ℝ) • 1)) :
    (form - (1 / 6 : ℝ) • 1).PosSemidef ∨ ((5 / 6 : ℝ) • 1 - form).PosSemidef := by
  have hhermitian := isHermitian_of_transpose_eq hsymm
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hlowSide, hhighSide⟩ := hnot
  have hlow : ∃ index, hhermitian.eigenvalues index < 1 / 6 := by
    by_contra hall
    push Not at hall
    exact hlowSide (posSemidef_sub_smul_one_of_le_eigenvalues hsymm hall)
  have hhigh : ∃ index, 5 / 6 < hhermitian.eigenvalues index := by
    by_contra hall
    push Not at hall
    exact hhighSide (posSemidef_smul_one_sub_of_eigenvalues_le hsymm hall)
  obtain ⟨lowIndex, hlowIndex⟩ := hlow
  obtain ⟨highIndex, hhighIndex⟩ := hhigh
  have hnonneg : ∀ index, 0 ≤ hhermitian.eigenvalues index := fun index =>
    hhermitian.posSemidef_iff_eigenvalues_nonneg.mp hpsd index
  have hleOne : ∀ index, hhermitian.eigenvalues index ≤ 1 := fun index =>
    eigenvalues_le_one_of_posSemidef_one_sub hhermitian hbox index
  have hsecond : secondInvariantOfThree (form - (1 / 2 : ℝ) • 1)
      = (hhermitian.eigenvalues 0 * hhermitian.eigenvalues 1
          + hhermitian.eigenvalues 0 * hhermitian.eigenvalues 2
          + hhermitian.eigenvalues 1 * hhermitian.eigenvalues 2)
        - (hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2)
        + 3 / 4 := by
    rw [secondInvariantOfThree_sub_smul_one, secondInvariantOfThree_eq_eigenvalues hhermitian,
      trace_eq_sum_eigenvalues_three hhermitian]
    ring
  have hkey : (hhermitian.eigenvalues 0 * hhermitian.eigenvalues 1
          + hhermitian.eigenvalues 0 * hhermitian.eigenvalues 2
          + hhermitian.eigenvalues 1 * hhermitian.eigenvalues 2)
        - (hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2)
        + 3 / 4 < -1 / 12 := by
    fin_cases lowIndex <;> fin_cases highIndex <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hlowIndex hhighIndex
    · linarith
    · nlinarith [shifted_secondInvariant_lt_of_extremes (hnonneg 0) hlowIndex hhighIndex
        (hleOne 1) (hnonneg 2) (hleOne 2)]
    · nlinarith [shifted_secondInvariant_lt_of_extremes (hnonneg 0) hlowIndex hhighIndex
        (hleOne 2) (hnonneg 1) (hleOne 1)]
    · nlinarith [shifted_secondInvariant_lt_of_extremes (hnonneg 1) hlowIndex hhighIndex
        (hleOne 0) (hnonneg 2) (hleOne 2)]
    · linarith
    · nlinarith [shifted_secondInvariant_lt_of_extremes (hnonneg 1) hlowIndex hhighIndex
        (hleOne 2) (hnonneg 0) (hleOne 0)]
    · nlinarith [shifted_secondInvariant_lt_of_extremes (hnonneg 2) hlowIndex hhighIndex
        (hleOne 0) (hnonneg 1) (hleOne 1)]
    · nlinarith [shifted_secondInvariant_lt_of_extremes (hnonneg 2) hlowIndex hhighIndex
        (hleOne 1) (hnonneg 0) (hleOne 0)]
    · linarith
  linarith

/-- **T3, THE SHARP TWO-VARIABLE SPLIT GATE.**  Inside the box, if neither `M >= 1/6` nor
`M <= 5/6` holds, then the half-shifted trace `T` has modulus at most `2/3` and the
half-shifted second invariant lies below `(((|T| - 1/3) ⊔ 0)^2 - 4/9)/4`.  Both bounds are
attained in the closure. -/
theorem abs_trace_le_and_secondInvariant_le_of_split_fails {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef)
    (hlowSide : ¬ (form - (1 / 6 : ℝ) • 1).PosSemidef)
    (hhighSide : ¬ ((5 / 6 : ℝ) • 1 - form).PosSemidef) :
    |Matrix.trace (form - (1 / 2 : ℝ) • 1)| ≤ 2 / 3
      ∧ secondInvariantOfThree (form - (1 / 2 : ℝ) • 1)
        ≤ ((max (|Matrix.trace (form - (1 / 2 : ℝ) • 1)| - 1 / 3) 0) ^ 2 - 4 / 9) / 4 := by
  have hhermitian := isHermitian_of_transpose_eq hsymm
  have hlow : ∃ index, hhermitian.eigenvalues index < 1 / 6 := by
    by_contra hall
    push Not at hall
    exact hlowSide (posSemidef_sub_smul_one_of_le_eigenvalues hsymm hall)
  have hhigh : ∃ index, 5 / 6 < hhermitian.eigenvalues index := by
    by_contra hall
    push Not at hall
    exact hhighSide (posSemidef_smul_one_sub_of_eigenvalues_le hsymm hall)
  obtain ⟨lowIndex, hlowIndex⟩ := hlow
  obtain ⟨highIndex, hhighIndex⟩ := hhigh
  have hnonneg : ∀ index, 0 ≤ hhermitian.eigenvalues index := fun index =>
    hhermitian.posSemidef_iff_eigenvalues_nonneg.mp hpsd index
  have hleOne : ∀ index, hhermitian.eigenvalues index ≤ 1 := fun index =>
    eigenvalues_le_one_of_posSemidef_one_sub hhermitian hbox index
  have htrace : Matrix.trace (form - (1 / 2 : ℝ) • 1)
      = hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2
        - 3 / 2 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      trace_eq_sum_eigenvalues_three hhermitian, smul_eq_mul]
    ring
  have hsecond : secondInvariantOfThree (form - (1 / 2 : ℝ) • 1)
      = (hhermitian.eigenvalues 0 * hhermitian.eigenvalues 1
          + hhermitian.eigenvalues 0 * hhermitian.eigenvalues 2
          + hhermitian.eigenvalues 1 * hhermitian.eigenvalues 2)
        - (hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2)
        + 3 / 4 := by
    rw [secondInvariantOfThree_sub_smul_one, secondInvariantOfThree_eq_eigenvalues hhermitian,
      trace_eq_sum_eigenvalues_three hhermitian]
    ring
  rw [htrace, hsecond]
  fin_cases lowIndex <;> fin_cases highIndex <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at hlowIndex hhighIndex
  · exact absurd (lt_trans hhighIndex hlowIndex) (by norm_num)
  · exact ⟨abs_shifted_trace_le_of_extremes (hnonneg 0) hlowIndex hhighIndex (hleOne 1)
        (hnonneg 2) (hleOne 2),
      shifted_secondInvariant_le_curve_of_extremes (hnonneg 0) hlowIndex hhighIndex⟩
  · have hpair := shifted_secondInvariant_le_curve_of_extremes (z := hhermitian.eigenvalues 1)
      (hnonneg 0) hlowIndex hhighIndex
    have habs := abs_shifted_trace_le_of_extremes (hnonneg 0) hlowIndex hhighIndex (hleOne 2)
      (hnonneg 1) (hleOne 1)
    rw [show hhermitian.eigenvalues 0 + hhermitian.eigenvalues 2 + hhermitian.eigenvalues 1
        = hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2 by ring]
      at hpair habs
    exact ⟨habs, by linarith⟩
  · have hpair := shifted_secondInvariant_le_curve_of_extremes (z := hhermitian.eigenvalues 2)
      (hnonneg 1) hlowIndex hhighIndex
    have habs := abs_shifted_trace_le_of_extremes (hnonneg 1) hlowIndex hhighIndex (hleOne 0)
      (hnonneg 2) (hleOne 2)
    rw [show hhermitian.eigenvalues 1 + hhermitian.eigenvalues 0 + hhermitian.eigenvalues 2
        = hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2 by ring]
      at hpair habs
    exact ⟨habs, by linarith⟩
  · exact absurd (lt_trans hhighIndex hlowIndex) (by norm_num)
  · have hpair := shifted_secondInvariant_le_curve_of_extremes (z := hhermitian.eigenvalues 0)
      (hnonneg 1) hlowIndex hhighIndex
    have habs := abs_shifted_trace_le_of_extremes (hnonneg 1) hlowIndex hhighIndex (hleOne 2)
      (hnonneg 0) (hleOne 0)
    rw [show hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2 + hhermitian.eigenvalues 0
        = hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2 by ring]
      at hpair habs
    exact ⟨habs, by linarith⟩
  · have hpair := shifted_secondInvariant_le_curve_of_extremes (z := hhermitian.eigenvalues 1)
      (hnonneg 2) hlowIndex hhighIndex
    have habs := abs_shifted_trace_le_of_extremes (hnonneg 2) hlowIndex hhighIndex (hleOne 0)
      (hnonneg 1) (hleOne 1)
    rw [show hhermitian.eigenvalues 2 + hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1
        = hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2 by ring]
      at hpair habs
    exact ⟨habs, by linarith⟩
  · have hpair := shifted_secondInvariant_le_curve_of_extremes (z := hhermitian.eigenvalues 0)
      (hnonneg 2) hlowIndex hhighIndex
    have habs := abs_shifted_trace_le_of_extremes (hnonneg 2) hlowIndex hhighIndex (hleOne 1)
      (hnonneg 0) (hleOne 0)
    rw [show hhermitian.eigenvalues 2 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 0
        = hhermitian.eigenvalues 0 + hhermitian.eigenvalues 1 + hhermitian.eigenvalues 2 by ring]
      at hpair habs
    exact ⟨habs, by linarith⟩
  · exact absurd (lt_trans hhighIndex hlowIndex) (by norm_num)

/-! ## 5. The off-cell window: the bridge, two named quantities, four determinants -/

/-- **The bridge.**  The determinant clause of the weighted triple criterion
(`Gtz.slackDeterminantThree`) and the scalar third minor of the triple determinant cells
(`Gtz.tripleDetForm`) are the same polynomial in three surpluses and three pairings. -/
theorem slackDeterminantThree_eq_tripleDetForm (slackFirst slackSecond slackThird
    edgeFirst edgeSecond edgeThird : ℝ) :
    slackDeterminantThree slackFirst slackSecond slackThird edgeFirst edgeSecond edgeThird
      = tripleDetForm slackFirst slackSecond slackThird edgeFirst edgeSecond edgeThird := by
  rw [slackDeterminantThree, tripleDetForm]
  ring

/-- **The signed part of the window**, `x = tr N / 9 + det N`, of a half-shifted block `N`.
The two determinants at the shifts `1/3` and `-1/3` are `x - w` and `-x - w`. -/
noncomputable def windowSignedPart (shifted : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Matrix.trace shifted / 9 + shifted.det

/-- **The half width of the window**, `w = -(1 + 9 e_2(N)) / 27`, of a half-shifted block
`N`.  The one-variable split succeeds exactly when `|x|` reaches `w`. -/
noncomputable def windowHalfWidth (shifted : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(1 + 9 * secondInvariantOfThree shifted) / 27

/-- The scalar shift by `-1/3` is the negative of the shift by `+1/3`. -/
theorem scalar_neg_third_sub_eq_neg_add_third (shifted : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.scalar (Fin 3) (-1 / 3 : ℝ) - shifted = -(shifted + (1 / 3 : ℝ) • 1) := by
  ext rowIndex colIndex
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The determinant at the shift `+1/3`** is `x - w`.  For `N = M - 1/2` this is the
determinant of `M - 1/6`. -/
theorem det_add_third_smul_one (shifted : Matrix (Fin 3) (Fin 3) ℝ) :
    (shifted + (1 / 3 : ℝ) • 1).det = windowSignedPart shifted - windowHalfWidth shifted := by
  have hcubic := det_scalar_sub_eq_characteristicCubic shifted (-1 / 3)
  rw [scalar_neg_third_sub_eq_neg_add_third, Matrix.det_neg, Fintype.card_fin] at hcubic
  rw [windowSignedPart, windowHalfWidth]
  linear_combination (-1 : ℝ) * hcubic

/-- **The determinant at the shift `-1/3`** is `-x - w`.  For `N = M - 1/2` this is the
determinant of `5/6 - M`. -/
theorem det_third_smul_one_sub (shifted : Matrix (Fin 3) (Fin 3) ℝ) :
    ((1 / 3 : ℝ) • 1 - shifted).det = -windowSignedPart shifted - windowHalfWidth shifted := by
  have hcubic := det_scalar_sub_eq_characteristicCubic shifted (1 / 3)
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hcubic
  rw [hcubic, windowSignedPart, windowHalfWidth]
  ring

/-- The scalar shift by `-1/2` is the negative of the shift by `+1/2`. -/
theorem scalar_neg_half_sub_eq_neg_add_half (shifted : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.scalar (Fin 3) (-1 / 2 : ℝ) - shifted = -(shifted + (1 / 2 : ℝ) • 1) := by
  ext rowIndex colIndex
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The determinant at the shift `+1/2`** in bracket form: the odd part
`det N + tr N / 4` plus the even part `(1 + 4 e_2(N)) / 8`. -/
theorem det_add_half_smul_one (shifted : Matrix (Fin 3) (Fin 3) ℝ) :
    (shifted + (1 / 2 : ℝ) • 1).det
      = (shifted.det + Matrix.trace shifted / 4)
        + (1 + 4 * secondInvariantOfThree shifted) / 8 := by
  have hcubic := det_scalar_sub_eq_characteristicCubic shifted (-1 / 2)
  rw [scalar_neg_half_sub_eq_neg_add_half, Matrix.det_neg, Fintype.card_fin] at hcubic
  linear_combination (-1 : ℝ) * hcubic

/-- **The determinant at the shift `-1/2`** in bracket form: the even part minus the odd
part. -/
theorem det_half_smul_one_sub (shifted : Matrix (Fin 3) (Fin 3) ℝ) :
    ((1 / 2 : ℝ) • 1 - shifted).det
      = -(shifted.det + Matrix.trace shifted / 4)
        + (1 + 4 * secondInvariantOfThree shifted) / 8 := by
  have hcubic := det_scalar_sub_eq_characteristicCubic shifted (1 / 2)
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hcubic
  rw [hcubic]
  ring

/-- The half shift, undone. -/
theorem half_shift_add_half_smul_one (form : Matrix (Fin 3) (Fin 3) ℝ) :
    form - (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • 1 = form :=
  sub_add_cancel form _

/-- The half shift, reflected. -/
theorem half_smul_one_sub_half_shift (form : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (form - (1 / 2 : ℝ) • 1) = 1 - form := by
  ext rowIndex colIndex
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The bracket.**  Inside the box `0 <= M <= 1` the odd part of the half-shifted block
`N = M - 1/2` is bounded by its even part: `|det N + tr N / 4| <= (1 + 4 e_2(N)) / 8`.
Both box determinants are nonnegative, and they are the even part plus and minus the odd
part. -/
theorem abs_det_add_quarter_trace_le_of_box {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef) :
    |(form - (1 / 2 : ℝ) • 1).det + Matrix.trace (form - (1 / 2 : ℝ) • 1) / 4|
      ≤ (1 + 4 * secondInvariantOfThree (form - (1 / 2 : ℝ) • 1)) / 8 := by
  have hplus := det_add_half_smul_one (form - (1 / 2 : ℝ) • 1)
  have hminus := det_half_smul_one_sub (form - (1 / 2 : ℝ) • 1)
  rw [half_shift_add_half_smul_one] at hplus
  rw [half_smul_one_sub_half_shift] at hminus
  have hdet := hpsd.det_nonneg
  have hdetBox := hbox.det_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The off-cell cap, in invariant form.**  Inside the box, with `N = M - 1/2`,
`x = windowSignedPart N` and `T = tr N`,

    `-4 e_2(N) + 8 |x| <= 1 + (10/9) |T|` .

In the dictionary of the U6 route this reads `sigma_eff + 2 q_eff <= 1 + (10/9)|T|` with
`sigma_eff = -4 e_2(N)`, `q_eff = 4 |x|` and `G = 12 x`.  The proof is the bracket plus the
triangle inequality `|x| <= |det N + T/4| + (5/36) |T|`. -/
theorem neg_four_secondInvariant_add_eight_abs_windowSignedPart_le_of_box
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef) :
    -4 * secondInvariantOfThree (form - (1 / 2 : ℝ) • 1)
        + 8 * |windowSignedPart (form - (1 / 2 : ℝ) • 1)|
      ≤ 1 + 10 / 9 * |Matrix.trace (form - (1 / 2 : ℝ) • 1)| := by
  have hbracket := abs_det_add_quarter_trace_le_of_box hpsd hbox
  set shifted := form - (1 / 2 : ℝ) • 1 with hshifted
  have hsplit : windowSignedPart shifted
      = (shifted.det + Matrix.trace shifted / 4) + (-5 / 36 : ℝ) * Matrix.trace shifted := by
    rw [windowSignedPart]
    ring
  have htriangle : |windowSignedPart shifted|
      ≤ |shifted.det + Matrix.trace shifted / 4| + |(-5 / 36 : ℝ) * Matrix.trace shifted| := by
    rw [hsplit]
    exact abs_add_le _ _
  rw [abs_mul, abs_of_neg (by norm_num : (-5 / 36 : ℝ) < 0)] at htriangle
  linarith

/-! ## 6. The semidefinite hinge at `|tr N| <= 1/8` -/

/-- The low split block is the half-shifted block moved up by one third. -/
theorem sub_sixth_smul_one_eq_half_shift_add_third (form : Matrix (Fin 3) (Fin 3) ℝ) :
    form - (1 / 6 : ℝ) • 1 = form - (1 / 2 : ℝ) • 1 + (1 / 3 : ℝ) • 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- The high split block is one third minus the half-shifted block. -/
theorem fiveSixths_smul_one_sub_eq_third_sub_half_shift (form : Matrix (Fin 3) (Fin 3) ℝ) :
    (5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form
      = (1 / 3 : ℝ) • 1 - (form - (1 / 2 : ℝ) • 1) := by
  ext rowIndex colIndex
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The trace of the low split block is the half-shifted trace plus one. -/
theorem trace_sub_sixth_smul_one (form : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (form - (1 / 6 : ℝ) • 1) = Matrix.trace (form - (1 / 2 : ℝ) • 1) + 1 := by
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  ring

/-- The trace of the high split block is one minus the half-shifted trace. -/
theorem trace_fiveSixths_smul_one_sub (form : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form)
      = 1 - Matrix.trace (form - (1 / 2 : ℝ) • 1) := by
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  ring

/-- **The hinge, low side.**  Inside the box, a half-shifted trace of modulus at most `1/8`
makes the trace and the second invariant of `M - 1/6` nonnegative.  The constant is where
the box bound `e_2(N) >= -1/4` and the trace bound meet: `-1/4 - 1/12 + 1/3 = 0`. -/
theorem trace_nonneg_and_secondInvariant_nonneg_sub_sixth_of_hinge
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef)
    (hhinge : |Matrix.trace (form - (1 / 2 : ℝ) • 1)| ≤ 1 / 8) :
    0 ≤ Matrix.trace (form - (1 / 6 : ℝ) • 1)
      ∧ 0 ≤ secondInvariantOfThree (form - (1 / 6 : ℝ) • 1) := by
  have hboxBound := neg_quarter_le_secondInvariant_half_shift hpsd hbox
  obtain ⟨hlower, hupper⟩ := abs_le.mp hhinge
  refine ⟨?_, ?_⟩
  · rw [trace_sub_sixth_smul_one]
    linarith
  · rw [sub_sixth_smul_one_eq_half_shift_add_third, secondInvariantOfThree_add_smul_one]
    nlinarith

/-- **The hinge, high side.**  The mirror statement for `5/6 - M`. -/
theorem trace_nonneg_and_secondInvariant_nonneg_fiveSixths_sub_of_hinge
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef)
    (hhinge : |Matrix.trace (form - (1 / 2 : ℝ) • 1)| ≤ 1 / 8) :
    0 ≤ Matrix.trace ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form)
      ∧ 0 ≤ secondInvariantOfThree ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form) := by
  have hboxBound := neg_quarter_le_secondInvariant_half_shift hpsd hbox
  obtain ⟨hlower, hupper⟩ := abs_le.mp hhinge
  refine ⟨?_, ?_⟩
  · rw [trace_fiveSixths_smul_one_sub]
    linarith
  · rw [fiveSixths_smul_one_sub_eq_third_sub_half_shift, secondInvariantOfThree_smul_one_sub]
    nlinarith

/-- The low split block is symmetric when the block is. -/
theorem transpose_sub_sixth_smul_one {form : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : formᵀ = form) :
    (form - (1 / 6 : ℝ) • 1)ᵀ = form - (1 / 6 : ℝ) • 1 := by
  rw [Matrix.transpose_sub, hsymm, Matrix.transpose_smul, Matrix.transpose_one]

/-- The high split block is symmetric when the block is. -/
theorem transpose_fiveSixths_smul_one_sub {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) :
    ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form)ᵀ = (5 / 6 : ℝ) • 1 - form := by
  rw [Matrix.transpose_sub, hsymm, Matrix.transpose_smul, Matrix.transpose_one]

/-- **The hinge closes the low side on its determinant.**  Under `|tr N| <= 1/8` inside the
box, `M - 1/6` is positive semidefinite exactly when its determinant is nonnegative.  The
forward arrow is `Matrix.PosSemidef.det_nonneg`.  The backward arrow is the rank-three
elementary symmetric criterion `Gtz.posSemidef_three_of_elementarySymmetric`. -/
theorem posSemidef_sub_sixth_iff_det_nonneg_of_hinge {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef)
    (hhinge : |Matrix.trace (form - (1 / 2 : ℝ) • 1)| ≤ 1 / 8) :
    (form - (1 / 6 : ℝ) • 1).PosSemidef ↔ 0 ≤ (form - (1 / 6 : ℝ) • 1).det := by
  refine ⟨fun hsplit => hsplit.det_nonneg, fun hdet => ?_⟩
  obtain ⟨hfirst, hsecond⟩ :=
    trace_nonneg_and_secondInvariant_nonneg_sub_sixth_of_hinge hpsd hbox hhinge
  rw [Matrix.trace_fin_three] at hfirst
  rw [secondInvariantOfThree] at hsecond
  exact posSemidef_three_of_elementarySymmetric (transpose_sub_sixth_smul_one hsymm) hfirst
    hsecond hdet

/-- **The hinge closes the high side on its determinant.**  The mirror statement for
`5/6 - M`. -/
theorem posSemidef_fiveSixths_sub_iff_det_nonneg_of_hinge {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef)
    (hhinge : |Matrix.trace (form - (1 / 2 : ℝ) • 1)| ≤ 1 / 8) :
    ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form).PosSemidef
      ↔ 0 ≤ ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form).det := by
  refine ⟨fun hsplit => hsplit.det_nonneg, fun hdet => ?_⟩
  obtain ⟨hfirst, hsecond⟩ :=
    trace_nonneg_and_secondInvariant_nonneg_fiveSixths_sub_of_hinge hpsd hbox hhinge
  rw [Matrix.trace_fin_three] at hfirst
  rw [secondInvariantOfThree] at hsecond
  exact posSemidef_three_of_elementarySymmetric (transpose_fiveSixths_smul_one_sub hsymm) hfirst
    hsecond hdet

/-- **The split decision is one scalar inequality.**  Under the hinge inside the box, the
one-variable split `M >= 1/6` or `M <= 5/6` holds exactly when the half width of the window
is at most the modulus of its signed part: `w <= |x|`. -/
theorem split_iff_windowHalfWidth_le_abs_windowSignedPart {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) (hpsd : form.PosSemidef) (hbox : (1 - form).PosSemidef)
    (hhinge : |Matrix.trace (form - (1 / 2 : ℝ) • 1)| ≤ 1 / 8) :
    ((form - (1 / 6 : ℝ) • 1).PosSemidef
        ∨ ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form).PosSemidef)
      ↔ windowHalfWidth (form - (1 / 2 : ℝ) • 1)
          ≤ |windowSignedPart (form - (1 / 2 : ℝ) • 1)| := by
  rw [posSemidef_sub_sixth_iff_det_nonneg_of_hinge hsymm hpsd hbox hhinge,
    posSemidef_fiveSixths_sub_iff_det_nonneg_of_hinge hsymm hpsd hbox hhinge,
    sub_sixth_smul_one_eq_half_shift_add_third, fiveSixths_smul_one_sub_eq_third_sub_half_shift,
    det_add_third_smul_one, det_third_smul_one_sub, abs_eq_max_neg, le_max_iff]
  constructor
  · rintro (hlow | hhigh)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (hlow | hhigh)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-! ## 7. The heavy branch with a general cap -/

/-- The cap `3 r^2 + 2 r^3 <= 1 + ε` forces `r <= 1/2 + ε/4`.  The identity
`3 r^2 + 2 r^3 - 1 = (2r - 1)(r + 1)^2` and `(r + 1)^2 >= 9/4` past `r = 1/2` give
`2r - 1 <= 4ε/9`.  The tree's `Gtz.root_le_half_of_capBound` is the case `ε = 0`. -/
theorem root_le_half_add_quarter_of_capBound {rootBound excess : ℝ} (hexcessNonneg : 0 ≤ excess)
    (hcap : 3 * rootBound ^ 2 + 2 * rootBound ^ 3 ≤ 1 + excess) :
    rootBound ≤ 1 / 2 + excess / 4 := by
  rcases le_or_gt rootBound (1 / 2) with hsmall | hlarge
  · linarith
  · have hshift : (0 : ℝ) ≤ (rootBound + 1) ^ 2 - 9 / 4 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ rootBound - 1 / 2)
        (by linarith : (0 : ℝ) ≤ rootBound + 5 / 2)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * rootBound - 1) hshift]

/-- **The heavy-branch bound with a general cap `C >= 1`.**  Copy of
`Gtz.sub_le_max_of_heavyBounds` (EqualShareSixThreeMargin) with the cap `1` replaced by
`cap` in the second branch.  The first branch and the endpoint argument never see the cap.
The endpoint at `q = r^2 - 2 r^4` needs `1 <= cap` to sit below the second branch. -/
theorem sub_le_max_of_heavyBounds_cap {rootBound edgeSum productRoot cap : ℝ}
    (hrootNonneg : 0 ≤ rootBound) (hproductRootNonneg : 0 ≤ productRoot)
    (hcube : rootBound ^ 3 ≤ productRoot)
    (hfloor : rootBound ^ 4 * (edgeSum - 2 * rootBound ^ 2) ≤ productRoot ^ 2)
    (hcapOne : 1 ≤ cap) (hcap : edgeSum + 2 * productRoot ≤ cap) :
    edgeSum - 3 * productRoot
      ≤ max (3 * rootBound ^ 2 - 3 * rootBound ^ 3)
          (cap - 5 * rootBound ^ 2 + 10 * rootBound ^ 4) := by
  set upperValue : ℝ := max (3 * rootBound ^ 2 - 3 * rootBound ^ 3)
    (cap - 5 * rootBound ^ 2 + 10 * rootBound ^ 4) with hupperDef
  have hleftBranch : 3 * rootBound ^ 2 - 3 * rootBound ^ 3 ≤ upperValue := le_max_left _ _
  have hrightBranch : cap - 5 * rootBound ^ 2 + 10 * rootBound ^ 4 ≤ upperValue :=
    le_max_right _ _
  rcases le_or_gt productRoot (rootBound ^ 2 - 2 * rootBound ^ 4) with hsmall | hlarge
  · rcases eq_or_lt_of_le hrootNonneg with hzero | hpositive
    · rw [← hzero] at hrightBranch
      norm_num at hrightBranch
      linarith
    · have hfourth : (0 : ℝ) < rootBound ^ 4 := by positivity
      have hendpoints := quadratic_nonpos_of_endpoints_nonpos (leadCoeff := 1)
        (linearCoeff := -(3 * rootBound ^ 4))
        (constCoeff := 2 * rootBound ^ 6 - rootBound ^ 4 * upperValue)
        (lower := rootBound ^ 3) (upper := rootBound ^ 2 - 2 * rootBound ^ 4)
        (point := productRoot) (by norm_num)
        (by nlinarith [mul_nonneg hfourth.le (sub_nonneg.mpr hleftBranch)])
        (by nlinarith [mul_nonneg hfourth.le (sub_nonneg.mpr hrightBranch),
          mul_nonneg hfourth.le (sub_nonneg.mpr hcapOne)])
        hcube hsmall
      have hscaled : rootBound ^ 4 * (edgeSum - 3 * productRoot - upperValue)
          ≤ rootBound ^ 4 * 0 := by nlinarith [hendpoints, hfloor]
      linarith [le_of_mul_le_mul_left hscaled hfourth]
  · nlinarith [hrightBranch, hlarge, hcap]

/-- The heavy-branch bound with a general cap, at a triangle of weights.  Copy of
`Gtz.signFreeTripleResidual_le_max_of_heavyTriangle` with the cap `1` replaced by `cap`. -/
theorem signFreeTripleResidual_le_max_of_heavyTriangle_cap {rootBound firstWeight secondWeight
    thirdWeight cap : ℝ} (hrootNonneg : 0 ≤ rootBound) (hfirst : rootBound ^ 2 ≤ firstWeight)
    (hsecond : rootBound ^ 2 ≤ secondWeight) (hthird : rootBound ^ 2 ≤ thirdWeight)
    (hcapOne : 1 ≤ cap)
    (hcap : firstWeight + secondWeight + thirdWeight
      + 2 * Real.sqrt (firstWeight * secondWeight * thirdWeight) ≤ cap) :
    signFreeTripleResidual firstWeight secondWeight thirdWeight
      ≤ max (3 * rootBound ^ 2 - 3 * rootBound ^ 3)
          (cap - 5 * rootBound ^ 2 + 10 * rootBound ^ 4) := by
  have hsquareNonneg : (0 : ℝ) ≤ rootBound ^ 2 := sq_nonneg rootBound
  have hproductNonneg : (0 : ℝ) ≤ firstWeight * secondWeight * thirdWeight :=
    mul_nonneg (mul_nonneg (le_trans hsquareNonneg hfirst) (le_trans hsquareNonneg hsecond))
      (le_trans hsquareNonneg hthird)
  have hrootSquare : Real.sqrt (firstWeight * secondWeight * thirdWeight) ^ 2
      = firstWeight * secondWeight * thirdWeight := Real.sq_sqrt hproductNonneg
  have hfloor := rootProductFloor_le_edgeProduct_of_sq_le hfirst hsecond hthird
  rw [← hrootSquare] at hfloor
  exact sub_le_max_of_heavyBounds_cap hrootNonneg (Real.sqrt_nonneg _)
    (pow_three_le_sqrt_edgeProduct hrootNonneg hfirst hsecond hthird) hfloor hcapOne hcap

/-- **The perturbed heavy seam.**  Above the crossing `r^2 = 1/5`, with the root capped at
`1/2 + ε/4` and `ε <= 1/20`, the heavy branch delivers `2/5 + ε`.  The second branch is
`10 (r^2 - 1/5)(r^2 - 3/10) <= 0`, and `r^2 <= (1/2 + 1/80)^2 < 3/10` keeps it inside.  The
tree's `Gtz.heavyBranch_le_two_fifths` is the case `ε = 0`. -/
theorem heavyBranch_le_two_fifths_add {rootBound excess : ℝ} (hrootNonneg : 0 ≤ rootBound)
    (hexcessNonneg : 0 ≤ excess) (hexcessSmall : excess ≤ 1 / 20)
    (hhigh : 1 ≤ 5 * rootBound ^ 2) (hbound : rootBound ≤ 1 / 2 + excess / 4) :
    max (3 * rootBound ^ 2 - 3 * rootBound ^ 3)
        (1 + excess - 5 * rootBound ^ 2 + 10 * rootBound ^ 4) ≤ 2 / 5 + excess := by
  have hexcessSquare : excess ^ 2 ≤ excess / 20 := by
    nlinarith [mul_nonneg hexcessNonneg (sub_nonneg.mpr hexcessSmall)]
  have hsquare : rootBound ^ 2 ≤ (1 / 2 + excess / 4) ^ 2 := by
    have hproduct := mul_le_mul hbound hbound hrootNonneg (by linarith)
    nlinarith [hproduct]
  have hsquareSmall : rootBound ^ 2 ≤ 3 / 10 := by
    nlinarith [hsquare, hexcessNonneg, hexcessSmall, hexcessSquare]
  refine max_le ?_ ?_
  · rcases le_or_gt rootBound (1 / 2) with hhalf | hhalf
    · nlinarith [hrootNonneg, hhalf, sq_nonneg (2 * rootBound - 1)]
    · nlinarith [mul_nonneg (sq_nonneg rootBound) (by linarith : (0 : ℝ) ≤ rootBound - 1 / 2),
        hsquare, hexcessSquare]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ rootBound ^ 2 - 1 / 5)
      (sub_nonneg.mpr hsquareSmall)]

/-! ## 8. The scalar core of the shell -/

/-- The square root of the product of the three edge weights `4 n^2` is `8 |n01 n02 n12|`. -/
theorem sqrt_edgeProduct_four_sq (n01 n02 n12 : ℝ) :
    Real.sqrt (4 * n01 ^ 2 * (4 * n02 ^ 2) * (4 * n12 ^ 2)) = 8 * |n01 * n02 * n12| := by
  rw [show 4 * n01 ^ 2 * (4 * n02 ^ 2) * (4 * n12 ^ 2) = (8 * (n01 * n02 * n12)) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]

/-- The sign-free residual of the three edge weights `4 n^2`, in the entries. -/
theorem signFreeTripleResidual_four_sq (n01 n02 n12 : ℝ) :
    signFreeTripleResidual (4 * n01 ^ 2) (4 * n02 ^ 2) (4 * n12 ^ 2)
      = 4 * (n01 ^ 2 + n02 ^ 2 + n12 ^ 2) - 24 * |n01 * n02 * n12| := by
  rw [signFreeTripleResidual, sqrt_edgeProduct_four_sq]
  ring

/-- Two numeric powers of a shell radius at most `1/400`. -/
theorem shell_radius_bounds {δ : ℝ} (hδNonneg : 0 ≤ δ) (hδ : δ ≤ 1 / 400) :
    δ ^ 2 ≤ 1 / 160000 ∧ δ ^ 3 ≤ 1 / 64000000 := by
  have hsq : δ ^ 2 ≤ 1 / 160000 := by nlinarith [mul_nonneg (sub_nonneg.mpr hδ) hδNonneg]
  refine ⟨hsq, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hδ) (sq_nonneg δ), hsq]

/-- **The odd-part shift of a block on the shell** is small: with the three diagonal
deviations of modulus at most `δ`, `|T/9 + τ'| <= δ/3 + δ^3 + δ S`, where `T` is the sum of
the deviations, `τ'` the odd part of the determinant without its triple product, and `S` the
sum of the three squared off-diagonal entries. -/
theorem abs_shift_le_of_shell {d0 d1 d2 n01 n02 n12 δ : ℝ}
    (hd0 : |d0| ≤ δ) (hd1 : |d1| ≤ δ) (hd2 : |d2| ≤ δ) :
    |(d0 + d1 + d2) / 9 + (d0 * d1 * d2 - d0 * n12 ^ 2 - d1 * n02 ^ 2 - d2 * n01 ^ 2)|
      ≤ δ / 3 + (δ ^ 3 + δ * (n01 ^ 2 + n02 ^ 2 + n12 ^ 2)) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg d0) hd0
  have htrace : |d0 + d1 + d2| ≤ 3 * δ := by
    have h01 := abs_add_le d0 d1
    have h012 := abs_add_le (d0 + d1) d2
    linarith
  have hcube : |d0 * d1 * d2| ≤ δ ^ 3 := by
    rw [abs_mul, abs_mul]
    calc |d0| * |d1| * |d2| ≤ δ * δ * δ :=
          mul_le_mul (mul_le_mul hd0 hd1 (abs_nonneg _) hδ) hd2 (abs_nonneg _) (mul_nonneg hδ hδ)
      _ = δ ^ 3 := by ring
  have h0 : |d0 * n12 ^ 2| ≤ δ * n12 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg n12)]
    exact mul_le_mul_of_nonneg_right hd0 (sq_nonneg n12)
  have h1 : |d1 * n02 ^ 2| ≤ δ * n02 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg n02)]
    exact mul_le_mul_of_nonneg_right hd1 (sq_nonneg n02)
  have h2 : |d2 * n01 ^ 2| ≤ δ * n01 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg n01)]
    exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg n01)
  have hsplit := abs_add_le ((d0 + d1 + d2) / 9)
    (d0 * d1 * d2 - d0 * n12 ^ 2 - d1 * n02 ^ 2 - d2 * n01 ^ 2)
  have hdiv : |(d0 + d1 + d2) / 9| = |d0 + d1 + d2| / 9 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
  have hodd := abs_sub (d0 * d1 * d2 - d0 * n12 ^ 2 - d1 * n02 ^ 2) (d2 * n01 ^ 2)
  have hodd' := abs_sub (d0 * d1 * d2 - d0 * n12 ^ 2) (d1 * n02 ^ 2)
  have hodd'' := abs_sub (d0 * d1 * d2) (d0 * n12 ^ 2)
  linarith

/-- The sum of the three pairwise products of the diagonal deviations has modulus at most
`3 δ^2`. -/
theorem abs_pairProducts_le_of_shell {d0 d1 d2 δ : ℝ} (hd0 : |d0| ≤ δ) (hd1 : |d1| ≤ δ)
    (hd2 : |d2| ≤ δ) :
    |d0 * d1 + d0 * d2 + d1 * d2| ≤ 3 * δ ^ 2 := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg d0) hd0
  have h01 : |d0 * d1| ≤ δ ^ 2 := by
    rw [abs_mul]
    calc |d0| * |d1| ≤ δ * δ := mul_le_mul hd0 hd1 (abs_nonneg _) hδ
      _ = δ ^ 2 := by ring
  have h02 : |d0 * d2| ≤ δ ^ 2 := by
    rw [abs_mul]
    calc |d0| * |d2| ≤ δ * δ := mul_le_mul hd0 hd2 (abs_nonneg _) hδ
      _ = δ ^ 2 := by ring
  have h12 : |d1 * d2| ≤ δ ^ 2 := by
    rw [abs_mul]
    calc |d1| * |d2| ≤ δ * δ := mul_le_mul hd1 hd2 (abs_nonneg _) hδ
      _ = δ ^ 2 := by ring
  have hsum := abs_add_le (d0 * d1 + d0 * d2) (d1 * d2)
  have hsum' := abs_add_le (d0 * d1) (d0 * d2)
  linarith

/-- **The scalar core of the shell.**  Six block entries: three diagonal deviations `d` of
modulus at most `δ <= 1/400` and three off-diagonal entries `n` with `S = Σ n^2 <= 27/100`.
If the sign-free residual of the edge weights `4 n^2` is at most `2/5 + excess`, with the
excess at most `6 δ + 12 δ^2 + 8 δ^3 + 8 δ S`, then the half width of the window is at most
the modulus of its signed part, both written in the entries.  The slack at `δ = 1/400` is
`0.013` in the units of `27 |x|`. -/
theorem windowHalfWidth_le_abs_windowSignedPart_of_shell_scalar
    {d0 d1 d2 n01 n02 n12 δ excess : ℝ}
    (hd0 : |d0| ≤ δ) (hd1 : |d1| ≤ δ) (hd2 : |d2| ≤ δ) (hδ : δ ≤ 1 / 400)
    (hS : n01 ^ 2 + n02 ^ 2 + n12 ^ 2 ≤ 27 / 100)
    (hexcess : excess
      ≤ 6 * δ + 12 * δ ^ 2 + 8 * δ ^ 3 + 8 * δ * (n01 ^ 2 + n02 ^ 2 + n12 ^ 2))
    (hres : 4 * (n01 ^ 2 + n02 ^ 2 + n12 ^ 2) - 24 * |n01 * n02 * n12| ≤ 2 / 5 + excess) :
    -(1 + 9 * ((d0 * d1 - n01 ^ 2) + (d0 * d2 - n02 ^ 2) + (d1 * d2 - n12 ^ 2))) / 27
      ≤ |(d0 + d1 + d2) / 9
          + (d0 * d1 * d2 - d0 * n12 ^ 2 - d1 * n02 ^ 2 - d2 * n01 ^ 2
            + 2 * (n01 * n02 * n12))| := by
  have hδNonneg : 0 ≤ δ := le_trans (abs_nonneg d0) hd0
  have hSNonneg : 0 ≤ n01 ^ 2 + n02 ^ 2 + n12 ^ 2 := by positivity
  have hshift := abs_shift_le_of_shell (n01 := n01) (n02 := n02) (n12 := n12) hd0 hd1 hd2
  have hpair := abs_pairProducts_le_of_shell hd0 hd1 hd2
  have hpairLower := neg_abs_le (d0 * d1 + d0 * d2 + d1 * d2)
  have hsplit := abs_sub ((d0 + d1 + d2) / 9
      + (d0 * d1 * d2 - d0 * n12 ^ 2 - d1 * n02 ^ 2 - d2 * n01 ^ 2 + 2 * (n01 * n02 * n12)))
    ((d0 + d1 + d2) / 9 + (d0 * d1 * d2 - d0 * n12 ^ 2 - d1 * n02 ^ 2 - d2 * n01 ^ 2))
  rw [show (d0 + d1 + d2) / 9
      + (d0 * d1 * d2 - d0 * n12 ^ 2 - d1 * n02 ^ 2 - d2 * n01 ^ 2 + 2 * (n01 * n02 * n12))
      - ((d0 + d1 + d2) / 9 + (d0 * d1 * d2 - d0 * n12 ^ 2 - d1 * n02 ^ 2 - d2 * n01 ^ 2))
      = 2 * (n01 * n02 * n12) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    at hsplit
  obtain ⟨hδsq, hδcube⟩ := shell_radius_bounds hδNonneg hδ
  have hδS : δ * (n01 ^ 2 + n02 ^ 2 + n12 ^ 2) ≤ 27 / 40000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ) hSNonneg, mul_nonneg hδNonneg (sub_nonneg.mpr hS)]
  linarith [abs_nonneg (n01 * n02 * n12)]

/-! ## 9. The shell squeeze at one block -/

/-- The three lower entries of a symmetric block are its three upper entries. -/
theorem lower_entries_of_transpose_eq {block : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : blockᵀ = block) :
    block 1 0 = block 0 1 ∧ block 2 0 = block 0 2 ∧ block 2 1 = block 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrFun (congrFun hsymm 1) 0
    rw [Matrix.transpose_apply] at h
    exact h.symm
  · have h := congrFun (congrFun hsymm 2) 0
    rw [Matrix.transpose_apply] at h
    exact h.symm
  · have h := congrFun (congrFun hsymm 2) 1
    rw [Matrix.transpose_apply] at h
    exact h.symm

/-- The half-shifted second invariant of a symmetric block, in its six entries. -/
theorem secondInvariantOfThree_half_shift_entries {block : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : blockᵀ = block) :
    secondInvariantOfThree (block - (1 / 2 : ℝ) • 1)
      = ((block 0 0 - 1 / 2) * (block 1 1 - 1 / 2) - block 0 1 ^ 2)
        + ((block 0 0 - 1 / 2) * (block 2 2 - 1 / 2) - block 0 2 ^ 2)
        + ((block 1 1 - 1 / 2) * (block 2 2 - 1 / 2) - block 1 2 ^ 2) := by
  obtain ⟨h10, h20, h21⟩ := lower_entries_of_transpose_eq hsymm
  simp [secondInvariantOfThree, h10, h20, h21]
  ring

/-- The half-shifted determinant of a symmetric block, in its six entries. -/
theorem det_half_shift_entries {block : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : blockᵀ = block) :
    (block - (1 / 2 : ℝ) • 1).det
      = (block 0 0 - 1 / 2) * (block 1 1 - 1 / 2) * (block 2 2 - 1 / 2)
        - (block 0 0 - 1 / 2) * block 1 2 ^ 2 - (block 1 1 - 1 / 2) * block 0 2 ^ 2
        - (block 2 2 - 1 / 2) * block 0 1 ^ 2 + 2 * (block 0 1 * block 0 2 * block 1 2) := by
  obtain ⟨h10, h20, h21⟩ := lower_entries_of_transpose_eq hsymm
  rw [Matrix.det_fin_three]
  simp [h10, h20, h21]
  ring

/-- The half-shifted trace of a block, in its three diagonal entries. -/
theorem trace_half_shift_entries (block : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (block - (1 / 2 : ℝ) • 1)
      = (block 0 0 - 1 / 2) + (block 1 1 - 1 / 2) + (block 2 2 - 1 / 2) := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Matrix.trace_fin_three]
  ring

/-- **The split at one block, from a residual bound.**  A symmetric block inside the box with
its diagonal within `δ <= 1/400` of `1/2`, with `S <= 27/100`, and with sign-free residual of
its edge weights at most `2/5 + excess` for an excess at most `6 δ + 12 δ^2 + 8 δ^3 + 8 δ S`,
splits: `M >= 1/6` or `M <= 5/6`.  The hinge holds because `|tr N| <= 3 δ <= 1/8`. -/
theorem split_of_residual_block {block : Matrix (Fin 3) (Fin 3) ℝ} {δ excess : ℝ}
    (hsymm : blockᵀ = block) (hpsd : block.PosSemidef) (hbox : (1 - block).PosSemidef)
    (hdiag : ∀ index, |block index index - 1 / 2| ≤ δ) (hδ : δ ≤ 1 / 400)
    (hS : block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2 ≤ 27 / 100)
    (hexcess : excess ≤ 6 * δ + 12 * δ ^ 2 + 8 * δ ^ 3
      + 8 * δ * (block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2))
    (hres : signFreeTripleResidual (4 * block 0 1 ^ 2) (4 * block 0 2 ^ 2) (4 * block 1 2 ^ 2)
      ≤ 2 / 5 + excess) :
    (block - (1 / 6 : ℝ) • 1).PosSemidef
      ∨ ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - block).PosSemidef := by
  have hd0 := hdiag 0
  have hd1 := hdiag 1
  have hd2 := hdiag 2
  have hhinge : |Matrix.trace (block - (1 / 2 : ℝ) • 1)| ≤ 1 / 8 := by
    rw [trace_half_shift_entries]
    have h01 := abs_add_le (block 0 0 - 1 / 2) (block 1 1 - 1 / 2)
    have h012 := abs_add_le (block 0 0 - 1 / 2 + (block 1 1 - 1 / 2)) (block 2 2 - 1 / 2)
    linarith
  rw [split_iff_windowHalfWidth_le_abs_windowSignedPart hsymm hpsd hbox hhinge,
    windowHalfWidth, windowSignedPart, secondInvariantOfThree_half_shift_entries hsymm,
    det_half_shift_entries hsymm, trace_half_shift_entries]
  rw [signFreeTripleResidual_four_sq] at hres
  exact windowHalfWidth_le_abs_windowSignedPart_of_shell_scalar hd0 hd1 hd2 hδ hS hexcess hres

/-- **The light block splits.**  Below the seam `m <= 1/5`, a block whose three edge weights
`4 n^2` are at most `m` splits.  The light branch bound
`Gtz.signFreeTripleResidual_le_max_of_lightTriangle` and the seam
`Gtz.lightBranch_le_two_fifths` give the residual `2/5` with no excess. -/
theorem split_of_lightBlock {block : Matrix (Fin 3) (Fin 3) ℝ} {δ maxMin : ℝ}
    (hsymm : blockᵀ = block) (hpsd : block.PosSemidef) (hbox : (1 - block).PosSemidef)
    (hdiag : ∀ index, |block index index - 1 / 2| ≤ δ) (hδ : δ ≤ 1 / 400)
    (hmaxMinNonneg : 0 ≤ maxMin) (hseam : maxMin ≤ 1 / 5)
    (h01 : 4 * block 0 1 ^ 2 ≤ maxMin) (h02 : 4 * block 0 2 ^ 2 ≤ maxMin)
    (h12 : 4 * block 1 2 ^ 2 ≤ maxMin) :
    (block - (1 / 6 : ℝ) • 1).PosSemidef
      ∨ ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - block).PosSemidef := by
  have hδNonneg : 0 ≤ δ := le_trans (abs_nonneg _) (hdiag 0)
  have hroot : Real.sqrt maxMin ^ 2 = maxMin := Real.sq_sqrt hmaxMinNonneg
  have hrootNonneg : 0 ≤ Real.sqrt maxMin := Real.sqrt_nonneg maxMin
  have h01' : 4 * block 0 1 ^ 2 ≤ Real.sqrt maxMin ^ 2 := by rw [hroot]; exact h01
  have h02' : 4 * block 0 2 ^ 2 ≤ Real.sqrt maxMin ^ 2 := by rw [hroot]; exact h02
  have h12' : 4 * block 1 2 ^ 2 ≤ Real.sqrt maxMin ^ 2 := by rw [hroot]; exact h12
  have hlight := signFreeTripleResidual_le_max_of_lightTriangle hrootNonneg
    (by positivity : (0 : ℝ) ≤ 4 * block 1 2 ^ 2) h01' h02' h12'
  have hbranch := lightBranch_le_two_fifths hrootNonneg (by rw [hroot]; linarith)
  refine split_of_residual_block hsymm hpsd hbox hdiag hδ (by linarith) (excess := 0)
    (by positivity) (by linarith)

/-- **The heavy block splits.**  Above the seam `1/5 <= m`, a block whose three edge weights
`4 n^2` are at least `m` splits.  The box gives the cap
`Σ Q + 2 sqrt(Π Q) <= 1 + excess` with `excess = 6 δ + 12 δ^2 + 8 δ^3 + 8 δ S`, the cap
bounds `S` by `27/100` and the root by `1/2 + excess/4`, and the perturbed heavy seam gives
the residual `2/5 + excess`. -/
theorem split_of_heavyBlock {block : Matrix (Fin 3) (Fin 3) ℝ} {δ maxMin : ℝ}
    (hsymm : blockᵀ = block) (hpsd : block.PosSemidef) (hbox : (1 - block).PosSemidef)
    (hdiag : ∀ index, |block index index - 1 / 2| ≤ δ) (hδ : δ ≤ 1 / 400)
    (hseam : 1 / 5 ≤ maxMin)
    (h01 : maxMin ≤ 4 * block 0 1 ^ 2) (h02 : maxMin ≤ 4 * block 0 2 ^ 2)
    (h12 : maxMin ≤ 4 * block 1 2 ^ 2) :
    (block - (1 / 6 : ℝ) • 1).PosSemidef
      ∨ ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - block).PosSemidef := by
  have hd0 := hdiag 0
  have hd1 := hdiag 1
  have hd2 := hdiag 2
  have hδNonneg : 0 ≤ δ := le_trans (abs_nonneg _) hd0
  have hSNonneg : 0 ≤ block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2 := by positivity
  obtain ⟨hδsq, hδcube⟩ := shell_radius_bounds hδNonneg hδ
  -- the cap of the box, read in the entries
  have hcap := neg_four_secondInvariant_add_eight_abs_windowSignedPart_le_of_box hpsd hbox
  rw [secondInvariantOfThree_half_shift_entries hsymm, windowSignedPart,
    det_half_shift_entries hsymm, trace_half_shift_entries] at hcap
  have hshift := abs_shift_le_of_shell (n01 := block 0 1) (n02 := block 0 2) (n12 := block 1 2)
    hd0 hd1 hd2
  have hpair := abs_pairProducts_le_of_shell hd0 hd1 hd2
  have hpairUpper := le_abs_self ((block 0 0 - 1 / 2) * (block 1 1 - 1 / 2)
    + (block 0 0 - 1 / 2) * (block 2 2 - 1 / 2) + (block 1 1 - 1 / 2) * (block 2 2 - 1 / 2))
  have htrace : |(block 0 0 - 1 / 2) + (block 1 1 - 1 / 2) + (block 2 2 - 1 / 2)| ≤ 3 * δ := by
    have h01 := abs_add_le (block 0 0 - 1 / 2) (block 1 1 - 1 / 2)
    have h012 := abs_add_le (block 0 0 - 1 / 2 + (block 1 1 - 1 / 2)) (block 2 2 - 1 / 2)
    linarith
  have hsplit := abs_sub (((block 0 0 - 1 / 2) + (block 1 1 - 1 / 2) + (block 2 2 - 1 / 2)) / 9
      + ((block 0 0 - 1 / 2) * (block 1 1 - 1 / 2) * (block 2 2 - 1 / 2)
        - (block 0 0 - 1 / 2) * block 1 2 ^ 2 - (block 1 1 - 1 / 2) * block 0 2 ^ 2
        - (block 2 2 - 1 / 2) * block 0 1 ^ 2 + 2 * (block 0 1 * block 0 2 * block 1 2)))
    (((block 0 0 - 1 / 2) + (block 1 1 - 1 / 2) + (block 2 2 - 1 / 2)) / 9
      + ((block 0 0 - 1 / 2) * (block 1 1 - 1 / 2) * (block 2 2 - 1 / 2)
        - (block 0 0 - 1 / 2) * block 1 2 ^ 2 - (block 1 1 - 1 / 2) * block 0 2 ^ 2
        - (block 2 2 - 1 / 2) * block 0 1 ^ 2))
  rw [show ((block 0 0 - 1 / 2) + (block 1 1 - 1 / 2) + (block 2 2 - 1 / 2)) / 9
      + ((block 0 0 - 1 / 2) * (block 1 1 - 1 / 2) * (block 2 2 - 1 / 2)
        - (block 0 0 - 1 / 2) * block 1 2 ^ 2 - (block 1 1 - 1 / 2) * block 0 2 ^ 2
        - (block 2 2 - 1 / 2) * block 0 1 ^ 2 + 2 * (block 0 1 * block 0 2 * block 1 2))
      - (((block 0 0 - 1 / 2) + (block 1 1 - 1 / 2) + (block 2 2 - 1 / 2)) / 9
        + ((block 0 0 - 1 / 2) * (block 1 1 - 1 / 2) * (block 2 2 - 1 / 2)
          - (block 0 0 - 1 / 2) * block 1 2 ^ 2 - (block 1 1 - 1 / 2) * block 0 2 ^ 2
          - (block 2 2 - 1 / 2) * block 0 1 ^ 2))
      = 2 * (block 0 1 * block 0 2 * block 1 2) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsplit
  have hcapEntries : 4 * (block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2)
      + 16 * |block 0 1 * block 0 2 * block 1 2|
      ≤ 1 + (6 * δ + 12 * δ ^ 2 + 8 * δ ^ 3
        + 8 * δ * (block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2)) := by
    linarith
  have hSbound : block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2 ≤ 27 / 100 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ) hSNonneg,
      abs_nonneg (block 0 1 * block 0 2 * block 1 2)]
  have hδS : δ * (block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2) ≤ 27 / 40000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ) hSNonneg,
      mul_nonneg hδNonneg (sub_nonneg.mpr hSbound)]
  have hexcessNonneg : 0 ≤ 6 * δ + 12 * δ ^ 2 + 8 * δ ^ 3
      + 8 * δ * (block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2) := by positivity
  have hexcessSmall : 6 * δ + 12 * δ ^ 2 + 8 * δ ^ 3
      + 8 * δ * (block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2) ≤ 1 / 20 := by
    linarith
  -- the heavy branch with the cap
  have hmaxMinNonneg : 0 ≤ maxMin := by linarith
  have hroot : Real.sqrt maxMin ^ 2 = maxMin := Real.sq_sqrt hmaxMinNonneg
  have hrootNonneg : 0 ≤ Real.sqrt maxMin := Real.sqrt_nonneg maxMin
  have h01' : Real.sqrt maxMin ^ 2 ≤ 4 * block 0 1 ^ 2 := by rw [hroot]; exact h01
  have h02' : Real.sqrt maxMin ^ 2 ≤ 4 * block 0 2 ^ 2 := by rw [hroot]; exact h02
  have h12' : Real.sqrt maxMin ^ 2 ≤ 4 * block 1 2 ^ 2 := by rw [hroot]; exact h12
  have hcapSqrt : 4 * block 0 1 ^ 2 + 4 * block 0 2 ^ 2 + 4 * block 1 2 ^ 2
      + 2 * Real.sqrt (4 * block 0 1 ^ 2 * (4 * block 0 2 ^ 2) * (4 * block 1 2 ^ 2))
      ≤ 1 + (6 * δ + 12 * δ ^ 2 + 8 * δ ^ 3
        + 8 * δ * (block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2)) := by
    rw [sqrt_edgeProduct_four_sq]
    linarith
  have hheavy := signFreeTripleResidual_le_max_of_heavyTriangle_cap hrootNonneg h01' h02' h12'
    (by linarith) hcapSqrt
  have hcube := pow_three_le_sqrt_edgeProduct hrootNonneg h01' h02' h12'
  have hrootCap : 3 * Real.sqrt maxMin ^ 2 + 2 * Real.sqrt maxMin ^ 3
      ≤ 1 + (6 * δ + 12 * δ ^ 2 + 8 * δ ^ 3
        + 8 * δ * (block 0 1 ^ 2 + block 0 2 ^ 2 + block 1 2 ^ 2)) := by
    linarith
  have hbound := root_le_half_add_quarter_of_capBound hexcessNonneg hrootCap
  have hbranch := heavyBranch_le_two_fifths_add hrootNonneg hexcessNonneg hexcessSmall
    (by rw [hroot]; linarith) hbound
  exact split_of_residual_block hsymm hpsd hbox hdiag hδ hSbound le_rfl (by linarith)

/-! ## 10. The shell theorem at `(6,3)` -/

/-- **The edge weights of the uniform chart**: `w_ab = 4 P_ab^2`.  At equal share this is the
squared correlation `(2 P_ab)^2` of the two unit directions, the weight system of the U6
route. -/
noncomputable def chartEdgeWeight (D : WeightedDesign 6 3) (a b : Fin 6) : ℝ :=
  4 * projectionOfDesign D a b ^ 2

/-- The enumeration of three distinct labels is injective. -/
theorem injective_vecCons_three {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro leftSlot rightSlot hvalue
  fin_cases leftSlot <;> fin_cases rightSlot <;>
    first
      | rfl
      | exact absurd hvalue (by assumption)
      | exact absurd hvalue.symm (by assumption)

/-- Every three-label block of the projection form is symmetric. -/
theorem transpose_submatrix_projectionOfDesign (D : WeightedDesign 6 3)
    (pick : Fin 3 → Fin 6) :
    ((projectionOfDesign D).submatrix pick pick)ᵀ = (projectionOfDesign D).submatrix pick pick := by
  rw [Matrix.transpose_submatrix, projectionOfDesign_transpose]

/-- **A block below a level transports to any other enumeration of the same three labels.**
The second enumeration factors through the first by a relabelling of the three slots, and
positive semidefiniteness survives every principal submatrix. -/
theorem posSemidef_smul_one_sub_submatrix_of_image_eq {form : Matrix (Fin 6) (Fin 6) ℝ}
    {level : ℝ} {pick other : Fin 3 → Fin 6} (hother : Function.Injective other)
    (himage : Finset.image pick Finset.univ = Finset.image other Finset.univ)
    (hpsd : (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form.submatrix pick pick).PosSemidef) :
    (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form.submatrix other other).PosSemidef := by
  have hmem : ∀ slot : Fin 3, ∃ source : Fin 3, pick source = other slot := by
    intro slot
    have hin : other slot ∈ Finset.image pick Finset.univ := by
      rw [himage]
      exact Finset.mem_image_of_mem other (Finset.mem_univ slot)
    obtain ⟨source, -, hsource⟩ := Finset.mem_image.mp hin
    exact ⟨source, hsource⟩
  choose relabel hrelabel using hmem
  have hrelabelInj : Function.Injective relabel := by
    intro leftSlot rightSlot hequal
    apply hother
    rw [← hrelabel leftSlot, ← hrelabel rightSlot, hequal]
  have hblock : (level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form.submatrix pick pick).submatrix
        relabel relabel
      = level • (1 : Matrix (Fin 3) (Fin 3) ℝ) - form.submatrix other other := by
    ext leftSlot rightSlot
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      hrelabel, hrelabelInj.eq_iff]
  rw [← hblock]
  exact hpsd.submatrix relabel

/-- **A split at three labels is a dominating triple**, at a uniform weight.  The low side
is the selected triple by `Gtz.dominates_iff_posSemidef_projectionBlock`.  The high side is
the complementary triple by the complementary block law
`Gtz.posSemidef_projectionBlock_compl_iff` and the transport along enumerations. -/
theorem exists_dominating_of_split_at_pick (D : WeightedDesign 6 3)
    (hweight : ∀ c, D.weight c = 1 / 6) {pick : Fin 3 → Fin 6} (hinj : Function.Injective pick)
    (hsplit : ((projectionOfDesign D).submatrix pick pick - (1 / 6 : ℝ) • 1).PosSemidef
      ∨ ((5 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          - (projectionOfDesign D).submatrix pick pick).PosSemidef) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates D selected := by
  have hcard : (Finset.image pick Finset.univ).card = 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hdiagonal : ∀ enumerate : Fin 3 → Fin 6,
      Matrix.diagonal (fun slot => D.weight (enumerate slot))
        = (1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro enumerate
    rw [Matrix.smul_one_eq_diagonal]
    congr 1
    funext slot
    exact hweight (enumerate slot)
  rcases hsplit with hlow | hhigh
  · refine ⟨Finset.image pick Finset.univ, hcard, ?_⟩
    rw [dominates_iff_posSemidef_projectionBlock D pick hinj, hdiagonal]
    exact hlow
  · have hcardCompl := card_compl_three hcard
    refine ⟨(Finset.image pick Finset.univ)ᶜ, hcardCompl, ?_⟩
    rw [dominates_iff_posSemidef_projectionBlock_finset D _ hcardCompl, hdiagonal,
      posSemidef_projectionBlock_compl_iff D hcardCompl (level := (1 / 6 : ℝ)) (by norm_num)
        (by norm_num),
      show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num]
    refine posSemidef_smul_one_sub_submatrix_of_image_eq
      ((Finset.image pick Finset.univ)ᶜᶜ.orderEmbOfFin (card_compl_three hcardCompl)).injective
      ?_ hhigh
    rw [image_orderEmbOfFin_eq, compl_compl]

/-- **THE UNIFORM SHELL THEOREM.**  A `(6,3)` design with all six weights `1/6` and all six
shares within `δ <= 1/400` of `1/2` has a dominating triple.  Every three-label block sits in
the box `0 <= B <= 1` with diagonal within `δ` of `1/2`.  The chart edge weights `4 P_ab^2`
have a light triangle and a heavy triangle (`Gtz.exists_lightTriple`,
`Gtz.exists_heavyTriple`).  The seam `m = 1/5` selects the triangle whose block splits, and a
split is a dominating triple on one side.  `Gtz.exists_dominating_triple_of_isEqualShare` is
the case `δ = 0`. -/
theorem exists_dominating_triple_of_uniform_shell (D : WeightedDesign 6 3) {δ : ℝ}
    (hweight : ∀ c, D.weight c = 1 / 6) (hshell : ∀ c, |atomShare D c - 1 / 2| ≤ δ)
    (hδ : δ ≤ 1 / 400) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates D selected := by
  have hshare : ∀ label, |projectionOfDesign D label label - 1 / 2| ≤ δ := fun label => by
    rw [projectionOfDesign_diagonal]
    exact hshell label
  have hnonneg : ∀ a b, 0 ≤ chartEdgeWeight D a b := fun a b => by
    rw [chartEdgeWeight]
    positivity
  have hmaxMinNonneg : 0 ≤ maxMinWeight (chartEdgeWeight D) := maxMinWeight_nonneg hnonneg
  rcases le_or_gt (maxMinWeight (chartEdgeWeight D)) (1 / 5) with hlight | hheavy
  · obtain ⟨a, b, c, hab, hac, hbc, h01, h02, h12⟩ := exists_lightTriple (chartEdgeWeight D)
    have hinj := injective_vecCons_three hab hac hbc
    refine exists_dominating_of_split_at_pick D hweight hinj ?_
    exact split_of_lightBlock (transpose_submatrix_projectionOfDesign D _)
      (posSemidef_submatrix_projectionOfDesign D _)
      (posSemidef_one_sub_submatrix_projectionOfDesign D _ hinj)
      (fun index => hshare (![a, b, c] index)) hδ hmaxMinNonneg hlight h01 h02 h12
  · obtain ⟨a, b, c, hab, hac, hbc, h01, h02, h12⟩ := exists_heavyTriple (chartEdgeWeight D)
    have hinj := injective_vecCons_three hab hac hbc
    refine exists_dominating_of_split_at_pick D hweight hinj ?_
    exact split_of_heavyBlock (transpose_submatrix_projectionOfDesign D _)
      (posSemidef_submatrix_projectionOfDesign D _)
      (posSemidef_one_sub_submatrix_projectionOfDesign D _ hinj)
      (fun index => hshare (![a, b, c] index)) hδ hheavy.le h01 h02 h12

end Gtz
