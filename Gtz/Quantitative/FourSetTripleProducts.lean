import Gtz.Quantitative.GTransformGate

/-!
# The four-set identity of a rank-three chart, at ANY weight

For a four-subset `F` of a rank-three projector on `n` points, `rank P[F] <= 3 < 4` and
`rank (1 - P)[F] <= 3 < 4`, so BOTH determinants vanish.  Expanding `det (1 - X)` in the
elementary symmetric functions of `X` then gives, with no hypothesis on the weights,

  `e_2(P[F]) - e_3(P[F]) = e_1(P[F]) - 1`.

At EQUAL shares `e_1 = 4 * (1/2) = 2`, and the same pair of vanishing determinants splits into
the two halves the campaign already knows at the hollow normal form `N = 2 P - 1`:

  the four oriented triangle products of `F` sum to zero,   `det N[F] = sigma_F - 1`.

WHAT IS PRIOR ART AND WHAT IS NEW.

* `Gtz.IsHollowInvolution.sum_tripleProduct_fourSet_eq_zero` already carries the product half
  at a hollow involution, proved from the cubic block trace law.  The present module reproves
  it from a DIFFERENT input, the two vanishing determinants, and adds the determinant
  companion `det N[F] = sigma_F - 1`, which the tree lacks.
* `Gtz.det_fin_four` is the four by four determinant expansion.  Mathlib carries
  `Matrix.det_fin_three` and stops there, so the expansion is written by hand.
* `Gtz.fourSetMinorTwo_sub_fourSetMinorThree` is the general-weight identity.  The tree carries
  no general-weight four-set law of this shape.

WHAT IS NOT SUPPLIED HERE.  The passage from a design to the two vanishing determinants needs
`rank P[F] <= 3`, and the Gram half of it is `Gtz.det_gramFour_eq_zero`: four vectors in `R^3`
have a singular Gram matrix.  The complementary half needs the Naimark complement of the
design, which lives in `Gtz/Reduction/Naimark.lean` and is not consumed here.
`Gtz.FourSetChartSupply` names exactly what a caller must hand over.
-/

set_option maxRecDepth 20000

namespace Gtz

open Matrix

variable {R : Type*} [CommRing R]

/-! ## 1. The four by four determinant -/

/-- **THE FOUR BY FOUR DETERMINANT, EXPANDED.**  Mathlib carries `Matrix.det_fin_three` and no
sibling at four, so the twenty-four terms are written out here. -/
theorem det_fin_four (X : Matrix (Fin 4) (Fin 4) R) :
    X.det =
      X 0 0 * X 1 1 * X 2 2 * X 3 3 - X 0 0 * X 1 1 * X 2 3 * X 3 2
      - X 0 0 * X 1 2 * X 2 1 * X 3 3 + X 0 0 * X 1 2 * X 2 3 * X 3 1
      + X 0 0 * X 1 3 * X 2 1 * X 3 2 - X 0 0 * X 1 3 * X 2 2 * X 3 1
      - X 0 1 * X 1 0 * X 2 2 * X 3 3 + X 0 1 * X 1 0 * X 2 3 * X 3 2
      + X 0 1 * X 1 2 * X 2 0 * X 3 3 - X 0 1 * X 1 2 * X 2 3 * X 3 0
      - X 0 1 * X 1 3 * X 2 0 * X 3 2 + X 0 1 * X 1 3 * X 2 2 * X 3 0
      + X 0 2 * X 1 0 * X 2 1 * X 3 3 - X 0 2 * X 1 0 * X 2 3 * X 3 1
      - X 0 2 * X 1 1 * X 2 0 * X 3 3 + X 0 2 * X 1 1 * X 2 3 * X 3 0
      + X 0 2 * X 1 3 * X 2 0 * X 3 1 - X 0 2 * X 1 3 * X 2 1 * X 3 0
      - X 0 3 * X 1 0 * X 2 1 * X 3 2 + X 0 3 * X 1 0 * X 2 2 * X 3 1
      + X 0 3 * X 1 1 * X 2 0 * X 3 2 - X 0 3 * X 1 1 * X 2 2 * X 3 0
      - X 0 3 * X 1 2 * X 2 0 * X 3 1 + X 0 3 * X 1 2 * X 2 1 * X 3 0 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

/-- The trace of a four by four matrix. -/
theorem trace_fin_four (X : Matrix (Fin 4) (Fin 4) R) :
    X.trace = X 0 0 + X 1 1 + X 2 2 + X 3 3 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four]

/-! ## 2. The two remaining elementary symmetric functions -/

/-- `e_2`, the sum of the six two by two principal minors of a four by four matrix. -/
def fourSetMinorTwo (X : Matrix (Fin 4) (Fin 4) R) : R :=
  (X 0 0 * X 1 1 - X 0 1 * X 1 0) + (X 0 0 * X 2 2 - X 0 2 * X 2 0)
    + (X 0 0 * X 3 3 - X 0 3 * X 3 0) + (X 1 1 * X 2 2 - X 1 2 * X 2 1)
    + (X 1 1 * X 3 3 - X 1 3 * X 3 1) + (X 2 2 * X 3 3 - X 2 3 * X 3 2)

/-- `e_3`, the sum of the four three by three principal minors of a four by four matrix. -/
def fourSetMinorThree (X : Matrix (Fin 4) (Fin 4) R) : R :=
  (X 0 0 * X 1 1 * X 2 2 - X 0 0 * X 1 2 * X 2 1 - X 0 1 * X 1 0 * X 2 2
      + X 0 1 * X 1 2 * X 2 0 + X 0 2 * X 1 0 * X 2 1 - X 0 2 * X 1 1 * X 2 0)
  + (X 0 0 * X 1 1 * X 3 3 - X 0 0 * X 1 3 * X 3 1 - X 0 1 * X 1 0 * X 3 3
      + X 0 1 * X 1 3 * X 3 0 + X 0 3 * X 1 0 * X 3 1 - X 0 3 * X 1 1 * X 3 0)
  + (X 0 0 * X 2 2 * X 3 3 - X 0 0 * X 2 3 * X 3 2 - X 0 2 * X 2 0 * X 3 3
      + X 0 2 * X 2 3 * X 3 0 + X 0 3 * X 2 0 * X 3 2 - X 0 3 * X 2 2 * X 3 0)
  + (X 1 1 * X 2 2 * X 3 3 - X 1 1 * X 2 3 * X 3 2 - X 1 2 * X 2 1 * X 3 3
      + X 1 2 * X 2 3 * X 3 1 + X 1 3 * X 2 1 * X 3 2 - X 1 3 * X 2 2 * X 3 1)

/-- **THE CHARACTERISTIC EXPANSION AT SHIFT ONE.**  `det (1 - X) = 1 - e_1 + e_2 - e_3 + e_4`
for a four by four matrix over any commutative ring. -/
theorem det_one_sub_fin_four (X : Matrix (Fin 4) (Fin 4) R) :
    ((1 : Matrix (Fin 4) (Fin 4) R) - X).det
      = 1 - X.trace + fourSetMinorTwo X - fourSetMinorThree X + X.det := by
  have hdiag : ∀ index : Fin 4,
      ((1 : Matrix (Fin 4) (Fin 4) R) - X) index index = 1 - X index index := by
    intro index; simp [Matrix.sub_apply]
  have hoff : ∀ first second : Fin 4, first ≠ second →
      ((1 : Matrix (Fin 4) (Fin 4) R) - X) first second = -X first second := by
    intro first second hne; simp [Matrix.sub_apply, hne]
  rw [det_fin_four ((1 : Matrix (Fin 4) (Fin 4) R) - X)]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hoff 0 1 (by decide),
    hoff 0 2 (by decide),
    hoff 0 3 (by decide),
    hoff 1 0 (by decide),
    hoff 1 2 (by decide),
    hoff 1 3 (by decide),
    hoff 2 0 (by decide),
    hoff 2 1 (by decide),
    hoff 2 3 (by decide),
    hoff 3 0 (by decide),
    hoff 3 1 (by decide),
    hoff 3 2 (by decide)]
  rw [det_fin_four X, trace_fin_four, fourSetMinorTwo, fourSetMinorThree]
  ring

/-- **THE CHARACTERISTIC EXPANSION AT SHIFT MINUS ONE.**
`det (1 + X) = 1 + e_1 + e_2 + e_3 + e_4`. -/
theorem det_one_add_fin_four (X : Matrix (Fin 4) (Fin 4) R) :
    ((1 : Matrix (Fin 4) (Fin 4) R) + X).det
      = 1 + X.trace + fourSetMinorTwo X + fourSetMinorThree X + X.det := by
  have hdiag : ∀ index : Fin 4,
      ((1 : Matrix (Fin 4) (Fin 4) R) + X) index index = 1 + X index index := by
    intro index; simp [Matrix.add_apply]
  have hoff : ∀ first second : Fin 4, first ≠ second →
      ((1 : Matrix (Fin 4) (Fin 4) R) + X) first second = X first second := by
    intro first second hne; simp [Matrix.add_apply, hne]
  rw [det_fin_four ((1 : Matrix (Fin 4) (Fin 4) R) + X)]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hoff 0 1 (by decide),
    hoff 0 2 (by decide),
    hoff 0 3 (by decide),
    hoff 1 0 (by decide),
    hoff 1 2 (by decide),
    hoff 1 3 (by decide),
    hoff 2 0 (by decide),
    hoff 2 1 (by decide),
    hoff 2 3 (by decide),
    hoff 3 0 (by decide),
    hoff 3 1 (by decide),
    hoff 3 2 (by decide)]
  rw [det_fin_four X, trace_fin_four, fourSetMinorTwo, fourSetMinorThree]
  ring

/-! ## 3. The four-set identity -/

/-- **THE FOUR-SET IDENTITY, AT ANY WEIGHT.**  A four by four matrix whose determinant and
whose complementary determinant both vanish obeys `e_2 - e_3 = e_1 - 1`.  At a rank-three
projector both determinants vanish for the rank reason, so every four-subset of every chart
obeys this, with NO hypothesis on the weights. -/
theorem fourSetMinorTwo_sub_fourSetMinorThree (X : Matrix (Fin 4) (Fin 4) R)
    (hdet : X.det = 0) (hcodet : ((1 : Matrix (Fin 4) (Fin 4) R) - X).det = 0) :
    fourSetMinorTwo X - fourSetMinorThree X = X.trace - 1 := by
  have hexpand := det_one_sub_fin_four X
  rw [hcodet, hdet] at hexpand
  linear_combination -hexpand

/-- **THE EQUAL-SHARE READING.**  When the four shares are each `1/2` the trace is two, so
`e_2 - e_3 = 1`. -/
theorem fourSetMinorTwo_sub_fourSetMinorThree_of_trace_eq_two
    (X : Matrix (Fin 4) (Fin 4) ℝ) (hdet : X.det = 0)
    (hcodet : ((1 : Matrix (Fin 4) (Fin 4) ℝ) - X).det = 0) (htrace : X.trace = 2) :
    fourSetMinorTwo X - fourSetMinorThree X = 1 := by
  rw [fourSetMinorTwo_sub_fourSetMinorThree X hdet hcodet, htrace]; norm_num

/-! ## 4. The hollow reading -/

/-- **THE HOLLOW FOUR-SET LAW, BOTH HALVES.**  Let `N` be a hollow symmetric four by four real
matrix with `det (1 + N) = 0` and `det (1 - N) = 0`.  Then

* the four oriented triangle products of `N` sum to zero, and
* `det N = sigma - 1`, with `sigma` the sum of the six squared off-diagonal entries.

The first half reproves `Gtz.IsHollowInvolution.sum_tripleProduct_fourSet_eq_zero` from a
different input.  The second half is the companion the tree lacks.  Subtracting the two
expansions kills everything even and leaves `4 * (product sum) = 0`.  Adding them kills
everything odd and leaves `2 * (1 - sigma + det N) = 0`. -/
theorem hollowFourSet_law {N : Matrix (Fin 4) (Fin 4) ℝ}
    (hhollow : ∀ index : Fin 4, N index index = 0)
    (hsymm : ∀ first second : Fin 4, N first second = N second first)
    (hplus : ((1 : Matrix (Fin 4) (Fin 4) ℝ) + N).det = 0)
    (hminus : ((1 : Matrix (Fin 4) (Fin 4) ℝ) - N).det = 0) :
    N 0 1 * N 0 2 * N 1 2 + N 0 1 * N 0 3 * N 1 3 + N 0 2 * N 0 3 * N 2 3
        + N 1 2 * N 1 3 * N 2 3 = 0
      ∧ N.det = N 0 1 ^ 2 + N 0 2 ^ 2 + N 0 3 ^ 2 + N 1 2 ^ 2 + N 1 3 ^ 2 + N 2 3 ^ 2 - 1 := by
  have hexpandPlus := det_one_add_fin_four N
  have hexpandMinus := det_one_sub_fin_four N
  rw [hplus] at hexpandPlus
  rw [hminus] at hexpandMinus
  rw [trace_fin_four, fourSetMinorTwo, fourSetMinorThree] at hexpandPlus hexpandMinus
  simp only [hhollow, hsymm 1 0, hsymm 2 0, hsymm 3 0, hsymm 2 1, hsymm 3 1, hsymm 3 2,
    zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub] at hexpandPlus hexpandMinus
  refine ⟨?_, ?_⟩
  · linear_combination (hexpandMinus - hexpandPlus) / 4
  · linear_combination (-hexpandPlus - hexpandMinus) / 2

/-! ## 5. The Gram half of the supply -/

/-- **FOUR VECTORS IN `R^3` HAVE A SINGULAR GRAM MATRIX.**  This is the Gram half of
`det P[F] = 0` at a rank-three chart, and it is a polynomial identity in the twelve
coordinates, so it needs no rank theory. -/
theorem det_gramFour_eq_zero (vectors : Fin 4 → Fin 3 → ℝ) :
    (Matrix.of fun first second => vectors first ⬝ᵥ vectors second).det = 0 := by
  rw [det_fin_four]
  simp only [Matrix.of_apply, dotProduct, Fin.sum_univ_three]
  ring

/-! ## 6. What a caller must supply -/

/-- **THE FOUR-SET CHART SUPPLY.**  The one statement a caller has to hand over to run the
four-set identity at a chart: at every four-subset the chart block and its complement are both
singular.  At a rank-three projector on six points this is pure rank counting, with the Gram
half already discharged by `Gtz.det_gramFour_eq_zero`. -/
def FourSetChartSupply (chart : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  chart.det = 0 ∧ ((1 : Matrix (Fin 4) (Fin 4) ℝ) - chart).det = 0

/-- The supply delivers the four-set identity. -/
theorem fourSetMinorTwo_sub_fourSetMinorThree_of_supply {chart : Matrix (Fin 4) (Fin 4) ℝ}
    (hsupply : FourSetChartSupply chart) :
    fourSetMinorTwo chart - fourSetMinorThree chart = chart.trace - 1 :=
  fourSetMinorTwo_sub_fourSetMinorThree chart hsupply.1 hsupply.2

end Gtz
