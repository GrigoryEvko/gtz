/-
# A pure cross block is the alternating four-projector relation

This is the algebraic core of the positive-balance problem at a primitive
`(5,3)` tie.  Four unit tight vectors live on the triples

```
  013, 014, 023, 024.
```

Suppose a nonzero symmetric chart-range form has zero diagonal, zero shared
row, and no entries inside the pairs `12` and `34`.  Match its four remaining
cross entries by a linear combination of the four tight projectors.  The
tight equations and the strict chart pair minors through the shared atom force
all unmatched diagonal and shared entries of that combination to vanish.
Hence the matching is an exact matrix identity.  Its zero diagonal then forces
the four coefficients into a strict checkerboard sign pattern.

No design, tie, compactness, or numerical hypothesis occurs in the theorem.
The next semantic layer only has to supply the displayed tight rows from the
four active blocks of the canonical `(5,3)` bracket pattern.
-/
import Gtz.Wave.FiveThreeQuadricPolarSupport
import Gtz.Quantitative.ChartHadamard

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 10000000

namespace Gtz

open Matrix

/-- A positive-determinant symmetric `2 x 2` system has trivial kernel. -/
theorem eq_zero_of_twoByTwo_kernel_of_det_pos
    {a b d x y : ℝ} (hdet : 0 < a * d - b ^ 2)
    (hfirst : a * x + b * y = 0) (hsecond : b * x + d * y = 0) :
    x = 0 ∧ y = 0 := by
  have hx : (a * d - b ^ 2) * x = 0 := by
    linear_combination d * hfirst - b * hsecond
  have hy : (a * d - b ^ 2) * y = 0 := by
    linear_combination a * hsecond - b * hfirst
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet.ne',
    (mul_eq_zero.mp hy).resolve_left hdet.ne'⟩

/-- Two nonzero square-weighted summands adding to zero have opposite
coefficients. -/
theorem coeff_mul_coeff_neg_of_square_balance
    {firstCoeff secondCoeff firstRead secondRead : ℝ}
    (hfirstCoeff : firstCoeff ≠ 0)
    (hfirstRead : firstRead ≠ 0) (hsecondRead : secondRead ≠ 0)
    (hbalance : firstCoeff * firstRead ^ 2
      + secondCoeff * secondRead ^ 2 = 0) :
    firstCoeff * secondCoeff < 0 := by
  have hfirstSq : 0 < firstRead ^ 2 := sq_pos_of_ne_zero hfirstRead
  have hsecondSq : 0 < secondRead ^ 2 := sq_pos_of_ne_zero hsecondRead
  rcases lt_or_gt_of_ne hfirstCoeff with hfirstNeg | hfirstPos
  · have hsecondPos : 0 < secondCoeff := by
      by_contra hnot
      have hsecondNonpos : secondCoeff ≤ 0 := not_lt.mp hnot
      have hleftNeg : firstCoeff * firstRead ^ 2 < 0 :=
        mul_neg_of_neg_of_pos hfirstNeg hfirstSq
      have hrightNonpos : secondCoeff * secondRead ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsecondNonpos hsecondSq.le
      linarith
    exact mul_neg_of_neg_of_pos hfirstNeg hsecondPos
  · have hsecondNeg : secondCoeff < 0 := by
      by_contra hnot
      have hsecondNonneg : 0 ≤ secondCoeff := not_lt.mp hnot
      have hleftPos : 0 < firstCoeff * firstRead ^ 2 :=
        mul_pos hfirstPos hfirstSq
      have hrightNonneg : 0 ≤ secondCoeff * secondRead ^ 2 :=
        mul_nonneg hsecondNonneg hsecondSq.le
      linarith
    exact mul_neg_of_pos_of_neg hfirstPos hsecondNeg

/-- Nonzero of one coefficient propagates backwards through a square balance. -/
theorem first_coeff_ne_zero_of_second_of_square_balance
    {firstCoeff secondCoeff firstRead secondRead : ℝ}
    (hsecondCoeff : secondCoeff ≠ 0) (hsecondRead : secondRead ≠ 0)
    (hbalance : firstCoeff * firstRead ^ 2
      + secondCoeff * secondRead ^ 2 = 0) :
    firstCoeff ≠ 0 := by
  intro hfirstZero
  rw [hfirstZero, zero_mul, zero_add] at hbalance
  exact hsecondCoeff ((mul_eq_zero.mp hbalance).resolve_right
    (pow_ne_zero 2 hsecondRead))

/-- Nonzero of one coefficient propagates forwards through a square balance. -/
theorem second_coeff_ne_zero_of_first_of_square_balance
    {firstCoeff secondCoeff firstRead secondRead : ℝ}
    (hfirstCoeff : firstCoeff ≠ 0) (hfirstRead : firstRead ≠ 0)
    (hbalance : firstCoeff * firstRead ^ 2
      + secondCoeff * secondRead ^ 2 = 0) :
    secondCoeff ≠ 0 := by
  intro hsecondZero
  rw [hsecondZero, zero_mul, add_zero] at hbalance
  exact hfirstCoeff ((mul_eq_zero.mp hbalance).resolve_right
    (pow_ne_zero 2 hfirstRead))

/-- **THE FOUR-PROJECTOR RELATION.**

The hypotheses are precisely the scalar rows exposed by four zero-value tight
directions.  They are written out so the theorem is independent of any choice
of chart-stationarity bundle. -/
theorem exists_strict_checkerboard_fourProjector_relation
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (weight : Fin 5 → ℝ)
    (direction : Matrix (Fin 5) (Fin 5) ℝ)
    (tight013 tight014 tight023 tight024 : Fin 5 → ℝ)
    (hprojectionSymm : projectionᵀ = projection)
    (hdirectionNe : direction ≠ 0)
    (hdirectionSymm : directionᵀ = direction)
    (hdiag : ∀ label, direction label label = 0)
    (hshared : ∀ label, direction 0 label = 0)
    (hpair12 : direction 1 2 = 0)
    (hpair34 : direction 3 4 = 0)
    (hrange : projection * direction = direction)
    (hminor1 : 0 < chartGapPairMinor projection weight 0 1)
    (hminor2 : 0 < chartGapPairMinor projection weight 0 2)
    (hminor3 : 0 < chartGapPairMinor projection weight 0 3)
    (hminor4 : 0 < chartGapPairMinor projection weight 0 4)
    (h013_2 : tight013 2 = 0) (h013_4 : tight013 4 = 0)
    (h014_2 : tight014 2 = 0) (h014_3 : tight014 3 = 0)
    (h023_1 : tight023 1 = 0) (h023_4 : tight023 4 = 0)
    (h024_1 : tight024 1 = 0) (h024_3 : tight024 3 = 0)
    (h013_0 :
      (projection 0 0 - weight 0) * tight013 0
        + projection 0 1 * tight013 1 + projection 0 3 * tight013 3 = 0)
    (h013_1 :
      projection 1 0 * tight013 0
        + (projection 1 1 - weight 1) * tight013 1
        + projection 1 3 * tight013 3 = 0)
    (h013_3 :
      projection 3 0 * tight013 0 + projection 3 1 * tight013 1
        + (projection 3 3 - weight 3) * tight013 3 = 0)
    (h014_0 :
      (projection 0 0 - weight 0) * tight014 0
        + projection 0 1 * tight014 1 + projection 0 4 * tight014 4 = 0)
    (h014_1 :
      projection 1 0 * tight014 0
        + (projection 1 1 - weight 1) * tight014 1
        + projection 1 4 * tight014 4 = 0)
    (h014_4 :
      projection 4 0 * tight014 0 + projection 4 1 * tight014 1
        + (projection 4 4 - weight 4) * tight014 4 = 0)
    (h023_0 :
      (projection 0 0 - weight 0) * tight023 0
        + projection 0 2 * tight023 2 + projection 0 3 * tight023 3 = 0)
    (h023_2 :
      projection 2 0 * tight023 0
        + (projection 2 2 - weight 2) * tight023 2
        + projection 2 3 * tight023 3 = 0)
    (h023_3 :
      projection 3 0 * tight023 0 + projection 3 2 * tight023 2
        + (projection 3 3 - weight 3) * tight023 3 = 0)
    (h024_0 :
      (projection 0 0 - weight 0) * tight024 0
        + projection 0 2 * tight024 2 + projection 0 4 * tight024 4 = 0)
    (h024_2 :
      projection 2 0 * tight024 0
        + (projection 2 2 - weight 2) * tight024 2
        + projection 2 4 * tight024 4 = 0)
    (h024_4 :
      projection 4 0 * tight024 0 + projection 4 2 * tight024 2
        + (projection 4 4 - weight 4) * tight024 4 = 0)
    (h013one : tight013 ⬝ᵥ tight013 = 1)
    (h014one : tight014 ⬝ᵥ tight014 = 1)
    (h023one : tight023 ⬝ᵥ tight023 = 1)
    (h024one : tight024 ⬝ᵥ tight024 = 1)
    (h013read1 : tight013 1 ≠ 0) (h013read3 : tight013 3 ≠ 0)
    (h014read1 : tight014 1 ≠ 0) (h014read4 : tight014 4 ≠ 0)
    (h023read2 : tight023 2 ≠ 0) (h023read3 : tight023 3 ≠ 0)
    (h024read2 : tight024 2 ≠ 0) (h024read4 : tight024 4 ≠ 0) :
    ∃ coeff013 coeff014 coeff023 coeff024 : ℝ,
      direction = coeff013 • atomMatrix tight013
        + coeff014 • atomMatrix tight014
        + coeff023 • atomMatrix tight023
        + coeff024 • atomMatrix tight024
      ∧ coeff013 + coeff014 + coeff023 + coeff024 = 0
      ∧ coeff013 * coeff014 < 0
      ∧ coeff013 * coeff023 < 0
      ∧ 0 < coeff013 * coeff024 := by
  have hprojectionEntry : ∀ first second,
      projection first second = projection second first := by
    intro first second
    have hentry := congrFun (congrFun hprojectionSymm second) first
    simpa only [Matrix.transpose_apply] using hentry
  have hdirectionEntry : ∀ first second,
      direction first second = direction second first := by
    intro first second
    have hentry := congrFun (congrFun hdirectionSymm second) first
    simpa only [Matrix.transpose_apply] using hentry
  have hsharedCol : ∀ label, direction label 0 = 0 := by
    intro label
    rw [hdirectionEntry, hshared]
  have hpair21 : direction 2 1 = 0 := by rw [hdirectionEntry, hpair12]
  have hpair43 : direction 4 3 = 0 := by rw [hdirectionEntry, hpair34]

  let coeff013 := direction 1 3 / (tight013 1 * tight013 3)
  let coeff014 := direction 1 4 / (tight014 1 * tight014 4)
  let coeff023 := direction 2 3 / (tight023 2 * tight023 3)
  let coeff024 := direction 2 4 / (tight024 2 * tight024 4)
  have hmatch013 : coeff013 * (tight013 1 * tight013 3) = direction 1 3 := by
    dsimp only [coeff013]
    exact div_mul_cancel₀ _ (mul_ne_zero h013read1 h013read3)
  have hmatch014 : coeff014 * (tight014 1 * tight014 4) = direction 1 4 := by
    dsimp only [coeff014]
    exact div_mul_cancel₀ _ (mul_ne_zero h014read1 h014read4)
  have hmatch023 : coeff023 * (tight023 2 * tight023 3) = direction 2 3 := by
    dsimp only [coeff023]
    exact div_mul_cancel₀ _ (mul_ne_zero h023read2 h023read3)
  have hmatch024 : coeff024 * (tight024 2 * tight024 4) = direction 2 4 := by
    dsimp only [coeff024]
    exact div_mul_cancel₀ _ (mul_ne_zero h024read2 h024read4)

  have hrange03 : projection 0 1 * (coeff013 * (tight013 1 * tight013 3))
      + projection 0 2 * (coeff023 * (tight023 2 * tight023 3)) = 0 := by
    have hentry := congrFun (congrFun hrange 0) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_five] at hentry
    rw [hshared, hdiag, hpair43, ← hmatch013, ← hmatch023] at hentry
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using hentry
  have hrange33 : projection 3 1 * (coeff013 * (tight013 1 * tight013 3))
      + projection 3 2 * (coeff023 * (tight023 2 * tight023 3)) = 0 := by
    have hentry := congrFun (congrFun hrange 3) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_five] at hentry
    rw [hshared, hdiag, hpair43, ← hmatch013, ← hmatch023] at hentry
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using hentry
  let shared3 := coeff013 * (tight013 0 * tight013 3)
      + coeff023 * (tight023 0 * tight023 3)
  let diag3 := coeff013 * tight013 3 ^ 2 + coeff023 * tight023 3 ^ 2
  have hshared3eq :
      (projection 0 0 - weight 0) * shared3 + projection 0 3 * diag3 = 0 := by
    dsimp only [shared3, diag3]
    linear_combination
      (coeff013 * tight013 3) * h013_0
        + (coeff023 * tight023 3) * h023_0 - hrange03
  have hdiag3eq : projection 0 3 * shared3
      + (projection 3 3 - weight 3) * diag3 = 0 := by
    rw [← hprojectionEntry 3 0]
    dsimp only [shared3, diag3]
    linear_combination
      (coeff013 * tight013 3) * h013_3
        + (coeff023 * tight023 3) * h023_3 - hrange33
  have hminor3' : 0 < (projection 0 0 - weight 0)
      * (projection 3 3 - weight 3) - projection 0 3 ^ 2 := by
    simpa only [chartGapPairMinor] using hminor3
  obtain ⟨hshared3, hdiag3⟩ :=
    eq_zero_of_twoByTwo_kernel_of_det_pos hminor3' hshared3eq hdiag3eq

  have hrange04 : projection 0 1 * (coeff014 * (tight014 1 * tight014 4))
      + projection 0 2 * (coeff024 * (tight024 2 * tight024 4)) = 0 := by
    have hentry := congrFun (congrFun hrange 0) 4
    simp only [Matrix.mul_apply, Fin.sum_univ_five] at hentry
    rw [hshared, hdiag, hpair34, ← hmatch014, ← hmatch024] at hentry
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using hentry
  have hrange44 : projection 4 1 * (coeff014 * (tight014 1 * tight014 4))
      + projection 4 2 * (coeff024 * (tight024 2 * tight024 4)) = 0 := by
    have hentry := congrFun (congrFun hrange 4) 4
    simp only [Matrix.mul_apply, Fin.sum_univ_five] at hentry
    rw [hshared, hdiag, hpair34, ← hmatch014, ← hmatch024] at hentry
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using hentry
  let shared4 := coeff014 * (tight014 0 * tight014 4)
      + coeff024 * (tight024 0 * tight024 4)
  let diag4 := coeff014 * tight014 4 ^ 2 + coeff024 * tight024 4 ^ 2
  have hshared4eq :
      (projection 0 0 - weight 0) * shared4 + projection 0 4 * diag4 = 0 := by
    dsimp only [shared4, diag4]
    linear_combination
      (coeff014 * tight014 4) * h014_0
        + (coeff024 * tight024 4) * h024_0 - hrange04
  have hdiag4eq : projection 0 4 * shared4
      + (projection 4 4 - weight 4) * diag4 = 0 := by
    rw [← hprojectionEntry 4 0]
    dsimp only [shared4, diag4]
    linear_combination
      (coeff014 * tight014 4) * h014_4
        + (coeff024 * tight024 4) * h024_4 - hrange44
  have hminor4' : 0 < (projection 0 0 - weight 0)
      * (projection 4 4 - weight 4) - projection 0 4 ^ 2 := by
    simpa only [chartGapPairMinor] using hminor4
  obtain ⟨hshared4, hdiag4⟩ :=
    eq_zero_of_twoByTwo_kernel_of_det_pos hminor4' hshared4eq hdiag4eq

  have hrange01 : projection 0 3 * (coeff013 * (tight013 1 * tight013 3))
      + projection 0 4 * (coeff014 * (tight014 1 * tight014 4)) = 0 := by
    have hentry := congrFun (congrFun hrange 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_five] at hentry
    rw [hshared, hdiag, hpair21, ← hdirectionEntry 1 3,
      ← hdirectionEntry 1 4, ← hmatch013, ← hmatch014] at hentry
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using hentry
  have hrange11 : projection 1 3 * (coeff013 * (tight013 1 * tight013 3))
      + projection 1 4 * (coeff014 * (tight014 1 * tight014 4)) = 0 := by
    have hentry := congrFun (congrFun hrange 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_five] at hentry
    rw [hshared, hdiag, hpair21, ← hdirectionEntry 1 3,
      ← hdirectionEntry 1 4, ← hmatch013, ← hmatch014] at hentry
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using hentry
  let shared1 := coeff013 * (tight013 0 * tight013 1)
      + coeff014 * (tight014 0 * tight014 1)
  let diag1 := coeff013 * tight013 1 ^ 2 + coeff014 * tight014 1 ^ 2
  have hshared1eq :
      (projection 0 0 - weight 0) * shared1 + projection 0 1 * diag1 = 0 := by
    dsimp only [shared1, diag1]
    linear_combination
      (coeff013 * tight013 1) * h013_0
        + (coeff014 * tight014 1) * h014_0 - hrange01
  have hdiag1eq : projection 0 1 * shared1
      + (projection 1 1 - weight 1) * diag1 = 0 := by
    rw [← hprojectionEntry 1 0]
    dsimp only [shared1, diag1]
    linear_combination
      (coeff013 * tight013 1) * h013_1
        + (coeff014 * tight014 1) * h014_1 - hrange11
  have hminor1' : 0 < (projection 0 0 - weight 0)
      * (projection 1 1 - weight 1) - projection 0 1 ^ 2 := by
    simpa only [chartGapPairMinor] using hminor1
  obtain ⟨hshared1, hdiag1⟩ :=
    eq_zero_of_twoByTwo_kernel_of_det_pos hminor1' hshared1eq hdiag1eq

  have hrange02 : projection 0 3 * (coeff023 * (tight023 2 * tight023 3))
      + projection 0 4 * (coeff024 * (tight024 2 * tight024 4)) = 0 := by
    have hentry := congrFun (congrFun hrange 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_five] at hentry
    rw [hshared, hdiag, hpair12, ← hdirectionEntry 2 3,
      ← hdirectionEntry 2 4, ← hmatch023, ← hmatch024] at hentry
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using hentry
  have hrange22 : projection 2 3 * (coeff023 * (tight023 2 * tight023 3))
      + projection 2 4 * (coeff024 * (tight024 2 * tight024 4)) = 0 := by
    have hentry := congrFun (congrFun hrange 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_five] at hentry
    rw [hshared, hdiag, hpair12, ← hdirectionEntry 2 3,
      ← hdirectionEntry 2 4, ← hmatch023, ← hmatch024] at hentry
    simpa only [zero_mul, mul_zero, add_zero, zero_add] using hentry
  let shared2 := coeff023 * (tight023 0 * tight023 2)
      + coeff024 * (tight024 0 * tight024 2)
  let diag2 := coeff023 * tight023 2 ^ 2 + coeff024 * tight024 2 ^ 2
  have hshared2eq :
      (projection 0 0 - weight 0) * shared2 + projection 0 2 * diag2 = 0 := by
    dsimp only [shared2, diag2]
    linear_combination
      (coeff023 * tight023 2) * h023_0
        + (coeff024 * tight024 2) * h024_0 - hrange02
  have hdiag2eq : projection 0 2 * shared2
      + (projection 2 2 - weight 2) * diag2 = 0 := by
    rw [← hprojectionEntry 2 0]
    dsimp only [shared2, diag2]
    linear_combination
      (coeff023 * tight023 2) * h023_2
        + (coeff024 * tight024 2) * h024_2 - hrange22
  have hminor2' : 0 < (projection 0 0 - weight 0)
      * (projection 2 2 - weight 2) - projection 0 2 ^ 2 := by
    simpa only [chartGapPairMinor] using hminor2
  obtain ⟨hshared2, hdiag2⟩ :=
    eq_zero_of_twoByTwo_kernel_of_det_pos hminor2' hshared2eq hdiag2eq

  let diag0 := coeff013 * tight013 0 ^ 2 + coeff014 * tight014 0 ^ 2
      + coeff023 * tight023 0 ^ 2 + coeff024 * tight024 0 ^ 2
  have hdiag0eq : (projection 0 0 - weight 0) * diag0 = 0 := by
    dsimp only [diag0]
    linear_combination
      (coeff013 * tight013 0) * h013_0
        + (coeff014 * tight014 0) * h014_0
        + (coeff023 * tight023 0) * h023_0
        + (coeff024 * tight024 0) * h024_0
        - projection 0 1 * hshared1
        - projection 0 2 * hshared2
        - projection 0 3 * hshared3
        - projection 0 4 * hshared4
  have hsharedExcessNe : projection 0 0 - weight 0 ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul, zero_sub] at hminor1'
    nlinarith [sq_nonneg (projection 0 1)]
  have hdiag0 : diag0 = 0 :=
    (mul_eq_zero.mp hdiag0eq).resolve_left hsharedExcessNe

  have hentry00 : coeff013 * (tight013 0 * tight013 0)
      + coeff014 * (tight014 0 * tight014 0)
      + coeff023 * (tight023 0 * tight023 0)
      + coeff024 * (tight024 0 * tight024 0) = 0 := by
    simpa only [diag0, pow_two] using hdiag0
  have hentry01 : coeff013 * (tight013 0 * tight013 1)
      + coeff014 * (tight014 0 * tight014 1) = 0 := by
    simpa only [shared1] using hshared1
  have hentry02 : coeff023 * (tight023 0 * tight023 2)
      + coeff024 * (tight024 0 * tight024 2) = 0 := by
    simpa only [shared2] using hshared2
  have hentry03 : coeff013 * (tight013 0 * tight013 3)
      + coeff023 * (tight023 0 * tight023 3) = 0 := by
    simpa only [shared3] using hshared3
  have hentry04 : coeff014 * (tight014 0 * tight014 4)
      + coeff024 * (tight024 0 * tight024 4) = 0 := by
    simpa only [shared4] using hshared4
  have hentry11 : coeff013 * (tight013 1 * tight013 1)
      + coeff014 * (tight014 1 * tight014 1) = 0 := by
    simpa only [diag1, pow_two] using hdiag1
  have hentry22 : coeff023 * (tight023 2 * tight023 2)
      + coeff024 * (tight024 2 * tight024 2) = 0 := by
    simpa only [diag2, pow_two] using hdiag2
  have hentry33 : coeff013 * (tight013 3 * tight013 3)
      + coeff023 * (tight023 3 * tight023 3) = 0 := by
    simpa only [diag3, pow_two] using hdiag3
  have hentry44 : coeff014 * (tight014 4 * tight014 4)
      + coeff024 * (tight024 4 * tight024 4) = 0 := by
    simpa only [diag4, pow_two] using hdiag4
  have hmatch031 : coeff013 * (tight013 3 * tight013 1) = direction 3 1 := by
    rw [mul_comm (tight013 3), hmatch013, hdirectionEntry]
  have hmatch041 : coeff014 * (tight014 4 * tight014 1) = direction 4 1 := by
    rw [mul_comm (tight014 4), hmatch014, hdirectionEntry]
  have hmatch032 : coeff023 * (tight023 3 * tight023 2) = direction 3 2 := by
    rw [mul_comm (tight023 3), hmatch023, hdirectionEntry]
  have hmatch042 : coeff024 * (tight024 4 * tight024 2) = direction 4 2 := by
    rw [mul_comm (tight024 4), hmatch024, hdirectionEntry]

  let assembly := coeff013 • atomMatrix tight013
      + coeff014 • atomMatrix tight014
      + coeff023 • atomMatrix tight023
      + coeff024 • atomMatrix tight024
  have hassembly : direction = assembly := by
    ext row col
    fin_cases row <;> fin_cases col
    all_goals simp (config := { zeta := false }) only
      [assembly, Matrix.add_apply, Matrix.smul_apply, atomMatrix,
        Matrix.vecMulVec_apply, smul_eq_mul]
    · change direction 0 0 = coeff013 * (tight013 0 * tight013 0)
        + coeff014 * (tight014 0 * tight014 0)
        + coeff023 * (tight023 0 * tight023 0)
        + coeff024 * (tight024 0 * tight024 0)
      rw [hdiag]; linear_combination -hentry00
    · change direction 0 1 = coeff013 * (tight013 0 * tight013 1)
        + coeff014 * (tight014 0 * tight014 1)
        + coeff023 * (tight023 0 * tight023 1)
        + coeff024 * (tight024 0 * tight024 1)
      rw [hshared, h023_1, h024_1]; linear_combination -hentry01
    · change direction 0 2 = coeff013 * (tight013 0 * tight013 2)
        + coeff014 * (tight014 0 * tight014 2)
        + coeff023 * (tight023 0 * tight023 2)
        + coeff024 * (tight024 0 * tight024 2)
      rw [hshared, h013_2, h014_2]; linear_combination -hentry02
    · change direction 0 3 = coeff013 * (tight013 0 * tight013 3)
        + coeff014 * (tight014 0 * tight014 3)
        + coeff023 * (tight023 0 * tight023 3)
        + coeff024 * (tight024 0 * tight024 3)
      rw [hshared, h014_3, h024_3]; linear_combination -hentry03
    · change direction 0 4 = coeff013 * (tight013 0 * tight013 4)
        + coeff014 * (tight014 0 * tight014 4)
        + coeff023 * (tight023 0 * tight023 4)
        + coeff024 * (tight024 0 * tight024 4)
      rw [hshared, h013_4, h023_4]; linear_combination -hentry04
    · change direction 1 0 = coeff013 * (tight013 1 * tight013 0)
        + coeff014 * (tight014 1 * tight014 0)
        + coeff023 * (tight023 1 * tight023 0)
        + coeff024 * (tight024 1 * tight024 0)
      rw [hsharedCol, h023_1, h024_1]; linear_combination -hentry01
    · change direction 1 1 = coeff013 * (tight013 1 * tight013 1)
        + coeff014 * (tight014 1 * tight014 1)
        + coeff023 * (tight023 1 * tight023 1)
        + coeff024 * (tight024 1 * tight024 1)
      rw [hdiag, h023_1, h024_1]; linear_combination -hentry11
    · change direction 1 2 = coeff013 * (tight013 1 * tight013 2)
        + coeff014 * (tight014 1 * tight014 2)
        + coeff023 * (tight023 1 * tight023 2)
        + coeff024 * (tight024 1 * tight024 2)
      rw [hpair12, h013_2, h014_2, h023_1, h024_1]; ring
    · change direction 1 3 = coeff013 * (tight013 1 * tight013 3)
        + coeff014 * (tight014 1 * tight014 3)
        + coeff023 * (tight023 1 * tight023 3)
        + coeff024 * (tight024 1 * tight024 3)
      rw [h014_3, h023_1, h024_1]; linear_combination -hmatch013
    · change direction 1 4 = coeff013 * (tight013 1 * tight013 4)
        + coeff014 * (tight014 1 * tight014 4)
        + coeff023 * (tight023 1 * tight023 4)
        + coeff024 * (tight024 1 * tight024 4)
      rw [h013_4, h023_1, h024_1]; linear_combination -hmatch014
    · change direction 2 0 = coeff013 * (tight013 2 * tight013 0)
        + coeff014 * (tight014 2 * tight014 0)
        + coeff023 * (tight023 2 * tight023 0)
        + coeff024 * (tight024 2 * tight024 0)
      rw [hsharedCol, h013_2, h014_2]; linear_combination -hentry02
    · change direction 2 1 = coeff013 * (tight013 2 * tight013 1)
        + coeff014 * (tight014 2 * tight014 1)
        + coeff023 * (tight023 2 * tight023 1)
        + coeff024 * (tight024 2 * tight024 1)
      rw [hpair21, h013_2, h014_2, h023_1, h024_1]; ring
    · change direction 2 2 = coeff013 * (tight013 2 * tight013 2)
        + coeff014 * (tight014 2 * tight014 2)
        + coeff023 * (tight023 2 * tight023 2)
        + coeff024 * (tight024 2 * tight024 2)
      rw [hdiag, h013_2, h014_2]; linear_combination -hentry22
    · change direction 2 3 = coeff013 * (tight013 2 * tight013 3)
        + coeff014 * (tight014 2 * tight014 3)
        + coeff023 * (tight023 2 * tight023 3)
        + coeff024 * (tight024 2 * tight024 3)
      rw [h013_2, h014_2, h024_3]; linear_combination -hmatch023
    · change direction 2 4 = coeff013 * (tight013 2 * tight013 4)
        + coeff014 * (tight014 2 * tight014 4)
        + coeff023 * (tight023 2 * tight023 4)
        + coeff024 * (tight024 2 * tight024 4)
      rw [h013_2, h014_2, h023_4]; linear_combination -hmatch024
    · change direction 3 0 = coeff013 * (tight013 3 * tight013 0)
        + coeff014 * (tight014 3 * tight014 0)
        + coeff023 * (tight023 3 * tight023 0)
        + coeff024 * (tight024 3 * tight024 0)
      rw [hsharedCol, h014_3, h024_3]; linear_combination -hentry03
    · change direction 3 1 = coeff013 * (tight013 3 * tight013 1)
        + coeff014 * (tight014 3 * tight014 1)
        + coeff023 * (tight023 3 * tight023 1)
        + coeff024 * (tight024 3 * tight024 1)
      rw [h014_3, h023_1, h024_3]; linear_combination -hmatch031
    · change direction 3 2 = coeff013 * (tight013 3 * tight013 2)
        + coeff014 * (tight014 3 * tight014 2)
        + coeff023 * (tight023 3 * tight023 2)
        + coeff024 * (tight024 3 * tight024 2)
      rw [h013_2, h014_3, h024_3]; linear_combination -hmatch032
    · change direction 3 3 = coeff013 * (tight013 3 * tight013 3)
        + coeff014 * (tight014 3 * tight014 3)
        + coeff023 * (tight023 3 * tight023 3)
        + coeff024 * (tight024 3 * tight024 3)
      rw [hdiag, h014_3, h024_3]; linear_combination -hentry33
    · change direction 3 4 = coeff013 * (tight013 3 * tight013 4)
        + coeff014 * (tight014 3 * tight014 4)
        + coeff023 * (tight023 3 * tight023 4)
        + coeff024 * (tight024 3 * tight024 4)
      rw [hpair34, h013_4, h014_3, h023_4, h024_3]; ring
    · change direction 4 0 = coeff013 * (tight013 4 * tight013 0)
        + coeff014 * (tight014 4 * tight014 0)
        + coeff023 * (tight023 4 * tight023 0)
        + coeff024 * (tight024 4 * tight024 0)
      rw [hsharedCol, h013_4, h023_4]; linear_combination -hentry04
    · change direction 4 1 = coeff013 * (tight013 4 * tight013 1)
        + coeff014 * (tight014 4 * tight014 1)
        + coeff023 * (tight023 4 * tight023 1)
        + coeff024 * (tight024 4 * tight024 1)
      rw [h013_4, h023_4, h024_1]; linear_combination -hmatch041
    · change direction 4 2 = coeff013 * (tight013 4 * tight013 2)
        + coeff014 * (tight014 4 * tight014 2)
        + coeff023 * (tight023 4 * tight023 2)
        + coeff024 * (tight024 4 * tight024 2)
      rw [h013_4, h014_2, h023_4]; linear_combination -hmatch042
    · change direction 4 3 = coeff013 * (tight013 4 * tight013 3)
        + coeff014 * (tight014 4 * tight014 3)
        + coeff023 * (tight023 4 * tight023 3)
        + coeff024 * (tight024 4 * tight024 3)
      rw [hpair43, h013_4, h014_3, h023_4, h024_3]; ring
    · change direction 4 4 = coeff013 * (tight013 4 * tight013 4)
        + coeff014 * (tight014 4 * tight014 4)
        + coeff023 * (tight023 4 * tight023 4)
        + coeff024 * (tight024 4 * tight024 4)
      rw [hdiag, h013_4, h023_4]; linear_combination -hentry44

  have hcoeffSum : coeff013 + coeff014 + coeff023 + coeff024 = 0 := by
    have hunit013 : tight013 0 ^ 2 + tight013 1 ^ 2 + tight013 3 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_five, h013_2, h013_4, pow_two] using h013one
    have hunit014 : tight014 0 ^ 2 + tight014 1 ^ 2 + tight014 4 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_five, h014_2, h014_3, pow_two] using h014one
    have hunit023 : tight023 0 ^ 2 + tight023 2 ^ 2 + tight023 3 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_five, h023_1, h023_4, pow_two] using h023one
    have hunit024 : tight024 0 ^ 2 + tight024 2 ^ 2 + tight024 4 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_five, h024_1, h024_3, pow_two] using h024one
    have hd0 := hdiag0
    have hd1 := hdiag1
    have hd2 := hdiag2
    have hd3 := hdiag3
    have hd4 := hdiag4
    dsimp only [diag0] at hd0
    dsimp only [diag1] at hd1
    dsimp only [diag2] at hd2
    dsimp only [diag3] at hd3
    dsimp only [diag4] at hd4
    linear_combination
      -coeff013 * hunit013 - coeff014 * hunit014
        - coeff023 * hunit023 - coeff024 * hunit024
        + hd0 + hd1 + hd2 + hd3 + hd4

  have hsomeCoeff : coeff013 ≠ 0 ∨ coeff014 ≠ 0
      ∨ coeff023 ≠ 0 ∨ coeff024 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hcoeff013Zero, hcoeff014Zero, hcoeff023Zero, hcoeff024Zero⟩
    apply hdirectionNe
    rw [hassembly]
    simp [assembly, hcoeff013Zero, hcoeff014Zero, hcoeff023Zero, hcoeff024Zero]
  have hcoeff013 : coeff013 ≠ 0 := by
    rcases hsomeCoeff with hne | hne | hne | hne
    · exact hne
    · exact first_coeff_ne_zero_of_second_of_square_balance hne h014read1 hdiag1
    · exact first_coeff_ne_zero_of_second_of_square_balance hne h023read3 hdiag3
    · have hcoeff023 : coeff023 ≠ 0 :=
        first_coeff_ne_zero_of_second_of_square_balance hne h024read2 hdiag2
      exact first_coeff_ne_zero_of_second_of_square_balance
        hcoeff023 h023read3 hdiag3
  have hcoeff014 : coeff014 ≠ 0 :=
    second_coeff_ne_zero_of_first_of_square_balance hcoeff013 h013read1 hdiag1
  have hcoeff023 : coeff023 ≠ 0 :=
    second_coeff_ne_zero_of_first_of_square_balance hcoeff013 h013read3 hdiag3
  have hcoeff024 : coeff024 ≠ 0 :=
    second_coeff_ne_zero_of_first_of_square_balance hcoeff023 h023read2 hdiag2
  have hsignRow : coeff013 * coeff014 < 0 :=
    coeff_mul_coeff_neg_of_square_balance hcoeff013 h013read1 h014read1 hdiag1
  have hsignCol : coeff013 * coeff023 < 0 :=
    coeff_mul_coeff_neg_of_square_balance hcoeff013 h013read3 h023read3 hdiag3
  have hsignFar : 0 < coeff013 * coeff024 := by
    rcases lt_or_gt_of_ne hcoeff013 with h013neg | h013pos
    · have h023pos : 0 < coeff023 := by
        rcases (mul_neg_iff.mp hsignCol) with hcase | hcase
        · linarith
        · exact hcase.2
      have h024neg : coeff024 < 0 := by
        have hsign := coeff_mul_coeff_neg_of_square_balance
          hcoeff023 h023read2 h024read2 hdiag2
        rcases (mul_neg_iff.mp hsign) with hcase | hcase
        · exact hcase.2
        · linarith
      exact mul_pos_of_neg_of_neg h013neg h024neg
    · have h023neg : coeff023 < 0 := by
        rcases (mul_neg_iff.mp hsignCol) with hcase | hcase
        · exact hcase.2
        · linarith
      have h024pos : 0 < coeff024 := by
        have hsign := coeff_mul_coeff_neg_of_square_balance
          hcoeff023 h023read2 h024read2 hdiag2
        rcases (mul_neg_iff.mp hsign) with hcase | hcase
        · linarith
        · exact hcase.2
      exact mul_pos h013pos h024pos
  exact ⟨coeff013, coeff014, coeff023, coeff024,
    hassembly, hcoeffSum, hsignRow, hsignCol, hsignFar⟩

end Gtz
