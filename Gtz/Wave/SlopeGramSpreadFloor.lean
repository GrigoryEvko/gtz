import Gtz.Wave.SingleAtomMassFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The spread floor of the pseudo-inverse mass at count six

The count-six rung is the one inequality `1/3 - v < mass`
(`Gtz/Wave/SingleAtomTraceForm.lean`).  The mass is a sum over the six atoms and the six argmax
blocks.  This module groups it by BLOCK instead: at one block the six slope images make a
GRAM MATRIX, and the pseudo-inverse form of the block reads that Gram alone.

## What is here

* `slopeGramOf`: the Gram matrix of a family of images on one block.
* `traceSpreadTwo`: the squared Frobenius norm of the traceless part of a matrix on a
  two-dimensional plane, in traces only.
* `trace_mul_le_sqrt_of_symmetric`: the Cauchy-Schwarz inequality of the Frobenius product.
* `traceSpreadFloor_le_sum_dotProduct_inv_mulVec`: **THE SPREAD FLOOR.**  The pseudo-inverse
  forms of the images on one block add up to at least
  `(tr M tr U / 2 - sqrt(spread M * spread U)) / e`.
* `sum_traceSpreadFloor_le_pseudoInverseMass`: the multiplier sum of the block floors is at
  most the mass.
* `SlopeGramSpreadLawSixThree` and `isSixThreeActiveCountExcluded_six_of_spreadLaw`: the law
  and the count-six rung from it.

## Why this floor

The floor is the sharpest bound on `tr(M⁺U)` that the two spectra alone give: with `l` the
eigenvalues of the block gap and `U` those of the Gram, both on the plane orthogonal to the
tight vector, it is `U_max / l_max + U_min / l_min`.  The second term sees the ANISOTROPY of
the block.  A block with a small `l_min` carries a large mass, and this floor knows it, while
the largest-eigenvalue floor and the trace floor do not.

The measured record is `scratchpad/fakecrux/logs/ya_mass.log` and `ya_pop.log`, at 256 bits.
The floor total exceeds `1/3 - v` at 22 of the 22 stationary count-six level points of ledger
7z-av, at 22 of 22 of their level flips, and at 948 further stationary count-six level points
of the real and complex censuses, with least margin `2.7e-02`.  It is below `1/3 - v` at the
trine and at the count-14 crux, which are strict minima, as every true lower bound of the mass
must be.  At the flip of point 15, where every earlier closed-form floor fails, this floor
gives `24.458` against the threshold `0.310`.

## What is not here

The inequality.  No mechanism bounds the floor total from below.
-/

namespace Gtz

open Matrix

/-! ## 1. Traces of products of symmetric matrices -/

/-- The entries of a symmetric matrix are symmetric. -/
theorem entry_symm_of_transpose_eq {mat : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : matᵀ = mat)
    (rowIndex colIndex : Fin 6) : mat colIndex rowIndex = mat rowIndex colIndex := by
  have hentry := congr_fun (congr_fun hsymm rowIndex) colIndex
  simpa [Matrix.transpose_apply] using hentry

/-- **THE FROBENIUS PRODUCT.**  With a symmetric right factor the trace of a product is the sum
of the entrywise products. -/
theorem trace_mul_eq_sum_entry_mul {left right : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : rightᵀ = right) :
    Matrix.trace (left * right) = ∑ rowIndex, ∑ colIndex, left rowIndex colIndex
      * right rowIndex colIndex := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun rowIndex _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun colIndex _ => ?_
  rw [entry_symm_of_transpose_eq hsymm rowIndex colIndex]

/-- The Frobenius square of a symmetric matrix is a sum of squares, and so is nonnegative. -/
theorem trace_mul_self_nonneg {mat : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : matᵀ = mat) :
    0 ≤ Matrix.trace (mat * mat) := by
  rw [trace_mul_eq_sum_entry_mul hsymm]
  refine Finset.sum_nonneg fun rowIndex _ => Finset.sum_nonneg fun colIndex _ => ?_
  exact mul_self_nonneg _

/-- A sum over pairs is a double sum. -/
theorem sum_prod_entry (entry : Fin 6 → Fin 6 → ℝ) :
    ∑ pair : Fin 6 × Fin 6, entry pair.1 pair.2
      = ∑ rowIndex, ∑ colIndex, entry rowIndex colIndex :=
  Fintype.sum_prod_type (f := fun pair : Fin 6 × Fin 6 => entry pair.1 pair.2)

/-- **CAUCHY-SCHWARZ FOR THE FROBENIUS PRODUCT** of two symmetric matrices. -/
theorem trace_mul_le_sqrt_of_symmetric {left right : Matrix (Fin 6) (Fin 6) ℝ}
    (hleft : leftᵀ = left) (hright : rightᵀ = right) :
    Matrix.trace (left * right)
      ≤ Real.sqrt (Matrix.trace (left * left) * Matrix.trace (right * right)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6 × Fin 6))
    (fun pair => left pair.1 pair.2) (fun pair => right pair.1 pair.2)
  have hleftSum : ∑ pair : Fin 6 × Fin 6, left pair.1 pair.2 ^ 2
      = Matrix.trace (left * left) := by
    rw [sum_prod_entry (fun rowIndex colIndex => left rowIndex colIndex ^ 2),
      trace_mul_eq_sum_entry_mul hleft]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => pow_two _
  have hrightSum : ∑ pair : Fin 6 × Fin 6, right pair.1 pair.2 ^ 2
      = Matrix.trace (right * right) := by
    rw [sum_prod_entry (fun rowIndex colIndex => right rowIndex colIndex ^ 2),
      trace_mul_eq_sum_entry_mul hright]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => pow_two _
  have hprodSum : ∑ pair : Fin 6 × Fin 6, left pair.1 pair.2 * right pair.1 pair.2
      = Matrix.trace (left * right) := by
    rw [sum_prod_entry (fun rowIndex colIndex => left rowIndex colIndex * right rowIndex colIndex),
      trace_mul_eq_sum_entry_mul hright]
  rw [hleftSum, hrightSum, hprodSum] at hcs
  refine le_trans (le_abs_self _) ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs


/-! ## 2. The Gram matrix of a family of images -/

/-- **THE GRAM MATRIX OF A FAMILY OF IMAGES**: the sum of the rank-one atoms of the images.  At
one argmax block the six single-atom slope images make this matrix, and the pseudo-inverse form
of the block reads it alone. -/
noncomputable def slopeGramOf (image : Fin 6 → (Fin 6 → ℝ)) : Matrix (Fin 6) (Fin 6) ℝ :=
  ∑ atomIndex, atomMatrix (image atomIndex)

/-- The Gram matrix is symmetric. -/
theorem slopeGramOf_transpose (image : Fin 6 → (Fin 6 → ℝ)) :
    (slopeGramOf image)ᵀ = slopeGramOf image := by
  rw [slopeGramOf, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun atomIndex _ => atomMatrix_transpose _

/-- **THE TRACE OF THE GRAM MATRIX** is the sum of the squared lengths of the images. -/
theorem trace_slopeGramOf (image : Fin 6 → (Fin 6 → ℝ)) :
    Matrix.trace (slopeGramOf image) = ∑ atomIndex, image atomIndex ⬝ᵥ image atomIndex := by
  rw [slopeGramOf, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [trace_atomMatrix, leverageOf, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => pow_two _

/-- **THE TRACE OF A MATRIX AGAINST THE GRAM MATRIX** is the sum of the quadratic forms of the
images. -/
theorem trace_mul_slopeGramOf (mat : Matrix (Fin 6) (Fin 6) ℝ) (image : Fin 6 → (Fin 6 → ℝ)) :
    Matrix.trace (mat * slopeGramOf image)
      = ∑ atomIndex, image atomIndex ⬝ᵥ (mat *ᵥ image atomIndex) := by
  rw [slopeGramOf, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun atomIndex _ => trace_mul_atomMatrix mat (image atomIndex)

/-- **THE GRAM MATRIX APPLIED TO A VECTOR**: the images weighted by their pairings. -/
theorem slopeGramOf_mulVec (image : Fin 6 → (Fin 6 → ℝ)) (vec : Fin 6 → ℝ) :
    slopeGramOf image *ᵥ vec = ∑ atomIndex, (image atomIndex ⬝ᵥ vec) • image atomIndex := by
  rw [slopeGramOf, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun atomIndex _ => atomMatrix_mulVec_eq_dotProduct_smul _ _

/-- **THE FROBENIUS SQUARE OF THE GRAM MATRIX** is the sum of the squared pairings of the images.
With `trace_slopeGramOf` this makes the spread of the Gram matrix a function of the pairings
alone. -/
theorem trace_slopeGramOf_mul_self (image : Fin 6 → (Fin 6 → ℝ)) :
    Matrix.trace (slopeGramOf image * slopeGramOf image)
      = ∑ firstAtom, ∑ secondAtom, (image firstAtom ⬝ᵥ image secondAtom) ^ 2 := by
  rw [trace_mul_slopeGramOf]
  refine Finset.sum_congr rfl fun firstAtom _ => ?_
  rw [slopeGramOf_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun secondAtom _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (image secondAtom) (image firstAtom), pow_two]

/-- A matrix that fixes a vector absorbs its rank-one atom on the left. -/
theorem mul_atomMatrix_of_mulVec_eq {mat : Matrix (Fin 6) (Fin 6) ℝ} {vec : Fin 6 → ℝ}
    (hfix : mat *ᵥ vec = vec) : mat * atomMatrix vec = atomMatrix vec := by
  ext rowIndex colIndex
  have hentry : (mat * atomMatrix vec) rowIndex colIndex
      = (mat *ᵥ vec) rowIndex * vec colIndex := by
    simp only [Matrix.mul_apply, atomMatrix, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hentry, hfix]
  simp only [atomMatrix, Matrix.vecMulVec_apply]

/-- A symmetric matrix that fixes a vector absorbs its rank-one atom on the right. -/
theorem atomMatrix_mul_of_mulVec_eq {mat : Matrix (Fin 6) (Fin 6) ℝ} {vec : Fin 6 → ℝ}
    (hsymm : matᵀ = mat) (hfix : mat *ᵥ vec = vec) : atomMatrix vec * mat = atomMatrix vec := by
  have hleft := mul_atomMatrix_of_mulVec_eq hfix
  have htranspose : (mat * atomMatrix vec)ᵀ = (atomMatrix vec)ᵀ := by rw [hleft]
  rw [Matrix.transpose_mul, atomMatrix_transpose, hsymm] at htranspose
  exact htranspose

/-- A matrix that fixes every image absorbs the Gram matrix on the left. -/
theorem mul_slopeGramOf_of_mulVec_eq {mat : Matrix (Fin 6) (Fin 6) ℝ}
    {image : Fin 6 → (Fin 6 → ℝ)} (hfix : ∀ atomIndex, mat *ᵥ image atomIndex = image atomIndex) :
    mat * slopeGramOf image = slopeGramOf image := by
  rw [slopeGramOf, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun atomIndex _ => mul_atomMatrix_of_mulVec_eq (hfix atomIndex)

/-- A symmetric matrix that fixes every image absorbs the Gram matrix on the right. -/
theorem slopeGramOf_mul_of_mulVec_eq {mat : Matrix (Fin 6) (Fin 6) ℝ}
    (hsymm : matᵀ = mat) {image : Fin 6 → (Fin 6 → ℝ)}
    (hfix : ∀ atomIndex, mat *ᵥ image atomIndex = image atomIndex) :
    slopeGramOf image * mat = slopeGramOf image := by
  rw [slopeGramOf, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun atomIndex _ =>
    atomMatrix_mul_of_mulVec_eq hsymm (hfix atomIndex)

/-! ## 3. The spread of a matrix on a plane -/

/-- **THE SPREAD OF A MATRIX ON A PLANE**: the squared Frobenius norm of the traceless part of a
matrix that lives on a two-dimensional plane, `tr(X X) - (tr X)^2 / 2`. -/
noncomputable def traceSpreadTwo (mat : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  Matrix.trace (mat * mat) - Matrix.trace mat ^ 2 / 2

/-- **THE TRACE OF A PRODUCT OF TWO TRACELESS PARTS.**  With a projector that absorbs the left
factor on the right and the right factor on the left, the trace of the product of the two
shifted matrices has this closed form. -/
theorem trace_tracelessPair {left right proj : Matrix (Fin 6) (Fin 6) ℝ} (leftShift rightShift : ℝ)
    (hleftProj : left * proj = left) (hprojRight : proj * right = right)
    (hprojSq : proj * proj = proj) :
    Matrix.trace ((left - leftShift • proj) * (right - rightShift • proj))
      = Matrix.trace (left * right) - rightShift * Matrix.trace left
        - leftShift * Matrix.trace right + leftShift * rightShift * Matrix.trace proj := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hleftProj,
    hprojRight, hprojSq, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring


/-- **THE SPREAD BOUND.**  For two symmetric matrices that a common projector of trace two
absorbs on both sides, the Frobenius product is at most half the product of the traces plus the
square root of the product of the spreads.  This is Cauchy-Schwarz on the traceless parts. -/
theorem trace_mul_le_half_mul_trace_add_sqrt {left right proj : Matrix (Fin 6) (Fin 6) ℝ}
    (hleftSymm : leftᵀ = left) (hrightSymm : rightᵀ = right) (hprojSymm : projᵀ = proj)
    (hleftProj : left * proj = left) (hprojLeft : proj * left = left)
    (hrightProj : right * proj = right) (hprojRight : proj * right = right)
    (hprojSq : proj * proj = proj) (htraceProj : Matrix.trace proj = 2) :
    Matrix.trace (left * right)
      ≤ Matrix.trace left * Matrix.trace right / 2
        + Real.sqrt (traceSpreadTwo left * traceSpreadTwo right) := by
  have hleftShift : (left - (Matrix.trace left / 2) • proj)ᵀ
      = left - (Matrix.trace left / 2) • proj := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hleftSymm, hprojSymm]
  have hrightShift : (right - (Matrix.trace right / 2) • proj)ᵀ
      = right - (Matrix.trace right / 2) • proj := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hrightSymm, hprojSymm]
  have hleftSquare : Matrix.trace ((left - (Matrix.trace left / 2) • proj)
        * (left - (Matrix.trace left / 2) • proj)) = traceSpreadTwo left := by
    rw [trace_tracelessPair _ _ hleftProj hprojLeft hprojSq, htraceProj, traceSpreadTwo]
    ring
  have hrightSquare : Matrix.trace ((right - (Matrix.trace right / 2) • proj)
        * (right - (Matrix.trace right / 2) • proj)) = traceSpreadTwo right := by
    rw [trace_tracelessPair _ _ hrightProj hprojRight hprojSq, htraceProj, traceSpreadTwo]
    ring
  have hcross : Matrix.trace ((left - (Matrix.trace left / 2) • proj)
        * (right - (Matrix.trace right / 2) • proj))
      = Matrix.trace (left * right) - Matrix.trace left * Matrix.trace right / 2 := by
    rw [trace_tracelessPair _ _ hleftProj hprojRight hprojSq, htraceProj]
    ring
  have hbound := trace_mul_le_sqrt_of_symmetric hleftShift hrightShift
  rw [hleftSquare, hrightSquare, hcross] at hbound
  linarith

/-- **THE SPREAD IS NONNEGATIVE** for a matrix that a projector of trace two absorbs on both
sides: it is the Frobenius square of the traceless part. -/
theorem traceSpreadTwo_nonneg {mat proj : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : matᵀ = mat)
    (hprojSymm : projᵀ = proj) (hmatProj : mat * proj = mat) (hprojMat : proj * mat = mat)
    (hprojSq : proj * proj = proj) (htraceProj : Matrix.trace proj = 2) :
    0 ≤ traceSpreadTwo mat := by
  have hshift : (mat - (Matrix.trace mat / 2) • proj)ᵀ = mat - (Matrix.trace mat / 2) • proj := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hsymm, hprojSymm]
  have hsquare : Matrix.trace ((mat - (Matrix.trace mat / 2) • proj)
      * (mat - (Matrix.trace mat / 2) • proj)) = traceSpreadTwo mat := by
    rw [trace_tracelessPair _ _ hmatProj hprojMat hprojSq, htraceProj, traceSpreadTwo]
    ring
  rw [← hsquare]
  exact trace_mul_self_nonneg hshift

/-! ## 4. The spread floor of one block -/

/-- **THE SPREAD FLOOR OF ONE BLOCK**:
`(tr M tr U / 2 - sqrt(spread M * spread U)) / e`, with `M` the masked block gap, `U` the Gram
matrix of the images and `e` the second invariant of the block. -/
noncomputable def traceSpreadFloor (gap : Matrix (Fin 6) (Fin 6) ℝ) (triple : Finset (Fin 6))
    (image : Fin 6 → (Fin 6 → ℝ)) (secondInvariant : ℝ) : ℝ :=
  (Matrix.trace (tripleMask gap triple) * Matrix.trace (slopeGramOf image) / 2
      - Real.sqrt (traceSpreadTwo (tripleMask gap triple) * traceSpreadTwo (slopeGramOf image)))
    / secondInvariant

/-- **THE SPREAD OF THE MASKED BLOCK IN ENTRIES.**  With `trace_slopeGramOf_mul_self` and
`trace_slopeGramOf` this makes the spread floor a function of the entries of the block gap and
of the pairings of the images alone.  No eigenvalue and no inverse enters the formula. -/
theorem traceSpreadTwo_tripleMask_eq (gap : Matrix (Fin 6) (Fin 6) ℝ) (triple : Finset (Fin 6))
    (hsymm : gapᵀ = gap) :
    traceSpreadTwo (tripleMask gap triple)
      = (∑ rowIndex, ∑ colIndex, tripleMask gap triple rowIndex colIndex ^ 2)
        - Matrix.trace (tripleMask gap triple) ^ 2 / 2 := by
  rw [traceSpreadTwo, trace_mul_eq_sum_entry_mul (tripleMask_transpose hsymm triple)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (pow_two _).symm

/-- **THE TRACE OF THE BLOCK PROJECTOR IS TWO**: three atoms in the block, one unit tight
direction removed. -/
theorem trace_tripleProjector {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {tightVec : Fin 6 → ℝ} (hunit : tightVec ⬝ᵥ tightVec = 1) :
    Matrix.trace (tripleProjector triple tightVec) = 2 := by
  have hlever : leverageOf tightVec = 1 := by
    rw [leverageOf, ← hunit, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => pow_two _
  have hindicator : ∑ atomIndex : Fin 6, (if atomIndex ∈ triple then (1 : ℝ) else 0)
      = (3 : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    norm_num
  rw [tripleProjector, Matrix.trace_sub, Matrix.trace_diagonal, trace_atomMatrix, hlever,
    hindicator]
  norm_num

/-- **THE BLOCK FORM OF THE MASS.**  At one block the pseudo-inverse forms of images that are
supported on the block and orthogonal to the tight direction add up to
`(tr M tr U - tr(M U)) / e`, with `M` the masked block gap and `U` the Gram matrix of the
images.  The Gram matrix carries every atom at once, and no eigenvector enters. -/
theorem sum_dotProduct_closedFormPseudoInverse_eq_traceForm
    {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (secondInvariant : ℝ) {image : Fin 6 → (Fin 6 → ℝ)}
    (himageSupp : ∀ atomIndex blockIndex : Fin 6, blockIndex ∉ triple →
      image atomIndex blockIndex = 0)
    (himageOrth : ∀ atomIndex : Fin 6, tightVec ⬝ᵥ image atomIndex = 0) :
    ∑ atomIndex, image atomIndex
        ⬝ᵥ (closedFormPseudoInverse gap triple tightVec secondInvariant *ᵥ image atomIndex)
      = (Matrix.trace (tripleMask gap triple) * Matrix.trace (slopeGramOf image)
          - Matrix.trace (tripleMask gap triple * slopeGramOf image)) / secondInvariant := by
  have hterm : ∀ atomIndex : Fin 6, image atomIndex
      ⬝ᵥ (closedFormPseudoInverse gap triple tightVec secondInvariant *ᵥ image atomIndex)
      = (Matrix.trace (tripleMask gap triple) * (image atomIndex ⬝ᵥ image atomIndex)
          - image atomIndex ⬝ᵥ (tripleMask gap triple *ᵥ image atomIndex)) / secondInvariant :=
    fun atomIndex => by
      rw [dotProduct_closedFormPseudoInverse_mulVec secondInvariant (himageSupp atomIndex)
        (himageOrth atomIndex), dotProduct_tripleMask_mulVec (himageSupp atomIndex)]
  rw [Finset.sum_congr rfl fun atomIndex _ => hterm atomIndex, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← trace_slopeGramOf,
    ← trace_mul_slopeGramOf (tripleMask gap triple) image]

/-- **THE SPREAD FLOOR IS A LOWER BOUND OF THE BLOCK MASS.**  At a block with a positive second
invariant, the pseudo-inverse forms of images that are supported on the block and orthogonal to
the tight direction add up to at least the spread floor. -/
theorem traceSpreadFloor_le_sum_dotProduct_closedFormPseudoInverse
    {gap : Matrix (Fin 6) (Fin 6) ℝ} (hsymm : gapᵀ = gap)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {tightVec : Fin 6 → ℝ} (hunit : tightVec ⬝ᵥ tightVec = 1)
    (hsupp : ∀ atomIndex : Fin 6, atomIndex ∉ triple → tightVec atomIndex = 0)
    (hkernel : ∀ atomIndex ∈ triple, (gap *ᵥ tightVec) atomIndex = 0)
    {secondInvariant : ℝ} (hpos : 0 < secondInvariant)
    {image : Fin 6 → (Fin 6 → ℝ)}
    (himageSupp : ∀ atomIndex blockIndex : Fin 6, blockIndex ∉ triple →
      image atomIndex blockIndex = 0)
    (himageOrth : ∀ atomIndex : Fin 6, tightVec ⬝ᵥ image atomIndex = 0) :
    traceSpreadFloor gap triple image secondInvariant
      ≤ ∑ atomIndex, image atomIndex
          ⬝ᵥ (closedFormPseudoInverse gap triple tightVec secondInvariant *ᵥ image atomIndex) := by
  have hmaskSymm := tripleMask_transpose hsymm triple
  have hprojSymm := tripleProjector_transpose triple tightVec
  have hgramSymm := slopeGramOf_transpose image
  have hmaskProj := tripleMask_mul_tripleProjector hsymm hsupp hkernel
  have hprojMask := tripleProjector_mul_tripleMask hsymm hsupp hkernel
  have hprojSq := tripleProjector_mul_self hunit hsupp
  have hfix : ∀ atomIndex : Fin 6,
      tripleProjector triple tightVec *ᵥ image atomIndex = image atomIndex := fun atomIndex =>
    tripleProjector_mulVec_of_orthogonal (himageSupp atomIndex) (himageOrth atomIndex)
  have hprojGram := mul_slopeGramOf_of_mulVec_eq hfix
  have hgramProj := slopeGramOf_mul_of_mulVec_eq hprojSymm hfix
  have htraceProj := trace_tripleProjector hcard hunit
  have hspread := trace_mul_le_half_mul_trace_add_sqrt hmaskSymm hgramSymm hprojSymm hmaskProj
    hprojMask hgramProj hprojGram hprojSq htraceProj
  have hmass := sum_dotProduct_closedFormPseudoInverse_eq_traceForm (gap := gap) (triple := triple)
    (tightVec := tightVec) secondInvariant himageSupp himageOrth
  rw [traceSpreadFloor, hmass]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le


/-! ## 5. The spread floor of the mass at count six -/

/-- **THE SLOPE IMAGE OF ONE ATOM ON ONE BLOCK**, restricted to the block. -/
noncomputable def blockSlopeImage (point : ChartPoint 6 3) (triple : Finset (Fin 6))
    (tightVec : Fin 6 → ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) (atomIndex : Fin 6) : Fin 6 → ℝ :=
  tripleRestrict triple (chartSlopeMatrix point.chart
    (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex) *ᵥ tightVec)

/-- **THE SLOPE GRAM OF ONE ARGMAX BLOCK**: the Gram matrix of the six single-atom slope images
of that block. -/
noncomputable def blockSlopeGram (point : ChartPoint 6 3) (triple : Finset (Fin 6))
    (tightVec : Fin 6 → ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  slopeGramOf (blockSlopeImage point triple tightVec weightDir)

/-- **THE SPREAD FLOOR OF THE MASS**: the multiplier sum of the block spread floors of the six
single-atom slope images. -/
noncomputable def spreadFloorTotal (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (secondInvariant : Finset (Fin 6) → ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ triple ∈ family, multiplier triple
    * traceSpreadFloor (chartShiftedGap point.chart point.weight (chartObjective point)) triple
        (blockSlopeImage point triple (tightDir triple) weightDir) (secondInvariant triple)

/-- **THE SPREAD FLOOR OF THE MASS IS A LOWER BOUND.**  With flat single-atom pairs, nonnegative
multipliers, positive second invariants and closed-form pseudo-inverse data, the multiplier sum
of the block spread floors is at most the mass. -/
theorem spreadFloorTotal_le_pseudoInverseMass (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} (weightDir : Fin 6 → Fin 6 → ℝ)
    {secondInvariant : Finset (Fin 6) → ℝ}
    (hcard : ∀ triple ∈ family, triple.card = 3)
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hsecond : ∀ triple ∈ family, 0 < secondInvariant triple)
    (hflat : ∀ atomIndex : Fin 6, ∀ triple ∈ family,
      chartFlatFunctional point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
        (weightDir atomIndex) (tightDir triple) = 0)
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple)
        (closedFormPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
          triple (tightDir triple) (secondInvariant triple))) :
    spreadFloorTotal point family multiplier tightDir secondInvariant weightDir
      ≤ pseudoInverseMass point family multiplier tightDir
          (fun triple => closedFormPseudoInverse
            (chartShiftedGap point.chart point.weight (chartObjective point)) triple
            (tightDir triple) (secondInvariant triple)) weightDir := by
  rw [spreadFloorTotal, pseudoInverseMass, Finset.sum_comm]
  refine Finset.sum_le_sum fun triple hmem => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hnonneg triple hmem)
  have hrestrict : ∀ atomIndex : Fin 6,
      (chartSlopeMatrix point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
          (weightDir atomIndex) *ᵥ tightDir triple)
        ⬝ᵥ (closedFormPseudoInverse (chartShiftedGap point.chart point.weight
              (chartObjective point)) triple (tightDir triple) (secondInvariant triple)
          *ᵥ (chartSlopeMatrix point.chart
              (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex)
              *ᵥ tightDir triple))
      = blockSlopeImage point triple (tightDir triple) weightDir atomIndex
        ⬝ᵥ (closedFormPseudoInverse (chartShiftedGap point.chart point.weight
              (chartObjective point)) triple (tightDir triple) (secondInvariant triple)
          *ᵥ blockSlopeImage point triple (tightDir triple) weightDir atomIndex) := fun atomIndex =>
    dotProduct_inv_mulVec_eq_tripleRestrict (hpi triple hmem) _
  rw [Finset.sum_congr rfl fun atomIndex _ => hrestrict atomIndex]
  refine traceSpreadFloor_le_sum_dotProduct_closedFormPseudoInverse
    (transpose_chartShiftedGap point.isSymmetric _ _) (hcard triple hmem) (htight triple hmem).isUnit
    (htight triple hmem).hasSupport
    (fun atomIndex hin => shiftedGap_mulVec_tight_apply (htight triple hmem) hin)
    (hsecond triple hmem) (fun atomIndex blockIndex hnot => ?_) fun atomIndex => ?_
  · exact tripleRestrict_apply_of_not _ hnot
  · rw [blockSlopeImage, dotProduct_tripleRestrict_of_support (htight triple hmem).hasSupport]
    exact hflat atomIndex triple hmem


/-- **THE MASS IN THE BLOCK FORM.**  With flat single-atom pairs and closed-form pseudo-inverse
data the mass is the multiplier sum over the argmax blocks of
`(tr M_T tr U_T - tr(M_T U_T)) / e_T`.  The tree carried the mass as a sum over the 36 pairs of
one atom and one block (`pseudoInverseMass_closedForm_eq`).  This reading has six terms, one for
each block, and every term is a trace of the block gap against the slope Gram. -/
theorem pseudoInverseMass_blockForm_eq (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} (multiplier : Finset (Fin 6) → ℝ)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} (weightDir : Fin 6 → Fin 6 → ℝ)
    (secondInvariant : Finset (Fin 6) → ℝ)
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hflat : ∀ atomIndex : Fin 6, ∀ triple ∈ family,
      chartFlatFunctional point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
        (weightDir atomIndex) (tightDir triple) = 0)
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple)
        (closedFormPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
          triple (tightDir triple) (secondInvariant triple))) :
    pseudoInverseMass point family multiplier tightDir
        (fun triple => closedFormPseudoInverse
          (chartShiftedGap point.chart point.weight (chartObjective point)) triple
          (tightDir triple) (secondInvariant triple)) weightDir
      = ∑ triple ∈ family, multiplier triple
          * ((Matrix.trace (tripleMask (chartShiftedGap point.chart point.weight
                  (chartObjective point)) triple)
                * Matrix.trace (blockSlopeGram point triple (tightDir triple) weightDir)
              - Matrix.trace (tripleMask (chartShiftedGap point.chart point.weight
                    (chartObjective point)) triple
                  * blockSlopeGram point triple (tightDir triple) weightDir))
            / secondInvariant triple) := by
  rw [pseudoInverseMass, Finset.sum_comm]
  refine Finset.sum_congr rfl fun triple hmem => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hrestrict : ∀ atomIndex : Fin 6,
      (chartSlopeMatrix point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
          (weightDir atomIndex) *ᵥ tightDir triple)
        ⬝ᵥ (closedFormPseudoInverse (chartShiftedGap point.chart point.weight
              (chartObjective point)) triple (tightDir triple) (secondInvariant triple)
          *ᵥ (chartSlopeMatrix point.chart
              (diagonalInducedSkew point.chart (Pi.single atomIndex 1)) (weightDir atomIndex)
              *ᵥ tightDir triple))
      = blockSlopeImage point triple (tightDir triple) weightDir atomIndex
        ⬝ᵥ (closedFormPseudoInverse (chartShiftedGap point.chart point.weight
              (chartObjective point)) triple (tightDir triple) (secondInvariant triple)
          *ᵥ blockSlopeImage point triple (tightDir triple) weightDir atomIndex) := fun atomIndex =>
    dotProduct_inv_mulVec_eq_tripleRestrict (hpi triple hmem) _
  rw [Finset.sum_congr rfl fun atomIndex _ => hrestrict atomIndex, blockSlopeGram]
  exact sum_dotProduct_closedFormPseudoInverse_eq_traceForm (secondInvariant triple)
    (fun _atomIndex _blockIndex hnot => tripleRestrict_apply_of_not _ hnot)
    fun atomIndex => by
      rw [blockSlopeImage, dotProduct_tripleRestrict_of_support (htight triple hmem).hasSupport]
      exact hflat atomIndex triple hmem

/-! ## 6. The spread law and the count-six rung -/

/-- **CLOSED-FORM PSEUDO-INVERSE DATA AT COUNT SIX**: at every crux and every tight selection the
argmax blocks have positive second invariants whose closed forms are pseudo-inverses.  It is the
data of `PseudoInverseDataSixThree` with the closed form named, and the simple-kernel hypothesis
at every active block gives it through `pseudoInverseData_of_cayleyHamilton`. -/
def ClosedFormPseudoInverseDataSixThree : Prop :=
  ∀ (crux : SixThreeCrux) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)),
    (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
    ∃ secondInvariant : Finset (Fin 6) → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        0 < secondInvariant triple)
      ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
            (chartPointOfDesign crux.design).weight
            (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
            (closedFormPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight
              (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
              (secondInvariant triple))

/-- The closed-form data gives the pseudo-inverse data of the tree. -/
theorem pseudoInverseDataSixThree_of_closedForm (hdata : ClosedFormPseudoInverseDataSixThree) :
    PseudoInverseDataSixThree := by
  intro crux tightDir htight
  obtain ⟨secondInvariant, -, hpi⟩ := hdata crux tightDir htight
  exact ⟨fun triple => closedFormPseudoInverse
    (chartShiftedGap (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
    (secondInvariant triple), hpi⟩

/-- **THE SPREAD LAW AT COUNT SIX.**  At every count-six crux with the annihilator package, every
flat single-atom family and every closed-form pseudo-inverse data, the spread floor total is
above `1/3 - v`.  The measured record is `scratchpad/fakecrux/logs/ya_mass.log` and `ya_pop.log`:
the total exceeds the threshold at 22 of 22 stationary count-six level points, at 22 of 22 of
their level flips and at 948 further stationary count-six level points, with least margin
`2.7e-02`, and it is below the threshold at the trine and at the count-14 crux. -/
def SlopeGramSpreadLawSixThree : Prop :=
  ∀ crux : SixThreeCrux, (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6 →
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
        direction = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart) →
      ∀ weightDir : Fin 6 → Fin 6 → ℝ,
        (∀ atomIndex : Fin 6,
          IsChartFlatPair crux tightDir (Pi.single atomIndex 1) (weightDir atomIndex)) →
        ∀ secondInvariant : Finset (Fin 6) → ℝ,
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            0 < secondInvariant triple) →
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight
              (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
              (closedFormPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
                (chartPointOfDesign crux.design).weight
                (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
                (secondInvariant triple))) →
          1 / 3 - chartObjective (chartPointOfDesign crux.design)
            < spreadFloorTotal (chartPointOfDesign crux.design)
                (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
                secondInvariant weightDir

/-- **THE COUNT-SIX RUNG FROM THE SPREAD LAW**, under closed-form pseudo-inverse data.  The six
flat pairs exist at count six, the spread floor is below the mass, a negative single-atom total
gives a member with a negative true average, and the landed kill of the count-six stratum
closes. -/
theorem isSixThreeActiveCountExcluded_six_of_spreadLaw (hlaw : SlopeGramSpreadLawSixThree)
    (hdata : ClosedFormPseudoInverseDataSixThree) : IsSixThreeActiveCountExcluded 6 := by
  intro crux hcount
  refine crux.false_of_neg_average_of_card_eq_six hcount ?_
  intro tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
  obtain ⟨secondInvariant, hsecond, hpi⟩ := hdata crux tightDir htight
  have hex : ∀ atomIndex : Fin 6, ∃ dt : Fin 6 → ℝ,
      IsChartFlatPair crux tightDir (Pi.single atomIndex 1) dt
        ∧ ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          tightRow tightDir triple dt = 2 * leakRow crux tightDir triple (Pi.single atomIndex 1) :=
    fun atomIndex => exists_chartFlatPair_of_card_eq_six crux hcommute htight hassembly
      hannihilator hcount (Pi.single atomIndex 1)
  choose weightDir hweightDir using hex
  have hflatPair : ∀ atomIndex : Fin 6,
      IsChartFlatPair crux tightDir (Pi.single atomIndex 1) (weightDir atomIndex) :=
    fun atomIndex => (hweightDir atomIndex).1
  have hflat : ∀ atomIndex : Fin 6,
      ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        chartFlatFunctional (chartPointOfDesign crux.design).chart
          (diagonalInducedSkew (chartPointOfDesign crux.design).chart (Pi.single atomIndex 1))
          (weightDir atomIndex) (tightDir triple) = 0 :=
    fun atomIndex => crux.chartFlatFunctional_diagonalInducedSkew_eq_zero_of_chartFlatPair htight
      (hflatPair atomIndex)
  have hfloor := spreadFloorTotal_le_pseudoInverseMass (chartPointOfDesign crux.design) weightDir
    (fun _triple hmem => crux.card_eq_three_of_mem_chartArgmaxFamily hmem) htight hnonneg hsecond hflat
    hpi
  have hbound := hlaw crux hcount tightDir multiplier htight hassembly hannihilator hnonneg
    hmulSum hweightSum hcommute weightDir hflatPair secondInvariant hsecond hpi
  have htotal : singleAtomTotal (chartPointOfDesign crux.design)
      (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      (fun triple => closedFormPseudoInverse
        (chartShiftedGap (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
        (secondInvariant triple)) weightDir < 0 := by
    rw [singleAtomTotal_neg_iff (chartPointOfDesign crux.design) htight hassembly hcommute]
    linarith
  unfold singleAtomTotal at htotal
  have hsumZero : ∑ _atomIndex : Fin 6, (0 : ℝ) = 0 := by simp
  rw [← hsumZero] at htotal
  obtain ⟨atomIndex, -, hneg⟩ := Finset.exists_lt_of_sum_lt htotal
  have hskew := diagonalInducedSkew_transpose (chartPointOfDesign crux.design).isSymmetric
    (Pi.single atomIndex (1 : ℝ))
  refine ⟨diagonalInducedSkew (chartPointOfDesign crux.design).chart (Pi.single atomIndex 1),
    weightDir atomIndex,
    fun triple => optimalTestVec (chartPointOfDesign crux.design).chart
      (diagonalInducedSkew (chartPointOfDesign crux.design).chart (Pi.single atomIndex 1))
      (closedFormPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
        (secondInvariant triple))
      (weightDir atomIndex) (tightDir triple),
    hskew, (hflatPair atomIndex).1,
    fun triple hmem => optimalTestVec_support _ (hpi triple hmem),
    crux.chartFlatFunctional_diagonalInducedSkew_eq_zero_of_chartFlatPair htight
      (hflatPair atomIndex), ?_⟩
  have hrw := trueAverage_eq_averageStraightCoefficient_optimalTestVec
    (chartPointOfDesign crux.design) (chartArgmaxFamily (chartPointOfDesign crux.design))
    multiplier tightDir (fun triple => closedFormPseudoInverse
      (chartShiftedGap (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
      (secondInvariant triple)) hskew (weightDir atomIndex) hpi
  unfold averageStraightCoefficient at hrw
  rw [← hrw]
  exact hneg

end Gtz
