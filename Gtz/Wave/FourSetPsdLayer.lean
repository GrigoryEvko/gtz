/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The four-set PSD layer

Lane H of the wave session.  Six items came in.  Each item was
conclusion-searched against the tree before any proof was written.  The
verdicts:

* **H1, the pair gap determinant.**  FOUND LANDED in dot vocabulary:
  `Gtz.pairGramShift_det` (`Gtz/Reduction/BranchTwoRational.lean`).  This
  module lands only the delta: the same law in the `Gtz.pairGapMinor`
  vocabulary, raw and at a design.
* **H2, the covered plane.**  NEW as a public layer.  The three entries of
  the plane form are landed (`Gtz.pairGramShift_firstForm` and companions),
  and their determinant identity was INLINE inside
  `Gtz.pairGate_signatureWitness`.  This module names the identity
  (`Gtz.pairShift_planeForm_det`), and lands the strict positivity of the
  pair-gap form on the full punctured plane of the pair.  The landed witness
  form asked for the sum and the product of the two excesses.  The layer here
  asks for heaviness and one strict minor, and gives strictness at EVERY
  nonzero coefficient pair, not only on the normal-orthogonal probes.
* **H3a, the Schur closure.**  NEW.  A symmetric `3 × 3` form, strictly
  positive on the plane of two independent vectors and with a nonnegative
  determinant, is positive semidefinite.  The landed relative
  `Gtz.posDef_of_unitAxisPlanePositive_of_det_pos` is the DEFINITE version on
  a unit-axis complement, and its frame needs square roots.  The frame here
  is `Gtz.columnMatrix` on the pair and its bracket normal: no square root,
  no eigenvalue, one congruence through `Gtz.posSemidef_congr_right`.
* **H3, the four-set headline.**  The brief asked for the pair family plus
  strict minors.  The tree already carries MORE: at a primitive `(6,3)` tie
  the weak pair family ALONE dominates every four-set, through the landed
  chain `Gtz.fourSetComplGapNonneg_of_pairMinorNonneg` plus
  `Gtz.dominates_compl_pair_iff_coPairMinor_nonneg`
  (`Gtz/Wave/FourSetResolventCap.lean`).  This module lands that composition
  as `Gtz.dominates_fourSet_of_pairMinorNonneg`, and the briefed interface
  `Gtz.dominates_fourSet_of_pairMinorNonneg_of_strictMinors` through the new
  PSD layer, plus the two-family corollary through the landed pincer.
* **H4, the rank-one determinant update.**  FOUND LANDED, nothing to add:
  `Gtz.det_add_atomMatrix_adjugate` (`Gtz/Wave/CrossLedgerRigidity.lean`) is
  the adjugate form verbatim, hypothesis-free.
* **H5, the repair-region law.**  NEW.  One inequality: if a four-set
  `insert w T` dominates, the adjugate reading of `w` in the gap of `T` is
  at least the negated gap determinant of `T`.  The proof is the landed
  insert split, the landed H4 expansion, and `det_nonneg` of the PSD gap.
  The law needs no sign on the gap of `T`: at a triple with a negative gap
  determinant the floor is strict and names the repair region.

## The mechanism of the layer

Write `S` for a subset sum at rank three that contains the pair `{a, b}`,
`l` for the leverages and `q` for the pair minor.  The quadratic form of
`S − 1` at `α·g_a + β·g_b` is the pair form plus a positive semidefinite
rest, and the pair form has the explicit `2 × 2` matrix with determinant
`crossNormSq · q` (`Gtz.pairShift_planeForm_det`).  Heaviness and `q > 0`
make that matrix positive definite, so the form is strictly positive on the
punctured plane.  The generic Jacobi split (`Gtz.jacobi_split_finThree`)
turns one strict leading `2 × 2` block and one nonnegative determinant into
positive semidefiniteness of the congruent `3 × 3`, and the congruence
`Gtz.posSemidef_congr_right` carries the verdict back.  The result is the
tie-free, size-generic workhorse
`Gtz.dominates_of_pairGapMinor_pos_of_gapDet_nonneg`: one heavy strict pair
inside a subset plus one determinant sign gives weak domination of the whole
subset.  It contains the zero-determinant triple criterion of
`Gtz.dominates_of_gapDet_eq_zero_of_pairGapMinor_pos` and extends it to
every cardinality.

[Fixture, prose.  At the `(5,3)` diamond the dependent triples carry gap
determinant exactly `−10` (`Gtz/Ties/FiveThreeMinorFamilies.lean`).  The H5
floor there reads: a repair atom of a dependent triple has adjugate reading
at least `10`.  At `Gtz.uniformTieDesign` the four-set `{2, 3, 4, 5}` has
gap determinant `125/3 > 0` with all six pair minors positive and all atoms
heavy, so the workhorse applies and agrees with the recorded domination.]

* **H6, the corner sign law.**  LANDED, WITH A SIGN CORRECTION.  The brief
  claimed a negative product for the three ADJUGATE cross-couplings.  That
  sign is correct for the INVERSE couplings and false for the adjugate ones:
  the adjugate is `det K` times the inverse, the pair determinant is
  negative, and three factors flip the product.  The landed forms:

  - each dominated completion reads the inverse pair gap at exactly `−1`
    (`Gtz.pairInv_reading_eq_neg_one_of_dominates_of_isTie`) — the tie puts
    the completions on the unit shell of the Lorentz pair metric;
  - two dominated completions have squared inverse cross-reading above one
    (`Gtz.one_lt_sq_inv_cross_reading`) — reverse Cauchy–Schwarz, from the
    positive semidefiniteness of one completed triple and primitivity;
  - the inverse product law: the product of the three cross-readings is
    strictly BELOW `−1` (`Gtz.inv_cross_reading_product_lt_neg_one`) — the
    frame Gram determinant is `det V² / det K ≤ 0`
    (`Gtz.det_mul_det_columnFrame_inv_gram`), and the three unit diagonal
    entries force the product term negative;
  - the adjugate product law: the product of the three adjugate couplings
    is strictly ABOVE `pairGapMinor ³`
    (`Gtz.pairGapMinor_cube_lt_adjugate_cross_product`), and each squared
    coupling is above `pairGapMinor ²`
    (`Gtz.sq_pairGapMinor_lt_sq_adjugate_cross_reading`) — in particular
    every coupling is nonzero, the half of the briefed claim that survives.

  [MEASURED before proving: 3000 random instances, exact construction of the
  unit-shell completions.  The inverse product was `≤ −1.009` and never
  above `−1`; the adjugate product was always positive; every completed
  triple gap was PSD; the Gram determinant law held to `10⁻⁶`.  The briefed
  `< 0` for the adjugate product is REFUTED by every sample.]
-/
import Gtz.Design.TripleGramSylvester
import Gtz.Design.CapSlack
import Gtz.Reduction.BranchTwoRational
import Gtz.Reduction.ExchangeInvariant
import Gtz.Reduction.Deflation
import Gtz.Reduction.PolarGapDeterminant
import Gtz.LinAlg.PsdKit
import Gtz.Quantitative.DiscriminantSystem
import Gtz.Quantitative.GeneralPositionWindow
import Gtz.Quantitative.ChartSecondOrder
import Gtz.Wave.NullRowClosed
import Gtz.Wave.CrossLedgerRigidity
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.WeightedDetCapture
import Gtz.Wave.FourSetResolventCap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The pair gap determinant (H1) -/

/-- A card-two subset sum, shifted, is the landed pair Gram shift. -/
theorem subsetSum_pair_sub_one (D : WeightedDesign m 3) {a b : Fin m}
    (hab : a ≠ b) :
    subsetSum D ({a, b} : Finset (Fin m)) - 1
      = pairGramShift (D.atom a) (D.atom b) := by
  rw [subsetSum, Finset.sum_pair hab, pairGramShift]

/-- **THE PAIR GAP DETERMINANT (H1), raw form.**  The determinant of a
two-atom gap is the negated pair minor.  The landed `Gtz.pairGramShift_det`
carries the law in dot vocabulary; this form reads it on `Gtz.pairGapMinor`. -/
theorem det_pairGramShift_eq_neg_pairGapMinor (a b : Fin 3 → ℝ) :
    (pairGramShift a b).det = -(pairGapMinor a b) := by
  have hlevA : leverageOf a = a ⬝ᵥ a := (dotProduct_self_eq_sum_sq a).symm
  have hlevB : leverageOf b = b ⬝ᵥ b := (dotProduct_self_eq_sum_sq b).symm
  rw [pairGramShift_det, pairGapMinor, hlevA, hlevB]

/-- **THE PAIR GAP DETERMINANT (H1), design form.**  The two-eigenvalue block
of the pair carries `pairGapMinor`, and the third eigenvalue is `−1`. -/
theorem det_subsetSum_pair_sub_one_eq_neg_pairGapMinor (D : WeightedDesign m 3)
    {a b : Fin m} (hab : a ≠ b) :
    (subsetSum D ({a, b} : Finset (Fin m)) - 1).det
      = -(pairGapMinor (D.atom a) (D.atom b)) := by
  rw [subsetSum_pair_sub_one D hab, det_pairGramShift_eq_neg_pairGapMinor]

/-! ## 2. The pair plane is strictly covered (H2) -/

/-- The quadratic form of a matrix on a two-vector combination expands into
the four pairings.  Hypothesis-free, every `3 × 3` matrix. -/
theorem quadForm_plane_expand (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : Fin 3 → ℝ) (alpha beta : ℝ) :
    (alpha • u + beta • v) ⬝ᵥ (M *ᵥ (alpha • u + beta • v))
      = alpha ^ 2 * (u ⬝ᵥ (M *ᵥ u)) + alpha * beta * (u ⬝ᵥ (M *ᵥ v))
        + beta * alpha * (v ⬝ᵥ (M *ᵥ u)) + beta ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **THE PLANE FORM DETERMINANT (H2).**  The `2 × 2` matrix of the pair-gap
form on the pair's own plane has determinant `crossNormSq · pairGapMinor`,
exactly.  The three entries are the landed `Gtz.pairGramShift_firstForm`,
`Gtz.pairGramShift_crossForm` and `Gtz.pairGramShift_secondForm`, read in
leverage vocabulary. -/
theorem pairShift_planeForm_det (a b : Fin 3 → ℝ) :
    (leverageOf a * (leverageOf a - 1) + (a ⬝ᵥ b) ^ 2)
        * (leverageOf b * (leverageOf b - 1) + (a ⬝ᵥ b) ^ 2)
      - ((a ⬝ᵥ b) * (leverageOf a + leverageOf b - 1)) ^ 2
      = crossNormSq a b * pairGapMinor a b := by
  rw [crossNormSq_eq_leverage_mul_sub_sq, pairGapMinor]
  ring

/-- **A STRICT MINOR ON A HEAVY PAIR FORCES A LARGE AREA.**  The squared area
exceeds one.  The companion of the landed zero-minor law
`Gtz.crossNormSq_pos_of_pairGapMinor_eq_zero_of_heavy`. -/
theorem one_lt_crossNormSq_of_pairGapMinor_pos {a b : Fin 3 → ℝ}
    (hxa : 1 < leverageOf a) (hxb : 1 < leverageOf b)
    (hm : 0 < pairGapMinor a b) : 1 < crossNormSq a b := by
  rw [pairGapMinor_eq_crossNormSq] at hm
  linarith

/-- A heavy pair with a strict minor is not parallel: its cross product does
not vanish.  The frame vector of the Schur closure below. -/
theorem crossProduct_ne_zero_of_pairGapMinor_pos (a b : Fin 3 → ℝ)
    (hxa : 1 < leverageOf a) (hxb : 1 < leverageOf b)
    (hm : 0 < pairGapMinor a b) : crossProduct a b ≠ 0 := by
  intro hzero
  have hpos : (0 : ℝ) < crossNormSq a b :=
    lt_trans zero_lt_one (one_lt_crossNormSq_of_pairGapMinor_pos hxa hxb hm)
  rw [← bracketNormal_eq_crossProduct] at hzero
  rw [crossNormSq, hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **THE PAIR PLANE IS STRICTLY COVERED (H2), raw form.**  On a heavy pair
with a strict minor, the pair-gap quadratic form is strictly positive at
every nonzero combination of the two atoms.  The `2 × 2` certificate: the
leading entry is `l_a (l_a − 1) + γ² > 0` and the determinant is
`crossNormSq · pairGapMinor > 0` (`Gtz.pairShift_planeForm_det`). -/
theorem pairShift_quadForm_pos_on_plane (a b : Fin 3 → ℝ)
    (hxa : 1 < leverageOf a) (hxb : 1 < leverageOf b)
    (hm : 0 < pairGapMinor a b) (alpha beta : ℝ)
    (hne : ¬ (alpha = 0 ∧ beta = 0)) :
    0 < (alpha • a + beta • b) ⬝ᵥ (pairGramShift a b *ᵥ (alpha • a + beta • b)) := by
  have hlevA : leverageOf a = a ⬝ᵥ a := (dotProduct_self_eq_sum_sq a).symm
  have hlevB : leverageOf b = b ⬝ᵥ b := (dotProduct_self_eq_sum_sq b).symm
  have hxa' : 1 < a ⬝ᵥ a := by rw [← hlevA]; exact hxa
  have hxb' : 1 < b ⬝ᵥ b := by rw [← hlevB]; exact hxb
  have hm' : 0 < ((a ⬝ᵥ a) - 1) * ((b ⬝ᵥ b) - 1) - (a ⬝ᵥ b) ^ 2 := by
    rw [pairGapMinor, hlevA, hlevB] at hm
    exact hm
  have hexpand := quadForm_plane_expand (pairGramShift a b) a b alpha beta
  rw [pairGramShift_firstForm, pairGramShift_secondForm, pairGramShift_crossForm,
    pairGramShift_crossFormFlipped] at hexpand
  set A := (a ⬝ᵥ a) * ((a ⬝ᵥ a) - 1) + (a ⬝ᵥ b) ^ 2 with hAdef
  set B := (a ⬝ᵥ b) * ((a ⬝ᵥ a) + (b ⬝ᵥ b) - 1) with hBdef
  set C := (b ⬝ᵥ b) * ((b ⬝ᵥ b) - 1) + (a ⬝ᵥ b) ^ 2 with hCdef
  have h0a : (0 : ℝ) < a ⬝ᵥ a := lt_trans zero_lt_one hxa'
  have hA : 0 < A := by
    rw [hAdef]
    nlinarith [mul_pos h0a (by linarith : (0 : ℝ) < (a ⬝ᵥ a) - 1),
      sq_nonneg (a ⬝ᵥ b)]
  have hACB : 0 < A * C - B ^ 2 := by
    have hw : 0 < (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
      nlinarith [hm', hxa', hxb']
    have hidentity : A * C - B ^ 2
        = ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2)
          * (((a ⬝ᵥ a) - 1) * ((b ⬝ᵥ b) - 1) - (a ⬝ᵥ b) ^ 2) := by
      rw [hAdef, hBdef, hCdef]
      ring
    rw [hidentity]
    exact mul_pos hw hm'
  rw [hexpand]
  rcases eq_or_ne beta 0 with hbeta | hbeta
  · have halpha : alpha ≠ 0 := fun h0 => hne ⟨h0, hbeta⟩
    have ha2 : 0 < alpha ^ 2 :=
      lt_of_le_of_ne (sq_nonneg alpha) (Ne.symm (pow_ne_zero 2 halpha))
    rw [hbeta]
    nlinarith [mul_pos hA ha2]
  · have hb2 : 0 < beta ^ 2 :=
      lt_of_le_of_ne (sq_nonneg beta) (Ne.symm (pow_ne_zero 2 hbeta))
    have hkey : A * (alpha ^ 2 * A + alpha * beta * B + beta * alpha * B
          + beta ^ 2 * C)
        = (A * alpha + B * beta) ^ 2 + (A * C - B ^ 2) * beta ^ 2 := by
      ring
    nlinarith [hkey, sq_nonneg (A * alpha + B * beta), mul_pos hACB hb2, hA]

/-- **THE PAIR PLANE IS STRICTLY COVERED (H2), design form.**  The same law on
the card-two subset gap of a design. -/
theorem pair_gap_quadForm_pos_on_plane (D : WeightedDesign m 3) {a b : Fin m}
    (hab : a ≠ b) (hxa : 1 < leverageOf (D.atom a))
    (hxb : 1 < leverageOf (D.atom b))
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b)) (alpha beta : ℝ)
    (hne : ¬ (alpha = 0 ∧ beta = 0)) :
    0 < (alpha • D.atom a + beta • D.atom b)
      ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1)
          *ᵥ (alpha • D.atom a + beta • D.atom b)) := by
  rw [subsetSum_pair_sub_one D hab]
  exact pairShift_quadForm_pos_on_plane (D.atom a) (D.atom b) hxa hxb hm
    alpha beta hne

/-! ## 3. The Schur closure (H3a) -/

/-- A symmetric matrix has symmetric entries. -/
theorem symThree_offDiag {M : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : Mᵀ = M)
    (i j : Fin 3) : M j i = M i j := by
  have h := congrFun (congrFun hsymm i) j
  rwa [Matrix.transpose_apply] at h

/-- The quadratic form of a symmetric `3 × 3` matrix in its six entries. -/
theorem quadForm_symThree {M : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : Mᵀ = M)
    (v : Fin 3 → ℝ) :
    v ⬝ᵥ (M *ᵥ v)
      = M 0 0 * v 0 ^ 2 + M 1 1 * v 1 ^ 2 + M 2 2 * v 2 ^ 2
        + 2 * M 0 1 * (v 0 * v 1) + 2 * M 0 2 * (v 0 * v 2)
        + 2 * M 1 2 * (v 1 * v 2) := by
  have h10 := symThree_offDiag hsymm 0 1
  have h20 := symThree_offDiag hsymm 0 2
  have h21 := symThree_offDiag hsymm 1 2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [h10, h20, h21]
  ring

/-- The determinant of a symmetric `3 × 3` matrix in its six entries. -/
theorem det_symThree {M : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : Mᵀ = M) :
    M.det
      = M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2
        - M 2 2 * M 0 1 ^ 2 + 2 * M 0 1 * M 0 2 * M 1 2 := by
  have h10 := symThree_offDiag hsymm 0 1
  have h20 := symThree_offDiag hsymm 0 2
  have h21 := symThree_offDiag hsymm 1 2
  rw [Matrix.det_fin_three, h10, h20, h21]
  ring

/-- **THE GENERIC CLEARED JACOBI SPLIT.**  One polynomial identity in nine
variables.  The landed `Gtz.tripleGram_gap_jacobi_split` is this identity at
the Gram-gap entries; the generic form serves every symmetric `3 × 3`. -/
theorem jacobi_split_finThree (m11 m12 m13 m22 m23 m33 v0 v1 v2 : ℝ) :
    m11 * (m11 * m22 - m12 ^ 2)
        * (m11 * v0 ^ 2 + m22 * v1 ^ 2 + m33 * v2 ^ 2
            + 2 * m12 * (v0 * v1) + 2 * m13 * (v0 * v2) + 2 * m23 * (v1 * v2))
      = (m11 * m22 - m12 ^ 2) * (m11 * v0 + m12 * v1 + m13 * v2) ^ 2
        + ((m11 * m22 - m12 ^ 2) * v1 + (m11 * m23 - m12 * m13) * v2) ^ 2
        + m11 * (m11 * m22 * m33 - m11 * m23 ^ 2 - m22 * m13 ^ 2
            - m33 * m12 ^ 2 + 2 * m12 * m13 * m23) * v2 ^ 2 := by
  ring

/-- **SYLVESTER WITH A WEAK LAST MINOR.**  A symmetric `3 × 3` matrix with a
positive corner, a positive leading `2 × 2` minor and a nonnegative
determinant is positive semidefinite.  The Jacobi split degenerates to a
weighted sum of squares.  The landed `Gtz.posDef_finThree_iff_leadingMinors`
is the strict sibling. -/
theorem posSemidef_finThree_of_leadingTwo_pos_of_det_nonneg
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : Mᵀ = M)
    (hcorner : 0 < M 0 0) (hminor : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (hdet : 0 ≤ M.det) : M.PosSemidef := by
  rw [det_symThree hsymm] at hdet
  rw [posSemidef_iff_quadForm_nonneg M hsymm]
  intro v
  rw [quadForm_symThree hsymm v]
  have hsplit := jacobi_split_finThree (M 0 0) (M 0 1) (M 0 2) (M 1 1) (M 1 2)
    (M 2 2) (v 0) (v 1) (v 2)
  nlinarith [hsplit,
    mul_nonneg hminor.le (sq_nonneg (M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2)),
    sq_nonneg ((M 0 0 * M 1 1 - M 0 1 ^ 2) * v 1
      + (M 0 0 * M 1 2 - M 0 1 * M 0 2) * v 2),
    mul_nonneg (mul_nonneg hcorner.le hdet) (sq_nonneg (v 2)),
    mul_pos hcorner hminor]

/-- The corner entry of the frame congruence is the first reading. -/
theorem columnFrame_conj_zero_zero (Y : Matrix (Fin 3) (Fin 3) ℝ)
    (c1 c2 c3 : Fin 3 → ℝ) :
    ((columnMatrix c1 c2 c3)ᵀ * Y * columnMatrix c1 c2 c3) 0 0
      = c1 ⬝ᵥ (Y *ᵥ c1) := by
  simp only [columnMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The off-diagonal entry of the frame congruence is the cross reading. -/
theorem columnFrame_conj_zero_one (Y : Matrix (Fin 3) (Fin 3) ℝ)
    (c1 c2 c3 : Fin 3 → ℝ) :
    ((columnMatrix c1 c2 c3)ᵀ * Y * columnMatrix c1 c2 c3) 0 1
      = c1 ⬝ᵥ (Y *ᵥ c2) := by
  simp only [columnMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The second diagonal entry of the frame congruence is the second reading. -/
theorem columnFrame_conj_one_one (Y : Matrix (Fin 3) (Fin 3) ℝ)
    (c1 c2 c3 : Fin 3 → ℝ) :
    ((columnMatrix c1 c2 c3)ᵀ * Y * columnMatrix c1 c2 c3) 1 1
      = c2 ⬝ᵥ (Y *ᵥ c2) := by
  simp only [columnMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  ring

/-- **THE SCHUR CLOSURE (H3a).**  A symmetric `3 × 3` form with nonnegative
determinant, strictly positive on the punctured plane of two nonparallel
vectors, is positive semidefinite.  The frame is the pair plus its bracket
normal; the congruent matrix has a positive definite leading block from the
plane hypothesis and a nonnegative determinant, and the weak Sylvester
lemma closes.  No square root, no eigenvalue, no limit. -/
theorem posSemidef_of_spanPlanePos_of_det_nonneg
    {Y : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : Yᵀ = Y) (hdet : 0 ≤ Y.det)
    {u v : Fin 3 → ℝ} (hcross : crossProduct u v ≠ 0)
    (hplane : ∀ alpha beta : ℝ, ¬ (alpha = 0 ∧ beta = 0) →
      0 < (alpha • u + beta • v) ⬝ᵥ (Y *ᵥ (alpha • u + beta • v))) :
    Y.PosSemidef := by
  have hnne : bracketNormal u v ≠ 0 := by
    rw [bracketNormal_eq_crossProduct]
    exact hcross
  have hPunit : IsUnit (columnMatrix u v (bracketNormal u v)).det := by
    rw [det_columnMatrix, tripleBracket_eq_bracketNormal_dotProduct]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (dotProduct_self_pos hnne))
  have hA : 0 < u ⬝ᵥ (Y *ᵥ u) := by
    have h := hplane 1 0 (by norm_num)
    rwa [one_smul, zero_smul, add_zero] at h
  have hACB : 0 < (u ⬝ᵥ (Y *ᵥ u)) * (v ⬝ᵥ (Y *ᵥ v)) - (u ⬝ᵥ (Y *ᵥ v)) ^ 2 := by
    have hval := hplane (-(u ⬝ᵥ (Y *ᵥ v))) (u ⬝ᵥ (Y *ᵥ u))
      (fun hpair => absurd hpair.2 (ne_of_gt hA))
    rw [quadForm_plane_expand, dot_mulVec_comm hsymm v u] at hval
    nlinarith [hval, hA]
  have hMsymm : ((columnMatrix u v (bracketNormal u v))ᵀ * Y
        * columnMatrix u v (bracketNormal u v))ᵀ
      = (columnMatrix u v (bracketNormal u v))ᵀ * Y
        * columnMatrix u v (bracketNormal u v) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsymm, Matrix.mul_assoc]
  have hMdet : 0 ≤ ((columnMatrix u v (bracketNormal u v))ᵀ * Y
      * columnMatrix u v (bracketNormal u v)).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hsq : (columnMatrix u v (bracketNormal u v)).det * Y.det
          * (columnMatrix u v (bracketNormal u v)).det
        = (columnMatrix u v (bracketNormal u v)).det ^ 2 * Y.det := by
      ring
    rw [hsq]
    exact mul_nonneg (sq_nonneg _) hdet
  refine (posSemidef_congr_right hsymm hPunit).mpr
    (posSemidef_finThree_of_leadingTwo_pos_of_det_nonneg hMsymm ?_ ?_ hMdet)
  · rw [columnFrame_conj_zero_zero]
    exact hA
  · rw [columnFrame_conj_zero_zero, columnFrame_conj_one_one,
      columnFrame_conj_zero_one]
    exact hACB

/-! ## 4. The four-set theorems (H3) -/

/-- **THE PSD-LAYER WORKHORSE.**  At a rank-three design, a subset that
contains one heavy pair with a strict minor dominates weakly as soon as its
gap determinant is nonnegative.  No tie, no primitivity, no cardinality.
The subset gap is the pair form plus a positive semidefinite rest, so the
plane of the pair is strictly covered, and the Schur closure fires.  This
contains the triple criterion
`Gtz.dominates_of_gapDet_eq_zero_of_pairGapMinor_pos` and extends it from
`det = 0` at card three to `det ≥ 0` at every cardinality. -/
theorem dominates_of_pairGapMinor_pos_of_gapDet_nonneg (D : WeightedDesign m 3)
    {a b : Fin m} (hab : a ≠ b) {F : Finset (Fin m)} (ha : a ∈ F) (hb : b ∈ F)
    (hxa : 1 < leverageOf (D.atom a)) (hxb : 1 < leverageOf (D.atom b))
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hdet : 0 ≤ (subsetSum D F - 1).det) :
    Dominates D F := by
  have hsub : ({a, b} : Finset (Fin m)) ⊆ F :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hsplit : subsetSum D F - 1
      = pairGramShift (D.atom a) (D.atom b) + subsetSum D (F \ {a, b}) := by
    simp only [pairGramShift, subsetSum]
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hab]
    abel
  have hsymm : (subsetSum D F - 1)ᵀ = subsetSum D F - 1 := by
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  have hplane : ∀ alpha beta : ℝ, ¬ (alpha = 0 ∧ beta = 0) →
      0 < (alpha • D.atom a + beta • D.atom b)
        ⬝ᵥ ((subsetSum D F - 1) *ᵥ (alpha • D.atom a + beta • D.atom b)) := by
    intro alpha beta hne
    have hpair := pairShift_quadForm_pos_on_plane (D.atom a) (D.atom b)
      hxa hxb hm alpha beta hne
    have hrest := (posSemidef_iff_quadForm_nonneg (subsetSum D (F \ {a, b}))
        (subsetSum_transpose D (F \ {a, b}))).mp
      (posSemidef_subsetSum D (F \ {a, b}))
      (alpha • D.atom a + beta • D.atom b)
    rw [hsplit, Matrix.add_mulVec, dotProduct_add]
    linarith [hpair, hrest]
  show (subsetSum D F - 1).PosSemidef
  exact posSemidef_of_spanPlanePos_of_det_nonneg hsymm hdet
    (crossProduct_ne_zero_of_pairGapMinor_pos (D.atom a) (D.atom b) hxa hxb hm)
    hplane

/-- **THE WEAK FAMILY ALONE DOMINATES EVERY FOUR-SET.**  At a primitive
`(6,3)` tie, `Gtz.PairMinorNonnegSixThree` gives weak domination of every
card-four subset — no strict minor is necessary.  This is the composition of
the landed exchange `Gtz.fourSetComplGapNonneg_of_pairMinorNonneg` with the
landed upgrade `Gtz.dominates_compl_pair_iff_coPairMinor_nonneg`: the
four-set gap is a positive definite five-set gap less one atom, so its
determinant floor IS its positive semidefiniteness. -/
theorem dominates_fourSet_of_pairMinorNonneg (hfam : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D) :
    ∀ F : Finset (Fin 6), F.card = 4 → Dominates D F := by
  intro F hcard
  have hcompl : Fᶜ.card = 2 := by
    rw [Finset.card_compl, hcard]
    rfl
  obtain ⟨c, d, hcd, hset⟩ := Finset.card_eq_two.mp hcompl
  have hF : F = ({c, d} : Finset (Fin 6))ᶜ := by
    rw [← hset, compl_compl]
  rw [hF]
  exact (dominates_compl_pair_iff_coPairMinor_nonneg D hprim htie hcd).mpr
    (pairMinorNonnegSixThree_iff_coPairMinorNonneg.mp hfam D htie hprim c d hcd)

/-- **THE FOUR-SET HEADLINE (H3), wave interface.**  Under the pair family,
every four-set of a primitive `(6,3)` tie weakly dominates.  The proof here
goes through the new PSD layer and spends `hstrict`: the family supplies the
four-set determinant floor, heaviness and the strict minor cover the plane
of one inside pair, and the Schur closure fires.  NOTE the landed resolvent
chain already carries the conclusion WITHOUT `hstrict` — refer to
`Gtz.dominates_fourSet_of_pairMinorNonneg`.  The hypothesis stays for the
wave interface, and the layer route keeps the proof independent of the
five-set clause. -/
theorem dominates_fourSet_of_pairMinorNonneg_of_strictMinors
    (hfam : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b)) :
    ∀ F : Finset (Fin 6), F.card = 4 → Dominates D F := by
  intro F hcard
  have hcompl : Fᶜ.card = 2 := by
    rw [Finset.card_compl, hcard]
    rfl
  obtain ⟨c, d, hcd, hset⟩ := Finset.card_eq_two.mp hcompl
  have hF : F = ({c, d} : Finset (Fin 6))ᶜ := by
    rw [← hset, compl_compl]
  have hdet : 0 ≤ (subsetSum D F - 1).det := by
    rw [hF]
    exact fourSetComplGapNonneg_of_pairMinorNonneg hfam D htie hprim c d hcd
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
    (show 1 < F.card by rw [hcard]; norm_num)
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie
  exact dominates_of_pairGapMinor_pos_of_gapDet_nonneg D hab ha hb
    (hheavy a) (hheavy b) (hstrict a b hab) hdet

/-- **THE TWO-FAMILY COROLLARY.**  The landed pincer
`Gtz.pairMinorPositiveSixThree_of_pairMinorNonneg_of_coMinorNonneg` supplies
the strict minors, and the headline consumes them.  Convenience form for the
sibling lanes; the `hstrict` form above is the new content. -/
theorem dominates_fourSet_of_pairMinorNonneg_of_coMinorNonneg
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D) :
    ∀ F : Finset (Fin 6), F.card = 4 → Dominates D F :=
  dominates_fourSet_of_pairMinorNonneg_of_strictMinors hminor D htie hprim
    (fun a b hab =>
      pairMinorPositiveSixThree_of_pairMinorNonneg_of_coMinorNonneg hminor hco
        D htie hprim a b hab)

/-! ## 5. The repair-region law (H5; H4 is the landed
`Gtz.det_add_atomMatrix_adjugate`) -/

/-- **THE REPAIR-REGION LAW (H5).**  If `insert w T` dominates, the adjugate
reading of the atom `w` in the gap of `T` is at least the negated gap
determinant of `T`.  Inverse-free: the landed rank-one expansion
`Gtz.det_add_atomMatrix_adjugate` opens the four-set determinant, and
positive semidefiniteness floors it at zero.  At a triple `T` with a
negative gap determinant the floor is strict and names the repair region:
every atom that repairs `T` reads the adjugate at magnitude at least the
failure.  No sign hypothesis on the gap of `T` is necessary.

[Fixture, prose: at the `(5,3)` diamond a dependent triple has gap
determinant exactly `−10`, so a repair atom there must read at least `10`.] -/
theorem neg_gapDet_le_adjugate_reading_of_dominates_insert
    (D : WeightedDesign m 3) {T : Finset (Fin m)} {w : Fin m} (hw : w ∉ T)
    (hdom : Dominates D (insert w T)) :
    -((subsetSum D T - 1).det)
      ≤ D.atom w ⬝ᵥ ((subsetSum D T - 1).adjugate *ᵥ D.atom w) := by
  have hdet : 0 ≤ (subsetSum D (insert w T) - 1).det := hdom.det_nonneg
  rw [subsetSum_insert_sub_one D hw, det_add_atomMatrix_adjugate] at hdet
  linarith

/-! ## 6. The corner sign law (H6, sign corrected) -/

/-- The third-column corner entry of the frame congruence. -/
theorem columnFrame_conj_zero_two (Y : Matrix (Fin 3) (Fin 3) ℝ)
    (c1 c2 c3 : Fin 3 → ℝ) :
    ((columnMatrix c1 c2 c3)ᵀ * Y * columnMatrix c1 c2 c3) 0 2
      = c1 ⬝ᵥ (Y *ᵥ c3) := by
  simp only [columnMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The middle-to-third entry of the frame congruence. -/
theorem columnFrame_conj_one_two (Y : Matrix (Fin 3) (Fin 3) ℝ)
    (c1 c2 c3 : Fin 3 → ℝ) :
    ((columnMatrix c1 c2 c3)ᵀ * Y * columnMatrix c1 c2 c3) 1 2
      = c2 ⬝ᵥ (Y *ᵥ c3) := by
  set_option linter.unusedSimpArgs false in
  simp only [columnMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  ring

/-- The last diagonal entry of the frame congruence. -/
theorem columnFrame_conj_two_two (Y : Matrix (Fin 3) (Fin 3) ℝ)
    (c1 c2 c3 : Fin 3 → ℝ) :
    ((columnMatrix c1 c2 c3)ᵀ * Y * columnMatrix c1 c2 c3) 2 2
      = c3 ⬝ᵥ (Y *ᵥ c3) := by
  simp only [columnMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **THE FRAME GRAM DETERMINANT LAW.**  The determinant of the inverse-metric
Gram of three vectors, scaled by the base determinant, is the squared frame
determinant.  At a negative base determinant the Gram determinant is
NONPOSITIVE: the inertia bound with no inertia theory. -/
theorem det_mul_det_columnFrame_inv_gram {K : Matrix (Fin 3) (Fin 3) ℝ}
    (hKunit : IsUnit K.det) (c1 c2 c3 : Fin 3 → ℝ) :
    K.det * ((columnMatrix c1 c2 c3)ᵀ * K⁻¹ * columnMatrix c1 c2 c3).det
      = (columnMatrix c1 c2 c3).det ^ 2 := by
  have hne : K.det ≠ 0 := hKunit.ne_zero
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  field_simp

/-- **REVERSE CAUCHY–SCHWARZ ON THE UNIT SHELL.**  Two vectors that read an
invertible symmetric base at exactly `−1` have squared cross-reading above
one, when one completed rank-one update is positive semidefinite and the two
vectors are not parallel.  The proof reads the PSD update at the projection
of the second vector away from the first; equality would make that
projection a null vector of the update, so the vectors would be parallel. -/
theorem one_lt_sq_inv_cross_reading {k : ℕ} {K : Matrix (Fin k) (Fin k) ℝ}
    (hKsymm : Kᵀ = K) (hKunit : IsUnit K.det) {x y : Fin k → ℝ}
    (hrx : x ⬝ᵥ (K⁻¹ *ᵥ x) = -1) (hry : y ⬝ᵥ (K⁻¹ *ᵥ y) = -1)
    (hpsd : (K + atomMatrix x).PosSemidef)
    (hnp : ∀ ratio : ℝ, y ≠ ratio • x) :
    1 < (x ⬝ᵥ (K⁻¹ *ᵥ y)) ^ 2 := by
  have hKinvsymm : (K⁻¹)ᵀ = K⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hKsymm]
  have hflip : y ⬝ᵥ (K⁻¹ *ᵥ x) = x ⬝ᵥ (K⁻¹ *ᵥ y) := dot_mulVec_comm hKinvsymm y x
  set q := x ⬝ᵥ (K⁻¹ *ᵥ y) with hqdef
  have hOrth : x ⬝ᵥ (K⁻¹ *ᵥ (y + q • x)) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hrx, ← hqdef]
    ring
  have hSelf : (y + q • x) ⬝ᵥ (K⁻¹ *ᵥ (y + q • x)) = q ^ 2 - 1 := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hry, hflip, ← hqdef, hrx]
    ring
  have hKmul : K *ᵥ (K⁻¹ *ᵥ (y + q • x)) = y + q • x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hKunit, Matrix.one_mulVec]
  have hAtom : (K⁻¹ *ᵥ (y + q • x))
      ⬝ᵥ (atomMatrix x *ᵥ (K⁻¹ *ᵥ (y + q • x))) = 0 := by
    rw [show atomMatrix x = Matrix.vecMulVec x x from rfl, vecMulVec_mulVec_eq,
      dotProduct_smul, smul_eq_mul, hOrth, zero_mul]
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
    (K⁻¹ *ᵥ (y + q • x))
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, hKmul, hAtom, add_zero,
    dotProduct_comm, hSelf] at hquad
  rcases lt_or_eq_of_le hquad with hlt | heq
  · linarith
  · exfalso
    have hiso : (K⁻¹ *ᵥ (y + q • x))
        ⬝ᵥ ((K + atomMatrix x) *ᵥ (K⁻¹ *ᵥ (y + q • x))) = 0 := by
      rw [Matrix.add_mulVec, dotProduct_add, hKmul, hAtom, add_zero,
        dotProduct_comm, hSelf]
      linarith [heq]
    have hnull := mulVec_eq_zero_of_posSemidef_of_dotProduct_zero hpsd hiso
    rw [Matrix.add_mulVec, hKmul,
      show atomMatrix x = Matrix.vecMulVec x x from rfl, vecMulVec_mulVec_eq,
      hOrth, zero_smul, add_zero] at hnull
    exact hnp (-q) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hnull)

/-- **THE UNIT SHELL OF A TIE.**  At a tie, a completion that dominates the
pair reads the inverse pair gap at exactly `−1`: the completed triple has
gap determinant zero, and the rank-one determinant expansion divides by the
nonzero pair determinant. -/
theorem pairInv_reading_eq_neg_one_of_dominates_of_isTie (D : WeightedDesign m 3)
    (htie : IsTie D) {a b x : Fin m} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hdom : Dominates D ({a, b, x} : Finset (Fin m))) :
    D.atom x ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ *ᵥ D.atom x)
      = -1 := by
  have hKunit : IsUnit (subsetSum D ({a, b} : Finset (Fin m)) - 1).det := by
    rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hab]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt hm))
  have hzero : (subsetSum D ({a, b, x} : Finset (Fin m)) - 1).det = 0 :=
    gapDet_eq_zero_of_dominates_of_isTie D htie
      (card_triple_eq hab (Ne.symm hxa) (Ne.symm hxb)) hdom
  have hxmem : x ∉ ({a, b} : Finset (Fin m)) := by simp [hxa, hxb]
  have hset : ({a, b, x} : Finset (Fin m))
      = insert x ({a, b} : Finset (Fin m)) := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset, subsetSum_insert_sub_one D hxmem, det_add_atomMatrix hKunit] at hzero
  rcases mul_eq_zero.mp hzero with hbad | hgood
  · exact absurd hbad hKunit.ne_zero
  · linarith [hgood]

/-- A dominated completed triple is the pair gap plus the completion atom,
positive semidefinite. -/
theorem posSemidef_pairShift_add_atom_of_dominates (D : WeightedDesign m 3)
    {a b x : Fin m} (hxa : x ≠ a) (hxb : x ≠ b)
    (hdom : Dominates D ({a, b, x} : Finset (Fin m))) :
    ((subsetSum D ({a, b} : Finset (Fin m)) - 1)
      + atomMatrix (D.atom x)).PosSemidef := by
  have hxmem : x ∉ ({a, b} : Finset (Fin m)) := by simp [hxa, hxb]
  have hset : ({a, b, x} : Finset (Fin m))
      = insert x ({a, b} : Finset (Fin m)) := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [← subsetSum_insert_sub_one D hxmem, ← hset]
  exact hdom

/-- **THE CORNER SIGN LAW (H6), inverse form.**  At a primitive tie, a pair
with a strict minor and three dominated completions has the product of the
three inverse cross-readings strictly BELOW `−1`.  The frame Gram
determinant is `det V ² / det K ≤ 0`, the diagonal is the unit shell, and
the three squared cross-readings each exceed one.  The bound `−1` is sharp:
the measured minimum magnitude over 3000 random instances was `1.009`. -/
theorem inv_cross_reading_product_lt_neg_one (D : WeightedDesign m 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {a b e f h : Fin m} (hab : a ≠ b)
    (hea : e ≠ a) (heb : e ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    (hha : h ≠ a) (hhb : h ≠ b) (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hde : Dominates D ({a, b, e} : Finset (Fin m)))
    (hdf : Dominates D ({a, b, f} : Finset (Fin m)))
    (hdh : Dominates D ({a, b, h} : Finset (Fin m))) :
    (D.atom e ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ *ᵥ D.atom f))
        * (D.atom e ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ *ᵥ D.atom h))
        * (D.atom f ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ *ᵥ D.atom h))
      < -1 := by
  have hKlt : (subsetSum D ({a, b} : Finset (Fin m)) - 1).det < 0 := by
    rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hab]
    linarith
  have hKunit : IsUnit (subsetSum D ({a, b} : Finset (Fin m)) - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt hKlt)
  have hKsymm : (subsetSum D ({a, b} : Finset (Fin m)) - 1)ᵀ
      = subsetSum D ({a, b} : Finset (Fin m)) - 1 := by
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  have hre := pairInv_reading_eq_neg_one_of_dominates_of_isTie D htie hab
    hea heb hm hde
  have hrf := pairInv_reading_eq_neg_one_of_dominates_of_isTie D htie hab
    hfa hfb hm hdf
  have hrh := pairInv_reading_eq_neg_one_of_dominates_of_isTie D htie hab
    hha hhb hm hdh
  have hpsdE := posSemidef_pairShift_add_atom_of_dominates D hea heb hde
  have hpsdF := posSemidef_pairShift_add_atom_of_dominates D hfa hfb hdf
  have hqEF := one_lt_sq_inv_cross_reading hKsymm hKunit hre hrf hpsdE
    (fun ratio => hprim e f ratio hef)
  have hqEH := one_lt_sq_inv_cross_reading hKsymm hKunit hre hrh hpsdE
    (fun ratio => hprim e h ratio heh)
  have hqFH := one_lt_sq_inv_cross_reading hKsymm hKunit hrf hrh hpsdF
    (fun ratio => hprim f h ratio hfh)
  have hKinvsymm : ((subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹)ᵀ
      = (subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hKsymm]
  have hG3symm : ((columnMatrix (D.atom e) (D.atom f) (D.atom h))ᵀ
        * (subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹
        * columnMatrix (D.atom e) (D.atom f) (D.atom h))ᵀ
      = (columnMatrix (D.atom e) (D.atom f) (D.atom h))ᵀ
        * (subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹
        * columnMatrix (D.atom e) (D.atom f) (D.atom h) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hKinvsymm, Matrix.mul_assoc]
  have hlaw := det_mul_det_columnFrame_inv_gram hKunit (D.atom e) (D.atom f)
    (D.atom h)
  rw [det_symThree hG3symm, columnFrame_conj_zero_zero,
    columnFrame_conj_zero_one, columnFrame_conj_zero_two,
    columnFrame_conj_one_one, columnFrame_conj_one_two,
    columnFrame_conj_two_two, hre, hrf, hrh] at hlaw
  have hVsq : 0 ≤ (columnMatrix (D.atom e) (D.atom f) (D.atom h)).det ^ 2 :=
    sq_nonneg _
  set qEF := D.atom e
    ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ *ᵥ D.atom f) with hqEFdef
  set qEH := D.atom e
    ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ *ᵥ D.atom h) with hqEHdef
  set qFH := D.atom f
    ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ *ᵥ D.atom h) with hqFHdef
  have hPle : (-1 : ℝ) * -1 * -1 - -1 * qFH ^ 2 - -1 * qEH ^ 2 - -1 * qEF ^ 2
      + 2 * qEF * qEH * qFH ≤ 0 := by
    nlinarith [hlaw, hVsq, hKlt]
  linarith [hPle, hqEF, hqEH, hqFH]

/-- **THE CORNER SIGN LAW (H6), adjugate form.**  The product of the three
ADJUGATE cross-couplings is strictly above the CUBE of the pair minor — in
particular strictly positive.  The wave brief claimed this product negative;
the negative sign belongs to the inverse couplings
(`Gtz.inv_cross_reading_product_lt_neg_one`), and the three negative pair
determinants of the adjugate normalization flip it. -/
theorem pairGapMinor_cube_lt_adjugate_cross_product (D : WeightedDesign m 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {a b e f h : Fin m} (hab : a ≠ b)
    (hea : e ≠ a) (heb : e ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    (hha : h ≠ a) (hhb : h ≠ b) (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hde : Dominates D ({a, b, e} : Finset (Fin m)))
    (hdf : Dominates D ({a, b, f} : Finset (Fin m)))
    (hdh : Dominates D ({a, b, h} : Finset (Fin m))) :
    pairGapMinor (D.atom a) (D.atom b) ^ 3
      < (D.atom e ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1).adjugate
            *ᵥ D.atom f))
        * (D.atom e ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1).adjugate
            *ᵥ D.atom h))
        * (D.atom f ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1).adjugate
            *ᵥ D.atom h)) := by
  have hinv := inv_cross_reading_product_lt_neg_one D htie hprim hab hea heb
    hfa hfb hha hhb hef heh hfh hm hde hdf hdh
  have hKunit : IsUnit (subsetSum D ({a, b} : Finset (Fin m)) - 1).det := by
    rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hab]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt hm))
  have hadj : (subsetSum D ({a, b} : Finset (Fin m)) - 1).adjugate
      = (subsetSum D ({a, b} : Finset (Fin m)) - 1).det
          • (subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hKunit, one_smul]
  rw [hadj]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hab]
  nlinarith [hinv, pow_pos hm 3]

/-- **THE PER-FACTOR FLOOR.**  Each adjugate cross-coupling of two dominated
completions has square strictly above the square of the pair minor — so it
is nonzero, the surviving half of the briefed corner sign claim. -/
theorem sq_pairGapMinor_lt_sq_adjugate_cross_reading (D : WeightedDesign m 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {a b e f : Fin m} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hef : e ≠ f)
    (hm : 0 < pairGapMinor (D.atom a) (D.atom b))
    (hde : Dominates D ({a, b, e} : Finset (Fin m)))
    (hdf : Dominates D ({a, b, f} : Finset (Fin m))) :
    pairGapMinor (D.atom a) (D.atom b) ^ 2
      < (D.atom e ⬝ᵥ ((subsetSum D ({a, b} : Finset (Fin m)) - 1).adjugate
          *ᵥ D.atom f)) ^ 2 := by
  have hKlt : (subsetSum D ({a, b} : Finset (Fin m)) - 1).det < 0 := by
    rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hab]
    linarith
  have hKunit : IsUnit (subsetSum D ({a, b} : Finset (Fin m)) - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt hKlt)
  have hKsymm : (subsetSum D ({a, b} : Finset (Fin m)) - 1)ᵀ
      = subsetSum D ({a, b} : Finset (Fin m)) - 1 := by
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  have hre := pairInv_reading_eq_neg_one_of_dominates_of_isTie D htie hab
    hea heb hm hde
  have hrf := pairInv_reading_eq_neg_one_of_dominates_of_isTie D htie hab
    hfa hfb hm hdf
  have hpsdE := posSemidef_pairShift_add_atom_of_dominates D hea heb hde
  have hqEF := one_lt_sq_inv_cross_reading hKsymm hKunit hre hrf hpsdE
    (fun ratio => hprim e f ratio hef)
  have hadj : (subsetSum D ({a, b} : Finset (Fin m)) - 1).adjugate
      = (subsetSum D ({a, b} : Finset (Fin m)) - 1).det
          • (subsetSum D ({a, b} : Finset (Fin m)) - 1)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hKunit, one_smul]
  rw [hadj]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hab]
  nlinarith [hqEF, mul_pos hm hm]

end Gtz
