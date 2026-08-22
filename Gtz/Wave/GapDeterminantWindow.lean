import Gtz.Wave.DualityWeightBound
import Gtz.Wave.TotalGapSpectralFloor
import Gtz.Wave.TripleVolumeRowLaw

/-!
# The two-sided window of the total gap determinant at a primitive `(6,3)` tie

`Gtz.hingeHoldsAtSize_six_three_of_det_totalGap_lt` turns all of rank three into one
weight-free question: is `det (total gap) < 125` at every primitive `(6,3)` tie?  This
module pins the window that question lives in, and trades the determinant for the
leverage total, which is a linear reading of the design.

Both ends come from ONE inequality, the arithmetic-geometric mean bound
`det X <= (trace X / 3) ^ 3` for a positive semidefinite `3 x 3` matrix, proved here
from the two-by-two principal minors with no eigenvalue and no spectral theorem.

* Applied to the INVERSE of the total gap it gives the LOWER end.  At a primitive
  `(6,3)` tie `Gtz.trace_totalGap_inv_lt_one` says the inverse trace is below one, so
  the inverse determinant is below `1/27` and `det (total gap) > 27`.

* Applied to the total gap itself it gives the UPPER end.  The trace of the total gap
  is the leverage total minus the rank, so a leverage total below `18` forces
  `det (total gap) < 125`, and the hinge at `(6,3)` follows.

The two ends are not of the same status.  `27` is a THEOREM about every primitive
`(6,3)` tie.  `125` is not proved here and is not proved anywhere in the tree: it is
the threshold that the hinge reduces to, and this module only exchanges it for the
leverage total `18`.

The last section sharpens the lower end.  Newton's inequality between the elementary
symmetric functions, with a sum-of-squares certificate in the entries of the adjugate,
turns the same inverse trace hypothesis into `det (total gap) > 3 * trace (total gap)`,
that is three times the leverage total less nine.  Against the landed leverage floor
`12` this recovers `27`, and it is strictly stronger at every larger leverage total.

`18` is exactly the leverage total of the uniform weight, where Parseval makes the
atom sum six times the identity.  Every inequality in the chain is an equality there
at once: the weight bound, the arithmetic-geometric mean step (the total gap is a
scalar matrix there) and the threshold itself.  So the uniform locus is the single
obstruction to the whole route, exactly as
`Gtz.sq_det_totalGap_mul_prod_weight_eq_prod_coWeight_of_uniform` records.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## 1. Hadamard and the arithmetic-geometric mean at size three -/

/-- **HADAMARD AT SIZE THREE.**  The determinant of a positive semidefinite `3 x 3`
matrix is at most the product of its diagonal entries.  The proof multiplies the
target by the first diagonal entry and completes a square against the two-by-two
principal minors. -/
theorem det_le_prod_diag_of_posSemidef {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosSemidef) :
    X.det ≤ X 0 0 * X 1 1 * X 2 2 := by
  have hsym : ∀ i j : Fin 3, X j i = X i j := fun i j => by
    have h := hX.1.eq
    have := congrFun (congrFun h i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hminor : ∀ pick : Fin 2 → Fin 3,
      0 ≤ X (pick 0) (pick 0) * X (pick 1) (pick 1)
        - X (pick 0) (pick 1) * X (pick 1) (pick 0) := by
    intro pick
    have hdet := (hX.submatrix pick).det_nonneg
    rw [Matrix.det_fin_two] at hdet
    simpa [Matrix.submatrix_apply] using hdet
  have h01 := hminor ![0, 1]
  have h02 := hminor ![0, 2]
  have h12 := hminor ![1, 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h01 h02 h12
  have ha := posSemidef_diag_nonneg hX 0
  have hd := posSemidef_diag_nonneg hX 1
  have hf := posSemidef_diag_nonneg hX 2
  rw [Matrix.det_fin_three]
  rw [hsym 0 1, hsym 0 2, hsym 1 2] at *
  rcases eq_or_lt_of_le ha with hzero | hpos
  · have hb : X 0 1 = 0 := by nlinarith [sq_nonneg (X 0 1)]
    have hc : X 0 2 = 0 := by nlinarith [sq_nonneg (X 0 2)]
    rw [hb, hc]
    nlinarith [h12, hd, hf, sq_nonneg (X 1 2)]
  · nlinarith [sq_nonneg (X 0 0 * X 1 2 - X 0 1 * X 0 2),
      mul_nonneg hpos.le (mul_nonneg (sq_nonneg (X 0 1)) hf),
      mul_nonneg h01 (sq_nonneg (X 0 2)), hpos, h12]

/-- **THE ARITHMETIC-GEOMETRIC MEAN BOUND ON A DETERMINANT AT SIZE THREE.**  Hadamard
against the three-term arithmetic-geometric mean inequality.  Sharp exactly at a scalar
matrix. -/
theorem det_le_cube_trace_div_three {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosSemidef) :
    X.det ≤ (Matrix.trace X / 3) ^ 3 := by
  have ha := posSemidef_diag_nonneg hX 0
  have hd := posSemidef_diag_nonneg hX 1
  have hf := posSemidef_diag_nonneg hX 2
  have hHad := det_le_prod_diag_of_posSemidef hX
  have hAM : X 0 0 * X 1 1 * X 2 2 ≤ ((X 0 0 + X 1 1 + X 2 2) / 3) ^ 3 := by
    nlinarith [mul_nonneg ha (sq_nonneg (X 1 1 - X 2 2)),
      mul_nonneg hd (sq_nonneg (X 0 0 - X 2 2)),
      mul_nonneg hf (sq_nonneg (X 0 0 - X 1 1)),
      mul_nonneg (mul_nonneg ha hd) hf,
      mul_nonneg (add_nonneg (add_nonneg ha hd) hf)
        (add_nonneg (add_nonneg (sq_nonneg (X 0 0 - X 1 1)) (sq_nonneg (X 1 1 - X 2 2)))
          (sq_nonneg (X 0 0 - X 2 2)))]
  rw [Matrix.trace_fin_three]
  exact hHad.trans hAM

/-! ## 2. The lower end -/

/-- **THE LOWER END.**  A positive definite `3 x 3` matrix whose inverse has trace
below one has determinant above `27`. -/
theorem twentySeven_lt_det_of_trace_inv_lt_one {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X.PosDef) (htr : Matrix.trace X⁻¹ < 1) : 27 < X.det := by
  have hdetpos : 0 < X.det := hX.det_pos
  have hinv : X⁻¹.PosDef := hX.inv
  have hdetinv : X⁻¹.det = (X.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hkey := det_le_cube_trace_div_three hinv.posSemidef
  rw [hdetinv] at hkey
  have htrpos : 0 < Matrix.trace X⁻¹ := by
    rw [Matrix.trace_fin_three]
    have h0 := hinv.diag_pos (i := 0)
    have h1 := hinv.diag_pos (i := 1)
    have h2 := hinv.diag_pos (i := 2)
    linarith
  have hcube : (Matrix.trace X⁻¹ / 3) ^ 3 < (1 : ℝ) / 27 := by
    have h1 : Matrix.trace X⁻¹ / 3 < 1 / 3 := by linarith
    have h2 : (0 : ℝ) ≤ Matrix.trace X⁻¹ / 3 := by linarith
    nlinarith [h1, h2, sq_nonneg (Matrix.trace X⁻¹ / 3)]
  have : (X.det)⁻¹ < 1 / 27 := lt_of_le_of_lt hkey hcube
  rw [inv_lt_iff_one_lt_mul₀ hdetpos] at this
  linarith

/-- **THE TOTAL GAP DETERMINANT OF A PRIMITIVE `(6,3)` TIE EXCEEDS `27`.** -/
theorem twentySeven_lt_det_totalGap_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    27 < (totalGap D).det :=
  twentySeven_lt_det_of_trace_inv_lt_one (posDef_totalGap D (by norm_num))
    (trace_totalGap_inv_lt_one_of_isPrimitiveDesign_of_isTie D hprimitive htie)

/-! ## 3. The upper end: the leverage total -/

/-- **THE TOTAL GAP DETERMINANT AGAINST THE LEVERAGE TOTAL.**  At rank three the
determinant of the total gap is at most the cube of one third of the leverage total
minus one.  Sharp exactly when the total gap is a scalar matrix. -/
theorem det_totalGap_le_cube_sum_leverage (D : WeightedDesign m 3) (hm : 2 ≤ m) :
    (totalGap D).det ≤ (((∑ label, leverageOf (D.atom label)) - 3) / 3) ^ 3 := by
  have hkey := det_le_cube_trace_div_three (posDef_totalGap D hm).posSemidef
  rwa [trace_totalGap D] at hkey

/-- **THE LEVERAGE CEILING CLOSES THE HINGE.**  A leverage total below `18` at every
primitive `(6,3)` tie forces the total gap determinant below `125` there, which is the
weight-free reduction of `Gtz.hingeHoldsAtSize_six_three_of_det_totalGap_lt`.

`18` is the leverage total of the uniform weight: Parseval makes the atom sum six times
the identity there, so every leverage is three. -/
theorem hingeHoldsAtSize_six_three_of_sum_leverage_lt
    (hbound : ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
      (∑ label, leverageOf (D.atom label)) < 18) :
    HingeHoldsAtSize 6 3 := by
  refine hingeHoldsAtSize_six_three_of_det_totalGap_lt ?_
  intro D hprim htie
  have hcube := det_totalGap_le_cube_sum_leverage D (by norm_num)
  have hlt := hbound D hprim htie
  have hnine : (9 : ℝ) ≤ ∑ label, leverageOf (D.atom label) := by
    have hpos := trace_totalGap_pos D (by norm_num) (by norm_num)
    rw [trace_totalGap D] at hpos
    have h12 := twelve_lt_sum_leverage_of_isPrimitiveDesign_of_isTie D hprim htie
    linarith
  have hband : (((∑ label, leverageOf (D.atom label)) - 3) / 3) ^ 3 < 125 := by
    set s := ∑ label, leverageOf (D.atom label) with hs
    have h1 : (0 : ℝ) ≤ (s - 3) / 3 := by linarith
    have h2 : (s - 3) / 3 < 5 := by linarith
    nlinarith [h1, h2, sq_nonneg ((s - 3) / 3)]
  linarith

/-- **ALL OF RANK THREE FROM THE LEVERAGE CEILING.** -/
theorem gtzWeightedAll_three_of_sum_leverage_lt
    (hbound : ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
      (∑ label, leverageOf (D.atom label)) < 18) :
    GtzWeightedAll 3 :=
  gtzWeightedAll_three_of_hinge (hingeHoldsAtSize_six_three_of_sum_leverage_lt hbound)

/-- **THE LEVERAGE TOTAL OF THE UNIFORM WEIGHT IS `m * k / 1`**, that is `k` times the
size: Parseval makes the atom sum `m` times the identity.  At `(6,3)` it is `18`, the
exact threshold of `Gtz.hingeHoldsAtSize_six_three_of_sum_leverage_lt`. -/
theorem sum_leverage_of_uniform (D : WeightedDesign m k)
    (huniform : ∀ c, D.weight c = (m : ℝ)⁻¹) :
    (∑ label, leverageOf (D.atom label)) = (m : ℝ) * (k : ℝ) := by
  have htr : Matrix.trace (totalGap D) = (m : ℝ) * (k : ℝ) - (k : ℝ) := by
    rw [totalGap, Matrix.trace_sub, Matrix.trace_one, subsetSum_univ_of_uniform D huniform,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [trace_totalGap D] at htr
  linarith

/-! ## 4. Newton's inequality, and the leverage-dependent lower end

The lower end `27` uses only that the inverse trace is below one.  Newton's inequality
between the elementary symmetric functions turns the same hypothesis into a bound that
GROWS with the leverage total, and `27` is its value at the smallest permitted leverage
total. -/

/-- **NEWTON AT SIZE THREE**, for a symmetric matrix.  The square of the second
elementary symmetric function dominates three times the product of the first and the
third.  The certificate is a sum of squares in the entries of the adjugate, so no
eigenvalue and no positivity are needed: symmetry alone carries it. -/
theorem three_mul_trace_mul_det_le_sq_secondMinorSum {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : ∀ i j : Fin 3, X j i = X i j) :
    3 * Matrix.trace X * X.det ≤ (secondMinorSum X) ^ 2 := by
  rw [Matrix.det_fin_three, Matrix.trace_fin_three, secondMinorSum,
    hsym 0 1, hsym 0 2, hsym 1 2]
  nlinarith [sq_nonneg (X 1 1 * X 2 2 - X 1 2 ^ 2 - (X 0 0 * X 2 2 - X 0 2 ^ 2)),
    sq_nonneg (X 1 1 * X 2 2 - X 1 2 ^ 2 - (X 0 0 * X 1 1 - X 0 1 ^ 2)),
    sq_nonneg (X 0 0 * X 2 2 - X 0 2 ^ 2 - (X 0 0 * X 1 1 - X 0 1 ^ 2)),
    sq_nonneg (X 0 2 * X 1 2 - X 0 1 * X 2 2),
    sq_nonneg (X 0 1 * X 1 2 - X 0 2 * X 1 1),
    sq_nonneg (X 0 1 * X 0 2 - X 0 0 * X 1 2)]

/-- **THE INVERSE TRACE IS THE SECOND MINOR SUM OVER THE DETERMINANT.**  One
adjugate. -/
theorem trace_inv_eq_secondMinorSum_div_det {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X.PosDef) : Matrix.trace X⁻¹ = secondMinorSum X / X.det := by
  have hadj : Matrix.trace X.adjugate = secondMinorSum X := by
    rw [Matrix.adjugate_fin_three, Matrix.trace_fin_three, secondMinorSum]
    simp
    ring
  rw [Matrix.inv_def, Matrix.trace_smul, Ring.inverse_eq_inv', hadj, smul_eq_mul,
    div_eq_inv_mul]

/-- **THE LEVERAGE-DEPENDENT LOWER END.**  A positive definite `3 x 3` matrix whose
inverse has trace below one has determinant above three times its trace. -/
theorem three_mul_trace_lt_det_of_trace_inv_lt_one {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X.PosDef) (htr : Matrix.trace X⁻¹ < 1) : 3 * Matrix.trace X < X.det := by
  have hsym : ∀ i j : Fin 3, X j i = X i j := fun i j => by
    have h := hX.1.eq
    have hij := congrFun (congrFun h i) j
    simpa [Matrix.conjTranspose_apply] using hij
  have hdet : 0 < X.det := hX.det_pos
  have hminor : 0 ≤ secondMinorSum X := secondMinorSum_nonneg hX.posSemidef
  have hkey := trace_inv_eq_secondMinorSum_div_det hX
  rw [hkey, div_lt_one hdet] at htr
  have hnewton := three_mul_trace_mul_det_le_sq_secondMinorSum hsym
  nlinarith [hnewton, htr, hminor, hdet]

/-- **THE TOTAL GAP DETERMINANT OF A PRIMITIVE `(6,3)` TIE EXCEEDS THREE TIMES ITS
TRACE**, that is three times the leverage total less the rank.  Against the landed
leverage floor `12` this recovers `27`, and it is strictly stronger at every larger
leverage total. -/
theorem three_mul_sum_leverage_lt_det_totalGap_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    3 * ((∑ label, leverageOf (D.atom label)) - 3) < (totalGap D).det := by
  have hkey := three_mul_trace_lt_det_of_trace_inv_lt_one (posDef_totalGap D (by norm_num))
    (trace_totalGap_inv_lt_one_of_isPrimitiveDesign_of_isTie D hprimitive htie)
  rw [trace_totalGap D] at hkey
  norm_num at hkey
  linarith

end Gtz
