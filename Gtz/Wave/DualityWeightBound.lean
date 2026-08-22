import Gtz.Wave.DualityMonotone

/-!
# The weight factor of the duality scalar, and a weight-free reduction

`Gtz.hingeHoldsAtSize_six_three_of_sq_det_totalGap_lt` reduces the hinge at `(6,3)`
to one scalar inequality, but that inequality still mentions the weights: it asks for

    det (total gap) ^ 2 * prod_c t_c  <  prod_c (1 - t_c).

This module removes the weights.  The arithmetic-geometric mean inequality, applied
once for each atom to the other `m - 1` weights, gives

    (m - 1) ^ m * prod_c t_c  <=  prod_c (1 - t_c)

for EVERY design of size `m`, with equality on the uniform weight.  At `(6,3)` the
factor is `5 ^ 6 = 15625`, so the reduction inherits a weight-free form: the hinge at
`(6,3)`, hence all of rank three, follows from

    det (total gap of D)  <  125

at every primitive `(6,3)` tie.

The constant is the best possible one.  Parseval pins the unweighted atom sum to `m`
times the identity on the uniform weight, so the total gap is `(m - 1)` times the
identity there and its determinant is exactly `5 ^ 3 = 125` at `(6,3)`.  That matches
the degeneracy recorded in
`Gtz.sq_det_totalGap_mul_prod_weight_eq_prod_coWeight_of_uniform`: the uniform locus
sits at equality in BOTH factors at once, and neither factor can be sharpened without
first excluding a uniform primitive tie.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## 1. One atom against the other weights -/

/-- **THE AM-GM STEP.**  The product of the weights other than `t_c` is at most the
`(m-1)`-st power of their arithmetic mean, and that mean is `(1 - t_c) / (m - 1)`
because the weights sum to one. -/
theorem prod_erase_weight_le_pow (D : WeightedDesign m k) (hm : 2 ≤ m) (c : Fin m) :
    ∏ d ∈ Finset.univ.erase c, D.weight d
      ≤ ((1 - D.weight c) / ((m : ℝ) - 1)) ^ (m - 1) := by
  have hm1 : 1 ≤ m := le_trans one_le_two hm
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hne : (m - 1 : ℕ) ≠ 0 := by omega
  have hcard : (Finset.univ.erase c).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  have hnzR : (((m - 1 : ℕ) : ℝ)) ≠ 0 := by rw [hcast]; intro h; linarith
  have hw : ∑ _d ∈ Finset.univ.erase c, (((m - 1 : ℕ) : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
  have hsum : ∑ d ∈ Finset.univ.erase c, D.weight d = 1 - D.weight c := by
    have hadd := Finset.add_sum_erase Finset.univ D.weight (Finset.mem_univ c)
    rw [D.weight_sum_one] at hadd
    linarith
  have hnonneg : ∀ i ∈ Finset.univ.erase c, (0 : ℝ) ≤ D.weight i :=
    fun i _ => (D.weight_pos i).le
  have key := Real.geom_mean_le_arith_mean_weighted (Finset.univ.erase c)
    (fun _ => (((m - 1 : ℕ) : ℝ))⁻¹) D.weight (fun _ _ => by positivity) hw hnonneg
  rw [Real.finsetProd_rpow _ _ hnonneg, ← Finset.mul_sum, hsum] at key
  have hXnn : (0 : ℝ) ≤ ∏ d ∈ Finset.univ.erase c, D.weight d :=
    Finset.prod_nonneg hnonneg
  have hpow : ((∏ d ∈ Finset.univ.erase c, D.weight d) ^ (((m - 1 : ℕ) : ℝ))⁻¹) ^ (m - 1)
      ≤ ((((m - 1 : ℕ) : ℝ))⁻¹ * (1 - D.weight c)) ^ (m - 1) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hXnn _) key (m - 1)
  rw [Real.rpow_inv_natCast_pow hXnn hne] at hpow
  refine hpow.trans_eq ?_
  rw [hcast]
  rw [div_eq_inv_mul]

/-! ## 2. The weight bound -/

/-- **THE WEIGHT BOUND.**  For every design of size `m ≥ 2` the co-weight product
dominates `(m-1)^m` times the weight product.

The proof is `Gtz.prod_erase_weight_le_pow` once for each atom, multiplied together:
the left sides multiply to the `(m-1)`-st power of the weight product, because each
weight is omitted exactly once, and the right sides multiply to the `(m-1)`-st power
of the co-weight product over `(m-1)^m`. -/
theorem pow_mul_prod_weight_le_prod_coWeight (D : WeightedDesign m k) (hm : 2 ≤ m) :
    ((m : ℝ) - 1) ^ m * ∏ c, D.weight c ≤ ∏ c, (1 - D.weight c) := by
  have hm1 : 1 ≤ m := le_trans one_le_two hm
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hne : (m - 1 : ℕ) ≠ 0 := by omega
  have hWpos : (0 : ℝ) < ∏ c, D.weight c := Finset.prod_pos fun c _ => D.weight_pos c
  have hCpos : (0 : ℝ) < ∏ c, (1 - D.weight c) :=
    Finset.prod_pos fun c _ => by have := weight_lt_one D hm c; linarith
  have hcancel : (∏ c, ∏ d ∈ Finset.univ.erase c, D.weight d) * (∏ c, D.weight c)
      = (∏ c, D.weight c) ^ m := by
    rw [← Finset.prod_mul_distrib,
      Finset.prod_congr rfl (fun c _ => Finset.prod_erase_mul _ _ (Finset.mem_univ c)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hleft : (∏ c, ∏ d ∈ Finset.univ.erase c, D.weight d)
      = (∏ c, D.weight c) ^ (m - 1) := by
    have hsplit : (∏ c, D.weight c) ^ m = (∏ c, D.weight c) ^ (m - 1) * (∏ c, D.weight c) := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hsplit] at hcancel
    exact mul_right_cancel₀ (ne_of_gt hWpos) hcancel
  have hprod : (∏ c, D.weight c) ^ (m - 1)
      ≤ ∏ c, ((1 - D.weight c) / ((m : ℝ) - 1)) ^ (m - 1) := by
    rw [← hleft]
    exact Finset.prod_le_prod (fun c _ => Finset.prod_nonneg fun i _ => (D.weight_pos i).le)
      (fun c _ => prod_erase_weight_le_pow D hm c)
  rw [Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hprod
  have hle := le_of_pow_le_pow_left₀ hne (by positivity) hprod
  rw [le_div_iff₀ (by positivity : (0:ℝ) < ((m : ℝ) - 1) ^ m)] at hle
  linarith

/-! ## 3. The uniform locus sits at equality -/

/-- **THE WEIGHT BOUND IS ATTAINED ON THE UNIFORM WEIGHT.**  So the constant
`(m-1)^m` cannot be improved for any size. -/
theorem pow_mul_prod_weight_eq_prod_coWeight_of_uniform (D : WeightedDesign m k)
    (huniform : ∀ c, D.weight c = (m : ℝ)⁻¹) :
    ((m : ℝ) - 1) ^ m * ∏ c, D.weight c = ∏ c, (1 - D.weight c) := by
  have hpos : 0 < m := pos_of_weightedDesign D
  have hcast : ((m : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hL : (∏ c, D.weight c) = ((m : ℝ)⁻¹) ^ m := by
    rw [Finset.prod_congr rfl fun c _ => huniform c, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hR : (∏ c, (1 - D.weight c)) = (1 - (m : ℝ)⁻¹) ^ m := by
    rw [Finset.prod_congr rfl fun c _ => by rw [huniform c], Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hL, hR, ← mul_pow]
  congr 1
  field_simp

/-- **THE TOTAL GAP ON THE UNIFORM WEIGHT** is `(m-1)` times the identity, so its
determinant is `(m-1)^k`.  At `(6,3)` that is `125`, the exact threshold of
`Gtz.hingeHoldsAtSize_six_three_of_det_totalGap_lt`. -/
theorem det_totalGap_of_uniform (D : WeightedDesign m k)
    (huniform : ∀ c, D.weight c = (m : ℝ)⁻¹) :
    (totalGap D).det = ((m : ℝ) - 1) ^ k := by
  have hgap : totalGap D = ((m : ℝ) - 1) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [totalGap, subsetSum_univ_of_uniform D huniform, sub_smul, one_smul]
  rw [hgap, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-! ## 4. The weight-free reduction at `(6,3)` -/

/-- **THE REDUCTION, WITHOUT THE WEIGHTS.**  If the squared total gap determinant of
every primitive `(6,3)` tie is below `5 ^ 6`, then the hinge holds at `(6,3)`.

The weights are gone: `Gtz.pow_mul_prod_weight_le_prod_coWeight` absorbs them into the
single constant `5 ^ 6`, and the duality involution of
`Gtz.hingeHoldsAtSize_six_three_of_sq_det_totalGap_lt` does the rest. -/
theorem hingeHoldsAtSize_six_three_of_sq_det_totalGap_lt_pow
    (hbound : ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
      (totalGap D).det ^ 2 < 15625) :
    HingeHoldsAtSize 6 3 := by
  refine hingeHoldsAtSize_six_three_of_sq_det_totalGap_lt ?_
  intro D hprim htie
  have hWpos : (0 : ℝ) < ∏ c, D.weight c := Finset.prod_pos fun c _ => D.weight_pos c
  have hbnd := pow_mul_prod_weight_le_prod_coWeight D (by norm_num : (2 : ℕ) ≤ 6)
  norm_num at hbnd
  have hlt := hbound D hprim htie
  nlinarith [hbnd, hlt, hWpos]

/-- **THE REDUCTION AT THE THRESHOLD `125`.**  The total gap of a design with two or
more atoms is positive definite, so the squared form is the same as a plain upper
bound on the determinant. -/
theorem hingeHoldsAtSize_six_three_of_det_totalGap_lt
    (hbound : ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
      (totalGap D).det < 125) :
    HingeHoldsAtSize 6 3 := by
  refine hingeHoldsAtSize_six_three_of_sq_det_totalGap_lt_pow ?_
  intro D hprim htie
  have hpos : 0 < (totalGap D).det := (posDef_totalGap D (by norm_num)).det_pos
  have hlt := hbound D hprim htie
  nlinarith [hpos, hlt]

/-- **ALL OF RANK THREE FROM ONE WEIGHT-FREE INEQUALITY.**  Composing with
`Gtz.gtzWeightedAll_three_of_hinge`. -/
theorem gtzWeightedAll_three_of_det_totalGap_lt
    (hbound : ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
      (totalGap D).det < 125) :
    GtzWeightedAll 3 :=
  gtzWeightedAll_three_of_hinge (hingeHoldsAtSize_six_three_of_det_totalGap_lt hbound)

end Gtz
