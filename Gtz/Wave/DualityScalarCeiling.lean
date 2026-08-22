import Gtz.Wave.GapDeterminantWindow

/-!
# The duality scalar, its reciprocal law, and its leverage ceiling

The whole sharp-duality route runs on ONE number attached to a design,

    Theta D = det (total gap D) ^ 2 * prod_c t_c / prod_c (1 - t_c).

`Gtz.prod_weight_mul_det_totalGap_mul_det_totalGap_naimarkSharpDesign` says the two
total gap determinants of a design and its sharp design multiply to the co-weight
product over the weight product.  Since the duality preserves the weights, that is
exactly the statement that `Theta` is a RECIPROCAL across the involution:

    Theta D * Theta (E D) = 1.

This module names the number, proves the reciprocal law, and reads the reduction of
the hinge off it: `Theta < 1` at every primitive `(6,3)` tie closes the hinge, hence
all of rank three, because `E` carries the primitive tie stratum to itself.

Then it puts a CEILING on `Theta` built from the leverages alone.  The weight factor
is at most `5 ^ (-6)` (`Gtz.pow_mul_prod_weight_le_prod_coWeight`) and the determinant
factor is at most the sixth power of a third of the gap trace
(`Gtz.det_le_cube_trace_div_three`), so at `(6,3)`

    Theta D <= ((sum of leverages - 3) / 15) ^ 6

at EVERY design, with equality exactly on the uniform weight.  The ceiling is one at
leverage total `18`, which is the uniform value.

The route is one-sided, and this is where.  The weight factor `prod_c t_c / prod_c
(1 - t_c)` has a positive upper bound and NO positive lower bound: send one weight to
zero and it goes to zero with it.  So the `<` half of the duality reduction admits a
weight-free sufficient condition and the `>` half does not.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k r : ℕ} {D : WeightedDesign m k}

/-! ## 1. The scalar -/

/-- **THE DUALITY SCALAR** of a design: the squared total gap determinant carried by
the weight-to-co-weight ratio.  The sharp duality inverts it. -/
noncomputable def dualityScalar (D : WeightedDesign m k) : ℝ :=
  (totalGap D).det ^ 2 * (∏ c, D.weight c) / ∏ c, (1 - D.weight c)

theorem dualityScalar_pos (D : WeightedDesign m k) (hm : 2 ≤ m) : 0 < dualityScalar D := by
  have hdet : 0 < (totalGap D).det := (posDef_totalGap D hm).det_pos
  have hW : (0 : ℝ) < ∏ c, D.weight c := Finset.prod_pos fun c _ => D.weight_pos c
  have hC : (0 : ℝ) < ∏ c, (1 - D.weight c) :=
    Finset.prod_pos fun c _ => by have := weight_lt_one D hm c; linarith
  rw [dualityScalar]
  positivity

/-! ## 2. The reciprocal law -/

/-- **THE RECIPROCAL LAW.**  A design and its sharp design have duality scalars that
multiply to one.  Everything geometric cancels: the product law of
`Gtz.prod_weight_mul_det_totalGap_mul_det_totalGap_naimarkSharpDesign` leaves only the
weights, and the duality copies the weights across. -/
theorem dualityScalar_mul_dualityScalar_naimarkSharpDesign {N : NaimarkDual D r}
    (F : SharpFrame N) (hm : 2 ≤ m) :
    dualityScalar D * dualityScalar (naimarkSharpDesign F hm) = 1 := by
  have hW : (0 : ℝ) < ∏ c, D.weight c := Finset.prod_pos fun c _ => D.weight_pos c
  have hC : (0 : ℝ) < ∏ c, (1 - D.weight c) :=
    Finset.prod_pos fun c _ => by have := weight_lt_one D hm c; linarith
  have hw : ∀ c, (naimarkSharpDesign F hm).weight c = D.weight c := fun _ => rfl
  have hwprod : (∏ c, (naimarkSharpDesign F hm).weight c) = ∏ c, D.weight c :=
    Finset.prod_congr rfl fun c _ => hw c
  have hcoprod : (∏ c, (1 - (naimarkSharpDesign F hm).weight c)) = ∏ c, (1 - D.weight c) :=
    Finset.prod_congr rfl fun c _ => by rw [hw c]
  have hlaw := prod_weight_mul_det_totalGap_mul_det_totalGap_naimarkSharpDesign F hm
  rw [dualityScalar, dualityScalar, hwprod, hcoprod]
  field_simp
  nlinarith [hlaw, hW, hC, sq_nonneg ((totalGap D).det * (totalGap (naimarkSharpDesign F hm)).det)]

/-! ## 3. The reduction -/

/-- **THE REDUCTION, IN ONE SCALAR.**  If the duality scalar is below one at every
primitive `(6,3)` tie then there is no primitive `(6,3)` tie, which is the hinge. -/
theorem hingeHoldsAtSize_six_three_of_dualityScalar_lt_one
    (hbound : ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D → dualityScalar D < 1) :
    HingeHoldsAtSize 6 3 := by
  refine hingeHoldsAtSize_six_three_of_sq_det_totalGap_lt ?_
  intro D hprim htie
  have hC : (0 : ℝ) < ∏ c, (1 - D.weight c) :=
    Finset.prod_pos fun c _ => by have := weight_lt_one D (by norm_num) c; linarith
  have hlt := hbound D hprim htie
  rw [dualityScalar, div_lt_one hC] at hlt
  exact hlt

/-- **THE UNIFORM LOCUS OF A SELF-DUAL CELL HAS DUALITY SCALAR ONE.**  The involution
says nothing there, and the reduction is exactly vacuous. -/
theorem dualityScalar_of_uniform (D : WeightedDesign m k) (hm : 2 ≤ m)
    (huniform : ∀ c, D.weight c = (m : ℝ)⁻¹) (hself : m = 2 * k) :
    dualityScalar D = 1 := by
  have hC : (0 : ℝ) < ∏ c, (1 - D.weight c) :=
    Finset.prod_pos fun c _ => by have := weight_lt_one D hm c; linarith
  have hkey := sq_det_totalGap_mul_prod_weight_eq_prod_coWeight_of_uniform D huniform hself
  rw [dualityScalar, hkey]
  field_simp

/-! ## 4. The leverage ceiling -/

/-- **THE LEVERAGE CEILING ON THE DUALITY SCALAR AT `(6,3)`.**  Both factors are
bounded by the same two facts: the weight factor by the arithmetic-geometric mean of
the weights, the determinant factor by the arithmetic-geometric mean of the gap
spectrum.  Both are equalities on the uniform weight, where the leverage total is `18`
and the ceiling is one. -/
theorem dualityScalar_le_pow_sum_leverage (D : WeightedDesign 6 3) :
    dualityScalar D ≤ (((∑ label, leverageOf (D.atom label)) - 3) / 15) ^ 6 := by
  have hsix : (2 : ℕ) ≤ 6 := by norm_num
  have hW : (0 : ℝ) < ∏ c, D.weight c := Finset.prod_pos fun c _ => D.weight_pos c
  have hC : (0 : ℝ) < ∏ c, (1 - D.weight c) :=
    Finset.prod_pos fun c _ => by have := weight_lt_one D hsix c; linarith
  have hdetpos : 0 < (totalGap D).det := (posDef_totalGap D hsix).det_pos
  have hcube := det_totalGap_le_cube_sum_leverage D hsix
  have htr : (3 : ℝ) < ∑ label, leverageOf (D.atom label) := by
    have h := trace_totalGap_pos D hsix (by norm_num)
    rw [trace_totalGap D] at h
    norm_num at h
    linarith
  have hbase : (0 : ℝ) ≤ ((∑ label, leverageOf (D.atom label)) - 3) / 3 := by linarith
  have hsq : (totalGap D).det ^ 2
      ≤ ((((∑ label, leverageOf (D.atom label)) - 3) / 3) ^ 3) ^ 2 :=
    pow_le_pow_left₀ hdetpos.le hcube 2
  have hwt := pow_mul_prod_weight_le_prod_coWeight D hsix
  norm_num at hwt
  rw [dualityScalar, div_le_iff₀ hC]
  have hpow : ((((∑ label, leverageOf (D.atom label)) - 3) / 3) ^ 3) ^ 2
      = 15625 * ((((∑ label, leverageOf (D.atom label)) - 3) / 15) ^ 6) := by
    ring
  rw [hpow] at hsq
  have hceilnn : (0 : ℝ) ≤ (((∑ label, leverageOf (D.atom label)) - 3) / 15) ^ 6 := by positivity
  nlinarith [hsq, hwt, hW, hceilnn, hdetpos, sq_nonneg (totalGap D).det]

/-- **THE LEVERAGE CEILING CLOSES THE HINGE, THROUGH THE SCALAR.**  Below leverage
total `18` the ceiling of `Gtz.dualityScalar_le_pow_sum_leverage` is below one. -/
theorem dualityScalar_lt_one_of_sum_leverage_lt (D : WeightedDesign 6 3)
    (hlev : (∑ label, leverageOf (D.atom label)) < 18) : dualityScalar D < 1 := by
  have hsix : (2 : ℕ) ≤ 6 := by norm_num
  have hceil := dualityScalar_le_pow_sum_leverage D
  have htr : (3 : ℝ) < ∑ label, leverageOf (D.atom label) := by
    have h := trace_totalGap_pos D hsix (by norm_num)
    rw [trace_totalGap D] at h
    norm_num at h
    linarith
  have hbase : (0 : ℝ) ≤ ((∑ label, leverageOf (D.atom label)) - 3) / 15 := by linarith
  have hlt1 : ((∑ label, leverageOf (D.atom label)) - 3) / 15 < 1 := by linarith
  have hsmall : (((∑ label, leverageOf (D.atom label)) - 3) / 15) ^ 6 < 1 :=
    pow_lt_one₀ hbase hlt1 (by norm_num)
  linarith

end Gtz
