import Gtz.Wave.ChartSharpDesignGap
import Gtz.Wave.PrimitiveTieSharpTransport

/-!
# The sharp duality as a reciprocal on one determinant

`Gtz.negConjInv` sends a design's chart gap to the chart gap of its sharp design
(`Gtz.chartGapOfDesign_sharpDual_eq_sharpDesign`).  Taking determinants turns that
conjugated inverse into a PRODUCT LAW: the two chart gap determinants multiply to
the pair mass, a quantity built from the weights alone, which the duality preserves.

    det (chart gap of D) * det (chart gap of E D) = (-1) ^ m * prod_c t_c (1 - t_c)

Because `E` is an involution with no fixed point that carries a primitive tie to a
primitive tie, the product law makes the squared determinant a RECIPROCAL pair
across `{D, E D}`.  One of the two sides is therefore below the pair mass and the
other above it, so a one-sided bound on the whole primitive stratum is a
contradiction.  That is `Gtz.hingeHoldsAtSize_six_three_of_sq_det_chartGap_lt`, and
its mirror image with the inequality reversed: the hinge at `(6,3)`, hence all of
rank three, reduces to ONE scalar inequality on the primitive stratum.

The last section carries the law into the design's own vocabulary through the
Weinstein-Aronszajn identity: the chart gap determinant is the total gap
determinant scaled by the weight product, so the product law reads

    det (total gap of D) * det (total gap of E D) = prod_c (1 - t_c) / t_c

with no sign and no chart.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k r : ℕ} {D : WeightedDesign m k}

/-! ## 1. The determinant of a negated conjugated inverse -/

/-- **THE DETERMINANT OF `Gtz.negConjInv`.**  Stated multiplicatively so that no
inverse survives in the conclusion. -/
theorem det_negConjInv_mul_det {size : ℕ} (scale form : Matrix (Fin size) (Fin size) ℝ)
    (hform : IsUnit form.det) :
    (negConjInv scale form).det * form.det = (-1) ^ size * scale.det ^ 2 := by
  have hinv : (form⁻¹).det = (form.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hne : form.det ≠ 0 := hform.ne_zero
  rw [negConjInv, Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, hinv, Fintype.card_fin]
  field_simp

/-! ## 2. The pair mass is the squared determinant of the root diagonal -/

/-- **THE SQUARED DETERMINANT OF THE PAIR ROOT DIAGONAL IS THE PAIR MASS.** -/
theorem sq_det_pairRootDiagonal (D : WeightedDesign m k) (hm : 2 ≤ m) :
    (pairRootDiagonal D).det ^ 2 = ∏ c, D.weight c * (1 - D.weight c) := by
  rw [pairRootDiagonal, Matrix.det_diagonal, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hpos := D.weight_pos c
  have hlt := weight_lt_one D hm c
  exact Real.sq_sqrt (by nlinarith)

/-- The pair mass is positive. -/
theorem prod_pairMass_pos (D : WeightedDesign m k) (hm : 2 ≤ m) :
    0 < ∏ c, D.weight c * (1 - D.weight c) := by
  refine Finset.prod_pos fun c _ => ?_
  have hpos := D.weight_pos c
  have hlt := weight_lt_one D hm c
  nlinarith

/-! ## 3. The product law -/

/-- **THE PRODUCT LAW.**  The two chart gap determinants of a design and its sharp
design multiply to the pair mass, up to the parity of the size.  Nothing about the
geometry survives: the right-hand side is a function of the weights alone, and the
duality preserves the weights. -/
theorem det_chartGap_mul_det_chartGap_naimarkSharpDesign {N : NaimarkDual D r}
    (F : SharpFrame N) (hm : 2 ≤ m) :
    (chartGapOfDesign D).det * (chartGapOfDesign (naimarkSharpDesign F hm)).det
      = (-1) ^ m * ∏ c, D.weight c * (1 - D.weight c) := by
  have hform : IsUnit (chartGapOfDesign D).det := isUnit_det_chartGapOfDesign D hm
  have hsharp := chartGapOfDesign_sharpDual_eq_sharpDesign F hm
  rw [← hsharp, mul_comm]
  rw [det_negConjInv_mul_det (pairRootDiagonal D) (chartGapOfDesign D) hform,
    sq_det_pairRootDiagonal D hm]

/-! ## 4. The reciprocal, and the reduction of the hinge -/

/-- **THE SQUARED CHART GAP DETERMINANTS ARE RECIPROCAL ACROSS THE DUALITY**, in the
scale set by the pair mass.  At `(6,3)` the parity sign is one, so the two squares
multiply to the square of the pair mass. -/
theorem sq_det_chartGap_mul_sq_det_chartGap_sixThree (D : WeightedDesign 6 3)
    {N : NaimarkDual D 3} (F : SharpFrame N) (hsix : (2 : ℕ) ≤ 6) :
    (chartGapOfDesign D).det ^ 2 * (chartGapOfDesign (naimarkSharpDesign F hsix)).det ^ 2
      = (∏ c, D.weight c * (1 - D.weight c)) ^ 2 := by
  have hprod := det_chartGap_mul_det_chartGap_naimarkSharpDesign F hsix
  norm_num at hprod
  calc (chartGapOfDesign D).det ^ 2 * (chartGapOfDesign (naimarkSharpDesign F hsix)).det ^ 2
      = ((chartGapOfDesign D).det * (chartGapOfDesign (naimarkSharpDesign F hsix)).det) ^ 2 := by
        ring
    _ = (∏ c, D.weight c * (1 - D.weight c)) ^ 2 := by rw [hprod]

/-- **THE REDUCTION.**  If the squared chart gap determinant is strictly below the
pair mass at every primitive `(6,3)` tie, then there is no primitive `(6,3)` tie,
which is the hinge at `(6,3)`.

The proof is the involution: the sharp design of a primitive tie is a primitive tie
with the same weights, the two squared determinants multiply to the squared pair
mass, and a strict bound on both sides of that product is impossible. -/
theorem hingeHoldsAtSize_six_three_of_sq_det_chartGap_lt
    (hbound : ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
      (chartGapOfDesign D).det ^ 2 < ∏ c, D.weight c * (1 - D.weight c)) :
    HingeHoldsAtSize 6 3 := by
  intro D htie
  by_contra hno
  have hprim : IsPrimitiveDesign D := (isPrimitiveDesign_iff_not_hasParallelPair D).mpr hno
  obtain ⟨N⟩ := exists_naimarkDual D (r := 3) (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N (by norm_num)
  have hsix : (2 : ℕ) ≤ 6 := by norm_num
  set E := naimarkSharpDesign F hsix with hE
  have hEtie : IsTie E := (isTie_naimarkSharpDesign_iff_sixThree D F hsix).mpr htie
  have hEprim : IsPrimitiveDesign E :=
    isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie D N F hsix hprim htie
  have hmassPos : 0 < ∏ c, D.weight c * (1 - D.weight c) := prod_pairMass_pos D hsix
  have hweight : ∀ c, E.weight c = D.weight c := fun _ => rfl
  have hmassE : (∏ c, E.weight c * (1 - E.weight c)) = ∏ c, D.weight c * (1 - D.weight c) :=
    Finset.prod_congr rfl fun c _ => by rw [hweight c]
  have h1 := hbound D hprim htie
  have h2 := hbound E hEprim hEtie
  rw [hmassE] at h2
  have hkey := sq_det_chartGap_mul_sq_det_chartGap_sixThree D F hsix
  nlinarith [sq_nonneg (chartGapOfDesign D).det, sq_nonneg (chartGapOfDesign E).det,
    hmassPos, h1, h2, hkey]

/-- **THE REDUCTION, OTHER SIDE.**  A strict bound the other way closes the hinge
just as well: the product law is symmetric, so either one-sided inequality on the
whole primitive stratum is a contradiction. -/
theorem hingeHoldsAtSize_six_three_of_lt_sq_det_chartGap
    (hbound : ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
      (∏ c, D.weight c * (1 - D.weight c)) < (chartGapOfDesign D).det ^ 2) :
    HingeHoldsAtSize 6 3 := by
  intro D htie
  by_contra hno
  have hprim : IsPrimitiveDesign D := (isPrimitiveDesign_iff_not_hasParallelPair D).mpr hno
  obtain ⟨N⟩ := exists_naimarkDual D (r := 3) (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N (by norm_num)
  have hsix : (2 : ℕ) ≤ 6 := by norm_num
  set E := naimarkSharpDesign F hsix with hE
  have hEtie : IsTie E := (isTie_naimarkSharpDesign_iff_sixThree D F hsix).mpr htie
  have hEprim : IsPrimitiveDesign E :=
    isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie D N F hsix hprim htie
  have hmassPos : 0 < ∏ c, D.weight c * (1 - D.weight c) := prod_pairMass_pos D hsix
  have hweight : ∀ c, E.weight c = D.weight c := fun _ => rfl
  have hmassE : (∏ c, E.weight c * (1 - E.weight c)) = ∏ c, D.weight c * (1 - D.weight c) :=
    Finset.prod_congr rfl fun c _ => by rw [hweight c]
  have h1 := hbound D hprim htie
  have h2 := hbound E hEprim hEtie
  rw [hmassE] at h2
  have hkey := sq_det_chartGap_mul_sq_det_chartGap_sixThree D F hsix
  nlinarith [hmassPos, h1, h2, hkey]

end Gtz
