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

/-! ## 5. The law in the design's own vocabulary

The Weinstein-Aronszajn identity turns the chart gap determinant into the total gap
determinant scaled by the weight product, so the product law loses its sign and its
chart. -/

/-- **THE CHART GAP DETERMINANT IS THE TOTAL GAP DETERMINANT**, scaled by the weight
product and a parity sign.  One Weinstein-Aronszajn step: the chart gap is the
weight diagonal times a rank-`k` perturbation of the identity, and the perturbation
commutes across to the total gap. -/
theorem det_chartGapOfDesign_eq (D : WeightedDesign m k) :
    (chartGapOfDesign D).det
      = (-1) ^ (m + k) * (∏ c, D.weight c) * (totalGap D).det := by
  have hfac : chartGapOfDesign D
      = -(Matrix.diagonal D.weight * (1 - invRootAtomRows D * (scaledAtomRows D)ᵀ)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      weightDiagonal_mul_invRootAtomRows, chartGapOfDesign, projectionOfDesign]
    abel
  have hcomm : (1 - invRootAtomRows D * (scaledAtomRows D)ᵀ).det
      = (1 - (scaledAtomRows D)ᵀ * invRootAtomRows D).det :=
    Matrix.det_one_sub_mul_comm _ _
  have hgap : (1 : Matrix (Fin k) (Fin k) ℝ) - (scaledAtomRows D)ᵀ * invRootAtomRows D
      = -(totalGap D) := by
    rw [transpose_scaledAtomRows_mul_invRootAtomRows]; abel
  rw [hfac, Matrix.det_neg, Matrix.det_mul, hcomm, hgap, Matrix.det_neg, Matrix.det_diagonal,
    Fintype.card_fin, Fintype.card_fin, pow_add]
  ring

/-- **THE PRODUCT LAW, WITHOUT SIGN OR CHART.**  The two total gap determinants of a
design and its sharp design multiply to the ratio of the co-weight product to the
weight product. -/
theorem prod_weight_mul_det_totalGap_mul_det_totalGap_naimarkSharpDesign
    {N : NaimarkDual D r} (F : SharpFrame N) (hm : 2 ≤ m) :
    (∏ c, D.weight c) * ((totalGap D).det * (totalGap (naimarkSharpDesign F hm)).det)
      = ∏ c, (1 - D.weight c) := by
  have hrank : k + r = m := N.rankAdd
  have hprod := det_chartGap_mul_det_chartGap_naimarkSharpDesign F hm
  rw [det_chartGapOfDesign_eq D, det_chartGapOfDesign_eq (naimarkSharpDesign F hm)] at hprod
  have hw : ∀ c, (naimarkSharpDesign F hm).weight c = D.weight c := fun _ => rfl
  have hwprod : (∏ c, (naimarkSharpDesign F hm).weight c) = ∏ c, D.weight c :=
    Finset.prod_congr rfl fun c _ => hw c
  have hmass : (∏ c, D.weight c * (1 - D.weight c))
      = (∏ c, D.weight c) * ∏ c, (1 - D.weight c) := Finset.prod_mul_distrib
  rw [hwprod, hmass] at hprod
  have hsign : ((-1 : ℝ) ^ (m + k)) * ((-1 : ℝ) ^ (m + r)) = (-1) ^ m := by
    rw [← pow_add]
    have hexp : m + k + (m + r) = 2 * m + m := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  have hne : ((-1 : ℝ) ^ m) ≠ 0 := by positivity
  have hprodPos : (0 : ℝ) < ∏ c, D.weight c := Finset.prod_pos fun c _ => D.weight_pos c
  have hL : ((-1 : ℝ) ^ (m + k) * (∏ c, D.weight c) * (totalGap D).det)
        * ((-1 : ℝ) ^ (m + r) * (∏ c, D.weight c)
            * (totalGap (naimarkSharpDesign F hm)).det)
      = (-1 : ℝ) ^ m * ((∏ c, D.weight c)
          * ((∏ c, D.weight c)
              * ((totalGap D).det * (totalGap (naimarkSharpDesign F hm)).det))) := by
    rw [← hsign]; ring
  rw [hL] at hprod
  exact mul_left_cancel₀ (ne_of_gt hprodPos) (mul_left_cancel₀ hne hprod)
/-- **THE REDUCTION, IN THE DESIGN'S OWN VOCABULARY.**  No chart and no sign: if the
squared total gap determinant, weighted by the weight product, stays strictly below
the co-weight product at every primitive `(6,3)` tie, then there is no primitive
`(6,3)` tie and the hinge holds at `(6,3)`.

Since `Gtz.gtzWeightedAll_three_of_hinge` carries the hinge at `(6,3)` to all of
rank three, this is a reduction of rank three to one scalar inequality. -/
theorem hingeHoldsAtSize_six_three_of_sq_det_totalGap_lt
    (hbound : ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
      (totalGap D).det ^ 2 * (∏ c, D.weight c) < ∏ c, (1 - D.weight c)) :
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
  have hw : ∀ c, E.weight c = D.weight c := fun _ => rfl
  have hwprod : (∏ c, E.weight c) = ∏ c, D.weight c := Finset.prod_congr rfl fun c _ => hw c
  have hcoprod : (∏ c, (1 - E.weight c)) = ∏ c, (1 - D.weight c) :=
    Finset.prod_congr rfl fun c _ => by rw [hw c]
  have hprodPos : (0 : ℝ) < ∏ c, D.weight c := Finset.prod_pos fun c _ => D.weight_pos c
  have hcoPos : (0 : ℝ) < ∏ c, (1 - D.weight c) :=
    Finset.prod_pos fun c _ => by have := weight_lt_one D hsix c; linarith
  have h1 := hbound D hprim htie
  have h2 := hbound E hEprim hEtie
  rw [hwprod, hcoprod] at h2
  have hlaw := prod_weight_mul_det_totalGap_mul_det_totalGap_naimarkSharpDesign F hsix
  have hX0 : (0 : ℝ) ≤ (totalGap D).det ^ 2 * (∏ c, D.weight c) := by positivity
  have hY0 : (0 : ℝ) ≤ (totalGap E).det ^ 2 * (∏ c, D.weight c) := by positivity
  nlinarith [h1, h2, hlaw, hX0, hY0, hprodPos, hcoPos,
    sq_nonneg ((totalGap D).det * (totalGap E).det)]

/-! ## 6. Where the reduction degenerates

The inequality of `Gtz.hingeHoldsAtSize_six_three_of_sq_det_totalGap_lt` cannot be
relaxed to a non-strict one, because the two sides are EQUAL on the uniform locus of
every self-dual cell.  Parseval pins the unweighted moment there, so the total gap is
a scalar and both sides collapse to the same power of `m - 1`. -/

/-- **THE UNIFORM LOCUS OF A SELF-DUAL CELL SITS AT EQUALITY.**  When the weights are
uniform and the size is twice the rank, the squared total gap determinant times the
weight product equals the co-weight product exactly.

So the duality scalar is one on the whole uniform locus, the involution says nothing
there, and any route through `Gtz.hingeHoldsAtSize_six_three_of_sq_det_totalGap_lt`
must first exclude a uniform primitive tie. -/
theorem sq_det_totalGap_mul_prod_weight_eq_prod_coWeight_of_uniform
    (D : WeightedDesign m k) (huniform : ∀ c, D.weight c = (m : ℝ)⁻¹) (hself : m = 2 * k) :
    (totalGap D).det ^ 2 * (∏ c, D.weight c) = ∏ c, (1 - D.weight c) := by
  have hpos : 0 < m := pos_of_weightedDesign D
  have hcast : ((m : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hgap : totalGap D = ((m : ℝ) - 1) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [totalGap, subsetSum_univ_of_uniform D huniform, sub_smul, one_smul]
  have hdet : (totalGap D).det = ((m : ℝ) - 1) ^ k := by
    rw [hgap, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hprod : (∏ _c : Fin m, ((m : ℝ)⁻¹)) = ((m : ℝ)⁻¹) ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hco : (∏ _c : Fin m, (1 - (m : ℝ)⁻¹)) = (1 - (m : ℝ)⁻¹) ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hone : (1 : ℝ) - (m : ℝ)⁻¹ = ((m : ℝ) - 1) * (m : ℝ)⁻¹ := by field_simp
  rw [show (∏ c, D.weight c) = ∏ _c : Fin m, ((m : ℝ)⁻¹) from
        Finset.prod_congr rfl fun c _ => huniform c,
      show (∏ c, (1 - D.weight c)) = ∏ _c : Fin m, (1 - (m : ℝ)⁻¹) from
        Finset.prod_congr rfl fun c _ => by rw [huniform c],
      hprod, hco, hdet, hone, mul_pow, ← pow_mul, hself]
  ring

end Gtz
