import Gtz.Quantitative.EqualShareSixThree
import Gtz.Quantitative.MirrorLaw

/-!
# The field fence of the sign-free residual at the equal-share stratum

`Gtz.exists_signFreeTripleResidual_le_four_ninths` closes the equal-share `(6,3)` stratum from
ONE hypothesis, the norm cap

  `sigma_C + 2 sqrt(p_C) <= 1`     at every triple,

with `sigma_C` the sum of the three squared direction correlations and `p_C` their product.  The
cap is REAL ONLY: the complex trine has `sigma = 1` and `sqrt p = 1/(2 sqrt 3)` at its two
within-group triples, so the cap fails there by `1/sqrt 3`.  The obvious question is how much of
the cap the proof really needs, and in particular whether the FIELD-BLIND part of it is enough.

Two consequences of the cap are field blind, because each has a proof that reads the same over
`R` and over `C`.

* `Gtz.directionTripleSigma_le_one_six`: `sigma_C <= 1`.  Over either field this is the sum of
  the two determinant conditions of the compressed sandwich `-1 <= Gamma[C] <= 1`, whose odd
  parts cancel, so no absolute value and no realness enters.
* The vanishing supply chain `Gtz.sum_sdiff_directionGram_mul_six` gives four reals of sum zero
  at every pair, so their moduli obey the polygon inequality
  `Gtz.directionGram_edgePolygon_six`.  Over `C` the four numbers are complex of sum zero and the
  same inequality holds.

**THE RESULT OF THIS MODULE.**  The first consequence ALONE does not carry the theorem.
`Gtz.not_signFreeResidualFieldBlindSixThree` refutes

  for every nonnegative edge weight with vertex sums one and `sigma_C <= 1` at every triple,
  some triple has `h_C = sigma_C - 3 sqrt(p_C) <= 4/9`,

at an explicit rational weight system, `Gtz.fieldFenceWeight`.  Its zero set is the four-cycle
`0-1-2-3-0` together with the pair `{4,5}`, its three nonzero levels are `1/2` on the two
diagonals `{0,2}` and `{1,3}` and `1/4` on the eight pairs that meet `{4,5}`, every vertex sum is
one, every `sigma_C` is `1/2` or `1`, and every one of the twenty residuals is `1/2` or
`1 - 3 sqrt(1/32)`, both STRICTLY ABOVE `4/9`.  The least margin is
`1 - 3 sqrt(1/32) - 4/9 = 5/9 - 3 sqrt(2)/8 = 0.02522...`.

So the product term of the cap is load bearing, not decoration, and a field-blind proof of the
equal-share stratum must spend something the squared moduli alone do not see.  The measured
answer is the edge polygon: with it the modulus statement holds again, with a margin of
`0.0543` in direction units, against `0.0544` at the worst complex equal-share frame and
`0.0594` at the worst real one.  That measurement is recorded in the campaign ledger and is not
formalised here.

The witness is NOT a chart.  It fails the edge polygon at eight of the fifteen pairs, and the
wall law forbids its zero pattern at an equal-share chart, where the vanishing pairs form a
perfect matching or two disjoint triangles and never a four-cycle plus an edge.  The refutation
is therefore a statement about the hypothesis set of
`Gtz.exists_signFreeTripleResidual_le_four_ninths` and not about the stratum.
-/

namespace Gtz

open scoped BigOperators

/-! ## 1. The field-blind half of the cap -/

/-- **THE FIELD-BLIND CAP.**  At the equal-share `(6,3)` stratum every triple has
`sigma_C <= 1`.  This is the cap with its product term discarded, and unlike the cap itself it
survives the passage to `C`: over either field it is the sum of the two determinant conditions
of `-1 <= Gamma[C] <= 1`, whose oriented products cancel. -/
theorem directionTripleSigma_le_one_six (D : WeightedDesign 6 3) (hequal : IsEqualShare D)
    {firstIndex secondIndex thirdIndex : Fin 6} (hfirstSecond : firstIndex ≠ secondIndex)
    (hfirstThird : firstIndex ≠ thirdIndex) (hsecondThird : secondIndex ≠ thirdIndex) :
    directionTripleSigma D firstIndex secondIndex thirdIndex ≤ 1 := by
  have hcap := directionGram_normCap_triple_six D hequal hfirstSecond hfirstThird hsecondThird
  have habs : (0 : ℝ) ≤ |directionGram D firstIndex secondIndex
      * directionGram D firstIndex thirdIndex * directionGram D secondIndex thirdIndex| :=
    abs_nonneg _
  simp only [directionTripleSigma]
  linarith

/-! ## 2. The polygon inequality of four reals of sum zero -/

/-- Four reals of sum zero obey the polygon inequality: each is bounded by the sum of the
absolute values of the other three. -/
theorem abs_le_sum_abs_of_add_add_add_eq_zero {first second third fourth : ℝ}
    (hsum : first + second + third + fourth = 0) :
    |first| ≤ |second| + |third| + |fourth| := by
  rcases abs_cases first with ⟨hcase, _⟩ | ⟨hcase, _⟩ <;> rw [hcase] <;>
    linarith [le_abs_self second, le_abs_self third, le_abs_self fourth,
      neg_abs_le second, neg_abs_le third, neg_abs_le fourth]

/-- **THE EDGE POLYGON at the equal-share `(6,3)` stratum.**  The vanishing supply chain
`Gtz.sum_sdiff_directionGram_mul_six` makes the four products `gamma_cx gamma_xd` sum to zero, so
each is bounded by the sum of the other three.  The hypothesis names the four remaining indices,
which is what a caller holding a labelling already has.  Over `C` the four numbers are complex of
sum zero and the same conclusion holds, so the statement is field blind. -/
theorem directionGram_edgePolygon_six (D : WeightedDesign 6 3) (hequal : IsEqualShare D)
    {firstIndex secondIndex : Fin 6} (hdistinct : firstIndex ≠ secondIndex)
    {otherFirst otherSecond otherThird otherFourth : Fin 6}
    (hset : (Finset.univ \ ({firstIndex, secondIndex} : Finset (Fin 6)))
      = {otherFirst, otherSecond, otherThird, otherFourth})
    (hone : otherFirst ≠ otherSecond) (htwo : otherFirst ≠ otherThird)
    (hthree : otherFirst ≠ otherFourth) (hfour : otherSecond ≠ otherThird)
    (hfive : otherSecond ≠ otherFourth) (hsix : otherThird ≠ otherFourth) :
    |directionGram D firstIndex otherFirst * directionGram D otherFirst secondIndex|
      ≤ |directionGram D firstIndex otherSecond * directionGram D otherSecond secondIndex|
        + |directionGram D firstIndex otherThird * directionGram D otherThird secondIndex|
        + |directionGram D firstIndex otherFourth * directionGram D otherFourth secondIndex| := by
  have hchain := sum_sdiff_directionGram_mul_six D hequal hdistinct
  rw [hset] at hchain
  rw [Finset.sum_insert (by simp [hone, htwo, hthree]),
    Finset.sum_insert (by simp [hfour, hfive]),
    Finset.sum_insert (by simp [hsix]), Finset.sum_singleton] at hchain
  exact abs_le_sum_abs_of_add_add_add_eq_zero (by linarith)

/-! ## 3. The witness -/

/-- **THE FIELD FENCE WEIGHT SYSTEM.**  A rational edge weight on `Fin 6` whose zero set is the
four-cycle `0-1-2-3-0` together with the pair `{4,5}`.  The two diagonals of the four-cycle carry
`1/2` and the eight pairs that meet `{4,5}` carry `1/4`. -/
noncomputable def fieldFenceWeight (firstIndex secondIndex : Fin 6) : ℝ :=
  if firstIndex.val = secondIndex.val then 0
  else if 4 ≤ firstIndex.val ∧ 4 ≤ secondIndex.val then 0
  else if 4 ≤ firstIndex.val ∨ 4 ≤ secondIndex.val then 1 / 4
  else if (firstIndex.val + 2) % 4 = secondIndex.val then 1 / 2
  else 0

/-- The field fence weight system is symmetric. -/
theorem fieldFenceWeight_comm (firstIndex secondIndex : Fin 6) :
    fieldFenceWeight firstIndex secondIndex = fieldFenceWeight secondIndex firstIndex := by
  fin_cases firstIndex <;> fin_cases secondIndex <;> norm_num [fieldFenceWeight]

/-- Every entry of the field fence weight system is nonnegative. -/
theorem fieldFenceWeight_nonneg (firstIndex secondIndex : Fin 6) :
    0 ≤ fieldFenceWeight firstIndex secondIndex := by
  fin_cases firstIndex <;> fin_cases secondIndex <;> norm_num [fieldFenceWeight]

/-- Every vertex sum of the field fence weight system is one. -/
theorem fieldFenceWeight_vertexSum (vertexIndex : Fin 6) :
    ∑ otherIndex ∈ Finset.univ.erase vertexIndex, fieldFenceWeight vertexIndex otherIndex = 1 := by
  have hdiagonal : fieldFenceWeight vertexIndex vertexIndex = 0 := by
    simp [fieldFenceWeight]
  have hsplit : ∑ otherIndex ∈ Finset.univ.erase vertexIndex,
      fieldFenceWeight vertexIndex otherIndex
      = (∑ otherIndex : Fin 6, fieldFenceWeight vertexIndex otherIndex)
        - fieldFenceWeight vertexIndex vertexIndex := by
    rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ vertexIndex)]
  rw [hsplit, hdiagonal, sub_zero, Fin.sum_univ_six]
  fin_cases vertexIndex <;> norm_num [fieldFenceWeight]

/-! ## 4. The two residual shapes -/

/-- A triple whose three weights have a vanishing product and sum `1/2` has residual `1/2`,
strictly above `4/9`. -/
private theorem residual_gt_of_prod_zero {firstWeight secondWeight thirdWeight : ℝ}
    (hsum : firstWeight + secondWeight + thirdWeight = 1 / 2)
    (hprod : firstWeight * secondWeight * thirdWeight = 0) :
    4 / 9 < signFreeTripleResidual firstWeight secondWeight thirdWeight := by
  rw [signFreeTripleResidual, hsum, hprod, Real.sqrt_zero]
  norm_num

/-- A triple whose three weights have product `1/32` and sum `1` has residual
`1 - 3 sqrt(1/32)`, strictly above `4/9`. -/
private theorem residual_gt_of_prod_full {firstWeight secondWeight thirdWeight : ℝ}
    (hsum : firstWeight + secondWeight + thirdWeight = 1)
    (hprod : firstWeight * secondWeight * thirdWeight = 1 / 32) :
    4 / 9 < signFreeTripleResidual firstWeight secondWeight thirdWeight := by
  have hroot : Real.sqrt (1 / 32 : ℝ) < 5 / 27 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 32 by norm_num)
    have hnonneg := Real.sqrt_nonneg (1 / 32 : ℝ)
    nlinarith [hsq, hnonneg]
  rw [signFreeTripleResidual, hsum, hprod]
  linarith

set_option linter.unusedTactic false in
/-- **EVERY TRIPLE OF THE WITNESS SITS STRICTLY ABOVE `4/9`.** -/
theorem fieldFenceWeight_four_ninths_lt_residual (firstIndex secondIndex thirdIndex : Fin 6)
    (hfirstSecond : firstIndex ≠ secondIndex) (hfirstThird : firstIndex ≠ thirdIndex)
    (hsecondThird : secondIndex ≠ thirdIndex) :
    4 / 9 < signFreeTripleResidual (fieldFenceWeight firstIndex secondIndex)
      (fieldFenceWeight firstIndex thirdIndex) (fieldFenceWeight secondIndex thirdIndex) := by
  fin_cases firstIndex <;> fin_cases secondIndex <;> fin_cases thirdIndex <;>
    first
      | exact absurd rfl hfirstSecond
      | exact absurd rfl hfirstThird
      | exact absurd rfl hsecondThird
      | (refine residual_gt_of_prod_zero ?_ ?_ <;>
            (norm_num [fieldFenceWeight]; done))
      | (refine residual_gt_of_prod_full ?_ ?_ <;>
            (norm_num [fieldFenceWeight]; done))

/-- **EVERY TRIPLE OF THE WITNESS OBEYS THE FIELD-BLIND CAP `sigma_C <= 1`.** -/
theorem fieldFenceWeight_sigma_le_one (firstIndex secondIndex thirdIndex : Fin 6) :
    fieldFenceWeight firstIndex secondIndex + fieldFenceWeight firstIndex thirdIndex
      + fieldFenceWeight secondIndex thirdIndex ≤ 1 := by
  fin_cases firstIndex <;> fin_cases secondIndex <;> fin_cases thirdIndex <;>
    norm_num [fieldFenceWeight]

/-! ## 5. The refutation -/

/-- **THE FIELD-BLIND WEAKENING** of the hypothesis set of
`Gtz.exists_signFreeTripleResidual_le_four_ninths`: the norm cap is replaced by its field-blind
consequence `sigma_C <= 1`, and the vertex sums are added, which the chart supplies for free
through `Gtz.sum_sq_directionGram_erase_of_isEqualShare`.  Everything in the hypothesis is a
statement that holds at a Hermitian chart as well as at a real one. -/
def SignFreeResidualFieldBlindSixThree : Prop :=
  ∀ weightOf : Fin 6 → Fin 6 → ℝ,
    (∀ first second, 0 ≤ weightOf first second) →
    (∀ vertexIndex, ∑ otherIndex ∈ Finset.univ.erase vertexIndex,
      weightOf vertexIndex otherIndex = 1) →
    (∀ first second third : Fin 6,
      weightOf first second + weightOf first third + weightOf second third ≤ 1) →
    ∃ first second third : Fin 6, first ≠ second ∧ first ≠ third ∧ second ≠ third ∧
      signFreeTripleResidual (weightOf first second) (weightOf first third)
        (weightOf second third) ≤ 4 / 9

/-- **THE FIELD FENCE.**  The field-blind weakening is FALSE.  The product term of the norm cap
is load bearing: the squared moduli, the vertex sums and `sigma_C <= 1` do not force a triple
below `4/9`.  Every hypothesis of the weakening holds at `Gtz.fieldFenceWeight` and the
conclusion fails at all twenty triples, with least margin `5/9 - 3 sqrt(2)/8`. -/
theorem not_signFreeResidualFieldBlindSixThree : ¬ SignFreeResidualFieldBlindSixThree := by
  intro hclosed
  obtain ⟨first, second, third, hfirstSecond, hfirstThird, hsecondThird, hresidual⟩ :=
    hclosed fieldFenceWeight fieldFenceWeight_nonneg fieldFenceWeight_vertexSum
      fieldFenceWeight_sigma_le_one
  exact absurd hresidual (not_le.mpr
    (fieldFenceWeight_four_ninths_lt_residual first second third hfirstSecond hfirstThird
      hsecondThird))

end Gtz
