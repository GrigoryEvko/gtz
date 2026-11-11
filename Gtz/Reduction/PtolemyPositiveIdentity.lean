/-
# The weighted positive identity of Ptolemy at the cell `(4,2)`

Four vectors of the plane have six brackets `p_ij = det (a_i, a_j)`.  For a weighted design
with the weights `t_1, …, t_4` (positive, sum one) the gap of the pair `C = {a, b}` is
`S_C - 1 = sum_i e_i a_i a_iᵀ` with `e = 1_C - t`, and by the Cauchy--Binet formula

    `det (S_C - 1) = sum_{i<j} e_i e_j p_ij ^ 2`.

`Gtz.weightedFourTwoDet` is this polynomial.  THE SIGN LAW says that the six determinants are
not all negative.

## Relation to the modules of the other forks (read this before you use the module)

* The uniform weight is in `Gtz/Reduction/NonnegCoefficientCertificate.lean` (fork X1:
  `Gtz.fourTwo_triangle_certificate`, `Gtz.fourTwo_star_certificate`,
  `Gtz.fourTwo_matching_certificate`) and in `Gtz/Reduction/OneSidedPlueckerRelaxation.lean`
  (fork X4).
* The triangle part at each weight vector, in the PLAIN form (vectors `v_a = sqrt t_a * a_a`,
  multipliers from an exact linear program), is in
  `Gtz/Reduction/WeightedNonnegCertificate.lean` (fork X3: `Gtz.fourTwo_weighted_identity`).
  `Gtz.weightedFourTwo_triangle_certificate` of this module is the same identity in the DESIGN
  form of the tree (atoms `a_a`, the determinant `det (S_C - 1)`).

THIS MODULE ADDS: the local identities (four determinants give a star or a triangle of
squares), the STAR PART at each weight vector (coefficients of degree one in the weights), the
sign law on the CLOSED set with no hypothesis on the brackets, the signed form, and the bridge
to the objects of the tree (`Gtz.pairBracket`, `Gtz.pairGapForm`, `Gtz.Dominates`).

## The mechanism

In the absolute brackets `r_ij = |p_ij|` of four vectors in the cyclic order of their lines
the three-term relation is `r13 r24 = r12 r34 + r14 r23` (the relation of Ptolemy).  Write
`c_k` for the product of the three brackets of the triangle opposite to the label `k`, and
`pi_k` for the product of the three brackets at the label `k`.

* THE TRIANGLE PART.  For each label `k` (with `a, b, c` the next labels in the cyclic order)
  a combination of four determinants with nonnegative polynomial coefficients in the weights
  is a STAR of squares at `k`:
  `t_k (y_b r_kb ^ 2 - y_a r_ka ^ 2 - y_c r_kc ^ 2)`, `y_j = t_j (1 - t_j)`
  (`Gtz.weightedFourTwo_triangle_local`).  The sum of the four stars with the multipliers `c_k`
  is `(sum_j y_j pi_j)` times the relation (`Gtz.ptolemyWeighted_starForm_sum`).
  The cause: the four dyads `a_i a_iᵀ` are null vectors of the Lorentz form `det` on the
  symmetric `2 x 2` matrices, they have one linear relation with the coefficients `± c_k`, and
  the star at `k` is the pairing of the dyad `k` with the alternating sum of the dyads with
  the weights `y_j`.
* THE STAR PART.  For each label `k` a combination of four determinants with coefficients of
  degree one in the weights is the TRIANGLE of squares `t_b (r_ac ^ 2 - r_ab ^ 2 - r_bc ^ 2)`
  (`Gtz.weightedFourTwo_star_local`).  The sum of the four triangles with the multipliers
  `pi_k` is `(sum_l c_l)` times the relation (`Gtz.ptolemyWeighted_triangleForm_sum`).

## The results

* `Gtz.weightedFourTwo_triangle_certificate`, `Gtz.weightedFourTwo_star_certificate`: the two
  identities at each weight vector of sum one.
* `Gtz.weightedFourTwo_not_all_neg`: nonnegative brackets with the relation, positive weights
  of sum one: the six determinants are not all negative.
* `Gtz.weightedFourTwo_exists_nonneg_of_signed`: the same for signed brackets with the
  three-term relation.
* `Gtz.weightedFourTwo_pairGapForm_eq`: for a `WeightedDesign 4 2` the landed
  `Gtz.pairGapForm` is `Gtz.weightedFourTwoDet` in the landed brackets `Gtz.pairBracket`.
* `Gtz.weightedFourTwo_exists_det_gap_nonneg`: each `WeightedDesign 4 2` has a pair with
  `0 ≤ det (S_C - 1)`.
* `Gtz.weightedFourTwo_exists_dominating_of_heavy`: if each leverage is more than one, that
  pair dominates.  This is the all-heavy cell `(4,2)` of `Gtz.exists_dominating_pair_of_heavy`
  with a different proof.
* `Gtz.weightedFourTwo_gtzWeighted`, `Gtz.weightedFourTwo_gtzWeightedAll_two`: the cell `(4,2)`
  and all of rank two from the certificate and the reductions of the kernel (the deflation of a
  light atom, the duality to rank one, the crystallization).

## Scope

FIELD: real-only.  The relation of Ptolemy is used with its sign.  WEIGHT: each weight vector.
RANK: two.  A nonnegative determinant gives domination only with a positive trace, thus the
last result has the all-heavy hypothesis.  The kernel theorem of rank two is `Gtz.gtz_rank_two`.
-/
import Mathlib
import Gtz.Design.RankTwoTieCriterion
import Gtz.Reduction.Reductions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-! ## 1. The determinant form of a pair at a weight vector -/

/-- **The determinant of the gap of the pair `{a, b}` of the cell `(4,2)` at the weights
`t`**, as a polynomial in the brackets: `sum_{i<j} e_i e_j r_ij ^ 2` with `e = 1_C - t`.  The
labels `c, d` are the two labels that are not in the pair. -/
def weightedFourTwoDet (ta tb tc td rab rac rad rbc rbd rcd : ℝ) : ℝ :=
  (1 - ta) * (1 - tb) * rab ^ 2 - (1 - ta) * tc * rac ^ 2 - (1 - ta) * td * rad ^ 2
    - (1 - tb) * tc * rbc ^ 2 - (1 - tb) * td * rbd ^ 2 + tc * td * rcd ^ 2

/-- The determinant form reads only the squares of the brackets. -/
theorem weightedFourTwoDet_abs (ta tb tc td rab rac rad rbc rbd rcd : ℝ) :
    weightedFourTwoDet ta tb tc td |rab| |rac| |rad| |rbc| |rbd| |rcd|
      = weightedFourTwoDet ta tb tc td rab rac rad rbc rbd rcd := by
  simp only [weightedFourTwoDet, sq_abs]

/-! ## 2. The local identities: four determinants give a star or a triangle of squares -/

/-- **THE LOCAL IDENTITY OF THE TRIANGLE PART.**  Labels `k, a, b, c` in the cyclic order,
weights of sum one.  A combination of the determinants of the pairs `kb`, `ac`, `ab`, `bc`
with nonnegative coefficients is the star of squares at `k`. -/
theorem weightedFourTwo_triangle_local (tk ta tb tc rka rkb rkc rab rac rbc : ℝ)
    (hsum : tk + ta + tb + tc = 1) :
    tk * (1 - ta) * (1 - tc) * weightedFourTwoDet tk tb ta tc rkb rka rkc rab rbc rac
      + ta * tc * (1 - tb) * weightedFourTwoDet ta tc tk tb rac rka rab rkc rbc rkb
      + ta * (tk + tc * (ta + tb)) * weightedFourTwoDet ta tb tk tc rab rka rac rkb rbc rkc
      + tc * (tk + ta * (tb + tc)) * weightedFourTwoDet tb tc tk ta rbc rkb rab rkc rac rka
      = tk * (tb * (1 - tb) * rkb ^ 2 - ta * (1 - ta) * rka ^ 2 - tc * (1 - tc) * rkc ^ 2) := by
  have htc : tc = 1 - tk - ta - tb := by linarith
  subst htc
  simp only [weightedFourTwoDet]
  ring

/-- **THE LOCAL IDENTITY OF THE STAR PART.**  Labels `k, a, b, c` in the cyclic order, weights
of sum one.  A combination of the determinants of the pairs `kb`, `ac`, `ka`, `kc` with
nonnegative coefficients of degree one is the triangle of squares opposite to `k`. -/
theorem weightedFourTwo_star_local (tk ta tb tc rka rkb rkc rab rac rbc : ℝ)
    (hsum : tk + ta + tb + tc = 1) :
    tb * weightedFourTwoDet tk tb ta tc rkb rka rkc rab rbc rac
      + (1 - tk) * weightedFourTwoDet ta tc tk tb rac rka rab rkc rbc rkb
      + (tk + ta) * weightedFourTwoDet tk ta tb tc rka rkb rkc rab rac rbc
      + (tk + tc) * weightedFourTwoDet tk tc ta tb rkc rka rkb rac rbc rab
      = tb * (rac ^ 2 - rab ^ 2 - rbc ^ 2) := by
  have htc : tc = 1 - tk - ta - tb := by linarith
  subst htc
  simp only [weightedFourTwoDet]
  ring

/-! ## 3. The two sums of forms -/

/-- **THE SUM OF THE FOUR STARS.**  For each real numbers `y_1, …, y_4`, the stars of squares
with the multipliers `c_k` (the products of the triangles) have the sum
`(sum_j y_j pi_j) * (r13 r24 - r12 r34 - r14 r23)`.  The star at `k` is twice the Lorentz
pairing of the dyad `k` with the alternating sum of the dyads with the weights `y_j`, and the
multipliers `± c_k` are the linear relation of the four dyads. -/
theorem ptolemyWeighted_starForm_sum (y1 y2 y3 y4 r12 r13 r14 r23 r24 r34 : ℝ) :
    r23 * r24 * r34 * (y3 * r13 ^ 2 - y2 * r12 ^ 2 - y4 * r14 ^ 2)
      + r13 * r14 * r34 * (y4 * r24 ^ 2 - y3 * r23 ^ 2 - y1 * r12 ^ 2)
      + r12 * r14 * r24 * (y1 * r13 ^ 2 - y4 * r34 ^ 2 - y2 * r23 ^ 2)
      + r12 * r13 * r23 * (y2 * r24 ^ 2 - y1 * r14 ^ 2 - y3 * r34 ^ 2)
      = (y1 * (r12 * r13 * r14) + y2 * (r12 * r23 * r24) + y3 * (r13 * r23 * r34)
          + y4 * (r14 * r24 * r34)) * (r13 * r24 - r12 * r34 - r14 * r23) := by
  ring

/-- **THE SUM OF THE FOUR TRIANGLES.**  The triangles of squares with the multipliers `pi_k`
(the products of the stars) have the sum `(sum_l c_l) * (r13 r24 - r12 r34 - r14 r23)`. -/
theorem ptolemyWeighted_triangleForm_sum (r12 r13 r14 r23 r24 r34 : ℝ) :
    r12 * r13 * r14 * (r24 ^ 2 - r23 ^ 2 - r34 ^ 2)
      + r12 * r23 * r24 * (r13 ^ 2 - r34 ^ 2 - r14 ^ 2)
      + r13 * r23 * r34 * (r24 ^ 2 - r14 ^ 2 - r12 ^ 2)
      + r14 * r24 * r34 * (r13 ^ 2 - r12 ^ 2 - r23 ^ 2)
      = (r23 * r24 * r34 + r13 * r14 * r34 + r12 * r14 * r24 + r12 * r13 * r23)
          * (r13 * r24 - r12 * r34 - r14 * r23) := by
  ring

/-! ## 4. The two certificates at each weight vector -/

/-- **THE TRIANGLE PART OF THE WEIGHTED CERTIFICATE.**  Weights of sum one.  Each coefficient
of a determinant is a product of brackets times a polynomial in the weights with nonnegative
coefficients (write `1 - t_i` as the sum of the three other weights).  The right side is a
multiple of the relation of Ptolemy. -/
theorem weightedFourTwo_triangle_certificate (t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 : ℝ)
    (hsum : t1 + t2 + t3 + t4 = 1) :
    t2 * t3 * t4 * (r23 * r24 * r34)
          * (t1 * (1 - t2) * (1 - t4) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + t2 * t4 * (1 - t3) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + t2 * (t1 + t4 * (t2 + t3)) * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14
            + t4 * (t1 + t2 * (t3 + t4)) * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12)
      + t3 * t4 * t1 * (r13 * r14 * r34)
          * (t2 * (1 - t3) * (1 - t1) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + t3 * t1 * (1 - t4) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + t3 * (t2 + t1 * (t3 + t4)) * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12
            + t1 * (t2 + t3 * (t4 + t1)) * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23)
      + t4 * t1 * t2 * (r12 * r14 * r24)
          * (t3 * (1 - t4) * (1 - t2) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + t4 * t2 * (1 - t1) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + t4 * (t3 + t2 * (t4 + t1)) * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23
            + t2 * (t3 + t4 * (t1 + t2)) * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34)
      + t1 * t2 * t3 * (r12 * r13 * r23)
          * (t4 * (1 - t1) * (1 - t3) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + t1 * t3 * (1 - t2) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + t1 * (t4 + t3 * (t1 + t2)) * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34
            + t3 * (t4 + t1 * (t2 + t3)) * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14)
      = t1 * t2 * t3 * t4
          * (t1 * (1 - t1) * (r12 * r13 * r14) + t2 * (1 - t2) * (r12 * r23 * r24)
            + t3 * (1 - t3) * (r13 * r23 * r34) + t4 * (1 - t4) * (r14 * r24 * r34))
          * (r13 * r24 - r12 * r34 - r14 * r23) := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  simp only [weightedFourTwoDet]
  ring

/-- **THE STAR PART OF THE WEIGHTED CERTIFICATE.**  Weights of sum one.  The coefficients have
the degree one in the weights inside each bracket sum. -/
theorem weightedFourTwo_star_certificate (t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 : ℝ)
    (hsum : t1 + t2 + t3 + t4 = 1) :
    t1 * t2 * t4 * (r12 * r13 * r14)
          * (t3 * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + (1 - t1) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + (t1 + t2) * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34
            + (t1 + t4) * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23)
      + t2 * t3 * t1 * (r12 * r23 * r24)
          * (t4 * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + (1 - t2) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + (t2 + t3) * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14
            + (t2 + t1) * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34)
      + t3 * t4 * t2 * (r13 * r23 * r34)
          * (t1 * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + (1 - t3) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + (t3 + t4) * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12
            + (t3 + t2) * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14)
      + t4 * t1 * t3 * (r14 * r24 * r34)
          * (t2 * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + (1 - t4) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + (t4 + t1) * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23
            + (t4 + t3) * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12)
      = t1 * t2 * t3 * t4 * (r23 * r24 * r34 + r13 * r14 * r34 + r12 * r14 * r24 + r12 * r13 * r23)
          * (r13 * r24 - r12 * r34 - r14 * r23) := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  simp only [weightedFourTwoDet]
  ring

/-! ## 5. The sign law on the closed set -/

/-- **The four cross determinants of a zero matching.**  If the brackets `r12` and `r34` are
zero, the four determinants of the pairs with one label in `{1, 2}` and one label in
`{3, 4}` have a combination with positive coefficients that is a sum of squares. -/
theorem weightedFourTwo_crossSum_12_34 (t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 : ℝ)
    (hsum : t1 + t2 + t3 + t4 = 1) (hfirst : r12 = 0) (hsecond : r34 = 0) :
    t1 * t3 * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
      + t1 * t4 * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23
      + t2 * t3 * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14
      + t2 * t4 * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
      = (t1 + t2) * (t3 + t4)
          * (t1 * t3 * r13 ^ 2 + t1 * t4 * r14 ^ 2 + t2 * t3 * r23 ^ 2 + t2 * t4 * r24 ^ 2) := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  subst hfirst
  subst hsecond
  simp only [weightedFourTwoDet]
  ring

/-- **The four cross determinants of a zero matching.**  If the brackets `r13` and `r24` are
zero, the four determinants of the pairs with one label in `{1, 3}` and one label in
`{2, 4}` have a combination with positive coefficients that is a sum of squares. -/
theorem weightedFourTwo_crossSum_13_24 (t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 : ℝ)
    (hsum : t1 + t2 + t3 + t4 = 1) (hfirst : r13 = 0) (hsecond : r24 = 0) :
    t1 * t2 * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34
      + t1 * t4 * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23
      + t3 * t2 * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14
      + t3 * t4 * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12
      = (t1 + t3) * (t2 + t4)
          * (t1 * t2 * r12 ^ 2 + t1 * t4 * r14 ^ 2 + t3 * t2 * r23 ^ 2 + t3 * t4 * r34 ^ 2) := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  subst hfirst
  subst hsecond
  simp only [weightedFourTwoDet]
  ring

/-- **The four cross determinants of a zero matching.**  If the brackets `r14` and `r23` are
zero, the four determinants of the pairs with one label in `{1, 4}` and one label in
`{2, 3}` have a combination with positive coefficients that is a sum of squares. -/
theorem weightedFourTwo_crossSum_14_23 (t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 : ℝ)
    (hsum : t1 + t2 + t3 + t4 = 1) (hfirst : r14 = 0) (hsecond : r23 = 0) :
    t1 * t2 * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34
      + t1 * t3 * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
      + t4 * t2 * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
      + t4 * t3 * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12
      = (t1 + t4) * (t2 + t3)
          * (t1 * t2 * r12 ^ 2 + t1 * t3 * r13 ^ 2 + t4 * t2 * r24 ^ 2 + t4 * t3 * r34 ^ 2) := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  subst hfirst
  subst hsecond
  simp only [weightedFourTwoDet]
  ring

/-- A product of a positive number, a nonnegative number and a negative number is not
positive. -/
private theorem weightedFourTwo_aux_nonpos {w c s : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (hs : s < 0) :
    w * c * s ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw.le hc) hs.le

/-- Four numbers that are not positive and have the sum zero are zero. -/
private theorem weightedFourTwo_aux_four {x1 x2 x3 x4 : ℝ} (h1 : x1 ≤ 0) (h2 : x2 ≤ 0)
    (h3 : x3 ≤ 0) (h4 : x4 ≤ 0) (hs : x1 + x2 + x3 + x4 = 0) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A zero product with a positive first factor and a negative last factor has a zero middle
factor. -/
private theorem weightedFourTwo_aux_zero {w c s : ℝ} (hw : 0 < w) (hs : s < 0)
    (h : w * c * s = 0) : c = 0 := by
  rcases mul_eq_zero.mp h with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hw.ne'
    · exact h2
  · exact absurd h1 hs.ne

/-- **THE WEIGHTED SIGN LAW OF THE CELL `(4,2)` IN THE ABSOLUTE BRACKETS.**  Positive weights of
sum one, nonnegative brackets with the relation `r13 r24 = r12 r34 + r14 r23`: the six
determinants are not all negative.

If each determinant is negative, the two certificates make each product `c_k` and each product
`pi_k` zero.  Then the two brackets of one matching are zero, and the four cross determinants
have a positive combination that is a sum of squares. -/
theorem weightedFourTwo_not_all_neg {t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 : ℝ}
    (ht1 : 0 < t1) (ht2 : 0 < t2) (ht3 : 0 < t3) (ht4 : 0 < t4) (hsum : t1 + t2 + t3 + t4 = 1)
    (h12 : 0 ≤ r12) (h13 : 0 ≤ r13) (h14 : 0 ≤ r14) (h23 : 0 ≤ r23) (h24 : 0 ≤ r24)
    (h34 : 0 ≤ r34) (hrel : r13 * r24 = r12 * r34 + r14 * r23) :
    ¬ (weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 < 0
        ∧ weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24 < 0
        ∧ weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23 < 0
        ∧ weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14 < 0
        ∧ weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13 < 0
        ∧ weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12 < 0) := by
  rintro ⟨d12, d13, d14, d23, d24, d34⟩
  have hzero : r13 * r24 - r12 * r34 - r14 * r23 = 0 := by linarith
  have hA := weightedFourTwo_triangle_certificate t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 hsum
  have hB := weightedFourTwo_star_certificate t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 hsum
  rw [hzero, mul_zero] at hA hB
  have u1 : 0 < 1 - t1 := by linarith
  have u2 : 0 < 1 - t2 := by linarith
  have u3 : 0 < 1 - t3 := by linarith
  have u4 : 0 < 1 - t4 := by linarith
  have c1 : 0 ≤ r23 * r24 * r34 := mul_nonneg (mul_nonneg h23 h24) h34
  have c2 : 0 ≤ r13 * r14 * r34 := mul_nonneg (mul_nonneg h13 h14) h34
  have c3 : 0 ≤ r12 * r14 * r24 := mul_nonneg (mul_nonneg h12 h14) h24
  have c4 : 0 ≤ r12 * r13 * r23 := mul_nonneg (mul_nonneg h12 h13) h23
  have s1 : 0 ≤ r12 * r13 * r14 := mul_nonneg (mul_nonneg h12 h13) h14
  have s2 : 0 ≤ r12 * r23 * r24 := mul_nonneg (mul_nonneg h12 h23) h24
  have s3 : 0 ≤ r13 * r23 * r34 := mul_nonneg (mul_nonneg h13 h23) h34
  have s4 : 0 ≤ r14 * r24 * r34 := mul_nonneg (mul_nonneg h14 h24) h34
  have a1 : (t1 * (1 - t2) * (1 - t4) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + t2 * t4 * (1 - t3) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + t2 * (t1 + t4 * (t2 + t3)) * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14
            + t4 * (t1 + t2 * (t3 + t4)) * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12) < 0 := by
    have p1 := mul_neg_of_pos_of_neg (mul_pos (mul_pos ht1 u2) u4) d13
    have p2 := mul_neg_of_pos_of_neg (mul_pos (mul_pos ht2 ht4) u3) d24
    have p3 := mul_neg_of_pos_of_neg (mul_pos ht2 (add_pos ht1 (mul_pos ht4 (add_pos ht2 ht3)))) d23
    have p4 := mul_neg_of_pos_of_neg (mul_pos ht4 (add_pos ht1 (mul_pos ht2 (add_pos ht3 ht4)))) d34
    linarith
  have a2 : (t2 * (1 - t3) * (1 - t1) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + t3 * t1 * (1 - t4) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + t3 * (t2 + t1 * (t3 + t4)) * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12
            + t1 * (t2 + t3 * (t4 + t1)) * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23) < 0 := by
    have p1 := mul_neg_of_pos_of_neg (mul_pos (mul_pos ht2 u3) u1) d24
    have p2 := mul_neg_of_pos_of_neg (mul_pos (mul_pos ht3 ht1) u4) d13
    have p3 := mul_neg_of_pos_of_neg (mul_pos ht3 (add_pos ht2 (mul_pos ht1 (add_pos ht3 ht4)))) d34
    have p4 := mul_neg_of_pos_of_neg (mul_pos ht1 (add_pos ht2 (mul_pos ht3 (add_pos ht4 ht1)))) d14
    linarith
  have a3 : (t3 * (1 - t4) * (1 - t2) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + t4 * t2 * (1 - t1) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + t4 * (t3 + t2 * (t4 + t1)) * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23
            + t2 * (t3 + t4 * (t1 + t2)) * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34) < 0 := by
    have p1 := mul_neg_of_pos_of_neg (mul_pos (mul_pos ht3 u4) u2) d13
    have p2 := mul_neg_of_pos_of_neg (mul_pos (mul_pos ht4 ht2) u1) d24
    have p3 := mul_neg_of_pos_of_neg (mul_pos ht4 (add_pos ht3 (mul_pos ht2 (add_pos ht4 ht1)))) d14
    have p4 := mul_neg_of_pos_of_neg (mul_pos ht2 (add_pos ht3 (mul_pos ht4 (add_pos ht1 ht2)))) d12
    linarith
  have a4 : (t4 * (1 - t1) * (1 - t3) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + t1 * t3 * (1 - t2) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + t1 * (t4 + t3 * (t1 + t2)) * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34
            + t3 * (t4 + t1 * (t2 + t3)) * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14) < 0 := by
    have p1 := mul_neg_of_pos_of_neg (mul_pos (mul_pos ht4 u1) u3) d24
    have p2 := mul_neg_of_pos_of_neg (mul_pos (mul_pos ht1 ht3) u2) d13
    have p3 := mul_neg_of_pos_of_neg (mul_pos ht1 (add_pos ht4 (mul_pos ht3 (add_pos ht1 ht2)))) d12
    have p4 := mul_neg_of_pos_of_neg (mul_pos ht3 (add_pos ht4 (mul_pos ht1 (add_pos ht2 ht3)))) d23
    linarith
  have b1 : (t3 * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + (1 - t1) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + (t1 + t2) * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34
            + (t1 + t4) * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23) < 0 := by
    have p1 := mul_neg_of_pos_of_neg (ht3) d13
    have p2 := mul_neg_of_pos_of_neg (u1) d24
    have p3 := mul_neg_of_pos_of_neg (add_pos ht1 ht2) d12
    have p4 := mul_neg_of_pos_of_neg (add_pos ht1 ht4) d14
    linarith
  have b2 : (t4 * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + (1 - t2) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + (t2 + t3) * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14
            + (t2 + t1) * weightedFourTwoDet t1 t2 t3 t4 r12 r13 r14 r23 r24 r34) < 0 := by
    have p1 := mul_neg_of_pos_of_neg (ht4) d24
    have p2 := mul_neg_of_pos_of_neg (u2) d13
    have p3 := mul_neg_of_pos_of_neg (add_pos ht2 ht3) d23
    have p4 := mul_neg_of_pos_of_neg (add_pos ht2 ht1) d12
    linarith
  have b3 : (t1 * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + (1 - t3) * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + (t3 + t4) * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12
            + (t3 + t2) * weightedFourTwoDet t2 t3 t1 t4 r23 r12 r24 r13 r34 r14) < 0 := by
    have p1 := mul_neg_of_pos_of_neg (ht1) d13
    have p2 := mul_neg_of_pos_of_neg (u3) d24
    have p3 := mul_neg_of_pos_of_neg (add_pos ht3 ht4) d34
    have p4 := mul_neg_of_pos_of_neg (add_pos ht3 ht2) d23
    linarith
  have b4 : (t2 * weightedFourTwoDet t2 t4 t1 t3 r24 r12 r23 r14 r34 r13
            + (1 - t4) * weightedFourTwoDet t1 t3 t2 t4 r13 r12 r14 r23 r34 r24
            + (t4 + t1) * weightedFourTwoDet t1 t4 t2 t3 r14 r12 r13 r24 r34 r23
            + (t4 + t3) * weightedFourTwoDet t3 t4 t1 t2 r34 r13 r23 r14 r24 r12) < 0 := by
    have p1 := mul_neg_of_pos_of_neg (ht2) d24
    have p2 := mul_neg_of_pos_of_neg (u4) d13
    have p3 := mul_neg_of_pos_of_neg (add_pos ht4 ht1) d14
    have p4 := mul_neg_of_pos_of_neg (add_pos ht4 ht3) d34
    linarith
  have na1 := weightedFourTwo_aux_nonpos (mul_pos (mul_pos ht2 ht3) ht4) c1 a1
  have na2 := weightedFourTwo_aux_nonpos (mul_pos (mul_pos ht3 ht4) ht1) c2 a2
  have na3 := weightedFourTwo_aux_nonpos (mul_pos (mul_pos ht4 ht1) ht2) c3 a3
  have na4 := weightedFourTwo_aux_nonpos (mul_pos (mul_pos ht1 ht2) ht3) c4 a4
  have nb1 := weightedFourTwo_aux_nonpos (mul_pos (mul_pos ht1 ht2) ht4) s1 b1
  have nb2 := weightedFourTwo_aux_nonpos (mul_pos (mul_pos ht2 ht3) ht1) s2 b2
  have nb3 := weightedFourTwo_aux_nonpos (mul_pos (mul_pos ht3 ht4) ht2) s3 b3
  have nb4 := weightedFourTwo_aux_nonpos (mul_pos (mul_pos ht4 ht1) ht3) s4 b4
  obtain ⟨za1, za2, za3, za4⟩ := weightedFourTwo_aux_four na1 na2 na3 na4 hA
  obtain ⟨zb1, zb2, zb3, zb4⟩ := weightedFourTwo_aux_four nb1 nb2 nb3 nb4 hB
  have hc1 := weightedFourTwo_aux_zero (mul_pos (mul_pos ht2 ht3) ht4) a1 za1
  have hc2 := weightedFourTwo_aux_zero (mul_pos (mul_pos ht3 ht4) ht1) a2 za2
  have hc3 := weightedFourTwo_aux_zero (mul_pos (mul_pos ht4 ht1) ht2) a3 za3
  have hc4 := weightedFourTwo_aux_zero (mul_pos (mul_pos ht1 ht2) ht3) a4 za4
  have hs1 := weightedFourTwo_aux_zero (mul_pos (mul_pos ht1 ht2) ht4) b1 zb1
  have hs2 := weightedFourTwo_aux_zero (mul_pos (mul_pos ht2 ht3) ht1) b2 zb2
  have hs3 := weightedFourTwo_aux_zero (mul_pos (mul_pos ht3 ht4) ht2) b3 zb3
  have hs4 := weightedFourTwo_aux_zero (mul_pos (mul_pos ht4 ht1) ht3) b4 zb4
  have hprod : (r12 + r34) * ((r13 + r24) * (r14 + r23)) = 0 := by
    linear_combination hc1 + hc2 + hc3 + hc4 + hs1 + hs2 + hs3 + hs4
  rcases mul_eq_zero.mp hprod with h | h
  · -- The matching `{12, 34}` is zero.
    have e12 : r12 = 0 := by linarith
    have e34 : r34 = 0 := by linarith
    have hx := weightedFourTwo_crossSum_12_34 t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 hsum e12 e34
    have q1 := mul_neg_of_pos_of_neg (mul_pos ht1 ht3) d13
    have q2 := mul_neg_of_pos_of_neg (mul_pos ht1 ht4) d14
    have q3 := mul_neg_of_pos_of_neg (mul_pos ht2 ht3) d23
    have q4 := mul_neg_of_pos_of_neg (mul_pos ht2 ht4) d24
    have hnn : 0 ≤ (t1 + t2) * (t3 + t4)
        * (t1 * t3 * r13 ^ 2 + t1 * t4 * r14 ^ 2 + t2 * t3 * r23 ^ 2 + t2 * t4 * r24 ^ 2) :=
      mul_nonneg (mul_nonneg (add_pos ht1 ht2).le (add_pos ht3 ht4).le)
        (add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg (mul_pos ht1 ht3).le (sq_nonneg r13))
          (mul_nonneg (mul_pos ht1 ht4).le (sq_nonneg r14)))
          (mul_nonneg (mul_pos ht2 ht3).le (sq_nonneg r23)))
          (mul_nonneg (mul_pos ht2 ht4).le (sq_nonneg r24)))
    linarith
  · rcases mul_eq_zero.mp h with h | h
    · -- The matching `{13, 24}` is zero.
      have e13 : r13 = 0 := by linarith
      have e24 : r24 = 0 := by linarith
      have hx := weightedFourTwo_crossSum_13_24 t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 hsum e13 e24
      have q1 := mul_neg_of_pos_of_neg (mul_pos ht1 ht2) d12
      have q2 := mul_neg_of_pos_of_neg (mul_pos ht1 ht4) d14
      have q3 := mul_neg_of_pos_of_neg (mul_pos ht3 ht2) d23
      have q4 := mul_neg_of_pos_of_neg (mul_pos ht3 ht4) d34
      have hnn : 0 ≤ (t1 + t3) * (t2 + t4)
          * (t1 * t2 * r12 ^ 2 + t1 * t4 * r14 ^ 2 + t3 * t2 * r23 ^ 2 + t3 * t4 * r34 ^ 2) :=
        mul_nonneg (mul_nonneg (add_pos ht1 ht3).le (add_pos ht2 ht4).le)
          (add_nonneg (add_nonneg (add_nonneg
            (mul_nonneg (mul_pos ht1 ht2).le (sq_nonneg r12))
            (mul_nonneg (mul_pos ht1 ht4).le (sq_nonneg r14)))
            (mul_nonneg (mul_pos ht3 ht2).le (sq_nonneg r23)))
            (mul_nonneg (mul_pos ht3 ht4).le (sq_nonneg r34)))
      linarith
    · -- The matching `{14, 23}` is zero.
      have e14 : r14 = 0 := by linarith
      have e23 : r23 = 0 := by linarith
      have hx := weightedFourTwo_crossSum_14_23 t1 t2 t3 t4 r12 r13 r14 r23 r24 r34 hsum e14 e23
      have q1 := mul_neg_of_pos_of_neg (mul_pos ht1 ht2) d12
      have q2 := mul_neg_of_pos_of_neg (mul_pos ht1 ht3) d13
      have q3 := mul_neg_of_pos_of_neg (mul_pos ht4 ht2) d24
      have q4 := mul_neg_of_pos_of_neg (mul_pos ht4 ht3) d34
      have hnn : 0 ≤ (t1 + t4) * (t2 + t3)
          * (t1 * t2 * r12 ^ 2 + t1 * t3 * r13 ^ 2 + t4 * t2 * r24 ^ 2 + t4 * t3 * r34 ^ 2) :=
        mul_nonneg (mul_nonneg (add_pos ht1 ht4).le (add_pos ht2 ht3).le)
          (add_nonneg (add_nonneg (add_nonneg
            (mul_nonneg (mul_pos ht1 ht2).le (sq_nonneg r12))
            (mul_nonneg (mul_pos ht1 ht3).le (sq_nonneg r13)))
            (mul_nonneg (mul_pos ht4 ht2).le (sq_nonneg r24)))
            (mul_nonneg (mul_pos ht4 ht3).le (sq_nonneg r34)))
      linarith

/-! ## 6. The sign law for signed brackets -/

/-- Three reals in alternating balance: one absolute value is the sum of the two others.  The
real-only step.  (The uniform module of fork X1 has the same fact with a public name.  This
copy is private, because this module does not import a module that is not in the build.) -/
private theorem weightedFourTwo_abs_cases {u v w : ℝ} (h : u - v + w = 0) :
    |v| = |u| + |w| ∨ |u| = |v| + |w| ∨ |w| = |u| + |v| := by
  have hv : v = u + w := by linarith
  subst hv
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 w with hw | hw
  · left
    rw [abs_of_nonneg hu, abs_of_nonneg hw, abs_of_nonneg (add_nonneg hu hw)]
  · rcases le_total 0 (u + w) with hs | hs
    · right; left
      rw [abs_of_nonneg hu, abs_of_nonpos hw, abs_of_nonneg hs]; ring
    · right; right
      rw [abs_of_nonneg hu, abs_of_nonpos hw, abs_of_nonpos hs]; ring
  · rcases le_total 0 (u + w) with hs | hs
    · right; right
      rw [abs_of_nonpos hu, abs_of_nonneg hw, abs_of_nonneg hs]; ring
    · right; left
      rw [abs_of_nonpos hu, abs_of_nonneg hw, abs_of_nonpos hs]; ring
  · left
    rw [abs_of_nonpos hu, abs_of_nonpos hw, abs_of_nonpos (add_nonpos hu hw)]; ring

/-- **THE WEIGHTED SIGN LAW OF THE CELL `(4,2)` FOR SIGNED BRACKETS.**  Positive weights of sum
one, six real numbers with the three-term relation `p12 p34 - p13 p24 + p14 p23 = 0`: one of
the six determinants is nonnegative.  The three positions of the largest product are three
relabelings of `Gtz.weightedFourTwo_not_all_neg`. -/
theorem weightedFourTwo_exists_nonneg_of_signed {t1 t2 t3 t4 p12 p13 p14 p23 p24 p34 : ℝ}
    (ht1 : 0 < t1) (ht2 : 0 < t2) (ht3 : 0 < t3) (ht4 : 0 < t4) (hsum : t1 + t2 + t3 + t4 = 1)
    (hrel : p12 * p34 - p13 * p24 + p14 * p23 = 0) :
    0 ≤ weightedFourTwoDet t1 t2 t3 t4 p12 p13 p14 p23 p24 p34
      ∨ 0 ≤ weightedFourTwoDet t1 t3 t2 t4 p13 p12 p14 p23 p34 p24
      ∨ 0 ≤ weightedFourTwoDet t1 t4 t2 t3 p14 p12 p13 p24 p34 p23
      ∨ 0 ≤ weightedFourTwoDet t2 t3 t1 t4 p23 p12 p24 p13 p34 p14
      ∨ 0 ≤ weightedFourTwoDet t2 t4 t1 t3 p24 p12 p23 p14 p34 p13
      ∨ 0 ≤ weightedFourTwoDet t3 t4 t1 t2 p34 p13 p23 p14 p24 p12 := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨n12, n13, n14, n23, n24, n34⟩ := hcon
  simp only [weightedFourTwoDet] at n12 n13 n14 n23 n24 n34
  have habs := weightedFourTwo_abs_cases hrel
  simp only [abs_mul] at habs
  rcases habs with h | h | h
  · -- The product `|p13| |p24|` is the largest.
    refine weightedFourTwo_not_all_neg ht1 ht2 ht3 ht4 hsum (abs_nonneg p12) (abs_nonneg p13)
      (abs_nonneg p14) (abs_nonneg p23) (abs_nonneg p24) (abs_nonneg p34) h
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [weightedFourTwoDet, sq_abs] <;> linarith
  · -- The product `|p12| |p34|` is the largest: interchange the labels 2 and 3.
    refine weightedFourTwo_not_all_neg ht1 ht3 ht2 ht4 (by linarith) (abs_nonneg p13)
      (abs_nonneg p12) (abs_nonneg p14) (abs_nonneg p23) (abs_nonneg p34) (abs_nonneg p24)
      (by linarith) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [weightedFourTwoDet, sq_abs] <;> linarith
  · -- The product `|p14| |p23|` is the largest: interchange the labels 3 and 4.
    refine weightedFourTwo_not_all_neg ht1 ht2 ht4 ht3 (by linarith) (abs_nonneg p12)
      (abs_nonneg p14) (abs_nonneg p13) (abs_nonneg p24) (abs_nonneg p23) (abs_nonneg p34)
      (by linarith) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [weightedFourTwoDet, sq_abs] <;> linarith

/-! ## 7. The bridge to the designs of the tree -/

/-- The three scalar Parseval identities of a rank-two design. -/
private theorem weightedFourTwo_parseval {m : ℕ} (D : WeightedDesign m 2) :
    (∑ c, D.weight c * D.atom c 0 ^ 2 = 1) ∧ (∑ c, D.weight c * D.atom c 1 ^ 2 = 1)
      ∧ (∑ c, D.weight c * (D.atom c 0 * D.atom c 1) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrFun (congrFun D.isParseval 0) 0
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Matrix.one_apply_eq, smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun c _ => by ring
  · have h := congrFun (congrFun D.isParseval 1) 1
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Matrix.one_apply_eq, smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun c _ => by ring
  · have h := congrFun (congrFun D.isParseval 0) 1
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, smul_eq_mul] at h
    rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h
    exact h

/-- **THE PAIR GAP FORM OF A `(4,2)` DESIGN IS THE WEIGHTED DETERMINANT FORM IN THE BRACKETS.**
The labels `a, b, c, d` are the four labels in an order (the hypothesis `hperm`).  The landed
`Gtz.pairGapForm D a b` is `det (S_ab - 1)` by `Gtz.det_pairGap_eq_pairGapForm`.  The proof is
a combination of the three Parseval identities. -/
theorem weightedFourTwo_pairGapForm_eq (D : WeightedDesign 4 2) {a b c d : Fin 4}
    (hperm : ∀ f : Fin 4 → ℝ, ∑ i, f i = f a + f b + f c + f d) :
    pairGapForm D a b
      = weightedFourTwoDet (D.weight a) (D.weight b) (D.weight c) (D.weight d)
          (pairBracket D a b) (pairBracket D a c) (pairBracket D a d) (pairBracket D b c)
          (pairBracket D b d) (pairBracket D c d) := by
  obtain ⟨hxx, hyy, hxy⟩ := weightedFourTwo_parseval D
  rw [hperm] at hxx hyy hxy
  simp only [pairGapForm, pairBracket, weightedFourTwoDet, leverageOf, dotProduct,
    Fin.sum_univ_two, Fin.isValue]
  linear_combination
    (D.atom a 1 ^ 2 + D.atom b 1 ^ 2
        - (D.weight a * D.atom a 1 ^ 2 + D.weight b * D.atom b 1 ^ 2
            + D.weight c * D.atom c 1 ^ 2 + D.weight d * D.atom d 1 ^ 2)) * hxx
      + (D.atom a 0 ^ 2 + D.atom b 0 ^ 2 - 1) * hyy
      + (D.weight a * (D.atom a 0 * D.atom a 1) + D.weight b * (D.atom b 0 * D.atom b 1)
          + D.weight c * (D.atom c 0 * D.atom c 1) + D.weight d * (D.atom d 0 * D.atom d 1)
          - 2 * (D.atom a 0 * D.atom a 1 + D.atom b 0 * D.atom b 1)) * hxy

/-- The three-term relation of the landed brackets of a rank-two design. -/
theorem pairBracket_threeTerm {m : ℕ} (D : WeightedDesign m 2) (a b c d : Fin m) :
    pairBracket D a b * pairBracket D c d - pairBracket D a c * pairBracket D b d
      + pairBracket D a d * pairBracket D b c = 0 := by
  simp only [pairBracket]
  ring

/-- **THE WEIGHTED SIGN LAW OF THE CELL `(4,2)` IN THE PAIR GAP FORM.**  Each `WeightedDesign 4 2`
has two distinct labels with a nonnegative pair gap form.  No hypothesis on the atoms. -/
theorem weightedFourTwo_exists_pairGapForm_nonneg (D : WeightedDesign 4 2) :
    ∃ a b : Fin 4, a ≠ b ∧ 0 ≤ pairGapForm D a b := by
  have hsum : D.weight 0 + D.weight 1 + D.weight 2 + D.weight 3 = 1 := by
    have h := D.weight_sum_one
    rwa [Fin.sum_univ_four] at h
  have hlaw := weightedFourTwo_exists_nonneg_of_signed (D.weight_pos 0) (D.weight_pos 1)
    (D.weight_pos 2) (D.weight_pos 3) hsum (pairBracket_threeTerm D 0 1 2 3)
  have e01 := weightedFourTwo_pairGapForm_eq D (a := 0) (b := 1) (c := 2) (d := 3)
    (fun f => by rw [Fin.sum_univ_four])
  have e02 := weightedFourTwo_pairGapForm_eq D (a := 0) (b := 2) (c := 1) (d := 3)
    (fun f => by rw [Fin.sum_univ_four]; ring)
  have e03 := weightedFourTwo_pairGapForm_eq D (a := 0) (b := 3) (c := 1) (d := 2)
    (fun f => by rw [Fin.sum_univ_four]; ring)
  have e12 := weightedFourTwo_pairGapForm_eq D (a := 1) (b := 2) (c := 0) (d := 3)
    (fun f => by rw [Fin.sum_univ_four]; ring)
  have e13 := weightedFourTwo_pairGapForm_eq D (a := 1) (b := 3) (c := 0) (d := 2)
    (fun f => by rw [Fin.sum_univ_four]; ring)
  have e23 := weightedFourTwo_pairGapForm_eq D (a := 2) (b := 3) (c := 0) (d := 1)
    (fun f => by rw [Fin.sum_univ_four]; ring)
  simp only [weightedFourTwoDet, pairBracket] at hlaw e01 e02 e03 e12 e13 e23
  rcases hlaw with h | h | h | h | h | h
  · exact ⟨0, 1, by decide, by rw [e01]; linarith⟩
  · exact ⟨0, 2, by decide, by rw [e02]; linarith⟩
  · exact ⟨0, 3, by decide, by rw [e03]; linarith⟩
  · exact ⟨1, 2, by decide, by rw [e12]; linarith⟩
  · exact ⟨1, 3, by decide, by rw [e13]; linarith⟩
  · exact ⟨2, 3, by decide, by rw [e23]; linarith⟩

/-- **THE WEIGHTED SIGN LAW OF THE CELL `(4,2)`.**  Each `WeightedDesign 4 2` has a pair `C` with
`0 ≤ det (S_C - 1)`.  The proof is the certificate with nonnegative coefficients at the weights
of the design. -/
theorem weightedFourTwo_exists_det_gap_nonneg (D : WeightedDesign 4 2) :
    ∃ C : Finset (Fin 4), C.card = 2 ∧ 0 ≤ (subsetSum D C - 1).det := by
  obtain ⟨a, b, hab, hnn⟩ := weightedFourTwo_exists_pairGapForm_nonneg D
  exact ⟨{a, b}, Finset.card_pair hab, by rw [det_pairGap_eq_pairGapForm D hab]; exact hnn⟩

/-- **THE ALL-HEAVY CELL `(4,2)` FROM THE CERTIFICATE.**  If each leverage is more than one, the
pair of the sign law dominates: the trace of its gap is positive, and the determinant is
nonnegative.  The kernel has this statement at each size as
`Gtz.exists_dominating_pair_of_heavy`, with a different proof. -/
theorem weightedFourTwo_exists_dominating_of_heavy (D : WeightedDesign 4 2)
    (hheavy : ∀ c, 1 < leverageOf (D.atom c)) :
    ∃ C : Finset (Fin 4), C.card = 2 ∧ Dominates D C := by
  obtain ⟨a, b, hab, hnn⟩ := weightedFourTwo_exists_pairGapForm_nonneg D
  refine ⟨{a, b}, Finset.card_pair hab, ?_⟩
  have hsymmetric := transpose_pairGap D a b
  have htracePos : 0 < (subsetSum D {a, b} - 1) 0 0 + (subsetSum D {a, b} - 1) 1 1 := by
    rw [entryDiagonal_pairGap D hab]
    linarith [hheavy a, hheavy b]
  have hdetValue := det_pairGap_eq_pairGapForm D hab
  have hoffDiagonal : (subsetSum D {a, b} - 1) 1 0 = (subsetSum D {a, b} - 1) 0 1 := by
    have hentry := congrFun (congrFun hsymmetric 0) 1
    simpa [Matrix.transpose_apply] using hentry
  have hminorEq : (subsetSum D {a, b} - 1) 0 0 * (subsetSum D {a, b} - 1) 1 1
      - (subsetSum D {a, b} - 1) 0 1 ^ 2 = pairGapForm D a b := by
    rw [← hdetValue, Matrix.det_fin_two, hoffDiagonal]
    ring
  exact (posSemidef_two_iff_of_trace_pos hsymmetric htracePos).mpr (by rw [hminorEq]; exact hnn)

/-! ## 8. Rank two from the certificate and the reductions of the kernel -/

/-- **THE CELL `(4,2)` AT EACH WEIGHT FROM THE CERTIFICATE.**  A light atom gives a dominating pair
by the deflation of the kernel (`Gtz.dominating_of_light_atom`) and the cell `(3,2)`, which is
dual to rank one.  With no light atom the certificate gives the pair
(`Gtz.weightedFourTwo_exists_dominating_of_heavy`).  The kernel has the same statement as
`Gtz.gtzWeighted_four_two`.  This proof uses the relation of Ptolemy for the all-heavy case and
not the double-angle inequality of `Gtz.exists_dominating_pair_of_heavy`. -/
theorem weightedFourTwo_gtzWeighted : GtzWeighted 4 2 := by
  intro D
  by_cases hlight : ∃ d, leverageOf (D.atom d) ≤ 1
  · obtain ⟨d, hd⟩ := hlight
    exact dominating_of_light_atom D (by norm_num)
      (gtzWeighted_of_dual_rank (by omega) (by omega) (gtz_rank_one 3)) d hd
  · push Not at hlight
    exact weightedFourTwo_exists_dominating_of_heavy D hlight

/-- **RANK TWO AT EACH SIZE AND EACH WEIGHT FROM THE CERTIFICATE.**  The crystallization of the
kernel (`Gtz.gtz_rank_two_of_four_two`) needs the cell `(4,2)` only.  The kernel theorem is
`Gtz.gtz_rank_two`.  This is a second proof with the relation of Ptolemy as the real-only
step. -/
theorem weightedFourTwo_gtzWeightedAll_two : GtzWeightedAll 2 :=
  gtz_rank_two_of_four_two weightedFourTwo_gtzWeighted

end Gtz
