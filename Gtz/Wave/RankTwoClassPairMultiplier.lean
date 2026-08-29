/-
# The class-pair multiplier at the Target-A spike boundary

At the `(2,2,1)` rank-two shadow, let `A,B,C` be the three positive class
totals, summing to one.  For a cross-class pair put

```
  D_AB = A + B - 2 A B,
  lambda_AB = C D_AB / ((1-A)(1-B)).
```

These are the class totals of the two extreme KKT rays measured at the spike
boundary.  The formulas are positive, sum to one, and satisfy the three exact
class-marginal equations.  This module lands only that scalar certificate;
the geometric null-reading dictionary is a separate next layer.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The denominator appearing in a cross-class unit-null reading. -/
def rankTwoClassPairDenom (first second : ℝ) : ℝ :=
  first + second - 2 * first * second

/-- The KKT mass assigned to the pair of the first two classes; `third` is the
complementary class total. -/
noncomputable def rankTwoClassPairMultiplier (first second third : ℝ) : ℝ :=
  third * rankTwoClassPairDenom first second / ((1 - first) * (1 - second))

theorem rankTwoClassPairDenom_comm (first second : ℝ) :
    rankTwoClassPairDenom first second = rankTwoClassPairDenom second first := by
  rw [rankTwoClassPairDenom, rankTwoClassPairDenom]
  ring

theorem rankTwoClassPairMultiplier_comm (first second third : ℝ) :
    rankTwoClassPairMultiplier first second third
      = rankTwoClassPairMultiplier second first third := by
  rw [rankTwoClassPairMultiplier, rankTwoClassPairMultiplier,
    rankTwoClassPairDenom_comm first second]
  congr 1
  ring

/-- The pair denominator is the sum of two positive cross terms. -/
theorem rankTwoClassPairDenom_pos {first second : ℝ}
    (hfirst : 0 < first) (hsecond : 0 < second)
    (hfirstLt : first < 1) (hsecondLt : second < 1) :
    0 < rankTwoClassPairDenom first second := by
  rw [rankTwoClassPairDenom]
  have hfirstTerm : 0 < first * (1 - second) := mul_pos hfirst (sub_pos.mpr hsecondLt)
  have hsecondTerm : 0 < second * (1 - first) := mul_pos hsecond (sub_pos.mpr hfirstLt)
  nlinarith

/-- Every class-pair multiplier is strictly positive in the open simplex. -/
theorem rankTwoClassPairMultiplier_pos {first second third : ℝ}
    (hfirst : 0 < first) (hsecond : 0 < second) (hthird : 0 < third)
    (hsum : first + second + third = 1) :
    0 < rankTwoClassPairMultiplier first second third := by
  have hfirstLt : first < 1 := by linarith
  have hsecondLt : second < 1 := by linarith
  rw [rankTwoClassPairMultiplier]
  exact div_pos
    (mul_pos hthird (rankTwoClassPairDenom_pos hfirst hsecond hfirstLt hsecondLt))
    (mul_pos (sub_pos.mpr hfirstLt) (sub_pos.mpr hsecondLt))

/-- After multiplying by the null-reading coefficient at the first class, a
pair multiplier collapses to `third/(1-first)`. -/
theorem rankTwoClassPairMultiplier_mul_readingFactor
    {first second third : ℝ}
    (hfirst : 0 < first) (hsecond : 0 < second) (hthird : 0 < third)
    (hsum : first + second + third = 1) :
    rankTwoClassPairMultiplier first second third
        * (1 - second) / rankTwoClassPairDenom first second
      = third / (1 - first) := by
  have hfirstLt : first < 1 := by linarith
  have hsecondLt : second < 1 := by linarith
  have hdenom := rankTwoClassPairDenom_pos hfirst hsecond hfirstLt hsecondLt
  rw [rankTwoClassPairMultiplier]
  field_simp [ne_of_gt hdenom, ne_of_gt (sub_pos.mpr hfirstLt),
    ne_of_gt (sub_pos.mpr hsecondLt)]

/-- The symmetric cancellation at the second endpoint of the pair. -/
theorem rankTwoClassPairMultiplier_mul_secondReadingFactor
    {first second third : ℝ}
    (hfirst : 0 < first) (hsecond : 0 < second) (hthird : 0 < third)
    (hsum : first + second + third = 1) :
    rankTwoClassPairMultiplier first second third
        * (1 - first) / rankTwoClassPairDenom first second
      = third / (1 - second) := by
  rw [rankTwoClassPairMultiplier_comm first second third,
    rankTwoClassPairDenom_comm first second]
  exact rankTwoClassPairMultiplier_mul_readingFactor
    hsecond hfirst hthird (by linarith)

/-- The two endpoint null-reading coefficients of one class pair add to one
after weighting by their class totals. -/
theorem rankTwoClassPair_readingFactors_sum
    {first second : ℝ}
    (hfirst : 0 < first) (hsecond : 0 < second)
    (hfirstLt : first < 1) (hsecondLt : second < 1) :
    first * (1 - second) / rankTwoClassPairDenom first second
        + second * (1 - first) / rankTwoClassPairDenom first second = 1 := by
  have hdenom := rankTwoClassPairDenom_pos hfirst hsecond hfirstLt hsecondLt
  field_simp [ne_of_gt hdenom]
  rw [rankTwoClassPairDenom]
  ring

/-! ## The scalar null-reading dictionary -/

/-- **THE FIRST CLASS NULL READING.**  The class leverage laws and the
rank-one cross-class kernel determine the squared reading exactly. -/
theorem rankTwoClassPair_firstNullReading_sq
    {first second firstLeverage secondLeverage firstRead secondRead pairing : ℝ}
    (hfirst : 0 < first) (hsecond : 0 < second)
    (hfirstLt : first < 1) (hsecondLt : second < 1)
    (hfirstClass : (2 * firstLeverage - 1) * first = 1)
    (hsecondClass : (2 * secondLeverage - 1) * second = 1)
    (hunitReads : firstRead ^ 2 + secondRead ^ 2 = 1)
    (hkernelRead : (firstLeverage - 1) * firstRead + pairing * secondRead = 0)
    (hpairingSq : pairing ^ 2
      = (firstLeverage - 1) * (secondLeverage - 1)) :
    firstRead ^ 2
      = first * (1 - second) / rankTwoClassPairDenom first second := by
  have hfirstExcess : 0 < firstLeverage - 1 := by
    nlinarith [hfirstClass, mul_pos hfirst (sub_pos.mpr hfirstLt)]
  have hisolate : (firstLeverage - 1) * firstRead = -(pairing * secondRead) := by
    linarith
  have hsquare := congrArg (fun value : ℝ => value ^ 2) hisolate
  have hbalance : (firstLeverage - 1) * firstRead ^ 2
      = (secondLeverage - 1) * secondRead ^ 2 := by
    have hproduct : (firstLeverage - 1)
        * ((firstLeverage - 1) * firstRead ^ 2
          - (secondLeverage - 1) * secondRead ^ 2) = 0 := by
      ring_nf at hsquare
      rw [hpairingSq] at hsquare
      nlinarith [hsquare]
    rcases mul_eq_zero.mp hproduct with hzero | hzero
    · exact False.elim (ne_of_gt hfirstExcess hzero)
    · linarith
  have hfirstScaled : 2 * first * (firstLeverage - 1) = 1 - first := by
    nlinarith [hfirstClass]
  have hsecondScaled : 2 * second * (secondLeverage - 1) = 1 - second := by
    nlinarith [hsecondClass]
  have hweighted : second * (1 - first) * firstRead ^ 2
      = first * (1 - second) * secondRead ^ 2 := by
    linear_combination 2 * first * second * hbalance
      - second * firstRead ^ 2 * hfirstScaled
      + first * secondRead ^ 2 * hsecondScaled
  have hcleared : rankTwoClassPairDenom first second * firstRead ^ 2
      = first * (1 - second) := by
    rw [rankTwoClassPairDenom]
    linear_combination hweighted + first * (1 - second) * hunitReads
  have hdenom := rankTwoClassPairDenom_pos hfirst hsecond hfirstLt hsecondLt
  rw [eq_div_iff (ne_of_gt hdenom)]
  simpa only [mul_comm] using hcleared

/-- The symmetric null-reading formula at the second class. -/
theorem rankTwoClassPair_secondNullReading_sq
    {first second firstLeverage secondLeverage firstRead secondRead pairing : ℝ}
    (hfirst : 0 < first) (hsecond : 0 < second)
    (hfirstLt : first < 1) (hsecondLt : second < 1)
    (hfirstClass : (2 * firstLeverage - 1) * first = 1)
    (hsecondClass : (2 * secondLeverage - 1) * second = 1)
    (hunitReads : firstRead ^ 2 + secondRead ^ 2 = 1)
    (hkernelRead : (firstLeverage - 1) * firstRead + pairing * secondRead = 0)
    (hpairingSq : pairing ^ 2
      = (firstLeverage - 1) * (secondLeverage - 1)) :
    secondRead ^ 2
      = second * (1 - first) / rankTwoClassPairDenom first second := by
  have hfirstFormula := rankTwoClassPair_firstNullReading_sq
    hfirst hsecond hfirstLt hsecondLt hfirstClass hsecondClass hunitReads
      hkernelRead hpairingSq
  have hsumFactors := rankTwoClassPair_readingFactors_sum
    hfirst hsecond hfirstLt hsecondLt
  have hsecondFromUnit : secondRead ^ 2 = 1 - firstRead ^ 2 := by
    linarith [hunitReads]
  rw [hsecondFromUnit, hfirstFormula]
  linarith [hsumFactors]

/-- **THE THREE CLASS MARGINALS.**  At each class, the two incident pair
multipliers weighted by their unit-null reading coefficients sum to one. -/
theorem rankTwoClassPairMultiplier_marginals
    {first second third : ℝ}
    (hfirst : 0 < first) (hsecond : 0 < second) (hthird : 0 < third)
    (hsum : first + second + third = 1) :
    rankTwoClassPairMultiplier first second third
          * (1 - second) / rankTwoClassPairDenom first second
        + rankTwoClassPairMultiplier first third second
          * (1 - third) / rankTwoClassPairDenom first third = 1
      ∧ rankTwoClassPairMultiplier first second third
          * (1 - first) / rankTwoClassPairDenom first second
        + rankTwoClassPairMultiplier second third first
          * (1 - third) / rankTwoClassPairDenom second third = 1
      ∧ rankTwoClassPairMultiplier first third second
          * (1 - first) / rankTwoClassPairDenom first third
        + rankTwoClassPairMultiplier second third first
          * (1 - second) / rankTwoClassPairDenom second third = 1 := by
  constructor
  · rw [rankTwoClassPairMultiplier_mul_readingFactor hfirst hsecond hthird hsum,
      rankTwoClassPairMultiplier_mul_readingFactor hfirst hthird hsecond (by linarith)]
    have hfirstLt : first < 1 := by linarith
    rw [← add_div, show third + second = 1 - first by linarith,
      div_self (ne_of_gt (sub_pos.mpr hfirstLt))]
  constructor
  · rw [rankTwoClassPairMultiplier_mul_secondReadingFactor hfirst hsecond hthird hsum,
      rankTwoClassPairMultiplier_mul_readingFactor hsecond hthird hfirst (by linarith)]
    have hsecondLt : second < 1 := by linarith
    rw [← add_div, show third + first = 1 - second by linarith,
      div_self (ne_of_gt (sub_pos.mpr hsecondLt))]
  · rw [rankTwoClassPairMultiplier_mul_secondReadingFactor hfirst hthird hsecond (by linarith),
      rankTwoClassPairMultiplier_mul_secondReadingFactor hsecond hthird hfirst (by linarith)]
    have hthirdLt : third < 1 := by linarith
    rw [← add_div, show second + first = 1 - third by linarith,
      div_self (ne_of_gt (sub_pos.mpr hthirdLt))]

/-- The three class-pair masses form a probability vector. -/
theorem sum_rankTwoClassPairMultiplier_eq_one
    {first second third : ℝ}
    (hfirst : 0 < first) (hsecond : 0 < second) (hthird : 0 < third)
    (hsum : first + second + third = 1) :
    rankTwoClassPairMultiplier first second third
        + rankTwoClassPairMultiplier first third second
        + rankTwoClassPairMultiplier second third first = 1 := by
  let pairFirstSecond := rankTwoClassPairMultiplier first second third
  let pairFirstThird := rankTwoClassPairMultiplier first third second
  let pairSecondThird := rankTwoClassPairMultiplier second third first
  have hmargins := rankTwoClassPairMultiplier_marginals
    hfirst hsecond hthird hsum
  rcases hmargins with ⟨hmarginFirst, hmarginSecond, hmarginThird⟩
  have hfirstLt : first < 1 := by linarith
  have hsecondLt : second < 1 := by linarith
  have hthirdLt : third < 1 := by linarith
  have hpairFirstSecond := rankTwoClassPair_readingFactors_sum
    hfirst hsecond hfirstLt hsecondLt
  have hpairFirstThird := rankTwoClassPair_readingFactors_sum
    hfirst hthird hfirstLt hthirdLt
  have hpairSecondThird := rankTwoClassPair_readingFactors_sum
    hsecond hthird hsecondLt hthirdLt
  change pairFirstSecond + pairFirstThird + pairSecondThird = 1
  change pairFirstSecond * (1 - second) / rankTwoClassPairDenom first second
      + pairFirstThird * (1 - third) / rankTwoClassPairDenom first third = 1 at hmarginFirst
  change pairFirstSecond * (1 - first) / rankTwoClassPairDenom first second
      + pairSecondThird * (1 - third) / rankTwoClassPairDenom second third = 1 at hmarginSecond
  change pairFirstThird * (1 - first) / rankTwoClassPairDenom first third
      + pairSecondThird * (1 - second) / rankTwoClassPairDenom second third = 1 at hmarginThird
  linear_combination
    first * hmarginFirst + second * hmarginSecond + third * hmarginThird
      - pairFirstSecond * hpairFirstSecond
      - pairFirstThird * hpairFirstThird
      - pairSecondThird * hpairSecondThird + hsum

end Gtz
