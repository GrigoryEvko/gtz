/-
# The strict selection jaw on the `(3,1,1)` shadow face

The remaining rank-two tie pattern has one three-member class and two
singletons.  Orient the three readings in the large class and shift them by
`a*k`.  Their positive internal weights have mean `2*a*k`.

The six doubled-class refusals reduce to the pair floors

```
  -(k^2+1)/2 <= u_i*u_j,
```

and the three one-of-each refusals reduce to the common ceiling

```
  2*k*u_i <= a*(1+k^2).
```

Choose the maximum and minimum reading.  The third, distinct reading lies
strictly between them, so strict Bhatia--Davis bounds the variance.  The final
factorization is

```
  F_cap - 1 =
    -2 (a U + k) (a(1+k^2)-2kU) / (U(2a^2+1)).
```

Thus the `(3,1,1)` certificate is strictly below one on the positive primitive
face.  Its measured supremum one occurs only when a class/internal weight
vanishes, exactly as the proof predicts.
-/
import Gtz.Wave.SelectionAxisSignSymmetry
import Gtz.Reduction.TwoVanishedBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-- A third index exists in `Fin 3` outside any distinct pair. -/
theorem exists_fin_three_ne_both {first second : Fin 3} (hne : first ≠ second) :
    ∃ third : Fin 3, third ≠ first ∧ third ≠ second := by
  fin_cases first <;> fin_cases second <;> simp_all <;> decide

/-- **STRICT THREE-POINT BHATIA--DAVIS.**  Three pairwise distinct values with
positive weights have variance strictly below the product of their distances
from the actual extrema. -/
theorem weighted_fin_three_variance_lt_extreme_product
    (weight value : Fin 3 → ℝ) (mean : ℝ)
    (hweightPos : ∀ index, 0 < weight index)
    (hweightSum : ∑ index, weight index = 1)
    (hmean : ∑ index, weight index*value index = mean)
    (hdistinct : ∀ first second, first ≠ second → value first ≠ value second) :
    ∃ low high : Fin 3,
      low ≠ high
        ∧ (∀ index, value low ≤ value index)
        ∧ (∀ index, value index ≤ value high)
        ∧ ∑ index, weight index*(value index-mean)^2
            < (value high-mean)*(mean-value low) := by
  classical
  obtain ⟨high, hhigh⟩ := Finite.exists_max value
  obtain ⟨low, hlow⟩ := Finite.exists_min value
  have hvaluesLt : value low < value high := by
    rcases lt_or_eq_of_le (hlow high) with hstrict | heq
    · exact hstrict
    · have hallEqual : ∀ index, value index = value low :=
        fun index => le_antisymm (by rw [heq]; exact hhigh index) (hlow index)
      exact False.elim ((hdistinct 0 1 (by decide))
        ((hallEqual 0).trans (hallEqual 1).symm))
  have hne : low ≠ high := fun heq => by rw [heq] at hvaluesLt; exact lt_irrefl _ hvaluesLt
  obtain ⟨inside, hinsideLowIndex, hinsideHighIndex⟩ :=
    exists_fin_three_ne_both hne
  have hinsideLow : value low < value inside :=
    lt_of_le_of_ne (hlow inside) (hdistinct low inside hinsideLowIndex.symm)
  have hinsideHigh : value inside < value high :=
    lt_of_le_of_ne (hhigh inside) (hdistinct inside high hinsideHighIndex)
  let shifted : Fin 3 → ℝ := fun index => value index-mean
  have hshiftMean : ∑ index, weight index*shifted index = 0 := by
    calc
      _ = ∑ index, (weight index*value index-mean*weight index) := by
        apply Finset.sum_congr rfl
        intro index _
        dsimp only [shifted]
        ring
      _ = (∑ index, weight index*value index) - ∑ index, mean*weight index :=
        by rw [Finset.sum_sub_distrib]
      _ = (∑ index, weight index*value index) - mean*(∑ index, weight index) := by
        rw [Finset.mul_sum]
      _ = 0 := by rw [hmean, hweightSum]; ring
  have hstrict := weighted_sq_lt_neg_mul_of_mean_zero_of_strict_between
    weight shifted low high inside (fun index => (hweightPos index).le)
    hshiftMean (fun index => by dsimp [shifted]; linarith [hlow index])
    (fun index => by dsimp [shifted]; linarith [hhigh index])
    (hweightPos inside) (by dsimp [shifted]; linarith)
    (by dsimp [shifted]; linarith)
  rw [hweightSum, mul_one] at hstrict
  refine ⟨low, high, hne, hlow, hhigh, ?_⟩
  simpa only [shifted] using (show
    ∑ index, weight index*(value index-mean)^2
      < (value high-mean)*(mean-value low) by
        convert hstrict using 1 <;> ring)

/-- **THE `(3,1,1)` SCALAR JAW.**  Pair floors and the common ceiling force
the strict product-certificate inequality for a positive, primitive
three-member class. -/
theorem threeOneOne_selection_certificate_lt_one
    {a k : ℝ} (weight value : Fin 3 → ℝ)
    (ha : 0 < a) (hk : 0 ≤ k)
    (hweightPos : ∀ index, 0 < weight index)
    (hweightSum : ∑ index, weight index = 1)
    (hmean : ∑ index, weight index*value index = 2*a*k)
    (hdistinct : ∀ first second, first ≠ second → value first ≠ value second)
    (hpairFloor : ∀ first second, first ≠ second →
      -(k^2+1)/2 ≤ value first*value second)
    (hceiling : ∀ index, 2*k*value index ≤ a*(1+k^2)) :
    3*k^2
        + 2*(∑ index, weight index*(value index-2*a*k)^2)/(2*a^2+1) < 1 := by
  obtain ⟨low, high, hne, hlow, hhigh, hvariance⟩ :=
    weighted_fin_three_variance_lt_extreme_product
      weight value (2*a*k) hweightPos hweightSum hmean hdistinct
  have hdenom : 0 < 2*a^2+1 := by positivity
  by_cases hkzero : k = 0
  · subst k
    have hfloor := hpairFloor low high hne
    norm_num at hfloor hvariance ⊢
    have hvarianceHalf :
        ∑ index, weight index*value index^2 < 1/2 := by
      have hprod : (value high)*(0-value low) ≤ 1/2 := by
        nlinarith [hfloor]
      linarith
    apply (div_lt_one hdenom).2
    nlinarith
  · have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hkzero)
    have hmeanLeHigh : 2*a*k ≤ value high := by
      have havg : ∑ index, weight index*value index
          ≤ ∑ index, weight index*value high := by
        exact Finset.sum_le_sum fun index _ =>
          mul_le_mul_of_nonneg_left (hhigh index) (hweightPos index).le
      rw [hmean, ← Finset.sum_mul, hweightSum, one_mul] at havg
      exact havg
    have hhighPos : 0 < value high := lt_of_lt_of_le (by positivity) hmeanLeHigh
    have hfloor := hpairFloor low high hne
    have hlowBound : -(k^2+1)/(2*value high) ≤ value low := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*value high)).2
      nlinarith [hfloor]
    have hmeanSubLow : 2*a*k-value low
        ≤ 2*a*k+(k^2+1)/(2*value high) := by
      have hneg : -(k^2+1)/(2*value high)
          = -((k^2+1)/(2*value high)) := by ring
      rw [hneg] at hlowBound
      linarith
    have hhighSubMean : 0 ≤ value high-2*a*k := sub_nonneg.mpr hmeanLeHigh
    have hvarianceCap :
        ∑ index, weight index*(value index-2*a*k)^2
          < (value high-2*a*k)*(2*a*k+(k^2+1)/(2*value high)) := by
      exact lt_of_lt_of_le hvariance
        (mul_le_mul_of_nonneg_left hmeanSubLow hhighSubMean)
    have hcap : 0 ≤ a*(1+k^2)-2*k*value high := by
      linarith [hceiling high]
    have hfactorPos : 0 < value high*(2*a^2+1) := mul_pos hhighPos hdenom
    have hcapCertificate :
        3*k^2
          + 2*((value high-2*a*k)*(2*a*k+(k^2+1)/(2*value high)))/(2*a^2+1)
          ≤ 1 := by
      have hidentity :
          3*k^2
              + 2*((value high-2*a*k)*(2*a*k+(k^2+1)/(2*value high)))
                /(2*a^2+1) - 1
            = -2*(value high*a+k)*(a*(1+k^2)-2*k*value high)
                /(value high*(2*a^2+1)) := by
        field_simp [ne_of_gt hhighPos, ne_of_gt hdenom]
        ring
      rw [← sub_nonpos]
      rw [hidentity]
      have hpositive : 0 < value high*a+k := by positivity
      have hfirstFactor : -2*(value high*a+k) ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          hfirstFactor hcap)
        hfactorPos.le
    have hvarianceScaled :
        2*(∑ index, weight index*(value index-2*a*k)^2)/(2*a^2+1)
          < 2*((value high-2*a*k)*(2*a*k+(k^2+1)/(2*value high)))
              /(2*a^2+1) := by
      exact (div_lt_div_iff_of_pos_right hdenom).2 (by nlinarith [hvarianceCap])
    linarith

/-- **DIRECT REFUSAL CONSUMER FOR THE `(3,1,1)` JAW.**  The displayed
quadratics are exactly the two-alpha-plus-singleton and
one-alpha-plus-two-singletons triple determinants after shifting the large
class readings by `a*k`. -/
theorem threeOneOne_selection_certificate_lt_one_of_refusals
    {a b g k : ℝ} (weight value : Fin 3 → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 ≤ k)
    (hweightPos : ∀ index, 0 < weight index)
    (hweightSum : ∑ index, weight index = 1)
    (hmean : ∑ index, weight index*value index = 2*a*k)
    (hdistinct : ∀ first second, first ≠ second → value first ≠ value second)
    (hdoubledRefusal : ∀ first second, first ≠ second →
      -b^2*(2*value first*value second+k^2+1) ≤ 0)
    (honeEachRefusal : ∀ index,
      4*a*b^2*g^2*(2*k*value index-a*(1+k^2)) ≤ 0) :
    3*k^2
        + 2*(∑ index, weight index*(value index-2*a*k)^2)/(2*a^2+1) < 1 := by
  have hbSq : 0 < b^2 := sq_pos_of_pos hb
  have hcoefficient : 0 < 4*a*b^2*g^2 := by positivity
  have hpairFloor : ∀ first second, first ≠ second →
      -(k^2+1)/2 ≤ value first*value second := by
    intro first second hne
    have hrefusal := hdoubledRefusal first second hne
    have hcore : 0 ≤ 2*value first*value second+k^2+1 := by
      by_contra hnot
      push Not at hnot
      have hpositive : 0 < -b^2*(2*value first*value second+k^2+1) :=
        mul_pos_of_neg_of_neg (neg_neg_of_pos hbSq) hnot
      linarith
    linarith
  have hceiling : ∀ index, 2*k*value index ≤ a*(1+k^2) := by
    intro index
    have hrefusal := honeEachRefusal index
    have hbracket : 2*k*value index-a*(1+k^2) ≤ 0 := by
      by_contra hnot
      push Not at hnot
      have hpositive : 0 < 4*a*b^2*g^2
          *(2*k*value index-a*(1+k^2)) := mul_pos hcoefficient hnot
      linarith
    linarith
  exact threeOneOne_selection_certificate_lt_one weight value ha hk
    hweightPos hweightSum hmean hdistinct hpairFloor hceiling

end Gtz
