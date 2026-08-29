/-
# Safe radical elimination for the finite-deflation collar

At the shared endpoint `Q = B`, each sign-selected collar residue is

```
  base + coefficient * sqrt radicand,
```

with nonnegative radicand and positive coefficient.  This module lands the
exact safe-squaring interface:

```
  0 < base + coefficient * sqrt radicand
    iff 0 < base or base^2 < coefficient^2 * radicand.
```

It also supplies the three-variable Bernstein tensor step missing from the
repository's generic one- and two-variable core.  The symmetric endpoint's
squared residual has a measured exact 1071-coefficient Bernstein certificate;
the next layer can replay that finite table through this theorem.
-/
import Gtz.Wave.FiniteDeflationCollarDirection
import Gtz.LinAlg.BernsteinPositivity

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **SAFE SQUARING FOR A POSITIVE RADICAL COEFFICIENT.** -/
theorem base_add_mul_sqrt_pos_iff
    {base coefficient radicand : ℝ}
    (hradicand : 0 ≤ radicand) (hcoefficient : 0 < coefficient) :
    0 < base + coefficient * Real.sqrt radicand
      ↔ 0 < base ∨ base ^ 2 < coefficient ^ 2 * radicand := by
  have hsqrtNonneg : 0 ≤ Real.sqrt radicand := Real.sqrt_nonneg _
  have hrightNonneg : 0 ≤ coefficient * Real.sqrt radicand :=
    mul_nonneg hcoefficient.le hsqrtNonneg
  constructor
  · intro hsum
    by_cases hbase : 0 < base
    · exact Or.inl hbase
    · right
      have hbaseNegNonneg : 0 ≤ -base := by linarith
      have hlt : -base < coefficient * Real.sqrt radicand := by linarith
      have hsquared := (sq_lt_sq₀ hbaseNegNonneg hrightNonneg).2 hlt
      rw [mul_pow, Real.sq_sqrt hradicand] at hsquared
      simpa only [neg_sq] using hsquared
  · intro hcases
    rcases hcases with hbase | hsquared
    · exact add_pos_of_pos_of_nonneg hbase hrightNonneg
    · have hrightSquared :
          (coefficient * Real.sqrt radicand) ^ 2
            = coefficient ^ 2 * radicand := by
        rw [mul_pow, Real.sq_sqrt hradicand]
      have habs : |base| < |coefficient * Real.sqrt radicand| := by
        rw [← sq_lt_sq]
        rwa [hrightSquared]
      rw [abs_of_nonneg hrightNonneg] at habs
      have hnegLe : -base ≤ |base| := neg_le_abs base
      linarith

/-- A denominator-cleared endpoint consumer. -/
theorem base_add_mul_sqrt_pos_of_sq_lt
    {base coefficient radicand : ℝ}
    (hradicand : 0 ≤ radicand) (hcoefficient : 0 < coefficient)
    (hsquared : base ^ 2 < coefficient ^ 2 * radicand) :
    0 < base + coefficient * Real.sqrt radicand :=
  (base_add_mul_sqrt_pos_iff hradicand hcoefficient).2 (Or.inr hsquared)

open Polynomial

/-- **The three-variable Bernstein tensor step.**  A uniform coefficient
floor is a uniform function floor on `[0,1]^3`. -/
theorem bernstein_coeff_floor_three
    (degFirst degSecond degThird : ℕ)
    (coeff : ℕ → ℕ → ℕ → ℝ) {floor : ℝ}
    (hfloor : ∀ i ∈ Finset.range (degFirst + 1),
      ∀ j ∈ Finset.range (degSecond + 1),
      ∀ k ∈ Finset.range (degThird + 1), floor ≤ coeff i j k)
    {x y z : ℝ}
    (hxZero : 0 ≤ x) (hxOne : x ≤ 1)
    (hyZero : 0 ≤ y) (hyOne : y ≤ 1)
    (hzZero : 0 ≤ z) (hzOne : z ≤ 1) :
    floor ≤ ∑ i ∈ Finset.range (degFirst + 1),
      ∑ j ∈ Finset.range (degSecond + 1),
      ∑ k ∈ Finset.range (degThird + 1),
        coeff i j k *
          ((bernsteinPolynomial ℝ degFirst i).eval x
            * (bernsteinPolynomial ℝ degSecond j).eval y
            * (bernsteinPolynomial ℝ degThird k).eval z) := by
  have hrewrite :
      (∑ i ∈ Finset.range (degFirst + 1),
        ∑ j ∈ Finset.range (degSecond + 1),
        ∑ k ∈ Finset.range (degThird + 1),
          coeff i j k *
            ((bernsteinPolynomial ℝ degFirst i).eval x
              * (bernsteinPolynomial ℝ degSecond j).eval y
              * (bernsteinPolynomial ℝ degThird k).eval z))
        = ∑ i ∈ Finset.range (degFirst + 1),
            (∑ j ∈ Finset.range (degSecond + 1),
              ∑ k ∈ Finset.range (degThird + 1),
                coeff i j k *
                  ((bernsteinPolynomial ℝ degSecond j).eval y
                    * (bernsteinPolynomial ℝ degThird k).eval z))
              * (bernsteinPolynomial ℝ degFirst i).eval x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hrewrite]
  exact bernstein_coeff_floor degFirst _
    (fun i hi => bernstein_coeff_floor_two degSecond degThird (coeff i)
      (hfloor i hi) hyZero hyOne hzZero hzOne)
    hxZero hxOne

/-- Positive three-variable Bernstein coefficients imply strict positivity. -/
theorem bernstein_coeff_pos_three
    (degFirst degSecond degThird : ℕ)
    (coeff : ℕ → ℕ → ℕ → ℝ)
    (hpos : ∀ i ∈ Finset.range (degFirst + 1),
      ∀ j ∈ Finset.range (degSecond + 1),
      ∀ k ∈ Finset.range (degThird + 1), 0 < coeff i j k)
    {x y z : ℝ}
    (hxZero : 0 ≤ x) (hxOne : x ≤ 1)
    (hyZero : 0 ≤ y) (hyOne : y ≤ 1)
    (hzZero : 0 ≤ z) (hzOne : z ≤ 1) :
    0 < ∑ i ∈ Finset.range (degFirst + 1),
      ∑ j ∈ Finset.range (degSecond + 1),
      ∑ k ∈ Finset.range (degThird + 1),
        coeff i j k *
          ((bernsteinPolynomial ℝ degFirst i).eval x
            * (bernsteinPolynomial ℝ degSecond j).eval y
            * (bernsteinPolynomial ℝ degThird k).eval z) := by
  let indexSet := (Finset.range (degFirst + 1)).product
    ((Finset.range (degSecond + 1)).product (Finset.range (degThird + 1)))
  have hindexNonempty : indexSet.Nonempty := by
    exact ⟨(0, 0, 0), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos degFirst),
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.succ_pos degSecond),
            Finset.mem_range.mpr (Nat.succ_pos degThird)⟩⟩⟩
  obtain ⟨minIndex, hminMem, hminLe⟩ := Finset.exists_min_image indexSet
    (fun index => coeff index.1 index.2.1 index.2.2) hindexNonempty
  let floor := coeff minIndex.1 minIndex.2.1 minIndex.2.2
  have hfloorPos : 0 < floor := by
    rcases Finset.mem_product.mp hminMem with ⟨hi, hjk⟩
    rcases Finset.mem_product.mp hjk with ⟨hj, hk⟩
    exact hpos minIndex.1 hi minIndex.2.1 hj minIndex.2.2 hk
  have hfloor : ∀ i ∈ Finset.range (degFirst + 1),
      ∀ j ∈ Finset.range (degSecond + 1),
      ∀ k ∈ Finset.range (degThird + 1), floor ≤ coeff i j k := by
    intro i hi j hj k hk
    exact hminLe (i, j, k)
      (Finset.mem_product.mpr ⟨hi, Finset.mem_product.mpr ⟨hj, hk⟩⟩)
  exact lt_of_lt_of_le hfloorPos
    (bernstein_coeff_floor_three degFirst degSecond degThird coeff hfloor
      hxZero hxOne hyZero hyOne hzZero hzOne)

end Gtz
