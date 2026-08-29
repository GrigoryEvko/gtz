/-
# The merge branch of the selection theorem

On the `(alpha)(beta beta)(gamma gamma)` stratum with `W` weak and the
gamma readings merged, the certificate form is
`F = 3 k^2 + X / (2 b^2 + 1)` with
`X = k^2 (1 + 8 b^2) - 4 b k (d1 + d2) + 1`, where `d1, d2` are the two
beta deviations from the class mean.  The variance law of W-weakness is
`2 d1 d2 = -X`.  The one-of-each refusal at the merged gamma reading is
the floor `-(b (1 - 3 k^2)) <= 2 k d1`.

This module proves the branch bound `F <= 1` from these two facts and
the signs alone.  The certificate is one exact factorization:

```
  [(1-3k^2)(2b^2+1) - X] * (4bk - 2 d1)
    = 4 (2 k d1 + b (1-3k^2)) (k (2b^2+1) - b d1)  modulo the variance law,
```

and the two factors are nonnegative on the feasible interval.  Equality
holds exactly at the active floor — the one-of-each triple weak at the
merged reading — which explains the exact supremum one of the
certificate form.
-/
import Gtz.Wave.SelectionStratumBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE MERGE BRANCH BOUND.**  W-weakness, the one-of-each floor at
the merged reading, and the sign of the deviation force the certificate
form below one. -/
theorem stratum_merge_branch_bound {b k d1 d2 : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hd1 : d1 ≤ 0)
    (hfloor : -(b * (1 - 3 * k ^ 2)) ≤ 2 * k * d1)
    (hW : 2 * (d1 * d2)
      = -(k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1)) :
    3 * k ^ 2
      + (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1)
        / (2 * b ^ 2 + 1) ≤ 1 := by
  have hb2 : (0:ℝ) < 2 * b ^ 2 + 1 := by positivity
  have hf1 : (0:ℝ) ≤ 2 * k * d1 + b * (1 - 3 * k ^ 2) := by linarith
  have hf2 : (0:ℝ) ≤ k * (2 * b ^ 2 + 1) - b * d1 := by
    nlinarith [mul_pos hk hb2, mul_nonneg hb.le (neg_nonneg.mpr hd1)]
  have hpos : (0:ℝ) < 4 * b * k - 2 * d1 := by
    nlinarith [mul_pos hb hk]
  have hcert : ((1 - 3 * k ^ 2) * (2 * b ^ 2 + 1)
        - (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1))
      * (4 * b * k - 2 * d1)
      = 4 * ((2 * k * d1 + b * (1 - 3 * k ^ 2))
        * (k * (2 * b ^ 2 + 1) - b * d1)) := by
    linear_combination (-(4 * b * k)) * hW
  have hprod : (0:ℝ) ≤ ((1 - 3 * k ^ 2) * (2 * b ^ 2 + 1)
      - (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1))
      * (4 * b * k - 2 * d1) := by
    rw [hcert]
    nlinarith [mul_nonneg hf1 hf2]
  have hG : (0:ℝ) ≤ (1 - 3 * k ^ 2) * (2 * b ^ 2 + 1)
      - (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1) := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos (neg_pos.mpr hneg) hpos, hprod]
  have hdiv : (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1)
      / (2 * b ^ 2 + 1) ≤ 1 - 3 * k ^ 2 := by
    rw [div_le_iff₀ hb2]
    nlinarith [hG]
  linarith [hdiv]

end Gtz
