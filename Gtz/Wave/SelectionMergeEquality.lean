/-
# The equality locus of the selection merge branch

The merge-branch certificate is non-strict because its sharp boundary is real.
The factorization in `SelectionMergeBranch` contains more information than the
inequality recorded there: if the one-of-each refusal is strict, then the
certificate is strictly below one.  Consequently equality of the certificate
forces that refusal to be tight.

This is the exact equality datum needed by the split/merge splice.  It does not
claim the quantitative neighbourhood theorem: near the merge, that tight row
must still be combined with the other individual refusals.
-/
import Gtz.Wave.SelectionLineRectangle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- A strict one-of-each floor makes the merge certificate strict. -/
theorem stratum_merge_branch_bound_strict {b k d1 d2 : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hd1 : d1 ≤ 0)
    (hfloor : -(b * (1 - 3 * k ^ 2)) < 2 * k * d1)
    (hW : 2 * (d1 * d2)
      = -(k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1)) :
    3 * k ^ 2
      + (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1)
        / (2 * b ^ 2 + 1) < 1 := by
  have hb2 : (0 : ℝ) < 2 * b ^ 2 + 1 := by positivity
  have hf1 : (0 : ℝ) < 2 * k * d1 + b * (1 - 3 * k ^ 2) := by
    linarith
  have hf2 : (0 : ℝ) < k * (2 * b ^ 2 + 1) - b * d1 := by
    have hleft : 0 < k * (2 * b ^ 2 + 1) := mul_pos hk hb2
    have hright : 0 ≤ -(b * d1) := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le hd1]
    nlinarith
  have hpositiveFactor : (0 : ℝ) < 4 * b * k - 2 * d1 := by
    nlinarith [mul_pos hb hk]
  have hcertificate :
      ((1 - 3 * k ^ 2) * (2 * b ^ 2 + 1)
          - (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1))
        * (4 * b * k - 2 * d1)
        = 4 * ((2 * k * d1 + b * (1 - 3 * k ^ 2))
          * (k * (2 * b ^ 2 + 1) - b * d1)) := by
    linear_combination (-(4 * b * k)) * hW
  have hproductPos : (0 : ℝ) <
      ((1 - 3 * k ^ 2) * (2 * b ^ 2 + 1)
          - (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1))
        * (4 * b * k - 2 * d1) := by
    rw [hcertificate]
    positivity
  have hgapPos : (0 : ℝ) <
      (1 - 3 * k ^ 2) * (2 * b ^ 2 + 1)
        - (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1) := by
    by_contra hnot
    push Not at hnot
    have hnonpos :
        ((1 - 3 * k ^ 2) * (2 * b ^ 2 + 1)
            - (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1))
          * (4 * b * k - 2 * d1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnot hpositiveFactor.le
    linarith
  have hdiv :
      (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1)
          / (2 * b ^ 2 + 1) < 1 - 3 * k ^ 2 := by
    rw [div_lt_iff₀ hb2]
    linarith
  linarith

/-- Equality in the merge certificate forces equality in its one-of-each
floor. -/
theorem stratum_merge_branch_eq_forces_floor {b k d1 d2 : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hd1 : d1 ≤ 0)
    (hfloor : -(b * (1 - 3 * k ^ 2)) ≤ 2 * k * d1)
    (hW : 2 * (d1 * d2)
      = -(k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1))
    (hequality : 3 * k ^ 2
      + (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1)
        / (2 * b ^ 2 + 1) = 1) :
    2 * k * d1 + b * (1 - 3 * k ^ 2) = 0 := by
  have hnotStrict : ¬ (-(b * (1 - 3 * k ^ 2)) < 2 * k * d1) := by
    intro hstrict
    have hlt := stratum_merge_branch_bound_strict hb hk hd1 hstrict hW
    linarith
  linarith

/-- **THE ACTIVE ROW AT MERGE EQUALITY.**  On the canonical merge branch,
equality of the scalar certificate makes the one-of-each refusal used by the
proof an equality: the corresponding omitted triple is weak, not merely
refused. -/
theorem stratum_merge_certificate_eq_one_forces_line_eq_zero
    {a b g k dl r1 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hr1one : r1 ≤ 1) (hdl : dl ≤ 0)
    (hexcess : a ^ 2 + b ^ 2 + g ^ 2 + 1 = 4 * a ^ 2 * b ^ 2 * g ^ 2)
    (hweak : stratumWDet a b k dl r1 = 0)
    (hrefusal : stratumLineDet a b g k ((1 - r1) * dl) 0 ≤ 0)
    (hequality : 3 * k ^ 2
      + (k ^ 2 * (1 + 8 * b ^ 2)
          - 4 * b * k * (((1 - r1) * dl) + (-r1 * dl)) + 1)
        / (2 * b ^ 2 + 1) = 1) :
    stratumLineDet a b g k ((1 - r1) * dl) 0 = 0 := by
  let d1 : ℝ := (1 - r1) * dl
  let d2 : ℝ := -r1 * dl
  have hd1 : d1 ≤ 0 := by
    dsimp only [d1]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1one) hdl
  have hfloor : -(b * (1 - 3 * k ^ 2)) ≤ 2 * k * d1 :=
    stratum_linePair_beta_floor ha hb hg (show 0 ≤ (0 : ℝ) by norm_num)
      (show (0 : ℝ) ≤ 1 by norm_num) hexcess
      (by simpa [d1] using hrefusal) (by simpa [d1] using hrefusal)
  have hvariance := stratum_variance_law (ne_of_gt ha) hweak
  have hproduct : 2 * (d1 * d2)
      = -(k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1) := by
    dsimp only [d1, d2]
    nlinarith [hvariance]
  have hequality' : 3 * k ^ 2
      + (k ^ 2 * (1 + 8 * b ^ 2) - 4 * b * k * (d1 + d2) + 1)
        / (2 * b ^ 2 + 1) = 1 := by
    simpa [d1, d2] using hequality
  have hactive := stratum_merge_branch_eq_forces_floor hb hk hd1 hfloor
    hproduct hequality'
  rw [stratumLineDet_symmetric_of_excessLaw hexcess]
  dsimp only [d1] at hactive
  nlinarith

end Gtz
