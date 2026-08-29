/-
# The shifted chart of the selection stratum

Shift the deviations by the moment scale: `u_i = 2kb - d_i` for the
beta atoms and `v_j = 2kg - delta_j` for the gamma atoms.  Three laws
become elementary:

- the one-of-each line refusal is the PRODUCT CAP
  `u_i v_j <= b g (1 + k^2)`;
- the variance law of W-weakness is `u_1 u_2 = -(k^2 + 1)/2` — every
  trace of the class data cancels;
- the mirror refusal is `v_3 v_4 >= -(k^2 + 1)/2`.

With `c = (k^2+1)/2` the whole stratum reads: one hyperbola equality,
one hyperbola bound, four product caps `u_i v_j <= 2 b g c`, and the
defect-mass bound.  The moment cap of the one-inequality reduction is
`4 k (b T2 U + g T3 V) <= T1 (1 + 5 k^2)` in the shifted sums.
-/
import Gtz.Wave.SelectionMirrorReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE LINE IS A PRODUCT CAP.**  The symmetric bilinear refusal is
exactly the shifted product bound. -/
theorem stratum_line_product_form (b g k d de : ℝ) :
    b*g*(1+k^2) - (2*k*b - d)*(2*k*g - de)
      = (2*k*(g*d + b*de) - d*de) - b*g*(3*k^2-1) := by
  ring

/-- **THE SHIFTED VARIANCE LAW.**  W-weakness makes the product of the
shifted beta deviations the universal constant `-(k^2+1)/2`. -/
theorem stratum_variance_shifted {b k d1 d2 : ℝ}
    (hlaw : 2*(d1*d2) = -(k^2*(1+8*b^2) - 4*b*k*(d1+d2) + 1)) :
    (2*k*b - d1)*(2*k*b - d2) = -(k^2+1)/2 := by
  linear_combination (1/2 : ℝ) * hlaw

/-- **THE SHIFTED MIRROR CAP.**  The mirror refusal floors the product
of the shifted gamma deviations by the same universal constant. -/
theorem stratum_mirror_shifted {a g k et r3 : ℝ} (ha : a ≠ 0)
    (hrefusal : stratumMirrorDet a g k et r3 ≤ 0) :
    -(k^2+1)/2 ≤ (2*k*g - (1-r3)*et)*(2*k*g - (-(r3*et))) := by
  have hcap := stratum_mirror_cap ha hrefusal
  nlinarith [hcap]

end Gtz
