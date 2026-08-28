/-
# The exact two-ray obstruction in one diamond-fence chamber

The first-order escape test at the `(5,3)` diamond has a two-dimensional
KKT cone.  After using the diamond symmetries and choosing the larger of the
two rim coordinates, one chamber is described by nonnegative canonical
coordinates `x ≥ y` and `q` (the original normal coordinate multiplied by
`sqrt 30`).

The two extreme KKT rays require the smaller overshoot to be at least one.
Two of the ten mixed-triple caps then force

  `q * (x + y) ≤ 3 * (x - y)^2`,
  `9*x^2 ≤ q^2 + 6*y^2 - 2*x*y`.

Squaring the first inequality and eliminating `q` gives the exact factor

  `y * (7*x - 5*y) * (8*x^2 - x*y + 3*y^2) ≤ 0`.

On `0 ≤ y ≤ x` this forces `y = 0` and then `q = 3*x`; the strict pair minor
at that endpoint is `-26*x^2`, a contradiction.  The theorem below lands this
scalar core.  It is deliberately not advertised as a full neighborhood
theorem: transporting the two KKT rays and the finite diamond symmetries into
this chamber is a separate interface.
-/
import Gtz.Wave.SharedPairBlindBranchKill

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE NORMALIZED DIAMOND-FENCE CHAMBER IS EMPTY.**

`hovershoot` is the smaller of the two KKT-ray overshoot requirements.
`hcapSame` and `hcapCross` are the same-rim and cross-rim mixed-triple caps.
`hpair` is the strict pair minor between the sixth atom and the rim atom in
the selected sign chamber. -/
theorem diamondFence_chamber_twoRay_false
    {x y q : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) (hq : 0 ≤ q)
    (hovershoot :
      60 ≤ 15 * x ^ 2 + 15 * y ^ 2 - 10 * x * y + q ^ 2)
    (hcapSame : 60 * x ^ 2 - 15 * y ^ 2 - 4 * q ^ 2 ≤ 60)
    (hcapCross :
      0 ≤ 15 * x ^ 2 + 15 * y ^ 2 - 50 * x * y
        - 10 * q * (x + y) - q ^ 2 + 60)
    (hpair : 45 < -5 * x ^ 2 - 10 * x * q + 45 * y ^ 2 + q ^ 2) :
    False := by
  have hsum : 0 ≤ x + y := by linarith
  have hdiff : 0 ≤ x - y := by linarith
  -- Overshoot plus the cross-rim cap.
  have hfirst : q * (x + y) ≤ 3 * (x - y) ^ 2 := by
    nlinarith [hovershoot, hcapCross]
  -- Overshoot plus the same-rim cap.
  have hsecond : 9 * x ^ 2 ≤ q ^ 2 + 6 * y ^ 2 - 2 * x * y := by
    nlinarith [hovershoot, hcapSame]
  have hleftNonneg : 0 ≤ q * (x + y) := mul_nonneg hq hsum
  have hfirstSq := mul_self_le_mul_self hleftNonneg hfirst
  have hsumSq : 0 ≤ (x + y) ^ 2 := sq_nonneg _
  have hsecondMul := mul_le_mul_of_nonneg_right hsecond hsumSq
  -- The eliminated polynomial factors completely.
  have hfactor :
      0 ≤ -y * (7 * x - 5 * y) * (8 * x ^ 2 - x * y + 3 * y ^ 2) := by
    nlinarith [hfirstSq, hsecondMul]
  have hlinear : 0 < 7 * x - 5 * y := by
    nlinarith
  have hxy : x * y ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left hyx hx.le
    nlinarith
  have hquadratic : 0 < 8 * x ^ 2 - x * y + 3 * y ^ 2 := by
    nlinarith [sq_pos_of_pos hx, sq_nonneg y, hxy]
  have hyzero : y = 0 := by
    by_contra hyne
    have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hyne)
    have hprod : 0 < y * (7 * x - 5 * y) * (8 * x ^ 2 - x * y + 3 * y ^ 2) :=
      mul_pos (mul_pos hypos hlinear) hquadratic
    nlinarith
  subst y
  have hqle : q ≤ 3 * x := by
    by_contra hnot
    have hgap : 0 < q - 3 * x := by linarith
    have hprod : 0 < x * (q - 3 * x) := mul_pos hx hgap
    nlinarith [hfirst]
  have hqge : 3 * x ≤ q := by
    by_contra hnot
    have hlt : q < 3 * x := lt_of_not_ge hnot
    have hsqLt : q * q < (3 * x) * (3 * x) :=
      mul_self_lt_mul_self hq hlt
    nlinarith [hsecond]
  have hqeq : q = 3 * x := le_antisymm hqle hqge
  rw [hqeq] at hpair
  nlinarith [sq_pos_of_pos hx]

/-- **QUANTITATIVE FORM.**  Under the selected two caps and strict pair
minor, the smaller extreme-ray overshoot is strictly below its required
level `60`. -/
theorem diamondFence_chamber_twoRay_overshoot_lt
    {x y q : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) (hq : 0 ≤ q)
    (hcapSame : 60 * x ^ 2 - 15 * y ^ 2 - 4 * q ^ 2 ≤ 60)
    (hcapCross :
      0 ≤ 15 * x ^ 2 + 15 * y ^ 2 - 50 * x * y
        - 10 * q * (x + y) - q ^ 2 + 60)
    (hpair : 45 < -5 * x ^ 2 - 10 * x * q + 45 * y ^ 2 + q ^ 2) :
    15 * x ^ 2 + 15 * y ^ 2 - 10 * x * y + q ^ 2 < 60 := by
  by_contra hnot
  rw [not_lt] at hnot
  exact diamondFence_chamber_twoRay_false hx hy hyx hq hnot hcapSame hcapCross hpair

end Gtz
