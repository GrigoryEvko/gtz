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

/-! ## The finite sign and order transport -/

/-- The two extreme-ray inequalities give the smaller absolute-value
overshoot, independently of the sign of the two rim coordinates. -/
theorem diamondFence_overshoot_abs_of_two
    {x y q : ℝ}
    (hplus : 60 ≤ 15 * x ^ 2 + 15 * y ^ 2 + 10 * x * y + q ^ 2)
    (hminus : 60 ≤ 15 * x ^ 2 + 15 * y ^ 2 - 10 * x * y + q ^ 2) :
    60 ≤ 15 * |x| ^ 2 + 15 * |y| ^ 2 - 10 * |x| * |y| + |q| ^ 2 := by
  rw [sq_abs, sq_abs, sq_abs]
  by_cases hxy : 0 ≤ x * y
  · have habs := abs_mul x y
    rw [abs_of_nonneg hxy] at habs
    nlinarith
  · have habs := abs_mul x y
    rw [abs_of_nonpos (le_of_not_ge hxy)] at habs
    nlinarith

/-- The two strict pair inequalities against the two signs of one rim atom
give the selected absolute-value pair inequality. -/
theorem diamondFence_pair_abs_of_two
    {x y q : ℝ}
    (hplus : 45 < -5 * x ^ 2 + 10 * x * q + 45 * y ^ 2 + q ^ 2)
    (hminus : 45 < -5 * x ^ 2 - 10 * x * q + 45 * y ^ 2 + q ^ 2) :
    45 < -5 * |x| ^ 2 - 10 * |x| * |q| + 45 * |y| ^ 2 + |q| ^ 2 := by
  rw [sq_abs, sq_abs, sq_abs]
  by_cases hxq : 0 ≤ x * q
  · have habs := abs_mul x q
    rw [abs_of_nonneg hxq] at habs
    nlinarith
  · have habs := abs_mul x q
    rw [abs_of_nonpos (le_of_not_ge hxq)] at habs
    nlinarith

/-- The four cross-rim cap sign patterns give the cap with all three mixed
products replaced by their negative absolute values. -/
theorem diamondFence_cross_abs_of_four
    {x y q : ℝ}
    (hnpp : 0 ≤ 15 * x ^ 2 + 15 * y ^ 2 - 50 * x * y
      + 10 * q * x + 10 * q * y - q ^ 2 + 60)
    (hppn : 0 ≤ 15 * x ^ 2 + 15 * y ^ 2 + 50 * x * y
      + 10 * q * x - 10 * q * y - q ^ 2 + 60)
    (hpnp : 0 ≤ 15 * x ^ 2 + 15 * y ^ 2 + 50 * x * y
      - 10 * q * x + 10 * q * y - q ^ 2 + 60)
    (hnnn : 0 ≤ 15 * x ^ 2 + 15 * y ^ 2 - 50 * x * y
      - 10 * q * x - 10 * q * y - q ^ 2 + 60) :
    0 ≤ 15 * |x| ^ 2 + 15 * |y| ^ 2 - 50 * |x| * |y|
      - 10 * |q| * (|x| + |y|) - |q| ^ 2 + 60 := by
  rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 q with hq | hq
  · simp [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hq]
    nlinarith [hnnn]
  · simp [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hq]
    nlinarith [hnpp]
  · simp [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg hq]
    nlinarith [hpnp]
  · simp [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hq]
    nlinarith [hppn]
  · simp [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg hq]
    nlinarith [hppn]
  · simp [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hq]
    nlinarith [hpnp]
  · simp [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hq]
    nlinarith [hnpp]
  · simp [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos hq]
    nlinarith [hnnn]

/-- **THE FULL CANONICAL DIAMOND-FENCE SIGN SYSTEM IS EMPTY.**

The hypotheses are the two KKT-ray overshoots, the two same-rim caps, all four
cross-rim caps, the spine pair, and the two signs of each rim pair.  Absolute
values and one comparison of the two rim coordinates select exactly the
chamber consumed by `diamondFence_chamber_twoRay_false`.  No coordinate sign
case remains after this theorem. -/
theorem diamondFence_canonical_twoRay_false
    {x y q : ℝ}
    (hoverPlus : 60 ≤ 15 * x ^ 2 + 15 * y ^ 2 + 10 * x * y + q ^ 2)
    (hoverMinus : 60 ≤ 15 * x ^ 2 + 15 * y ^ 2 - 10 * x * y + q ^ 2)
    (hcapSameX : 60 * x ^ 2 - 15 * y ^ 2 - 4 * q ^ 2 ≤ 60)
    (hcapSameY : 60 * y ^ 2 - 15 * x ^ 2 - 4 * q ^ 2 ≤ 60)
    (hcapNPP : 0 ≤ 15 * x ^ 2 + 15 * y ^ 2 - 50 * x * y
      + 10 * q * x + 10 * q * y - q ^ 2 + 60)
    (hcapPPN : 0 ≤ 15 * x ^ 2 + 15 * y ^ 2 + 50 * x * y
      + 10 * q * x - 10 * q * y - q ^ 2 + 60)
    (hcapPNP : 0 ≤ 15 * x ^ 2 + 15 * y ^ 2 + 50 * x * y
      - 10 * q * x + 10 * q * y - q ^ 2 + 60)
    (hcapNNN : 0 ≤ 15 * x ^ 2 + 15 * y ^ 2 - 50 * x * y
      - 10 * q * x - 10 * q * y - q ^ 2 + 60)
    (hpairSpine : 30 < 30 * x ^ 2 + 30 * y ^ 2 - q ^ 2)
    (hpairXPlus : 45 < -5 * x ^ 2 + 10 * x * q + 45 * y ^ 2 + q ^ 2)
    (hpairXMinus : 45 < -5 * x ^ 2 - 10 * x * q + 45 * y ^ 2 + q ^ 2)
    (hpairYPlus : 45 < 45 * x ^ 2 - 5 * y ^ 2 + 10 * y * q + q ^ 2)
    (hpairYMinus : 45 < 45 * x ^ 2 - 5 * y ^ 2 - 10 * y * q + q ^ 2) :
    False := by
  have hover := diamondFence_overshoot_abs_of_two hoverPlus hoverMinus
  have hcross := diamondFence_cross_abs_of_four hcapNPP hcapPPN hcapPNP hcapNNN
  have hpairX := diamondFence_pair_abs_of_two hpairXPlus hpairXMinus
  have hpairY :
      45 < -5 * |y| ^ 2 - 10 * |y| * |q| + 45 * |x| ^ 2 + |q| ^ 2 := by
    have hplus : 45 < -5 * y ^ 2 + 10 * y * q + 45 * x ^ 2 + q ^ 2 := by
      nlinarith [hpairYPlus]
    have hminus : 45 < -5 * y ^ 2 - 10 * y * q + 45 * x ^ 2 + q ^ 2 := by
      nlinarith [hpairYMinus]
    exact diamondFence_pair_abs_of_two hplus hminus
  by_cases horder : |y| ≤ |x|
  · have hxne : x ≠ 0 := by
      intro hxzero
      subst x
      have hyabs : |y| = 0 := le_antisymm (by simpa using horder) (abs_nonneg y)
      have hyzero : y = 0 := abs_eq_zero.mp hyabs
      subst y
      nlinarith [sq_nonneg q]
    have hxabs : 0 < |x| := abs_pos.mpr hxne
    have hsame : 60 * |x| ^ 2 - 15 * |y| ^ 2 - 4 * |q| ^ 2 ≤ 60 := by
      simpa only [sq_abs] using hcapSameX
    exact diamondFence_chamber_twoRay_false hxabs (abs_nonneg y) horder
      (abs_nonneg q) hover hsame hcross hpairX
  · have horder' : |x| ≤ |y| := le_of_lt (lt_of_not_ge horder)
    have hyne : y ≠ 0 := by
      intro hyzero
      subst y
      have hxabs : |x| = 0 := le_antisymm (by simpa using horder') (abs_nonneg x)
      have hxzero : x = 0 := abs_eq_zero.mp hxabs
      subst x
      nlinarith [sq_nonneg q]
    have hyabs : 0 < |y| := abs_pos.mpr hyne
    have hsame : 60 * |y| ^ 2 - 15 * |x| ^ 2 - 4 * |q| ^ 2 ≤ 60 := by
      simpa only [sq_abs] using hcapSameY
    have hover' :
        60 ≤ 15 * |y| ^ 2 + 15 * |x| ^ 2 - 10 * |y| * |x| + |q| ^ 2 := by
      nlinarith
    have hcross' :
        0 ≤ 15 * |y| ^ 2 + 15 * |x| ^ 2 - 50 * |y| * |x|
          - 10 * |q| * (|y| + |x|) - |q| ^ 2 + 60 := by
      nlinarith
    exact diamondFence_chamber_twoRay_false hyabs (abs_nonneg x) horder'
      (abs_nonneg q) hover' hsame hcross' hpairY

end Gtz
