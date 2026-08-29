/-
# The budget laws of the selection stratum

Chart of the `(alpha)(beta beta)(gamma gamma)` stratum with
`W = {0,1,2}`: sqrt-excesses `a,b,g`, moment scale `k = sqrt(2A)`,
beta contrast `dl`, split `r1`.  The readings are `s0 = k a`,
`s1 = -k b + (1-r1) dl`, `s2 = -k b - r1 dl`, and the gamma mean is
`-k g`.  Two exact laws govern the budget:

- **The variance law.**  The W determinant factors as `-a^2` times a
  quadric.  W-weakness therefore converts the beta variance into the
  closed form `2 r1 (1-r1) dl^2 = k^2 (1+8b^2) + 4 b k (2r1-1) dl + 1`.
- **The mean reciprocity.**  The both-beta triple determinant,
  evaluated at the gamma-mean reading `x = -k g`, equals `(g^2/a^2)`
  times the W determinant — identically, before any weakness
  assumption.  At a weak W the both-beta parabola has a root exactly at
  the gamma mean: every gamma spread must jump the parabola's forbidden
  interval.  This is the tooth of the jaw.

Both facts are polynomial identities, verified to six decimals at the
attaining point and at the equality maximizer of the stratum.
-/
import Gtz.Wave.ClassifiedRefusalShapes

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The W determinant of the stratum, as a polynomial in the chart. -/
def stratumWDet (a b k dl r1 : ℝ) : ℝ :=
  -a^2 * (8*b^2*k^2 + 8*b*dl*k*r1 - 4*b*dl*k + 2*dl^2*r1^2 - 2*dl^2*r1
    + k^2 + 1)

/-- The both-beta triple determinant of the stratum, as a polynomial in
the chart and the gamma reading `x`. -/
def stratumBothBetaDet (b g k dl r1 x : ℝ) : ℝ :=
  -(2*b^2+1) * x^2 + 2*b*g*(2*b*k + 2*dl*r1 - dl) * x
    - g^2 * (2*b^2*k^2 + 4*b*dl*k*r1 - 2*b*dl*k + 2*dl^2*r1^2
      - 2*dl^2*r1 + 1)

/-- **THE VARIANCE LAW.**  W-weakness converts the beta contrast energy
into a closed form, linear in the combination `(2r1-1) dl`. -/
theorem stratum_variance_law {a b k dl r1 : ℝ} (ha : a ≠ 0)
    (hweak : stratumWDet a b k dl r1 = 0) :
    2*r1*(1-r1)*dl^2 = k^2*(1+8*b^2) + 4*b*k*((2*r1-1)*dl) + 1 := by
  rw [stratumWDet] at hweak
  have hfactor : (8*b^2*k^2 + 8*b*dl*k*r1 - 4*b*dl*k + 2*dl^2*r1^2
      - 2*dl^2*r1 + k^2 + 1) = 0 := by
    rcases mul_eq_zero.mp hweak with h | h
    · exact absurd (neg_eq_zero.mp h) (pow_ne_zero 2 ha)
    · exact h
  linarith [hfactor, sq_nonneg dl, sq_nonneg k]

/-- **THE MEAN RECIPROCITY.**  The both-beta determinant at the gamma
mean equals the scaled W determinant, identically. -/
theorem stratum_mean_reciprocity (a b g k dl r1 : ℝ) :
    a^2 * stratumBothBetaDet b g k dl r1 (-(k*g))
      = g^2 * stratumWDet a b k dl r1 := by
  rw [stratumBothBetaDet, stratumWDet]
  ring

/-- **THE TOOTH OF THE JAW.**  At a weak W, the gamma mean is a root of
the both-beta parabola. -/
theorem bothBeta_root_at_gammaMean {a b g k dl r1 : ℝ} (ha : a ≠ 0)
    (hweak : stratumWDet a b k dl r1 = 0) :
    stratumBothBetaDet b g k dl r1 (-(k*g)) = 0 := by
  have h := stratum_mean_reciprocity a b g k dl r1
  rw [hweak, mul_zero] at h
  have ha2 : a^2 ≠ 0 := pow_ne_zero 2 ha
  exact (mul_eq_zero.mp h).resolve_left ha2

end Gtz
