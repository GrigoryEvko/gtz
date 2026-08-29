/-
# The mirror reduction of the selection stratum

Three exact laws collapse the whole `(alpha)(beta beta)(gamma gamma)`
stratum — both branches at once — to one moment-combination cap.

- **The mirror cap.**  The `alpha gamma gamma` triple determinant is the
  exact mirror of the W determinant under the swap of the two paired
  classes.  Its refusal caps the gamma variance by the mirrored
  variance law: `2 r3 (1-r3) et^2 <= k^2 (1+8g^2) + 4 g k mg + 1`.
- **The symmetric line.**  A one-of-each determinant, in deviation
  variables and modulo the excess law, is
  `4 a^2 b g [ b g (3k^2-1) - 2k (g d + b delta) + d delta ]` —
  symmetric under the exchange of the two paired classes.
- **The one-inequality reduction.**  The certificate form obeys
  `3k^2 + X_beta T2 + X_gamma T3
     = 1 + 8k^2 + (3k^2-1) T1 + 4k (b T2 mb + g T3 mg)
       + (1-3k^2)(T1+T2+T3-1)`,
  so on the class-law surface `F <= 1` is exactly the cap
  `4k (b T2 mb + g T3 mg) <= T1 (1-3k^2) - 8k^2`.

The four symmetric lines are the remaining producers of that cap.
-/
import Gtz.Wave.SelectionMergeBranch

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The `alpha gamma gamma` determinant of the stratum: the exact mirror
of `stratumWDet` under the swap of the paired classes. -/
def stratumMirrorDet (a g k et r3 : ℝ) : ℝ :=
  -a^2 * (8*g^2*k^2 + 8*g*et*k*r3 - 4*g*et*k + 2*et^2*r3^2 - 2*et^2*r3
    + k^2 + 1)

/-- **THE MIRROR CAP.**  The refusal of the mirror triple caps the gamma
contrast energy by the mirrored variance law. -/
theorem stratum_mirror_cap {a g k et r3 : ℝ} (ha : a ≠ 0)
    (hrefusal : stratumMirrorDet a g k et r3 ≤ 0) :
    2*r3*(1-r3)*et^2 ≤ k^2*(1+8*g^2) + 4*g*k*((2*r3-1)*et) + 1 := by
  rw [stratumMirrorDet] at hrefusal
  have ha2 : (0:ℝ) < a^2 := by positivity
  nlinarith [mul_pos ha2 ha2, hrefusal, sq_nonneg a]

/-- The one-of-each determinant in deviation variables: the raw frame
polynomial of the triple `{alpha, beta-atom, gamma-atom}`. -/
def stratumLineDet (a b g k d de : ℝ) : ℝ :=
  4*a^2*b*g*(b*g*(3*k^2-1) - 2*k*(g*d + b*de) + d*de)
    - (a^2 + b^2 + g^2 + 1 - 4*a^2*b^2*g^2)

/-- **THE SYMMETRIC LINE.**  Modulo the excess law, the one-of-each
determinant is the symmetric bilinear form of the two deviations. -/
theorem stratumLineDet_symmetric_of_excessLaw {a b g k d de : ℝ}
    (hlaw : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2) :
    stratumLineDet a b g k d de
      = 4*a^2*b*g*(b*g*(3*k^2-1) - 2*k*(g*d + b*de) + d*de) := by
  rw [stratumLineDet]
  linear_combination -hlaw

/-- **THE ONE-INEQUALITY REDUCTION.**  The certificate form equals the
budget form plus `(1-3k^2)` times the class-law defect. -/
theorem stratum_oneInequality_reduction (a b g k mb mg : ℝ)
    (ha : (0:ℝ) < 2*a^2+1) (hb : (0:ℝ) < 2*b^2+1) (hg : (0:ℝ) < 2*g^2+1) :
    3*k^2 + (k^2*(1+8*b^2) + 4*b*k*mb + 1)/(2*b^2+1)
        + (k^2*(1+8*g^2) + 4*g*k*mg + 1)/(2*g^2+1)
      = 1 + 8*k^2 + (3*k^2-1)/(2*a^2+1)
        + 4*k*(b*mb/(2*b^2+1) + g*mg/(2*g^2+1))
        + (1-3*k^2)*(1/(2*a^2+1) + 1/(2*b^2+1) + 1/(2*g^2+1) - 1) := by
  field_simp
  ring

end Gtz
