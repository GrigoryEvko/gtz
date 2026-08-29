/-
# The curves of the second selection stratum

The `(beta beta gamma)` stratum folds onto two binding curves, and both
close by exact factorization.

- **The double-root curve.**  Both gamma readings sit at the two roots
  of the W parabola, and the beta contrast energy sits at the
  alpha-beta-beta cap.  Every `g`-dependence cancels, and the
  certificate form equals one plus `2[k^2(7b^2+2) + 2bkm - b^2]`
  over `(2b^2+1)`: the bound is VERBATIM the first stratum's
  merge-branch inequality.
- **The line-floor curve.**  The out-of-W gamma reading sits at the
  line floor and the in-W reading at the alpha-beta-beta-active root.
  The certificate form minus one factors as minus the product of the
  feasibility factor `b(k^2+1) - 2kU` and an everywhere-positive
  factor: the bound holds on the whole feasible range, with equality
  at the collapse endpoint.

The strata interlock: the second stratum's escapes land on the first
stratum's W locus, where the closed theorem takes over.
-/
import Gtz.Wave.SelectionCurveClosed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-- **THE DOUBLE-ROOT CAP IDENTITY.**  On the double-root curve at the
alpha-beta-beta cap, the certificate form is one plus the merge-branch
defect, and the gamma data cancels. -/
theorem secondStratum_doubleRoot_cap_identity (b g k m : ℝ) :
    3*k^2 + (k^2*(1+8*b^2) + 4*b*k*m + 1)/(2*b^2+1)
      - 2*((-(g^2*k*(6*b^2*k+k+2*b*m))/(2*b^2+1))
          + k*g*(2*b*g*(2*b*k+m)/(2*b^2+1)) + k^2*g^2)/(2*g^2+1)
      = 1 + 2*(k^2*(7*b^2+2) + 2*b*k*m - b^2)/(2*b^2+1) := by
  have hb2 : (2*b^2+1 : ℝ) ≠ 0 := by positivity
  have hb2' : (1+2*b^2 : ℝ) ≠ 0 := by positivity
  have hg2 : (2*g^2+1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **THE DOUBLE-ROOT BOUND.**  The merge-branch inequality closes the
double-root curve. -/
theorem secondStratum_doubleRoot_bound {b g k m : ℝ}
    (hmb : 2*b*k*m ≤ b^2 - (7*b^2+2)*k^2) :
    3*k^2 + (k^2*(1+8*b^2) + 4*b*k*m + 1)/(2*b^2+1)
      - 2*((-(g^2*k*(6*b^2*k+k+2*b*m))/(2*b^2+1))
          + k*g*(2*b*g*(2*b*k+m)/(2*b^2+1)) + k^2*g^2)/(2*g^2+1)
      ≤ 1 := by
  rw [secondStratum_doubleRoot_cap_identity]
  have hb2 : (0:ℝ) < 2*b^2+1 := by positivity
  have hnum : k^2*(7*b^2+2) + 2*b*k*m - b^2 ≤ 0 := by nlinarith [hmb]
  have hdiv : 2*(k^2*(7*b^2+2) + 2*b*k*m - b^2)/(2*b^2+1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hb2.le
  linarith

/-- **THE LINE-FLOOR FACTORIZATION.**  With the alpha-beta-beta cap
active, the certificate form on the line-floor curve factors through
the feasibility factor. -/
theorem secondStratum_lineFloor_factorization {b g k U u2p : ℝ}
    (hU : U ≠ 0)
    (hcap : k^2*(1+8*b^2) + 4*b*k*(U + u2p - 4*b*k) + 1
      = -(2*((2*k*b - U)*(2*k*b - u2p)))) :
    3*k^2 + (k^2*(1+8*b^2) + 4*b*k*(U + u2p - 4*b*k) + 1)/(2*b^2+1)
      - 2*(2*g*(k*(4*b^2+1) + b*(U + u2p - 4*b*k))/(2*b^2+1))
        * (2*k*g - b*g*(k^2+1)/U)/(2*g^2+1)
      = 1 - 2*(b*(k^2+1) - 2*k*U)*(U^2*b + U*k + b*g^2*(k^2+1))
          /(U^2*(2*b^2+1)*(2*g^2+1)) := by
  have hb2 : (2*b^2+1 : ℝ) ≠ 0 := by positivity
  have hg2 : (2*g^2+1 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (2*b*(U*k + b*g^2*k^2 + b*g^2)) * hcap

/-- **THE LINE-FLOOR BOUND.**  On the feasible range the line-floor
curve stays below one. -/
theorem secondStratum_lineFloor_bound {b g k U u2p : ℝ}
    (hb : 0 < b) (hg : 0 < g) (hk : 0 < k) (hUpos : 0 < U)
    (hfeas : 2*k*U ≤ b*(k^2+1))
    (hcap : k^2*(1+8*b^2) + 4*b*k*(U + u2p - 4*b*k) + 1
      = -(2*((2*k*b - U)*(2*k*b - u2p)))) :
    3*k^2 + (k^2*(1+8*b^2) + 4*b*k*(U + u2p - 4*b*k) + 1)/(2*b^2+1)
      - 2*(2*g*(k*(4*b^2+1) + b*(U + u2p - 4*b*k))/(2*b^2+1))
        * (2*k*g - b*g*(k^2+1)/U)/(2*g^2+1)
      ≤ 1 := by
  rw [secondStratum_lineFloor_factorization (ne_of_gt hUpos) hcap]
  have hfac1 : (0:ℝ) ≤ b*(k^2+1) - 2*k*U := by linarith
  have hfac2 : (0:ℝ) < U^2*b + U*k + b*g^2*(k^2+1) := by positivity
  have hden : (0:ℝ) < U^2*(2*b^2+1)*(2*g^2+1) := by positivity
  have hquot : (0:ℝ) ≤ 2*(b*(k^2+1) - 2*k*U)*(U^2*b + U*k + b*g^2*(k^2+1))
      /(U^2*(2*b^2+1)*(2*g^2+1)) := by
    apply div_nonneg _ hden.le
    positivity
  linarith

end Gtz
