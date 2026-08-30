/-
# Positivity of the canonical dead-row commutator square

The canonical `(5,3)` dead-row elimination produces the scalar

```
  shared * survivor^2 /
    (25 * (1-target) * (target+survivor) * (1-target-survivor)).
```

All five design weights are strictly positive.  Hence the class total
`target+survivor` lies strictly between zero and one, and the displayed
quantity is strictly positive.  Once the semantic elimination identity is
landed, a zero Grassmann commutator is therefore impossible.
-/
import Gtz.Wave.FiveThreeLivenessDiagonalRefutation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The squared commutator forced by a dead row in a two-atom sharp class. -/
noncomputable def fiveThreeDeadRowCommSquare
    (shared target survivor : ℝ) : ℝ :=
  shared * survivor ^ 2 /
    (25 * (1 - target) * (target + survivor) * (1 - target - survivor))

/-- **THE DEAD-ROW COMMUTATOR SQUARE IS STRICTLY POSITIVE.** -/
theorem fiveThreeDeadRowCommSquare_pos
    {shared target survivor rest : ℝ}
    (hshared : 0 < shared) (htarget : 0 < target)
    (hsurvivor : 0 < survivor) (hrest : 0 < rest)
    (hsum : shared + target + survivor + rest = 1) :
    0 < fiveThreeDeadRowCommSquare shared target survivor := by
  have htargetLt : target < 1 := by linarith
  have hclassPos : 0 < target + survivor := add_pos htarget hsurvivor
  have hclassLt : target + survivor < 1 := by linarith
  rw [fiveThreeDeadRowCommSquare]
  exact div_pos
    (mul_pos hshared (sq_pos_of_ne_zero hsurvivor.ne'))
    (mul_pos
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 25)
        (sub_pos.mpr htargetLt)) hclassPos)
      (by linarith))

/-- A scalar with the canonical square cannot vanish. -/
theorem comm_ne_zero_of_sq_eq_fiveThreeDeadRowCommSquare
    {comm shared target survivor rest : ℝ}
    (hshared : 0 < shared) (htarget : 0 < target)
    (hsurvivor : 0 < survivor) (hrest : 0 < rest)
    (hsum : shared + target + survivor + rest = 1)
    (hsquare : comm ^ 2
      = fiveThreeDeadRowCommSquare shared target survivor) :
    comm ≠ 0 := by
  intro hzero
  rw [hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsquare
  have hpos := fiveThreeDeadRowCommSquare_pos
    hshared htarget hsurvivor hrest hsum
  linarith

/-- Consequently a vanishing commutator contradicts the canonical square
identity outright. -/
theorem false_of_comm_eq_zero_of_sq_eq_fiveThreeDeadRowCommSquare
    {comm shared target survivor rest : ℝ}
    (hshared : 0 < shared) (htarget : 0 < target)
    (hsurvivor : 0 < survivor) (hrest : 0 < rest)
    (hsum : shared + target + survivor + rest = 1)
    (hcomm : comm = 0)
    (hsquare : comm ^ 2
      = fiveThreeDeadRowCommSquare shared target survivor) : False :=
  (comm_ne_zero_of_sq_eq_fiveThreeDeadRowCommSquare
    hshared htarget hsurvivor hrest hsum hsquare) hcomm

end Gtz
