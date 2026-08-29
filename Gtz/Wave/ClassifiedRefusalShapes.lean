/-
# The shape of the classified refusals

At the classified `(2,2,1)` spike shadow, every triple determinant
`d_T = det(S_T - I)` is a polynomial in the five readings through the
frame determinant form.  The coefficient of the SQUARE of one reading,
with the other readings fixed, is a pure plane constant:

- zero, when the triple takes one atom from each class (the one-of-each
  conic law: each class vector lies on the adjugate conic of the
  one-of-each plane gap);
- zero, when the reading's class is doubled inside the triple;
- `-(2 e + 1) = -1/T`, when the reading sits in a singleton slot facing
  a doubled class of excess `e` and total `T`.

So the nine-refusal jaw of the selection theorem is affine in every
reading except the singleton-versus-doubled slots, where it is a
downward parabola with universal curvature `-1/T`.  The three
identities below are the complete table up to relabels.  The Gram laws
`c_ij^2 = e_i e_j` are the only inputs, and the third identity is a
ring identity with no input at all.
-/
import Gtz.Wave.SameClassReadingGap

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE ONE-OF-EACH CONIC LAW.**  In the one-of-each triple the slot
square coefficient vanishes: the frame determinant is affine in each
reading. -/
theorem oneOfEach_slot_flat (e1 e2 e3 c12 c13 c23 : ℝ)
    (h12 : c12 ^ 2 = e1 * e2) :
    ((((1+e1)*(1+e2) - c12^2) + ((1+e1)*(1+e3) - c13^2)
        + ((1+e2)*(1+e3) - c23^2))
      - ((1+e1) + (1+e2) + (1+e3)) + 1)
    - ((((1+e1) + (1+e2) + (1+e3)) - 2) * (1+e3)
        - (c13^2 + c23^2 + (1+e3)^2) + (1+e3)) = 0 := by
  linear_combination (-1 : ℝ) * h12

/-- **THE DOUBLED SLOT IS FLAT.**  A reading whose class is doubled
inside the triple also has vanishing square coefficient. -/
theorem doubledSlot_flat (e1 e3 c13 : ℝ)
    (h13 : c13 ^ 2 = e1 * e3) :
    ((2*((1+e1)*(1+e3) - c13^2))
      - ((1+e1) + 2*(1+e3)) + 1)
    - ((((1+e1) + 2*(1+e3)) - 2) * (1+e3)
        - (c13^2 + 2*(1+e3)^2) + (1+e3)) = 0 := by
  linear_combination (-1 : ℝ) * h13

/-- **THE SINGLETON SLOT CURVATURE.**  A singleton reading facing a
doubled class of excess `e2` has square coefficient exactly
`-(2 e2 + 1)`, the negative reciprocal class total. -/
theorem singletonSlot_curvature (e2 e3 c23 : ℝ) :
    ((2*((1+e2)*(1+e3) - c23^2))
      - (2*(1+e2) + (1+e3)) + 1)
    - (((2*(1+e2) + (1+e3)) - 2) * (1+e3)
        - (2*c23^2 + (1+e3)^2) + (1+e3))
    = -(2*e2 + 1) := by
  ring

end Gtz
