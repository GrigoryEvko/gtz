/-
# The projection chart of a rank-two tie, class by class

The rank-two tie classification fixes both the leverage of a class and the
squared pairing between different classes.  After multiplying out the chart's
weight roots, every projection entry therefore has a division-free formula in
the individual weights and the two class totals.

These identities are the coordinate-free input for reconstructing the primal
`(5,3)` chart from its sharp `(2,2,1)` dual.
-/
import Gtz.Wave.FiveThreeTieClassGram
import Gtz.Quantitative.ChartHadamard

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {size : ℕ}

/-- **A CLASS DIAGONAL, DIVISION-FREE.**  If `member` lies in the class of
`pivot`, then

`2 T P_mm = t_m (T+1)`.
-/
theorem two_mul_classWeight_mul_projection_diagonal
    (design : WeightedDesign size 2) (htie : IsTie design)
    (pivot : Fin size) {member : Fin size}
    (hmember : member ∈ tieClass design pivot) :
    2 * (∑ label ∈ tieClass design pivot, design.weight label)
        * projectionOfDesign design member member
      = design.weight member
        * ((∑ label ∈ tieClass design pivot, design.weight label) + 1) := by
  let total := ∑ label ∈ tieClass design pivot, design.weight label
  have hclass := two_leverage_sub_one_mul_classWeight design
    (heavy_of_isTie design htie) (noStrictPair_of_isTie design htie)
    pivot hmember
  rw [projectionOfDesign_diagonal]
  change 2 * total * (design.weight member * leverageOf (design.atom member))
    = design.weight member * (total + 1)
  change (2 * leverageOf (design.atom member) - 1) * total = 1 at hclass
  linear_combination design.weight member * hclass

/-- **A SAME-CLASS CHART ENTRY, SQUARED AND DIVISION-FREE.** -/
theorem four_mul_classWeight_sq_mul_projection_sq_sameClass
    (design : WeightedDesign size 2) (htie : IsTie design)
    (pivot : Fin size) {first second : Fin size}
    (hfirst : first ∈ tieClass design pivot)
    (hsecond : second ∈ tieClass design pivot) :
    4 * (∑ label ∈ tieClass design pivot, design.weight label) ^ 2
        * projectionOfDesign design first second ^ 2
      = design.weight first * design.weight second
        * ((∑ label ∈ tieClass design pivot, design.weight label) + 1) ^ 2 := by
  let total := ∑ label ∈ tieClass design pivot, design.weight label
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  have hclassFirst := two_leverage_sub_one_mul_classWeight
    design hheavy hnostrict pivot hfirst
  have hclassSecond := two_leverage_sub_one_mul_classWeight
    design hheavy hnostrict pivot hsecond
  have hwedge := planeWedge_eq_zero_of_mem_tieClass
    design hheavy hnostrict pivot hfirst hsecond
  have hlagrange := sq_dotProduct_add_sq_planeWedge
    (design.atom first) (design.atom second)
  rw [hwedge, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hlagrange
  have hscaled :
      (2 * total * leverageOf (design.atom first))
          * (2 * total * leverageOf (design.atom second))
        = (total + 1) ^ 2 := by
    have hfirstLinear : 2 * total * leverageOf (design.atom first) = total + 1 := by
      change (2 * leverageOf (design.atom first) - 1) * total = 1 at hclassFirst
      linarith
    have hsecondLinear : 2 * total * leverageOf (design.atom second) = total + 1 := by
      change (2 * leverageOf (design.atom second) - 1) * total = 1 at hclassSecond
      linarith
    rw [hfirstLinear, hsecondLinear]
    ring
  rw [sq_projectionOfDesign_apply, hlagrange]
  calc
    4 * total ^ 2 *
          (design.weight first * design.weight second
            * (leverageOf (design.atom first) * leverageOf (design.atom second)))
        = design.weight first * design.weight second
            * ((2 * total * leverageOf (design.atom first))
              * (2 * total * leverageOf (design.atom second))) := by ring
    _ = design.weight first * design.weight second * (total + 1) ^ 2 := by
      rw [hscaled]

/-- **A CROSS-CLASS CHART ENTRY, SQUARED AND DIVISION-FREE.**

For labels in unequal classes `A,B`,

`4 T_A T_B P_ij^2 = t_i t_j (1-T_A)(1-T_B)`.
-/
theorem four_mul_classWeights_mul_projection_sq_crossClass
    (design : WeightedDesign size 2) (htie : IsTie design)
    (firstPivot secondPivot : Fin size) {first second : Fin size}
    (hfirst : first ∈ tieClass design firstPivot)
    (hsecond : second ∈ tieClass design secondPivot)
    (hcross : second ∉ tieClass design firstPivot) :
    4 * (∑ label ∈ tieClass design firstPivot, design.weight label)
        * (∑ label ∈ tieClass design secondPivot, design.weight label)
        * projectionOfDesign design first second ^ 2
      = design.weight first * design.weight second
        * (1 - ∑ label ∈ tieClass design firstPivot, design.weight label)
        * (1 - ∑ label ∈ tieClass design secondPivot, design.weight label) := by
  let firstTotal := ∑ label ∈ tieClass design firstPivot, design.weight label
  let secondTotal := ∑ label ∈ tieClass design secondPivot, design.weight label
  have hheavy := heavy_of_isTie design htie
  have hnostrict := noStrictPair_of_isTie design htie
  have hclassFirst := two_leverage_sub_one_mul_classWeight
    design hheavy hnostrict firstPivot hfirst
  have hclassSecond := two_leverage_sub_one_mul_classWeight
    design hheavy hnostrict secondPivot hsecond
  have houtsideFirst : second ∉ tieClass design first := by
    intro hmem
    have hfirstClass := tieClass_eq_of_mem design hheavy hnostrict hfirst
    apply hcross
    rwa [hfirstClass] at hmem
  have hpairing := sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
    design htie first second houtsideFirst
  have hfirstLinear :
      2 * firstTotal * (leverageOf (design.atom first) - 1) = 1 - firstTotal := by
    change (2 * leverageOf (design.atom first) - 1) * firstTotal = 1 at hclassFirst
    linarith
  have hsecondLinear :
      2 * secondTotal * (leverageOf (design.atom second) - 1) = 1 - secondTotal := by
    change (2 * leverageOf (design.atom second) - 1) * secondTotal = 1 at hclassSecond
    linarith
  rw [sq_projectionOfDesign_apply, hpairing]
  calc
    4 * firstTotal * secondTotal
          * (design.weight first * design.weight second
            * ((leverageOf (design.atom first) - 1)
              * (leverageOf (design.atom second) - 1)))
        = design.weight first * design.weight second
            * (2 * firstTotal * (leverageOf (design.atom first) - 1))
            * (2 * secondTotal * (leverageOf (design.atom second) - 1)) := by ring
    _ = design.weight first * design.weight second
          * (1 - firstTotal) * (1 - secondTotal) := by
      rw [hfirstLinear, hsecondLinear]

end Gtz
