/-
# The reach of the two-line branch at the two named one-line designs

`Gtz.oneLine_not_isTie_of_linePairMargin_of_pattern` decides the two-line branch
of the one-line stratum from a margin.  Its hypothesis asks for a margin at every
unit normal that reads zero against the line.  This module decides that
hypothesis at the two designs that the tree names on this stratum.  At both of
them the hypothesis is false, at every choice of the two line labels and the free
label.

## Why the hypothesis fails

The line of each design spans a plane, so the third axis is a unit normal that
reads zero against the line.  Two clauses of the hypothesis then compete.

The margin clause bounds the margin by what the line pair wins against the
identity in the plane.  One probe reads that bound.  The budget clause asks the
free label to pay its in-plane leverage out of its height surplus times the
margin.  A probe that puts the first bound at or below the second one refutes the
pair and the free label together.

## The two designs behave differently

At `Gtz.oneLineSampleDesign` the refusal is generous.  Every line pair gives a
margin of at most zero, and every free label of height more than one carries
positive in-plane leverage.  The line pair `{0,1}` reads the identity exactly,
and the other two pairs fall below it.

At `Gtz.tightLlfDesign` the refusal is exact.  The line pair `{0,1}` beats the
identity in the plane by one eighth, and the free label three asks for a margin
of more than one eighth.  The two bounds meet, and the strict inequality of the
budget clause fails on the nose.  The other two line pairs fall below the
identity.

## What this does not say

The branch stays live.  These two designs carry strict dominators, and each of
those dominators meets the line in one label or in none.  Section 4 records the
free triple of the sample as such a dominator.  So the two designs are covered by
the two branches that the tree already carries, and neither design is a tie.
-/
import Gtz.Wave.OneLineBacklog
import Gtz.Design.SelectorEquivalences

set_option linter.style.longLine false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1.  The third axis reads zero against each line

Each design puts its three line labels in the plane of the first two
coordinates.  The third axis is a unit vector, and it reads zero against every
line label. -/

/-- The third axis is a unit vector. -/
theorem thirdAxis_dotProduct_self : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The third axis reads zero against every line label of the sample. -/
theorem oneLineSample_line_flat_thirdAxis :
    ∀ lineLabel ∈ ({0, 1, 2} : Finset (Fin 6)),
      oneLineSampleDesign.atom lineLabel ⬝ᵥ ![0, 0, 1] = (0 : ℝ) := by
  intro lineLabel hmem
  fin_cases hmem <;>
    norm_num [oneLineSampleDesign, oneLineSampleAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.tail_cons]

/-- The third axis reads zero against every line label of the tight design. -/
theorem tightLlf_line_flat_thirdAxis :
    ∀ lineLabel ∈ ({0, 1, 2} : Finset (Fin 6)),
      tightLlfDesign.atom lineLabel ⬝ᵥ ![0, 0, 1] = (0 : ℝ) := by
  intro lineLabel hmem
  fin_cases hmem <;>
    norm_num [tightLlfDesign, tightLlfAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.tail_cons]

/-! ## 2.  The three probes

Each probe lies in the plane of the first two coordinates, so it reads zero
against the third axis.  Each probe is not the zero vector. -/

/-- The first probe reads zero against the third axis. -/
theorem probeOne_orthogonal : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The first probe is not the zero vector. -/
theorem probeOne_ne_zero : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero
  have hentry := congrFun hzero 0
  norm_num at hentry

/-- The second probe reads zero against the third axis. -/
theorem probeTwo_orthogonal : (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The second probe is not the zero vector. -/
theorem probeTwo_ne_zero : (![1, -1, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero
  have hentry := congrFun hzero 0
  norm_num at hentry

/-- The third probe reads zero against the third axis. -/
theorem probeThree_orthogonal : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The third probe is not the zero vector. -/
theorem probeThree_ne_zero : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero
  have hentry := congrFun hzero 1
  norm_num at hentry

/-- The fourth probe reads zero against the third axis. -/
theorem probeFour_orthogonal : (![-1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The fourth probe is not the zero vector. -/
theorem probeFour_ne_zero : (![-1, -1, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero
  have hentry := congrFun hzero 0
  norm_num at hentry

/-! ## 3.  The general law

The two refutations below use no property of either design beyond a single
probe.  This section states what they use, at every rank-three design and every
unit normal.

The margin clause bounds the margin by the excess that the line pair wins over
the identity along any one probe, divided by the length of that probe.  The
budget clause asks the margin to exceed the free label's in-plane leverage
divided by its height surplus.  One probe that puts the first quantity at or
below the second one refutes the pair and the free label together. -/

/-- The in-plane leverage of an atom is not negative.  Cauchy and Schwarz against
the unit normal. -/
theorem inPlaneLeverage_nonneg {size : ℕ} (design : WeightedDesign size 3) (label : Fin size)
    {unitNormal : Fin 3 → ℝ} (hunit : unitNormal ⬝ᵥ unitNormal = 1) :
    0 ≤ leverageOf (design.atom label) - (design.atom label ⬝ᵥ unitNormal) ^ 2 := by
  have hcs := dotProduct_sq_le_mul (design.atom label) unitNormal
  rw [hunit, mul_one, ← leverageOf_eq_dotProduct_self] at hcs
  linarith

/-- **ONE PROBE REFUTES THE MARGIN HYPOTHESIS.**  A general law, at every
rank-three design, every unit normal, every line pair and every free label.

The hypothesis compares two products.  On the left the line pair's excess over
the identity along the probe, amplified by the free label's height surplus.  On
the right the free label's in-plane leverage, amplified by the squared length of
the probe.  If the left side does not exceed the right one, no margin satisfies
the margin clause and the budget clause together.

A probe along which the line pair fails to beat the identity satisfies the
hypothesis on its own, because the left side is then not positive and the right
side is not negative. -/
theorem not_exists_linePairMargin_of_probe {size : ℕ} (design : WeightedDesign size 3)
    {unitNormal : Fin 3 → ℝ}
    {lineFirst lineSecond freeLabel : Fin size}
    (probeVec : Fin 3 → ℝ) (horthogonal : probeVec ⬝ᵥ unitNormal = 0)
    (hprobeNe : probeVec ≠ 0)
    (htight : ((design.atom lineFirst ⬝ᵥ probeVec) ^ 2
          + (design.atom lineSecond ⬝ᵥ probeVec) ^ 2 - probeVec ⬝ᵥ probeVec)
        * ((design.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1)
      ≤ (leverageOf (design.atom freeLabel) - (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2)
        * (probeVec ⬝ᵥ probeVec)) :
    ¬ ∃ margin : ℝ,
        (∀ probe : Fin 3 → ℝ, probe ⬝ᵥ unitNormal = 0 → probe ≠ 0 →
          margin * (probe ⬝ᵥ probe)
            ≤ (design.atom lineFirst ⬝ᵥ probe) ^ 2
              + (design.atom lineSecond ⬝ᵥ probe) ^ 2 - probe ⬝ᵥ probe)
        ∧ 1 < (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2
        ∧ leverageOf (design.atom freeLabel) - (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2
          < ((design.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1) * margin := by
  rintro ⟨margin, hmargin, hheight, hbudget⟩
  have hlen : 0 < probeVec ⬝ᵥ probeVec := dotProduct_self_pos hprobeNe
  have hstep := hmargin probeVec horthogonal hprobeNe
  have hsurplus : 0 < (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1 := by linarith
  nlinarith [hstep, hbudget, hlen, hsurplus, htight]

/-- **A LINE PAIR THAT DOES NOT BEAT THE IDENTITY KILLS THE BRANCH.**  The
special case of the general law at a probe along which the line pair reads the
identity or less.  No height and no leverage enter the hypothesis. -/
theorem not_exists_linePairMargin_of_weakProbe {size : ℕ} (design : WeightedDesign size 3)
    {unitNormal : Fin 3 → ℝ} (hunit : unitNormal ⬝ᵥ unitNormal = 1)
    {lineFirst lineSecond freeLabel : Fin size}
    (probeVec : Fin 3 → ℝ) (horthogonal : probeVec ⬝ᵥ unitNormal = 0)
    (hprobeNe : probeVec ≠ 0)
    (hweak : (design.atom lineFirst ⬝ᵥ probeVec) ^ 2
        + (design.atom lineSecond ⬝ᵥ probeVec) ^ 2 ≤ probeVec ⬝ᵥ probeVec) :
    ¬ ∃ margin : ℝ,
        (∀ probe : Fin 3 → ℝ, probe ⬝ᵥ unitNormal = 0 → probe ≠ 0 →
          margin * (probe ⬝ᵥ probe)
            ≤ (design.atom lineFirst ⬝ᵥ probe) ^ 2
              + (design.atom lineSecond ⬝ᵥ probe) ^ 2 - probe ⬝ᵥ probe)
        ∧ 1 < (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2
        ∧ leverageOf (design.atom freeLabel) - (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2
          < ((design.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1) * margin := by
  rintro ⟨margin, hmargin, hheight, hbudget⟩
  refine not_exists_linePairMargin_of_probe design probeVec horthogonal hprobeNe ?_
    ⟨margin, hmargin, hheight, hbudget⟩
  have hlen : 0 < probeVec ⬝ᵥ probeVec := dotProduct_self_pos hprobeNe
  have hnn := inPlaneLeverage_nonneg design freeLabel hunit
  have hsurplus : 0 < (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1 := by linarith
  nlinarith [hweak, hnn, hlen, hsurplus]

/-- **WHAT THE MARGIN HYPOTHESIS FORCES.**  The general law read forwards.  One
margin that satisfies the two clauses gives a whole family of scalar
inequalities, one at every in-plane probe.  Along every such probe the line
pair's excess over the identity, amplified by the height surplus, exceeds the
free label's in-plane leverage amplified by the squared length of the probe.

This is the sharpest necessary condition the margin route carries, and it needs
no positive definiteness anywhere. -/
theorem forall_probe_excess_of_linePairMargin {size : ℕ} (design : WeightedDesign size 3)
    {unitNormal : Fin 3 → ℝ} {lineFirst lineSecond freeLabel : Fin size} {margin : ℝ}
    (hmargin : ∀ probe : Fin 3 → ℝ, probe ⬝ᵥ unitNormal = 0 → probe ≠ 0 →
      margin * (probe ⬝ᵥ probe)
        ≤ (design.atom lineFirst ⬝ᵥ probe) ^ 2
          + (design.atom lineSecond ⬝ᵥ probe) ^ 2 - probe ⬝ᵥ probe)
    (hheight : 1 < (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2)
    (hbudget : leverageOf (design.atom freeLabel)
        - (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2
      < ((design.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1) * margin) :
    ∀ probeVec : Fin 3 → ℝ, probeVec ⬝ᵥ unitNormal = 0 → probeVec ≠ 0 →
      (leverageOf (design.atom freeLabel) - (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2)
          * (probeVec ⬝ᵥ probeVec)
        < ((design.atom lineFirst ⬝ᵥ probeVec) ^ 2
            + (design.atom lineSecond ⬝ᵥ probeVec) ^ 2 - probeVec ⬝ᵥ probeVec)
          * ((design.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1) := by
  intro probeVec horthogonal hprobeNe
  by_contra hle
  push Not at hle
  exact not_exists_linePairMargin_of_probe design probeVec horthogonal hprobeNe hle
    ⟨margin, hmargin, hheight, hbudget⟩

/-! ## 4.  The self probe

The general law of section 3 asks for a probe.  One probe is available at every
free label without a search: the part of that label's atom that lies in the
plane.  It turns the law into a test in the atoms alone, with no probe and no
quantifier. -/

/-- The part of an atom that lies in the plane of a unit normal. -/
noncomputable def inPlanePart {size : ℕ} (design : WeightedDesign size 3)
    (label : Fin size) (unitNormal : Fin 3 → ℝ) : Fin 3 → ℝ :=
  design.atom label - (design.atom label ⬝ᵥ unitNormal) • unitNormal

/-- The in-plane part reads zero against the unit normal. -/
theorem inPlanePart_orthogonal {size : ℕ} (design : WeightedDesign size 3) (label : Fin size)
    {unitNormal : Fin 3 → ℝ} (hunit : unitNormal ⬝ᵥ unitNormal = 1) :
    inPlanePart design label unitNormal ⬝ᵥ unitNormal = 0 := by
  simp only [inPlanePart, sub_dotProduct, smul_dotProduct, smul_eq_mul, hunit, mul_one, sub_self]

/-- The squared length of the in-plane part is the in-plane leverage. -/
theorem inPlanePart_dotProduct_self {size : ℕ} (design : WeightedDesign size 3)
    (label : Fin size) {unitNormal : Fin 3 → ℝ} (hunit : unitNormal ⬝ᵥ unitNormal = 1) :
    inPlanePart design label unitNormal ⬝ᵥ inPlanePart design label unitNormal
      = leverageOf (design.atom label) - (design.atom label ⬝ᵥ unitNormal) ^ 2 := by
  have hcomm : unitNormal ⬝ᵥ design.atom label = design.atom label ⬝ᵥ unitNormal :=
    dotProduct_comm _ _
  simp only [inPlanePart, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hunit, hcomm]
  rw [leverageOf_eq_dotProduct_self]
  ring

/-- The atom reads its own in-plane part at the in-plane leverage. -/
theorem dotProduct_inPlanePart_self {size : ℕ} (design : WeightedDesign size 3)
    (label : Fin size) (unitNormal : Fin 3 → ℝ) :
    design.atom label ⬝ᵥ inPlanePart design label unitNormal
      = leverageOf (design.atom label) - (design.atom label ⬝ᵥ unitNormal) ^ 2 := by
  simp only [inPlanePart, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [leverageOf_eq_dotProduct_self]
  ring

/-- A positive in-plane leverage makes the in-plane part a genuine probe. -/
theorem inPlanePart_ne_zero {size : ℕ} (design : WeightedDesign size 3) (label : Fin size)
    {unitNormal : Fin 3 → ℝ} (hunit : unitNormal ⬝ᵥ unitNormal = 1)
    (hpos : 0 < leverageOf (design.atom label) - (design.atom label ⬝ᵥ unitNormal) ^ 2) :
    inPlanePart design label unitNormal ≠ 0 := by
  intro hzero
  rw [← inPlanePart_dotProduct_self design label hunit, hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **THE SELF PROBE TEST.**  A general law with no probe in its hypothesis.
Read the free label's own in-plane part as the probe.  The line pair's excess
over the identity along that direction, amplified by the height surplus, must
exceed the square of the in-plane leverage.  If it does not, no margin satisfies
the two clauses at this pair and this free label.

The test needs the free label to lie outside the normal, which its own height
clause already forces at every atom of unit leverage or more. -/
theorem not_exists_linePairMargin_of_selfProbe {size : ℕ} (design : WeightedDesign size 3)
    {unitNormal : Fin 3 → ℝ} (hunit : unitNormal ⬝ᵥ unitNormal = 1)
    {lineFirst lineSecond freeLabel : Fin size}
    (hpos : 0 < leverageOf (design.atom freeLabel)
      - (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2)
    (htest : ((design.atom lineFirst ⬝ᵥ inPlanePart design freeLabel unitNormal) ^ 2
          + (design.atom lineSecond ⬝ᵥ inPlanePart design freeLabel unitNormal) ^ 2
          - (leverageOf (design.atom freeLabel)
              - (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2))
        * ((design.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1)
      ≤ (leverageOf (design.atom freeLabel)
          - (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2) ^ 2) :
    ¬ ∃ margin : ℝ,
        (∀ probe : Fin 3 → ℝ, probe ⬝ᵥ unitNormal = 0 → probe ≠ 0 →
          margin * (probe ⬝ᵥ probe)
            ≤ (design.atom lineFirst ⬝ᵥ probe) ^ 2
              + (design.atom lineSecond ⬝ᵥ probe) ^ 2 - probe ⬝ᵥ probe)
        ∧ 1 < (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2
        ∧ leverageOf (design.atom freeLabel) - (design.atom freeLabel ⬝ᵥ unitNormal) ^ 2
          < ((design.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1) * margin := by
  refine not_exists_linePairMargin_of_probe design (inPlanePart design freeLabel unitNormal)
    (inPlanePart_orthogonal design freeLabel hunit)
    (inPlanePart_ne_zero design freeLabel hunit hpos) ?_
  rw [inPlanePart_dotProduct_self design freeLabel hunit]
  nlinarith [htest]

/-! ## 5.  The margin at the sample is at most zero

The line labels of `Gtz.oneLineSampleDesign` are the two axes of the plane and
their sum.  The pair of the two axes reads the identity exactly.  Each pair that
carries the sum falls below the identity along one probe. -/

/-- **THE SAMPLE GIVES NO POSITIVE MARGIN.**  At every ordered pair of distinct
line labels of the sample, a margin that obeys the plane bound at the third axis
is at most zero.  One probe decides each pair. -/
theorem oneLineSample_margin_nonpos {lineFirst lineSecond : Fin 6}
    (hFirstMem : lineFirst ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hSecondMem : lineSecond ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hFirstSecond : lineFirst ≠ lineSecond) {margin : ℝ}
    (hmargin : ∀ probeVec : Fin 3 → ℝ, probeVec ⬝ᵥ ![0, 0, 1] = 0 → probeVec ≠ 0 →
      margin * (probeVec ⬝ᵥ probeVec)
        ≤ (oneLineSampleDesign.atom lineFirst ⬝ᵥ probeVec) ^ 2
          + (oneLineSampleDesign.atom lineSecond ⬝ᵥ probeVec) ^ 2 - probeVec ⬝ᵥ probeVec) :
    margin ≤ 0 := by
  have hone := hmargin ![1, 0, 0] probeOne_orthogonal probeOne_ne_zero
  have htwo := hmargin ![1, -1, 0] probeTwo_orthogonal probeTwo_ne_zero
  fin_cases hFirstMem <;> fin_cases hSecondMem <;>
    first
      | exact absurd rfl hFirstSecond
      | (revert hone htwo
         norm_num [oneLineSampleDesign, oneLineSampleAtom, dotProduct, Fin.sum_univ_three,
           Matrix.cons_val_two, Matrix.tail_cons]
         intros
         linarith)

/-! ## 4.  The margin at the tight design

The tight design behaves differently.  The pair `{0,1}` wins one eighth against
the identity, and no probe improves on that.  The other two pairs fall below the
identity. -/

/-- **THE TIGHT DESIGN GIVES A MARGIN OF AT MOST ONE EIGHTH.**  At every ordered
pair of distinct line labels of the tight design, a margin that obeys the plane
bound at the third axis is at most one eighth.  The pair of the first two labels
attains that value. -/
theorem tightLlf_margin_le_eighth {lineFirst lineSecond : Fin 6}
    (hFirstMem : lineFirst ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hSecondMem : lineSecond ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hFirstSecond : lineFirst ≠ lineSecond) {margin : ℝ}
    (hmargin : ∀ probeVec : Fin 3 → ℝ, probeVec ⬝ᵥ ![0, 0, 1] = 0 → probeVec ≠ 0 →
      margin * (probeVec ⬝ᵥ probeVec)
        ≤ (tightLlfDesign.atom lineFirst ⬝ᵥ probeVec) ^ 2
          + (tightLlfDesign.atom lineSecond ⬝ᵥ probeVec) ^ 2 - probeVec ⬝ᵥ probeVec) :
    margin ≤ 1 / 8 := by
  have hthree := hmargin ![0, 1, 0] probeThree_orthogonal probeThree_ne_zero
  have htwo := hmargin ![1, -1, 0] probeTwo_orthogonal probeTwo_ne_zero
  have hfour := hmargin ![-1, -1, 0] probeFour_orthogonal probeFour_ne_zero
  fin_cases hFirstMem <;> fin_cases hSecondMem <;>
    first
      | exact absurd rfl hFirstSecond
      | (revert hthree htwo hfour
         norm_num [tightLlfDesign, tightLlfAtom, dotProduct, Fin.sum_univ_three,
           Matrix.cons_val_two, Matrix.tail_cons]
         intros
         linarith)

/-! ## 5.  The two refutations

The height clause and the budget clause finish the work.  At each design the
height clause names the free labels that survive, and the budget clause then
asks for a margin that sections 3 and 4 forbid. -/

/-- **THE TWO-LINE BRANCH DOES NOT REACH THE SAMPLE.**  The hypothesis of
`Gtz.oneLine_not_isTie_of_linePairMargin_of_pattern` is false at
`Gtz.oneLineSampleDesign`, at every choice of the two line labels and the free
label.  So that theorem decides nothing at this design. -/
theorem not_linePairMargin_oneLineSampleDesign {lineFirst lineSecond freeLabel : Fin 6}
    (hFirstMem : lineFirst ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hSecondMem : lineSecond ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hFirstSecond : lineFirst ≠ lineSecond) :
    ¬ (∀ unitNormal : Fin 3 → ℝ, unitNormal ⬝ᵥ unitNormal = 1 →
        (∀ lineLabel ∈ ({0, 1, 2} : Finset (Fin 6)),
          oneLineSampleDesign.atom lineLabel ⬝ᵥ unitNormal = 0) →
        ∃ margin : ℝ,
          (∀ probeVec : Fin 3 → ℝ, probeVec ⬝ᵥ unitNormal = 0 → probeVec ≠ 0 →
            margin * (probeVec ⬝ᵥ probeVec)
              ≤ (oneLineSampleDesign.atom lineFirst ⬝ᵥ probeVec) ^ 2
                + (oneLineSampleDesign.atom lineSecond ⬝ᵥ probeVec) ^ 2 - probeVec ⬝ᵥ probeVec)
          ∧ 1 < (oneLineSampleDesign.atom freeLabel ⬝ᵥ unitNormal) ^ 2
          ∧ leverageOf (oneLineSampleDesign.atom freeLabel)
              - (oneLineSampleDesign.atom freeLabel ⬝ᵥ unitNormal) ^ 2
            < ((oneLineSampleDesign.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1) * margin) := by
  intro hproducer
  obtain ⟨margin, hmargin, hheight, hbudget⟩ :=
    hproducer ![0, 0, 1] thirdAxis_dotProduct_self oneLineSample_line_flat_thirdAxis
  have hnonpos := oneLineSample_margin_nonpos hFirstMem hSecondMem hFirstSecond hmargin
  revert hheight hbudget
  fin_cases freeLabel <;>
    norm_num [oneLineSampleDesign, oneLineSampleAtom, leverageOf, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons] <;>
    linarith

/-- **THE TWO-LINE BRANCH DOES NOT REACH THE TIGHT DESIGN.**  The hypothesis of
`Gtz.oneLine_not_isTie_of_linePairMargin_of_pattern` is false at
`Gtz.tightLlfDesign`, at every choice of the two line labels and the free label.
The free label three is the only one that clears the height clause, and its
budget clause asks for more than the one eighth that section 4 allows. -/
theorem not_linePairMargin_tightLlfDesign {lineFirst lineSecond freeLabel : Fin 6}
    (hFirstMem : lineFirst ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hSecondMem : lineSecond ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hFirstSecond : lineFirst ≠ lineSecond) :
    ¬ (∀ unitNormal : Fin 3 → ℝ, unitNormal ⬝ᵥ unitNormal = 1 →
        (∀ lineLabel ∈ ({0, 1, 2} : Finset (Fin 6)),
          tightLlfDesign.atom lineLabel ⬝ᵥ unitNormal = 0) →
        ∃ margin : ℝ,
          (∀ probeVec : Fin 3 → ℝ, probeVec ⬝ᵥ unitNormal = 0 → probeVec ≠ 0 →
            margin * (probeVec ⬝ᵥ probeVec)
              ≤ (tightLlfDesign.atom lineFirst ⬝ᵥ probeVec) ^ 2
                + (tightLlfDesign.atom lineSecond ⬝ᵥ probeVec) ^ 2 - probeVec ⬝ᵥ probeVec)
          ∧ 1 < (tightLlfDesign.atom freeLabel ⬝ᵥ unitNormal) ^ 2
          ∧ leverageOf (tightLlfDesign.atom freeLabel)
              - (tightLlfDesign.atom freeLabel ⬝ᵥ unitNormal) ^ 2
            < ((tightLlfDesign.atom freeLabel ⬝ᵥ unitNormal) ^ 2 - 1) * margin) := by
  intro hproducer
  obtain ⟨margin, hmargin, hheight, hbudget⟩ :=
    hproducer ![0, 0, 1] thirdAxis_dotProduct_self tightLlf_line_flat_thirdAxis
  have hbound := tightLlf_margin_le_eighth hFirstMem hSecondMem hFirstSecond hmargin
  revert hheight hbudget
  fin_cases freeLabel <;>
    norm_num [tightLlfDesign, tightLlfAtom, leverageOf, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons]
  all_goals linarith

end Gtz
