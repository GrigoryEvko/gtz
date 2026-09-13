import Mathlib
import Gtz.Core.Basic
import Gtz.Design.TripleGramSylvester
import Gtz.Reduction.Reductions
import Gtz.Wave.TripleDeterminantCells
import Gtz.Wave.SignFreeTripleGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The floor of the sign-free triple gate, and its exact real witness

`Gtz.GateNonemptySixThree` (`Gtz/Wave/SignFreeTripleGate.lean`) says that every
uniform `(6,3)` design carries a triple whose six sign-free clauses are all
nonnegative.  That statement is FIELD BLIND, so it carries no realness.  The
question this module answers is quantitative: HOW MUCH MARGIN does the gate have?

`Gtz.MarginSignFreeTripleGate` is the gate with a chart-unit margin `c`.  At
`c = 0` it is `Gtz.SignFreeTripleGate` exactly.  The conversion is the landed
uniform dictionary: at the uniform weight `leverageOf` is six times the share and
`Gtz.pairGapMinor` is `36` times its chart form, so a chart margin `c` reads
`1 + 6 c` on each leverage and `36 c` on each pair minor.

**THE ANSWER IS `1 / 63`, AND IT IS ATTAINED.**  `Gtz.gateFloorDesign` is an
exact uniform `(6,3)` design over `Q(sqrt 3)` at which the gate holds with margin
exactly `1 / 63` and at no larger margin.  So
`Gtz.not_gateNonemptyWithMarginSixThree_of_lt` rules out every constant above
`1 / 63`, and `Gtz.gateNonemptyWithMarginSixThree_oneSixtyThird_attained` shows
the constant `1 / 63` is reached at this design.  A proof of the gate can claim no
larger uniform margin.

## The witness

Atom `5` is ISOLATED: its share is `1` and it is orthogonal to the other five.
The other five atoms have shares `4 / 7` once and `5 / 14` four times.  The chart
entries lie in `Q(sqrt 3)`, with `P 0 a = ± sqrt 3 / 7` for `a` in `1, 2, 3, 4`
and the six remaining plane entries in `{± 1 / 7, ± 5 / 14}`.  The fifteen pair
minors take four values in tree units: `4 / 7` at eight pairs, `-23 / 7` at the
two pairs `(1,4)` and `(2,3)`, `85 / 7` at `(0,5)` and `40 / 7` at the four other
pairs with atom `5`.

WHY `1 / 63` IS FORCED HERE.  Each of the four atoms of share `5 / 14` has gap
diagonal `8 / 7`, and each of the six pairs among them has a squared pairing of
`36 / 49` or `225 / 49`.  The first gives `64 / 49 - 36 / 49 = 4 / 7` and the
second gives a negative value.  The four pairs `(0,a)` give
`(17 / 7)(8 / 7) - 108 / 49 = 4 / 7` as well.  Among the four light atoms the good
edges form a four-cycle and the two bad edges are its diagonals, so every triple
of the four carries a bad edge.  Twelve of the twenty triples pass the gate and
every one of them has a pair minor exactly `4 / 7`.

## The complex floor, recorded and not landed

Over the complex field the same floor is exactly `1 / 468`, a ratio of `52 / 7`.
The extremal is again a chart with one isolated atom.  The other five are Bloch
points of shares `(6/13, 6/13, 4/13, 6/13, 4/13)` whose Bloch vectors `n 0`,
`n 1`, `n 3` form a symmetric tripod with `n i ⬝ n j = -11 / 54`, and
`n 2 = n 4 = -(3/4)(n 0 + n 1 + n 3)`, a unit vector with `n i ⬝ n 2 = -4 / 9`.
The weighted Bloch vectors sum to zero and the plane shares total `2`.  The fifteen
chart pair minors are `1 / 468` at nine pairs, `-35 / 468` at one pair, and
`115 / 468` and `55 / 468` at the five pairs with the isolated atom.  Sixteen of
the twenty triples attain the floor.  The tree carries
`Gtz.ComplexWeightedDesign` and `Gtz.complexPairGapMinor`, so the complex half is
expressible, and it is NOT landed here: it needs the five spinors of the tripod in
closed form.  The data above is verified in exact rational arithmetic.

TWO NUMBERS OF THE RECORD DO NOT REPRODUCE, and the correct values are above.
The real chart has TWELVE attaining triples and not ten.  The complex chart has
NINE pair minors at `1 / 468` and not twelve.  Neither correction moves a floor.

## The boundary reading, and the join nobody made

Both extremals have an atom of share exactly one.  Such an atom is orthogonal to
the other five, which then carry a RANK TWO chart on five atoms.  The tree PROVES
the rank two case at `Gtz.chartGtz_five_two`
(`Gtz/Reduction/ChartRealization.lean`).  So the extremal of the gate floor sits
on a boundary where a landed theorem already lives, and the spiked rank-two
program of the tree (`Gtz/Wave/SpikedRankTwoPair.lean`,
`Gtz/Wave/AtomShadowTransfer.lean`) works on that same family from the other side.
`Gtz.gateFloorDesign_atom_five_orthogonal` records the orthogonality, which is the
hypothesis that opens that door.

## What this module does NOT claim

The floor `1 / 63` is the floor over ALL uniform `(6,3)` designs.  A uniform proof
owns only the OPEN WINDOW `1/6 < share < 5/6`, because a share above `5/6` is
closed by the Gale ceiling and a share at most `1/6` by deflation.  Both extremals
sit outside that window, at a share of one.  On the window the real floor rises to
about `1/36` and the complex one to about `0.012632`, and NEITHER has an exact
witness.  So the constant a window proof may consume is larger than `1 / 63`, and
this module does not certify it.

At a GENERAL weight the positive floor is gone: the infimum of the same quantity
over weighted designs is zero.  The positive floor is a uniform-weight phenomenon.
-/

namespace Gtz

open Matrix

/-! ## 1. The gate with a margin -/

/-- **THE SIGN-FREE GATE WITH A CHART-UNIT MARGIN.**  The margin `c` is measured in
CHART units, where the diagonal of the shifted block is `share - 1/6` and the pair
minor is `(share - 1/6)(share - 1/6) - P ^ 2`.  The landed uniform dictionary
turns that into `1 + 6 c` on each leverage and `36 c` on each `Gtz.pairGapMinor`.
At `c = 0` this is `Gtz.SignFreeTripleGate`. -/
def MarginSignFreeTripleGate {m : ℕ} (D : WeightedDesign m 3) (x y z : Fin m)
    (margin : ℝ) : Prop :=
  1 + 6 * margin ≤ leverageOf (D.atom x) ∧ 1 + 6 * margin ≤ leverageOf (D.atom y)
    ∧ 1 + 6 * margin ≤ leverageOf (D.atom z)
    ∧ 36 * margin ≤ pairGapMinor (D.atom x) (D.atom y)
    ∧ 36 * margin ≤ pairGapMinor (D.atom x) (D.atom z)
    ∧ 36 * margin ≤ pairGapMinor (D.atom y) (D.atom z)

/-- At margin zero the margin gate is the sign-free gate. -/
theorem marginSignFreeTripleGate_zero_iff {m : ℕ} (D : WeightedDesign m 3)
    (x y z : Fin m) :
    MarginSignFreeTripleGate D x y z 0 ↔ SignFreeTripleGate D x y z := by
  unfold MarginSignFreeTripleGate SignFreeTripleGate
  norm_num

/-- A larger margin is a stronger demand. -/
theorem marginSignFreeTripleGate_mono {m : ℕ} (D : WeightedDesign m 3) (x y z : Fin m)
    {smallMargin largeMargin : ℝ} (hle : smallMargin ≤ largeMargin)
    (hgate : MarginSignFreeTripleGate D x y z largeMargin) :
    MarginSignFreeTripleGate D x y z smallMargin := by
  obtain ⟨hlx, hly, hlz, hxy, hxz, hyz⟩ := hgate
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **THE GATE-NONEMPTY STATEMENT WITH A MARGIN.**  At margin zero it is
`Gtz.GateNonemptySixThree`. -/
def GateNonemptyWithMarginSixThree (margin : ℝ) : Prop :=
  ∀ D : WeightedDesign 6 3, (∀ atomIndex : Fin 6, D.weight atomIndex = (6 : ℝ)⁻¹) →
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ MarginSignFreeTripleGate D x y z margin

/-- At margin zero the margin statement is the landed gate-nonempty statement. -/
theorem gateNonemptyWithMarginSixThree_zero_iff :
    GateNonemptyWithMarginSixThree 0 ↔ GateNonemptySixThree := by
  constructor
  · intro hmargin D huniform
    obtain ⟨x, y, z, hxy, hxz, hyz, hgate⟩ := hmargin D huniform
    exact ⟨x, y, z, hxy, hxz, hyz,
      (marginSignFreeTripleGate_zero_iff D x y z).mp hgate⟩
  · intro hgate D huniform
    obtain ⟨x, y, z, hxy, hxz, hyz, hsix⟩ := hgate D huniform
    exact ⟨x, y, z, hxy, hxz, hyz,
      (marginSignFreeTripleGate_zero_iff D x y z).mpr hsix⟩

/-! ## 2. The exact real extremal over `Q(sqrt 3)` -/

/-- The rational-plus-quadratic orthonormal frame of the gate-floor extremal.  Row
`5` is the isolated atom.  The other five rows lie in the plane of the first two
coordinates and carry the five plane vectors of the extremal. -/
noncomputable def gateFloorFrame : Matrix (Fin 6) (Fin 3) ℝ :=
  !![2 * Real.sqrt 7 / 7, 0, 0;
     Real.sqrt 21 / 14, 1 / 2, 0;
     Real.sqrt 21 / 14, -(1 / 2), 0;
     -(Real.sqrt 21 / 14), 1 / 2, 0;
     -(Real.sqrt 21 / 14), -(1 / 2), 0;
     0, 0, 1]

/-- The frame has orthonormal columns.  Only the two squares `sqrt 7 ^ 2 = 7` and
`sqrt 21 ^ 2 = 21` enter: no product of distinct roots survives. -/
theorem transpose_mul_gateFloorFrame :
    gateFloorFrameᵀ * gateFloorFrame = 1 := by
  have hseven : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have htwentyOne : Real.sqrt 21 * Real.sqrt 21 = 21 := Real.mul_self_sqrt (by norm_num)
  ext leftSlot rightSlot
  fin_cases leftSlot <;> fin_cases rightSlot <;>
    simp [gateFloorFrame, Matrix.mul_apply, Fin.sum_univ_six] <;>
    nlinarith [hseven, htwentyOne]

/-- **THE GATE-FLOOR DESIGN.**  The uniform `(6,3)` design of the extremal. -/
noncomputable def gateFloorDesign : WeightedDesign 6 3 :=
  rowDesign (by norm_num) gateFloorFrame transpose_mul_gateFloorFrame

/-- The gate-floor design carries the uniform weight. -/
theorem gateFloorDesign_weight (atomIndex : Fin 6) :
    gateFloorDesign.weight atomIndex = (6 : ℝ)⁻¹ := by
  show ((6 : ℕ) : ℝ)⁻¹ = (6 : ℝ)⁻¹
  norm_num

/-- The product of the two roots of the frame.  It is the one cross relation the
pairing table needs, and it puts the chart back over `Q(sqrt 3)`. -/
theorem sqrt_seven_mul_sqrt_twentyOne :
    Real.sqrt 7 * Real.sqrt 21 = 7 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7),
    show (7 : ℝ) * 21 = 7 ^ 2 * 3 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]

/-- The thirty-six atom pairings of the gate-floor design, as a table.  The
diagonal carries the six leverages `(24/7, 15/7, 15/7, 15/7, 15/7, 6)`, which are
six times the shares `(4/7, 5/14, 5/14, 5/14, 5/14, 1)`. -/
noncomputable def gateFloorPair : Fin 6 → Fin 6 → ℝ :=
  ![![24 / 7, 6 * Real.sqrt 3 / 7, 6 * Real.sqrt 3 / 7,
      -(6 * Real.sqrt 3 / 7), -(6 * Real.sqrt 3 / 7), 0],
    ![6 * Real.sqrt 3 / 7, 15 / 7, -(6 / 7), 6 / 7, -(15 / 7), 0],
    ![6 * Real.sqrt 3 / 7, -(6 / 7), 15 / 7, -(15 / 7), 6 / 7, 0],
    ![-(6 * Real.sqrt 3 / 7), 6 / 7, -(15 / 7), 15 / 7, -(6 / 7), 0],
    ![-(6 * Real.sqrt 3 / 7), -(15 / 7), 6 / 7, -(6 / 7), 15 / 7, 0],
    ![0, 0, 0, 0, 0, 6]]

/-- The pairing table is correct. -/
theorem gateFloorDesign_pairing (leftSlot rightSlot : Fin 6) :
    gateFloorDesign.atom leftSlot ⬝ᵥ gateFloorDesign.atom rightSlot
      = gateFloorPair leftSlot rightSlot := by
  have hseven : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have htwentyOne : Real.sqrt 21 * Real.sqrt 21 = 21 := Real.mul_self_sqrt (by norm_num)
  have hcross : Real.sqrt 7 * Real.sqrt 21 = 7 * Real.sqrt 3 :=
    sqrt_seven_mul_sqrt_twentyOne
  rw [gateFloorDesign, dotProduct_rowDesign_atom]
  fin_cases leftSlot <;> fin_cases rightSlot <;>
    simp [gateFloorFrame, gateFloorPair, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [hseven, htwentyOne, hcross]

/-- The six leverages sit on the diagonal of the pairing table. -/
theorem gateFloorDesign_leverage (atomIndex : Fin 6) :
    leverageOf (gateFloorDesign.atom atomIndex) = gateFloorPair atomIndex atomIndex := by
  rw [leverageOf_eq_dotProduct, gateFloorDesign_pairing]

/-- **THE ISOLATED ATOM.**  Atom `5` has share one and is orthogonal to the other
five.  The other five then carry a RANK TWO chart, which is the family the landed
`Gtz.chartGtz_five_two` decides and the family the spiked rank-two program of the
tree works on. -/
theorem gateFloorDesign_atom_five_orthogonal (atomIndex : Fin 6) (hne : atomIndex ≠ 5) :
    gateFloorDesign.atom 5 ⬝ᵥ gateFloorDesign.atom atomIndex = 0 := by
  rw [gateFloorDesign_pairing]
  fin_cases atomIndex <;>
    first
      | exact absurd rfl hne
      | simp [gateFloorPair]

/-- The thirty-six pair minors of the gate-floor design, as a table. -/
noncomputable def gateFloorMinor : Fin 6 → Fin 6 → ℝ :=
  ![![-(41 / 7), 4 / 7, 4 / 7, 4 / 7, 4 / 7, 85 / 7],
    ![4 / 7, -(23 / 7), 4 / 7, 4 / 7, -(23 / 7), 40 / 7],
    ![4 / 7, 4 / 7, -(23 / 7), -(23 / 7), 4 / 7, 40 / 7],
    ![4 / 7, 4 / 7, -(23 / 7), -(23 / 7), 4 / 7, 40 / 7],
    ![4 / 7, -(23 / 7), 4 / 7, 4 / 7, -(23 / 7), 40 / 7],
    ![85 / 7, 40 / 7, 40 / 7, 40 / 7, 40 / 7, -11]]

/-- The pair-minor table is correct. -/
theorem gateFloorDesign_pairGapMinor (leftSlot rightSlot : Fin 6) :
    pairGapMinor (gateFloorDesign.atom leftSlot) (gateFloorDesign.atom rightSlot)
      = gateFloorMinor leftSlot rightSlot := by
  have hthree : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [pairGapMinor_eq_sub_sq, gateFloorDesign_leverage, gateFloorDesign_leverage,
    gateFloorDesign_pairing]
  fin_cases leftSlot <;> fin_cases rightSlot <;>
    simp [gateFloorPair, gateFloorMinor] <;> nlinarith [hthree]

/-! ## 3. The floor from above -/

/-- **THE PLANE PAIRS ARE CAPPED.**  Every pair of atoms off the isolated atom has
a pair minor at most `4 / 7`, which is `1 / 63` in chart units.  Eight such pairs
sit exactly at `4 / 7` and two sit at `-23 / 7`. -/
theorem gateFloorDesign_pairGapMinor_le_of_ne_five (leftSlot rightSlot : Fin 6)
    (hleft : leftSlot ≠ 5) (hright : rightSlot ≠ 5) :
    pairGapMinor (gateFloorDesign.atom leftSlot) (gateFloorDesign.atom rightSlot)
      ≤ 4 / 7 := by
  rw [gateFloorDesign_pairGapMinor]
  fin_cases leftSlot <;> fin_cases rightSlot <;>
    first
      | exact absurd rfl hleft
      | exact absurd rfl hright
      | norm_num [gateFloorMinor]

/-- **EVERY TRIPLE HAS A CAPPED PAIR.**  Only one atom of the gate-floor design is
the isolated one, so every triple of distinct atoms carries a pair of plane atoms,
and that pair has a minor at most `4 / 7`. -/
theorem gateFloorDesign_exists_pairGapMinor_le (x y z : Fin 6)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairGapMinor (gateFloorDesign.atom x) (gateFloorDesign.atom y) ≤ 4 / 7
      ∨ pairGapMinor (gateFloorDesign.atom x) (gateFloorDesign.atom z) ≤ 4 / 7
      ∨ pairGapMinor (gateFloorDesign.atom y) (gateFloorDesign.atom z) ≤ 4 / 7 := by
  by_cases hx : x = 5
  · subst hx
    exact Or.inr (Or.inr (gateFloorDesign_pairGapMinor_le_of_ne_five y z
      (fun hy => hxy hy.symm) (fun hz => hxz hz.symm)))
  · by_cases hy : y = 5
    · subst hy
      exact Or.inr (Or.inl (gateFloorDesign_pairGapMinor_le_of_ne_five x z
        hx (fun hz => hyz hz.symm)))
    · exact Or.inl (gateFloorDesign_pairGapMinor_le_of_ne_five x y hx hy)

/-- **THE MARGIN `1 / 63` IS ATTAINED.**  The triple `0, 1, 2` of the gate-floor
design passes the gate with margin exactly `1 / 63`: every leverage is at least
`23 / 21` and every pair minor is exactly `4 / 7`. -/
theorem gateFloorDesign_marginSignFreeTripleGate :
    MarginSignFreeTripleGate gateFloorDesign 0 1 2 (1 / 63) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [gateFloorDesign_leverage, gateFloorDesign_pairGapMinor] <;>
    norm_num [gateFloorPair, gateFloorMinor, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]

/-- **THE GATE-FLOOR DESIGN CAPS EVERY MARGIN AT `1 / 63`.**  No triple of this
design passes the gate with a margin above `1 / 63`. -/
theorem gateFloorDesign_not_marginSignFreeTripleGate_of_lt {margin : ℝ}
    (hmargin : 1 / 63 < margin) (x y z : Fin 6)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ MarginSignFreeTripleGate gateFloorDesign x y z margin := by
  rintro ⟨-, -, -, hpairXY, hpairXZ, hpairYZ⟩
  rcases gateFloorDesign_exists_pairGapMinor_le x y z hxy hxz hyz with
    hcap | hcap | hcap <;> linarith

/-- **THE FLOOR OF THE GATE IS AT MOST `1 / 63`.**  No constant above `1 / 63` is a
uniform margin for the gate-nonempty statement. -/
theorem not_gateNonemptyWithMarginSixThree_of_lt {margin : ℝ} (hmargin : 1 / 63 < margin) :
    ¬ GateNonemptyWithMarginSixThree margin := by
  intro hstatement
  obtain ⟨x, y, z, hxy, hxz, hyz, hgate⟩ :=
    hstatement gateFloorDesign gateFloorDesign_weight
  exact gateFloorDesign_not_marginSignFreeTripleGate_of_lt hmargin x y z hxy hxz hyz hgate

/-- **THE CONSTANT `1 / 63` IS REACHED.**  The gate-floor design, which caps every
larger margin, itself passes the gate at margin `1 / 63`.  So `1 / 63` is the exact
floor of this design and the exact ceiling of any uniform margin constant. -/
theorem gateNonemptyWithMarginSixThree_oneSixtyThird_attained :
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z
      ∧ MarginSignFreeTripleGate gateFloorDesign x y z (1 / 63) :=
  ⟨0, 1, 2, by decide, by decide, by decide, gateFloorDesign_marginSignFreeTripleGate⟩

/-- The gate itself holds at the gate-floor design, as the margin form at zero. -/
theorem gateFloorDesign_signFreeTripleGate :
    SignFreeTripleGate gateFloorDesign 0 1 2 :=
  (marginSignFreeTripleGate_zero_iff gateFloorDesign 0 1 2).mp
    (marginSignFreeTripleGate_mono gateFloorDesign 0 1 2 (by norm_num)
      gateFloorDesign_marginSignFreeTripleGate)

end Gtz
