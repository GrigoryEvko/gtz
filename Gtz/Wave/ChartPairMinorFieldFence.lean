/-
# The pair-minor family in the chart, and why no field-blind proof of it exists

`Gtz.PairMinorNonnegSixThree` is one of the two families that give the hinge and
the cell (`Gtz.gtzWeighted_six_three_of_pairMinorNonneg_of_coMinorNonneg`).  This
module does two things with it.

## Part 1, the chart entry

The tree already reads DOMINATION in the chart.  `Gtz.chartPointOfDesign` sends a
design to the pair `(P, t)` with `P = Gtz.projectionOfDesign` a rank-`k`
projection on the index space and `t` the weights, `Gtz.chartPointGap` is
`W = P - diag t`, and `Gtz.dominates_iff_chartDominates` says that a subset
dominates exactly when its principal submatrix of `W` is positive semidefinite.

The pair minor had no chart entry.  `Gtz.chartGap_pairMinor_eq` supplies it:

    W a a * W b b - (W a b) ^ 2 = t a * t b * pairGapMinor (g a) (g b)

with `W a a = t a * (leverageOf (g a) - 1)` and `W a b = √(t a) √(t b) ⟨g a, g b⟩`.
Since the two weights are positive, the two sides have the SAME SIGN, and
`Gtz.chartGapPairMinorNonnegSixThree_iff` reads the whole family as one sentence
about a projection and a probability vector:

  **at a primitive `(6,3)` tie every two-by-two principal minor of `P - diag t`
  is nonnegative.**

The three chart entries now line up by size.  A one-by-one principal minor of `W`
is nonnegative exactly when the atom is heavy, a three-by-three principal
submatrix is positive semidefinite exactly when the triple dominates, and the
two-by-two entry above is the open family.  So the target is the MIDDLE size, and
the cell asks for a positive semidefinite three-by-three principal submatrix of a
matrix whose one-by-one and two-by-two principal minors are already nonnegative.

SCOPE.  This is the chart DICTIONARY, not the chart ARSENAL.  `Gtz.SixThreeCrux`
carries `chartObjective < 0` and a tie has chart objective exactly zero, so no
stationarity instrument of the crux road becomes available here.  The entry is a
translation and it costs nothing.

## Part 2, the field status of the family

The chart sentence of Part 1 names no field.  The same words describe a Hermitian
projection and a probability vector, and the tree carries the complex vocabulary
for them (`Gtz.complexPairGapMinor`).  So the sentence invites a field-blind
proof.  This part forbids one.

`Gtz.ComplexPairMinorNonnegSixThree` is the word-for-word complex transport, with
the all-heavy clause added, which over `ℝ` is the free theorem
`Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree`.  It is FALSE:
`Gtz.not_complexPairMinorNonnegSixThree`.  The witness is
`Gtz.complexHingeSixDesign`, whose pair `{1,4}` has minor exactly `-1`
(`Gtz.complexHingeSix_minor_one_four`), at strictly positive weights, with no
parallel pair and every leverage at least `2`.

The tree already refuted the NONZERO half of the strict target over `ℂ`
(`Gtz.not_complexForallPairGapMinorNeZeroSixThree`, at the pair `{2,3}` where the
minor vanishes).  With this module BOTH halves of
`Gtz.PairMinorPositiveSixThree` are refuted over `ℂ`, and so is the weak family
that the volume-support lane aims at.

WHAT THIS CORRECTS.  The record said that the pair family SURVIVES at the complex
corner tie, which it does (`Gtz.cornerPairGapMinor_zero_one` and its two siblings
vanish and the other twelve minors are positive there), and it drew from that the
reading that the co-minor family carries the realness of the chain on its own.
That reading is wrong.  The two families are real-only SEPARATELY, at two
different witnesses: the co-minor family at `Gtz.cornerDesign`
(`Gtz.not_complexCoMinorNonnegSixThree`) and the pair family at
`Gtz.complexHingeSixDesign`.  `Gtz.not_complexPairMinorNonneg_and_not_complexCoMinorNonneg`
records the pair.

WHICH REAL INGREDIENT.  `Gtz.complexHingeSixDesign` is a COORDINATE SPLIT
(`Gtz.complexHingeSix_isCoordinateSplit`): five atoms in one plane and one spike.
Over `ℝ` the landed cap `Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie`
holds at most three atoms in one plane, so the cap alone forbids the real analogue
of this witness.

MEASURED, NOT LANDED.  A lane cannot stand on that cap.  The adversary of
`scratchpad/fakecrux/yb_adv3.jl` reaches complex `(6,3)` ties with a strictly
negative pair minor and with EVERY ONE OF THE TWENTY TRIPLES INDEPENDENT, so no
three of their atoms are coplanar at all.  Two witnesses from two seeds, each at
256 bits and each rechecked from its file alone by `yb_recheck.jl`:

| quantity | `logs/yb_witness256.txt` | `logs/yb_witness256_b.txt` |
|---|---|---|
| Parseval residual | `1.7e-77` | `1.7e-77` |
| chart objective | `-3.0e-78` | `4.6e-78` |
| the next block | `-2.0e-10` | `-1.3e-9` |
| tight block spectrum | `(0, 0.414, 0.737)` | `(0, 0.405, 0.845)` |
| least pair minor | `-1.4970` | `-2.3459` |
| least pair cross norm | `0.0866` | `0.0215` |
| least triple determinant | `0.0060` | `0.00066` |
| least leverage | `1.9751` | `1.4487` |
| least weight | `0.1089` | `0.0946` |

So the real ingredient that a proof of the pair family needs is STRICTLY STRONGER
than the coplanarity cap.  This is a MEASUREMENT, it is not mechanized, and
nothing in this module rests on it.
-/
import Gtz.Wave.CoMinorFences
import Gtz.Complex.ComplexWitnessDominators
import Gtz.Reduction.ChartRealization

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset
open scoped ComplexOrder

variable {m k : ℕ}

/-! ## Part 1 — the chart entry of the pair minor -/

/-- **THE DIAGONAL OF THE CHART GAP IS THE WEIGHTED HEAVINESS.**  The entry
`W c c` is the weight times the excess of the leverage over one, so it is positive
exactly at a heavy atom. -/
theorem chartGap_apply_diag (design : WeightedDesign m k) (atomLabel : Fin m) :
    chartPointGap (chartPointOfDesign design) atomLabel atomLabel
      = design.weight atomLabel * (leverageOf (design.atom atomLabel) - 1) := by
  have hroot : Real.sqrt (design.weight atomLabel) * Real.sqrt (design.weight atomLabel)
      = design.weight atomLabel :=
    Real.mul_self_sqrt (design.weight_pos atomLabel).le
  have hchart : (chartPointOfDesign design).chart = projectionOfDesign design := rfl
  have hweight : (chartPointOfDesign design).weight = design.weight := rfl
  simp only [chartPointGap, Matrix.sub_apply, hchart, hweight,
    Matrix.diagonal_apply_eq, projectionOfDesign_apply]
  rw [← leverageOf_eq_dotProduct, hroot]
  ring

/-- **THE OFF-DIAGONAL OF THE CHART GAP IS THE SCALED PAIRING.**  The diagonal
weight matrix contributes nothing off the diagonal. -/
theorem chartGap_apply_offDiag (design : WeightedDesign m k) {first second : Fin m}
    (hne : first ≠ second) :
    chartPointGap (chartPointOfDesign design) first second
      = Real.sqrt (design.weight first) * Real.sqrt (design.weight second)
        * (design.atom first ⬝ᵥ design.atom second) := by
  have hchart : (chartPointOfDesign design).chart = projectionOfDesign design := rfl
  have hweight : (chartPointOfDesign design).weight = design.weight := rfl
  simp only [chartPointGap, Matrix.sub_apply, hchart, hweight,
    Matrix.diagonal_apply_ne _ hne, projectionOfDesign_apply, sub_zero]

/-- **THE CHART ENTRY OF THE PAIR MINOR.**  The two-by-two principal minor of the
chart gap on a pair of distinct labels is the pair gap minor of the two atoms,
scaled by the product of the two weights. -/
theorem chartGap_pairMinor_eq (design : WeightedDesign m 3) {first second : Fin m}
    (hne : first ≠ second) :
    chartPointGap (chartPointOfDesign design) first first
          * chartPointGap (chartPointOfDesign design) second second
        - chartPointGap (chartPointOfDesign design) first second ^ 2
      = design.weight first * design.weight second
        * pairGapMinor (design.atom first) (design.atom second) := by
  have hsq : (Real.sqrt (design.weight first) * Real.sqrt (design.weight second)
        * (design.atom first ⬝ᵥ design.atom second)) ^ 2
      = design.weight first * design.weight second
        * (design.atom first ⬝ᵥ design.atom second) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (design.weight_pos first).le,
      Real.sq_sqrt (design.weight_pos second).le]
  rw [chartGap_apply_diag, chartGap_apply_diag, chartGap_apply_offDiag design hne, hsq,
    pairGapMinor]
  ring

/-- **THE TWO READINGS HAVE THE SAME SIGN.**  The scale is a product of two
positive weights. -/
theorem chartGap_pairMinor_nonneg_iff (design : WeightedDesign m 3) {first second : Fin m}
    (hne : first ≠ second) :
    0 ≤ chartPointGap (chartPointOfDesign design) first first
          * chartPointGap (chartPointOfDesign design) second second
        - chartPointGap (chartPointOfDesign design) first second ^ 2
      ↔ 0 ≤ pairGapMinor (design.atom first) (design.atom second) := by
  rw [chartGap_pairMinor_eq design hne]
  constructor
  · intro hle
    have hpos : 0 < design.weight first * design.weight second :=
      mul_pos (design.weight_pos first) (design.weight_pos second)
    exact nonneg_of_mul_nonneg_right hle hpos
  · intro hle
    have hpos : 0 < design.weight first * design.weight second :=
      mul_pos (design.weight_pos first) (design.weight_pos second)
    exact mul_nonneg hpos.le hle

/-- **THE PAIR FAMILY, IN THE CHART.**  Every two-by-two principal minor of the
chart gap of a primitive `(6,3)` tie is nonnegative.  The sentence names a
projection, a probability vector and a two-by-two minor, and nothing else. -/
def ChartGapPairMinorNonnegSixThree : Prop :=
  ∀ design : WeightedDesign 6 3, IsTie design → IsPrimitiveDesign design →
    ∀ first second : Fin 6, first ≠ second →
      0 ≤ chartPointGap (chartPointOfDesign design) first first
            * chartPointGap (chartPointOfDesign design) second second
          - chartPointGap (chartPointOfDesign design) first second ^ 2

/-- **THE CHART READING IS THE FAMILY.**  No content is added or lost by the
translation. -/
theorem chartGapPairMinorNonnegSixThree_iff :
    ChartGapPairMinorNonnegSixThree ↔ PairMinorNonnegSixThree := by
  constructor
  · intro hchart design htie hprimitive first second hne
    exact (chartGap_pairMinor_nonneg_iff design hne).mp
      (hchart design htie hprimitive first second hne)
  · intro hfamily design htie hprimitive first second hne
    exact (chartGap_pairMinor_nonneg_iff design hne).mpr
      (hfamily design htie hprimitive first second hne)

/-! ## Part 2 — the field fence -/

/-- **THE COMPLEX TRANSPORT OF THE PAIR FAMILY.**  At a primitive complex `(6,3)`
tie whose atoms are all heavy, every pair gap minor is nonnegative.  The
determinant of a Hermitian gap is real, so the real part carries the sign, exactly
as in `Gtz.ComplexCoMinorNonnegSixThree`.  The all-heavy clause is free over `ℝ`
by `Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree`, so adding it makes the
refutation below STRONGER.  FALSE — refer to
`Gtz.not_complexPairMinorNonnegSixThree`. -/
def ComplexPairMinorNonnegSixThree : Prop :=
  ∀ D : ComplexWeightedDesign 6 3, ComplexIsTie D → ¬ ComplexHasParallelPair D →
    (∀ atomLabel : Fin 6, (1 : ℂ) < complexLeverage D atomLabel) →
    ∀ first second : Fin 6, first ≠ second →
      0 ≤ (complexPairGapMinor D first second).re

/-- **THE PAIR FAMILY IS FALSE OVER `ℂ`, AT THE PAIR `{1,4}`.**

`Gtz.complexHingeSixDesign` is a complex `(6,3)` tie
(`Gtz.complexHingeSixDesign_isTie`) with no parallel pair
(`Gtz.not_complexHingeSixDesign_hasParallelPair`), with every leverage at least
two (`Gtz.complexHingeSix_allHeavy`) and with strictly positive rational weights.
Its pair `{1,4}` has minor exactly `-1` (`Gtz.complexHingeSix_minor_one_four`).

CONSEQUENCE.  A proof of `Gtz.PairMinorNonnegSixThree` must consume a real-only
ingredient.  Every step of it must fail over `ℂ`, because this design satisfies
every hypothesis and refutes the conclusion. -/
theorem not_complexPairMinorNonnegSixThree : ¬ ComplexPairMinorNonnegSixThree := by
  intro hlaw
  have hminor := hlaw complexHingeSixDesign complexHingeSixDesign_isTie
    not_complexHingeSixDesign_hasParallelPair complexHingeSix_allHeavy 1 4 (by decide)
  rw [complexHingeSix_minor_one_four] at hminor
  norm_num at hminor

/-- **THE COMPLEX TRANSPORT OF THE STRICT TARGET.**  The transport of
`Gtz.PairMinorPositiveSixThree`. -/
def ComplexPairMinorPositiveSixThree : Prop :=
  ∀ D : ComplexWeightedDesign 6 3, ComplexIsTie D → ¬ ComplexHasParallelPair D →
    (∀ atomLabel : Fin 6, (1 : ℂ) < complexLeverage D atomLabel) →
    ∀ first second : Fin 6, first ≠ second →
      0 < (complexPairGapMinor D first second).re

/-- **THE STRICT TARGET IS FALSE OVER `ℂ` TWICE OVER.**  The nonnegative half dies
at the pair `{1,4}` here, and the nonzero half dies at the pair `{2,3}` through
`Gtz.not_complexForallPairGapMinorNeZeroSixThree`. -/
theorem not_complexPairMinorPositiveSixThree : ¬ ComplexPairMinorPositiveSixThree := by
  intro hlaw
  exact not_complexPairMinorNonnegSixThree
    fun D htie hprimitive hheavy first second hne =>
      (hlaw D htie hprimitive hheavy first second hne).le

/-- **BOTH WEAK FAMILIES ARE REAL-ONLY, AT TWO DIFFERENT WITNESSES.**  The pair
family dies at `Gtz.complexHingeSixDesign` and the co-minor family dies at
`Gtz.cornerDesign`.  Neither family carries the realness of the chain on its own:
each one needs a real ingredient of its own. -/
theorem not_complexPairMinorNonneg_and_not_complexCoMinorNonneg :
    ¬ ComplexPairMinorNonnegSixThree ∧ ¬ ComplexCoMinorNonnegSixThree :=
  ⟨not_complexPairMinorNonnegSixThree, not_complexCoMinorNonnegSixThree⟩

/-- **THE COMPLEX SUPPORT LAW.**  The transport of `Gtz.SupportLawSixThree`: at a
primitive complex tie every independent triple dominates.  FALSE — refer to
`Gtz.not_complexSupportLawSixThree`. -/
def ComplexSupportLawSixThree : Prop :=
  ∀ D : ComplexWeightedDesign 6 3, ComplexIsTie D → ¬ ComplexHasParallelPair D →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      (Matrix.of ![D.atom x, D.atom y, D.atom z]).det ≠ 0 →
        ComplexDominates D ({x, y, z} : Finset (Fin 6))
/-- **THE SUPPORT LAW IS FALSE OVER `ℂ`.**  At `Gtz.cornerDesign` the outside
triple is independent and its gap determinant is `-49/16`, so it does not
dominate: a positive semidefinite matrix has a nonnegative determinant. -/
theorem not_complexSupportLawSixThree : ¬ ComplexSupportLawSixThree := by
  intro hlaw
  have hdom := hlaw cornerDesign complexCornerTie_isTie
    not_complexCornerTie_hasParallelPair 3 4 5 (by decide) (by decide) (by decide)
    (by rw [cornerDesign_atom]; exact cornerOutside_bracket_ne_zero)
  have hnonneg : (0 : ℂ) ≤ ((∑ c ∈ ({3, 4, 5} : Finset (Fin 6)),
      complexAtom (cornerDesign.atom c)) - 1).det := hdom.det_nonneg
  have hre := (Complex.le_def.mp hnonneg).1
  simp only [Complex.zero_re, cornerDesign_atom] at hre
  rw [cornerOutside_gap_det] at hre
  norm_num at hre

end Gtz
