/-
# A primitive all-heavy COMPLEX `(6,3)` tie that carries a CORNER dominator

Two lanes of the campaign record, in prose, that such an object exists.
`Skeleton/Obligations.lean` says that a corner emptiness proof must use realness.
`Gtz/Complex/ComplexWitnessDominators.lean` says that the campaign measured a
primitive all-heavy complex tie with a corner dominator.  Neither record carries the
object.  This module builds it.

## The design

`Gtz.cornerDesign` has six atoms in `ℂ³`.  Write `ω` for `Gtz.omegaRoot`, a
primitive cube root of unity.  The INSIDE triple is

    g_k = (1/√3, ω^k/√3, √2 ω^(2k)),              weight 1/7,    k = 0, 1, 2

and the OUTSIDE triple is

    g_(3+j) = (√6/2, (√6/2) ω^j, (i/2) ω^(2j)),   weight 4/21,   j = 0, 1, 2.

Every entry lives in the field `ℚ(i, √2, √3)`, which contains `ω`.  The whole census
is exact.  No step of it is numerical.

## The certificate

* **Parseval.**  `Gtz.cornerParseval` is an exact matrix identity.  The six weights
  are `1/7` and `4/21`.  They are strictly positive and they sum to one.
* **All-heavy.**  `Gtz.complexCornerTie_allHeavy`.  Each inside leverage is `8/3`.
  Each outside leverage is `13/4`.
* **Primitive.**  `Gtz.not_complexCornerTie_hasParallelPair`.  The fifteen overlaps
  are `25/9`, `25/16`, `5/2` and `1`.  The three products of leverages are `64/9`,
  `169/16` and `26/3`.  No pair makes Cauchy-Schwarz an equality.
* **Corner.**  `Gtz.complexCornerTie_hasCornerDominator`.  The unweighted atom sum
  of `{0,1,2}` is `diag (1, 1, 6)`, so the gap is `5 * u u*` with `u` the third
  coordinate axis.  `Gtz.cornerPairGapMinor_zero_one` and its two companions put
  each inside pair gap minor at exactly zero.
* **Tie.**  `Gtz.complexCornerTie_isTie`.  No triple has a positive definite gap.
  Each of the twenty gaps reads at most zero at an explicit probe vector.
* **Census.**  `Gtz.complexCornerTie_dominates_iff`.  Exactly FOUR triples dominate:
  the corner `{0,1,2}`, and `{0,1,5}`, `{0,2,4}`, `{1,2,3}`.  The other sixteen read
  strictly below zero at their probe vector.

Two probe readings are not rational: `17/6 - (3/2)√2 - (1/3)√6` and `16/3 - (7/3)√6`.
`Gtz.cornerValueA_neg` and `Gtz.cornerValueB_neg` put each below zero from
`√2 ≥ 1.414` and `√2 √3 ≥ 2.449`.

## What this fences

`Gtz/Wave/CornerVacuity.lean` reduces the corner stratum to one hypothesis,
`Gtz.CornerSparseTripleStrictSixThree`.  That hypothesis asks that every primitive
all-heavy real `(6,3)` design with a corner carry a STRICTLY dominating triple that
meets the corner in at most one label.  Its complex transport is
`Gtz.ComplexCornerSparseTripleStrictSixThree`, and
`Gtz.not_complexCornerSparseTripleStrictSixThree` refutes it with this design.  That
clause is the step where a real corner-vacuity proof must stop.

`Gtz.not_complexCornerStratumClosedSixThree` says the same at the level of the
stratum.  Corner emptiness for primitive all-heavy ties is FALSE over `ℂ`.  A corner
emptiness proof every ingredient of which survives the passage to `ℂ` cannot exist.

## A theorem that the corner lane records as a measurement

`Gtz/Wave/CornerVacuity.lean` states, as MEASURED, that the corner obstruction lives
in the ten triples that meet the corner in at most one label.
`Gtz.complexCorner_two_inside_not_posDef` proves the complex half of that sentence.
At a corner, take a triple that keeps two corner labels.  Its gap is
`scale * axis axis* + outside outside* - dropped dropped*`.  A probe vector that is
orthogonal to the axis and to the outside atom reads `-|<dropped, probe>|²` on it.
That reading is not above zero, so the triple does not dominate strictly.

The same three lines are correct over `ℝ`.  The proof uses no tie, no primitivity,
no all-heavy hypothesis and no size.

## The scope

Every theorem here is about ONE design.  A fence needs one object, and one object is
not a classification.  This module does NOT say that every complex `(6,3)` tie
carries a corner.  It does NOT say that the corner stratum over `ℂ` is large.  The
record says that the stratum is thin, and an unconstrained search does not find it.
The design here comes from an exact chart, not from a search.

The module also proves no complex analogue of a real theorem.  It refutes a
FIELD-BLIND route, which is a weaker statement.  A real corner-vacuity proof stays
open.  The result only tells the corner lane which step of such a proof has to stop
over `ℂ`.

## How the object was found

A corner sets the inside Gram to `I + lam n n*` with `n` a unit vector.  Take the
inside atoms as the columns of `(I + lam u u*)^(1/2) V` with `V` unitary.  Put
`M = I - Σ tau_i a_i a_i*`.  Every decomposition of `M` into three positive rank-one
terms gives the outside atoms.  Parseval, the unit weight sum and the corner then
hold identically, and only inequalities stay free.  This chart is the complex
analogue of section 3 of `Gtz/Wave/CornerVacuity.lean`.

The design here is the `ℤ/3`-symmetric point of that chart, with `lam = 5`, inside
weight `1/7` and the outside phase `i`.  The phase carries the whole object.

[MEASURED three times, by three independent methods.  A `Complex{BigFloat}` run at
256 bits in Julia gives a Parseval residual of `1.7e-77`.  A `sympy` run over
explicit radicals and a hand-coded exact arithmetic over
`ℚ[√2,√3,i]/(√2²-2, √3²-3, i²+1)` give the same twenty determinants and the same
twenty probe readings, EXACTLY.  The 256-bit run reported the triple `{0,2,4}` as
positive definite from a determinant of `+1e-77`.  The two exact runs put that
determinant at exactly zero, and the Lean census agrees.  Do not decide domination
from a floating determinant.

A 256-bit grid over the same symmetric family with both outside phases at zero stays
above zero.  Its best value is `+2.4e-3`, at `tau = 1/1200` and `lam = 1198.5`.  That
grid is a measurement and not a proof, but it shows that the phase is the ingredient
that makes the object.]
-/
import Gtz.Wave.KOneComplexFeasibility
import Gtz.Complex.PerRankConstantLedger

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Complex
open scoped ComplexOrder

/-! ## 1. The surd amplitudes and the reduction finisher -/

/-- `√3`, as a complex number. -/
noncomputable def rootThreeAmp : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

/-- `√5`, as a complex number.  It carries the corner scale. -/
noncomputable def rootFiveAmp : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)

theorem rootThreeAmp_conj : (starRingEnd ℂ) rootThreeAmp = rootThreeAmp :=
  Complex.conj_ofReal _

theorem rootFiveAmp_conj : (starRingEnd ℂ) rootFiveAmp = rootFiveAmp :=
  Complex.conj_ofReal _

theorem rootThreeAmp_sq : rootThreeAmp * rootThreeAmp = 3 := by
  rw [rootThreeAmp, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem rootFiveAmp_sq : rootFiveAmp * rootFiveAmp = 5 := by
  rw [rootFiveAmp, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  norm_num

/-- `√42`, and `√462`: the two lengths of the rank-two dominators. -/
noncomputable def rootFortyTwoAmp : ℂ := ((Real.sqrt 42 : ℝ) : ℂ)
noncomputable def rootFourSixTwoAmp : ℂ := ((Real.sqrt 462 : ℝ) : ℂ)

theorem rootFortyTwoAmp_conj : (starRingEnd ℂ) rootFortyTwoAmp = rootFortyTwoAmp :=
  Complex.conj_ofReal _
theorem rootFourSixTwoAmp_conj : (starRingEnd ℂ) rootFourSixTwoAmp = rootFourSixTwoAmp :=
  Complex.conj_ofReal _

theorem rootFortyTwoAmp_sq : rootFortyTwoAmp * rootFortyTwoAmp = 42 := by
  rw [rootFortyTwoAmp, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 42)]
  norm_num

theorem rootFourSixTwoAmp_sq : rootFourSixTwoAmp * rootFourSixTwoAmp = 462 := by
  rw [rootFourSixTwoAmp, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 462)]
  norm_num

theorem rootFortyTwoAmp_pow_two : rootFortyTwoAmp ^ 2 = 42 := by
  rw [pow_two]; exact rootFortyTwoAmp_sq
theorem rootFourSixTwoAmp_pow_two : rootFourSixTwoAmp ^ 2 = 462 := by
  rw [pow_two]; exact rootFourSixTwoAmp_sq

theorem rootThreeAmp_pow_two : rootThreeAmp ^ 2 = 3 := by rw [pow_two]; exact rootThreeAmp_sq
theorem rootFiveAmp_pow_two : rootFiveAmp ^ 2 = 5 := by rw [pow_two]; exact rootFiveAmp_sq
theorem rootTwoAmp_pow_two : rootTwoAmp ^ 2 = 2 := by rw [pow_two]; exact rootTwoAmp_sq



theorem rootTwoAmp_pow_add_two (exponent : ℕ) :
    rootTwoAmp ^ (exponent + 2) = 2 * rootTwoAmp ^ exponent := by
  rw [pow_add, mul_comm]
  congr 1
  rw [pow_two]
  exact rootTwoAmp_sq

theorem rootTwoAmp_pow_three : rootTwoAmp ^ 3 = 2 * rootTwoAmp ^ 1 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_four : rootTwoAmp ^ 4 = 2 * rootTwoAmp ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_five : rootTwoAmp ^ 5 = 2 * rootTwoAmp ^ 3 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_six : rootTwoAmp ^ 6 = 2 * rootTwoAmp ^ 4 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_seven : rootTwoAmp ^ 7 = 2 * rootTwoAmp ^ 5 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_eight : rootTwoAmp ^ 8 = 2 * rootTwoAmp ^ 6 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_nine : rootTwoAmp ^ 9 = 2 * rootTwoAmp ^ 7 := by
  rw [show (9 : ℕ) = 7 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_ten : rootTwoAmp ^ 10 = 2 * rootTwoAmp ^ 8 := by
  rw [show (10 : ℕ) = 8 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_eleven : rootTwoAmp ^ 11 = 2 * rootTwoAmp ^ 9 := by
  rw [show (11 : ℕ) = 9 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_twelve : rootTwoAmp ^ 12 = 2 * rootTwoAmp ^ 10 := by
  rw [show (12 : ℕ) = 10 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_thirteen : rootTwoAmp ^ 13 = 2 * rootTwoAmp ^ 11 := by
  rw [show (13 : ℕ) = 11 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_fourteen : rootTwoAmp ^ 14 = 2 * rootTwoAmp ^ 12 := by
  rw [show (14 : ℕ) = 12 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_fifteen : rootTwoAmp ^ 15 = 2 * rootTwoAmp ^ 13 := by
  rw [show (15 : ℕ) = 13 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_sixteen : rootTwoAmp ^ 16 = 2 * rootTwoAmp ^ 14 := by
  rw [show (16 : ℕ) = 14 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_seventeen : rootTwoAmp ^ 17 = 2 * rootTwoAmp ^ 15 := by
  rw [show (17 : ℕ) = 15 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_eighteen : rootTwoAmp ^ 18 = 2 * rootTwoAmp ^ 16 := by
  rw [show (18 : ℕ) = 16 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_nineteen : rootTwoAmp ^ 19 = 2 * rootTwoAmp ^ 17 := by
  rw [show (19 : ℕ) = 17 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootTwoAmp_pow_twenty : rootTwoAmp ^ 20 = 2 * rootTwoAmp ^ 18 := by
  rw [show (20 : ℕ) = 18 + 2 from rfl, rootTwoAmp_pow_add_two]

theorem rootThreeAmp_pow_add_two (exponent : ℕ) :
    rootThreeAmp ^ (exponent + 2) = 3 * rootThreeAmp ^ exponent := by
  rw [pow_add, mul_comm]
  congr 1
  rw [pow_two]
  exact rootThreeAmp_sq

theorem rootThreeAmp_pow_three : rootThreeAmp ^ 3 = 3 * rootThreeAmp ^ 1 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_four : rootThreeAmp ^ 4 = 3 * rootThreeAmp ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_five : rootThreeAmp ^ 5 = 3 * rootThreeAmp ^ 3 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_six : rootThreeAmp ^ 6 = 3 * rootThreeAmp ^ 4 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_seven : rootThreeAmp ^ 7 = 3 * rootThreeAmp ^ 5 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_eight : rootThreeAmp ^ 8 = 3 * rootThreeAmp ^ 6 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_nine : rootThreeAmp ^ 9 = 3 * rootThreeAmp ^ 7 := by
  rw [show (9 : ℕ) = 7 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_ten : rootThreeAmp ^ 10 = 3 * rootThreeAmp ^ 8 := by
  rw [show (10 : ℕ) = 8 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_eleven : rootThreeAmp ^ 11 = 3 * rootThreeAmp ^ 9 := by
  rw [show (11 : ℕ) = 9 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_twelve : rootThreeAmp ^ 12 = 3 * rootThreeAmp ^ 10 := by
  rw [show (12 : ℕ) = 10 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_thirteen : rootThreeAmp ^ 13 = 3 * rootThreeAmp ^ 11 := by
  rw [show (13 : ℕ) = 11 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_fourteen : rootThreeAmp ^ 14 = 3 * rootThreeAmp ^ 12 := by
  rw [show (14 : ℕ) = 12 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_fifteen : rootThreeAmp ^ 15 = 3 * rootThreeAmp ^ 13 := by
  rw [show (15 : ℕ) = 13 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_sixteen : rootThreeAmp ^ 16 = 3 * rootThreeAmp ^ 14 := by
  rw [show (16 : ℕ) = 14 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_seventeen : rootThreeAmp ^ 17 = 3 * rootThreeAmp ^ 15 := by
  rw [show (17 : ℕ) = 15 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_eighteen : rootThreeAmp ^ 18 = 3 * rootThreeAmp ^ 16 := by
  rw [show (18 : ℕ) = 16 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_nineteen : rootThreeAmp ^ 19 = 3 * rootThreeAmp ^ 17 := by
  rw [show (19 : ℕ) = 17 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem rootThreeAmp_pow_twenty : rootThreeAmp ^ 20 = 3 * rootThreeAmp ^ 18 := by
  rw [show (20 : ℕ) = 18 + 2 from rfl, rootThreeAmp_pow_add_two]

theorem complexI_pow_add_two (exponent : ℕ) :
    Complex.I ^ (exponent + 2) = -Complex.I ^ exponent := by
  rw [pow_add, Complex.I_sq]
  ring

theorem complexI_pow_three : Complex.I ^ 3 = -Complex.I ^ 1 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_four : Complex.I ^ 4 = -Complex.I ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_five : Complex.I ^ 5 = -Complex.I ^ 3 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_six : Complex.I ^ 6 = -Complex.I ^ 4 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_seven : Complex.I ^ 7 = -Complex.I ^ 5 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_eight : Complex.I ^ 8 = -Complex.I ^ 6 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_nine : Complex.I ^ 9 = -Complex.I ^ 7 := by
  rw [show (9 : ℕ) = 7 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_ten : Complex.I ^ 10 = -Complex.I ^ 8 := by
  rw [show (10 : ℕ) = 8 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_eleven : Complex.I ^ 11 = -Complex.I ^ 9 := by
  rw [show (11 : ℕ) = 9 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_twelve : Complex.I ^ 12 = -Complex.I ^ 10 := by
  rw [show (12 : ℕ) = 10 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_thirteen : Complex.I ^ 13 = -Complex.I ^ 11 := by
  rw [show (13 : ℕ) = 11 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_fourteen : Complex.I ^ 14 = -Complex.I ^ 12 := by
  rw [show (14 : ℕ) = 12 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_fifteen : Complex.I ^ 15 = -Complex.I ^ 13 := by
  rw [show (15 : ℕ) = 13 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_sixteen : Complex.I ^ 16 = -Complex.I ^ 14 := by
  rw [show (16 : ℕ) = 14 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_seventeen : Complex.I ^ 17 = -Complex.I ^ 15 := by
  rw [show (17 : ℕ) = 15 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_eighteen : Complex.I ^ 18 = -Complex.I ^ 16 := by
  rw [show (18 : ℕ) = 16 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_nineteen : Complex.I ^ 19 = -Complex.I ^ 17 := by
  rw [show (19 : ℕ) = 17 + 2 from rfl, complexI_pow_add_two]

theorem complexI_pow_twenty : Complex.I ^ 20 = -Complex.I ^ 18 := by
  rw [show (20 : ℕ) = 18 + 2 from rfl, complexI_pow_add_two]

/-- **THE VALUE OF `omegaRoot`.**  The relations `omegaRoot ^ 3 = 1` and
`1 + omegaRoot + omegaRoot ^ 2 = 0` do NOT pin the root: they hold for the complex
conjugate as well.  The design mixes `omegaRoot` with `I`, so the census needs the
value itself. -/
theorem omegaRoot_eq : omegaRoot = -(1 / 2) + Complex.I * rootThreeAmp / 2 := by
  apply Complex.ext <;>
    simp [omegaRoot, rootThreeAmp, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem omegaRoot_sq_eq : omegaRoot ^ 2 = -1 - omegaRoot := by
  linear_combination omegaRoot_sum

/-- One reduction round: kill the surd squares, the powers of `omegaRoot` past the
second, and the powers of `I`.  Then eliminate `omegaRoot ^ 2` by the quadratic
relation, so that what is left is linear in `omegaRoot`. -/
local macro "corner_reduce" : tactic =>
  `(tactic| (try simp only [rootThreeAmp_pow_two, rootTwoAmp_pow_two, rootFiveAmp_pow_two, rootTwoAmp_pow_three, rootTwoAmp_pow_four, rootTwoAmp_pow_five, rootTwoAmp_pow_six, rootTwoAmp_pow_seven, rootTwoAmp_pow_eight, rootTwoAmp_pow_nine, rootTwoAmp_pow_ten, rootTwoAmp_pow_eleven, rootTwoAmp_pow_twelve, rootTwoAmp_pow_thirteen, rootTwoAmp_pow_fourteen, rootTwoAmp_pow_fifteen, rootTwoAmp_pow_sixteen, rootTwoAmp_pow_seventeen, rootTwoAmp_pow_eighteen, rootTwoAmp_pow_nineteen, rootTwoAmp_pow_twenty, rootThreeAmp_pow_three, rootThreeAmp_pow_four, rootThreeAmp_pow_five, rootThreeAmp_pow_six, rootThreeAmp_pow_seven, rootThreeAmp_pow_eight, rootThreeAmp_pow_nine, rootThreeAmp_pow_ten, rootThreeAmp_pow_eleven, rootThreeAmp_pow_twelve, rootThreeAmp_pow_thirteen, rootThreeAmp_pow_fourteen, rootThreeAmp_pow_fifteen, rootThreeAmp_pow_sixteen, rootThreeAmp_pow_seventeen, rootThreeAmp_pow_eighteen, rootThreeAmp_pow_nineteen, rootThreeAmp_pow_twenty, Complex.I_sq, complexI_pow_three, complexI_pow_four, complexI_pow_five, complexI_pow_six, complexI_pow_seven, complexI_pow_eight, complexI_pow_nine, complexI_pow_ten, complexI_pow_eleven, complexI_pow_twelve, complexI_pow_thirteen, complexI_pow_fourteen, complexI_pow_fifteen, complexI_pow_sixteen, complexI_pow_seventeen, complexI_pow_eighteen, complexI_pow_nineteen, complexI_pow_twenty, rootFortyTwoAmp_pow_two, rootFourSixTwoAmp_pow_two, Matrix.head_fin_const]))

/-- Three reduction rounds close every scalar identity of this module.  The ring
`ℚ(ω, √2, √3, √5, i)` needs no more, because each round strictly lowers the degree
in `omegaRoot`. -/
local macro "corner_finish" : tactic =>
  `(tactic| (try simp only [omegaRoot_eq]; try ring_nf; try corner_reduce; try ring_nf;
             try corner_reduce; try ring_nf; try corner_reduce; try ring_nf))

/-! ## 2. The design -/

/-- The six atoms.  Labels `0,1,2` are the INSIDE triple, whose unweighted atom sum
is the corner `diag (1, 1, 6)`.  Labels `3,4,5` are the OUTSIDE triple. -/
noncomputable def cornerAtom : Fin 6 → (Fin 3 → ℂ)
  | 0 => ![rootThreeAmp / 3, rootThreeAmp / 3, rootTwoAmp]
  | 1 => ![rootThreeAmp / 3, rootThreeAmp / 3 * omegaRoot, rootTwoAmp * omegaRoot ^ 2]
  | 2 => ![rootThreeAmp / 3, rootThreeAmp / 3 * omegaRoot ^ 2, rootTwoAmp * omegaRoot]
  | 3 => ![rootTwoAmp * rootThreeAmp / 2, rootTwoAmp * rootThreeAmp / 2, Complex.I / 2]
  | 4 => ![rootTwoAmp * rootThreeAmp / 2, rootTwoAmp * rootThreeAmp / 2 * omegaRoot,
            Complex.I / 2 * omegaRoot ^ 2]
  | 5 => ![rootTwoAmp * rootThreeAmp / 2, rootTwoAmp * rootThreeAmp / 2 * omegaRoot ^ 2,
            Complex.I / 2 * omegaRoot]

theorem cornerAtom_zero : cornerAtom 0 = ![rootThreeAmp / 3, rootThreeAmp / 3, rootTwoAmp] := rfl
theorem cornerAtom_one : cornerAtom 1
    = ![rootThreeAmp / 3, rootThreeAmp / 3 * omegaRoot, rootTwoAmp * omegaRoot ^ 2] := rfl
theorem cornerAtom_two : cornerAtom 2
    = ![rootThreeAmp / 3, rootThreeAmp / 3 * omegaRoot ^ 2, rootTwoAmp * omegaRoot] := rfl
theorem cornerAtom_three : cornerAtom 3
    = ![rootTwoAmp * rootThreeAmp / 2, rootTwoAmp * rootThreeAmp / 2, Complex.I / 2] := rfl
theorem cornerAtom_four : cornerAtom 4
    = ![rootTwoAmp * rootThreeAmp / 2, rootTwoAmp * rootThreeAmp / 2 * omegaRoot,
        Complex.I / 2 * omegaRoot ^ 2] := rfl
theorem cornerAtom_five : cornerAtom 5
    = ![rootTwoAmp * rootThreeAmp / 2, rootTwoAmp * rootThreeAmp / 2 * omegaRoot ^ 2,
        Complex.I / 2 * omegaRoot] := rfl

/-- The weights: `1/7` on each inside atom and `4/21` on each outside atom. -/
noncomputable def cornerTieWeight : Fin 6 → ℝ :=
  ![1 / 7, 1 / 7, 1 / 7, 4 / 21, 4 / 21, 4 / 21]

theorem cornerTieWeight_pos (atomLabel : Fin 6) : 0 < cornerTieWeight atomLabel := by
  fin_cases atomLabel <;> norm_num [cornerTieWeight]

theorem cornerTieWeight_zero : cornerTieWeight 0 = 1 / 7 := rfl
theorem cornerTieWeight_one : cornerTieWeight 1 = 1 / 7 := rfl
theorem cornerTieWeight_two : cornerTieWeight 2 = 1 / 7 := rfl
theorem cornerTieWeight_three : cornerTieWeight 3 = 4 / 21 := rfl
theorem cornerTieWeight_four : cornerTieWeight 4 = 4 / 21 := rfl
theorem cornerTieWeight_five : cornerTieWeight 5 = 4 / 21 := rfl

theorem cornerTieWeight_sum_one : ∑ atomLabel, cornerTieWeight atomLabel = 1 := by
  rw [Fin.sum_univ_six, cornerTieWeight_zero, cornerTieWeight_one, cornerTieWeight_two,
    cornerTieWeight_three, cornerTieWeight_four, cornerTieWeight_five]
  norm_num

/-- **Parseval, exactly.**  The inside triple contributes `diag (1, 1, 6) / 7` and
the outside triple contributes `(4/21) * diag (9/2, 9/2, 3/4)`. -/
theorem cornerParseval :
    ∑ atomLabel, ((cornerTieWeight atomLabel : ℂ)) • complexAtom (cornerAtom atomLabel) = 1 := by
  rw [Fin.sum_univ_six, Matrix.one_fin_three]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp only [cornerTieWeight_zero, cornerTieWeight_one, cornerTieWeight_two, cornerTieWeight_three,
      cornerTieWeight_four, cornerTieWeight_five, cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
      cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.star_apply, RCLike.star_def, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply, Matrix.empty_val',
      Matrix.head_fin_const, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      map_mul, map_div₀, map_ofNat, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
      rootTwoAmp_conj, rootThreeAmp_conj] <;>
    corner_finish <;>
    linear_combination (0 : ℂ) * omegaRoot_sum

/-- **THE COMPLEX CORNER DESIGN.** -/
noncomputable def cornerDesign : ComplexWeightedDesign 6 3 where
  atom := cornerAtom
  weight := cornerTieWeight
  weight_pos := cornerTieWeight_pos
  weight_sum_one := cornerTieWeight_sum_one
  isParseval := cornerParseval

@[simp] theorem cornerDesign_atom : cornerDesign.atom = cornerAtom := rfl

/-! ## 3. The quadratic form of a triple gap -/

/-- The quadratic form of the gap of a triple, read at a probe vector. -/
noncomputable def gapForm (leftAtom midAtom rightAtom probe : Fin 3 → ℂ) : ℂ :=
  star probe ⬝ᵥ ((complexAtom leftAtom + (complexAtom midAtom + complexAtom rightAtom) - 1)
    *ᵥ probe)

/-- **ONE NONPOSITIVE READING REFUTES STRICT DOMINATION.**  A positive definite
matrix is strictly positive at every nonzero vector. -/
theorem not_posDef_of_gapForm_nonpos {leftAtom midAtom rightAtom probe : Fin 3 → ℂ}
    (hprobe : probe ≠ 0) (hle : gapForm leftAtom midAtom rightAtom probe ≤ 0) :
    ¬ (complexAtom leftAtom + (complexAtom midAtom + complexAtom rightAtom) - 1).PosDef := by
  intro hposDef
  exact absurd (lt_of_lt_of_le (hposDef.dotProduct_mulVec_pos hprobe) hle) (lt_irrefl 0)

theorem cornerProbe_ne_zero {probe : Fin 3 → ℂ} (index : Fin 3) (hentry : probe index ≠ 0) :
    probe ≠ 0 := fun hzero => hentry (by rw [hzero]; rfl)

/-! ### The two surd bounds -/

theorem rootTwo_lower : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by
  rw [show (1414 : ℝ) / 1000 = Real.sqrt (((1414 : ℝ) / 1000) ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem rootThree_lower : (1732 : ℝ) / 1000 ≤ Real.sqrt 3 := by
  rw [show (1732 : ℝ) / 1000 = Real.sqrt (((1732 : ℝ) / 1000) ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem rootSix_lower : (2449 : ℝ) / 1000 ≤ Real.sqrt 2 * Real.sqrt 3 := by
  nlinarith [rootTwo_lower, rootThree_lower, Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]

theorem ofReal_nonpos_of_le {value : ℝ} (hvalue : value ≤ 0) : ((value : ℝ) : ℂ) ≤ 0 := by
  rw [Complex.le_def]
  constructor
  · simpa using hvalue
  · simp

/-- `17/6 - (3/2)√2 - (1/3)√6 < 0`, the reading of the six triples that hold one
inside atom and split the outside pair. -/
theorem cornerValueA_nonpos :
    (17 : ℂ) / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp) ≤ 0 := by
  have hreal : (17 : ℝ) / 6 - 3 / 2 * Real.sqrt 2 - 1 / 3 * (Real.sqrt 2 * Real.sqrt 3) ≤ 0 := by
    nlinarith [rootTwo_lower, rootSix_lower]
  have hcast : (17 : ℂ) / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp)
      = (((17 : ℝ) / 6 - 3 / 2 * Real.sqrt 2 - 1 / 3 * (Real.sqrt 2 * Real.sqrt 3) : ℝ) : ℂ) := by
    rw [rootTwoAmp, rootThreeAmp]
    push_cast
    ring
  rw [hcast]
  exact ofReal_nonpos_of_le hreal

/-- `16/3 - (7/3)√6 < 0`, the reading of the three triples that hold one inside atom
and the outside pair adjacent to it. -/
theorem cornerValueB_nonpos :
    (16 : ℂ) / 3 - 7 / 3 * (rootTwoAmp * rootThreeAmp) ≤ 0 := by
  have hreal : (16 : ℝ) / 3 - 7 / 3 * (Real.sqrt 2 * Real.sqrt 3) ≤ 0 := by
    nlinarith [rootSix_lower]
  have hcast : (16 : ℂ) / 3 - 7 / 3 * (rootTwoAmp * rootThreeAmp)
      = (((16 : ℝ) / 3 - 7 / 3 * (Real.sqrt 2 * Real.sqrt 3) : ℝ) : ℂ) := by
    rw [rootTwoAmp, rootThreeAmp]
    push_cast
    ring
  rw [hcast]
  exact ofReal_nonpos_of_le hreal

/-! ## 4. The Gram data -/

theorem cornerLeverage_zero : complexLeverage cornerDesign 0 = 8 / 3 := by
  show star (cornerAtom 0) ⬝ᵥ cornerAtom 0 = 8 / 3
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerLeverage_one : complexLeverage cornerDesign 1 = 8 / 3 := by
  show star (cornerAtom 1) ⬝ᵥ cornerAtom 1 = 8 / 3
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerLeverage_two : complexLeverage cornerDesign 2 = 8 / 3 := by
  show star (cornerAtom 2) ⬝ᵥ cornerAtom 2 = 8 / 3
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerLeverage_three : complexLeverage cornerDesign 3 = 13 / 4 := by
  show star (cornerAtom 3) ⬝ᵥ cornerAtom 3 = 13 / 4
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerLeverage_four : complexLeverage cornerDesign 4 = 13 / 4 := by
  show star (cornerAtom 4) ⬝ᵥ cornerAtom 4 = 13 / 4
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerLeverage_five : complexLeverage cornerDesign 5 = 13 / 4 := by
  show star (cornerAtom 5) ⬝ᵥ cornerAtom 5 = 13 / 4
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

/-- **THE DESIGN IS ALL-HEAVY.**  Every leverage is `8/3` or `13/4`. -/
theorem complexCornerTie_allHeavy (atomLabel : Fin 6) :
    (1 : ℂ) < complexLeverage cornerDesign atomLabel := by
  fin_cases atomLabel
  · rw [show ((⟨0, by omega⟩ : Fin 6)) = 0 from rfl, cornerLeverage_zero]
    norm_num [Complex.lt_def]
  · rw [show ((⟨1, by omega⟩ : Fin 6)) = 1 from rfl, cornerLeverage_one]
    norm_num [Complex.lt_def]
  · rw [show ((⟨2, by omega⟩ : Fin 6)) = 2 from rfl, cornerLeverage_two]
    norm_num [Complex.lt_def]
  · rw [show ((⟨3, by omega⟩ : Fin 6)) = 3 from rfl, cornerLeverage_three]
    norm_num [Complex.lt_def]
  · rw [show ((⟨4, by omega⟩ : Fin 6)) = 4 from rfl, cornerLeverage_four]
    norm_num [Complex.lt_def]
  · rw [show ((⟨5, by omega⟩ : Fin 6)) = 5 from rfl, cornerLeverage_five]
    norm_num [Complex.lt_def]

theorem cornerOverlap_zero_one : complexOverlap cornerDesign 0 1 = 25 / 9 := by
  show (star (cornerAtom 0) ⬝ᵥ cornerAtom 1) * (star (cornerAtom 1) ⬝ᵥ cornerAtom 0) = 25 / 9
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_zero_two : complexOverlap cornerDesign 0 2 = 25 / 9 := by
  show (star (cornerAtom 0) ⬝ᵥ cornerAtom 2) * (star (cornerAtom 2) ⬝ᵥ cornerAtom 0) = 25 / 9
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_zero_three : complexOverlap cornerDesign 0 3 = 5 / 2 := by
  show (star (cornerAtom 0) ⬝ᵥ cornerAtom 3) * (star (cornerAtom 3) ⬝ᵥ cornerAtom 0) = 5 / 2
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_zero_four : complexOverlap cornerDesign 0 4 = 1 := by
  show (star (cornerAtom 0) ⬝ᵥ cornerAtom 4) * (star (cornerAtom 4) ⬝ᵥ cornerAtom 0) = 1
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_zero_five : complexOverlap cornerDesign 0 5 = 1 := by
  show (star (cornerAtom 0) ⬝ᵥ cornerAtom 5) * (star (cornerAtom 5) ⬝ᵥ cornerAtom 0) = 1
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_one_two : complexOverlap cornerDesign 1 2 = 25 / 9 := by
  show (star (cornerAtom 1) ⬝ᵥ cornerAtom 2) * (star (cornerAtom 2) ⬝ᵥ cornerAtom 1) = 25 / 9
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_one_three : complexOverlap cornerDesign 1 3 = 1 := by
  show (star (cornerAtom 1) ⬝ᵥ cornerAtom 3) * (star (cornerAtom 3) ⬝ᵥ cornerAtom 1) = 1
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_one_four : complexOverlap cornerDesign 1 4 = 5 / 2 := by
  show (star (cornerAtom 1) ⬝ᵥ cornerAtom 4) * (star (cornerAtom 4) ⬝ᵥ cornerAtom 1) = 5 / 2
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_one_five : complexOverlap cornerDesign 1 5 = 1 := by
  show (star (cornerAtom 1) ⬝ᵥ cornerAtom 5) * (star (cornerAtom 5) ⬝ᵥ cornerAtom 1) = 1
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_two_three : complexOverlap cornerDesign 2 3 = 1 := by
  show (star (cornerAtom 2) ⬝ᵥ cornerAtom 3) * (star (cornerAtom 3) ⬝ᵥ cornerAtom 2) = 1
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_two_four : complexOverlap cornerDesign 2 4 = 1 := by
  show (star (cornerAtom 2) ⬝ᵥ cornerAtom 4) * (star (cornerAtom 4) ⬝ᵥ cornerAtom 2) = 1
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_two_five : complexOverlap cornerDesign 2 5 = 5 / 2 := by
  show (star (cornerAtom 2) ⬝ᵥ cornerAtom 5) * (star (cornerAtom 5) ⬝ᵥ cornerAtom 2) = 5 / 2
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_three_four : complexOverlap cornerDesign 3 4 = 25 / 16 := by
  show (star (cornerAtom 3) ⬝ᵥ cornerAtom 4) * (star (cornerAtom 4) ⬝ᵥ cornerAtom 3) = 25 / 16
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_three_five : complexOverlap cornerDesign 3 5 = 25 / 16 := by
  show (star (cornerAtom 3) ⬝ᵥ cornerAtom 5) * (star (cornerAtom 5) ⬝ᵥ cornerAtom 3) = 25 / 16
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerOverlap_four_five : complexOverlap cornerDesign 4 5 = 25 / 16 := by
  show (star (cornerAtom 4) ⬝ᵥ cornerAtom 5) * (star (cornerAtom 5) ⬝ᵥ cornerAtom 4) = 25 / 16
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

/-! ## 6. The twenty probe vectors -/

theorem cornerQuad_zero_one_two :
    gapForm (cornerAtom 0) (cornerAtom 1) (cornerAtom 2) ![1, 0, 0] = 0 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_zero_one_three :
    gapForm (cornerAtom 0) (cornerAtom 1) (cornerAtom 3) ![1, -1, 0] = -1 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_zero_one_four :
    gapForm (cornerAtom 0) (cornerAtom 1) (cornerAtom 4) ![1, -omegaRoot, 0] = -1 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_zero_one_five :
    gapForm (cornerAtom 0) (cornerAtom 1) (cornerAtom 5) ![1, -omegaRoot ^ 2, 0] = 0 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_zero_two_three :
    gapForm (cornerAtom 0) (cornerAtom 2) (cornerAtom 3) ![1, -1, 0] = -1 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_zero_two_four :
    gapForm (cornerAtom 0) (cornerAtom 2) (cornerAtom 4) ![1, -omegaRoot, 0] = 0 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_zero_two_five :
    gapForm (cornerAtom 0) (cornerAtom 2) (cornerAtom 5) ![1, -omegaRoot ^ 2, 0] = -1 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_zero_three_four :
    gapForm (cornerAtom 0) (cornerAtom 3) (cornerAtom 4) ![1, omegaRoot ^ 2, -1] = 17 / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_zero_three_five :
    gapForm (cornerAtom 0) (cornerAtom 3) (cornerAtom 5) ![1, omegaRoot, -omegaRoot] = 17 / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_zero_four_five :
    gapForm (cornerAtom 0) (cornerAtom 4) (cornerAtom 5) ![1, 1, -1 + Complex.I] = 16 / 3 - 7 / 3 * (rootTwoAmp * rootThreeAmp) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_one_two_three :
    gapForm (cornerAtom 1) (cornerAtom 2) (cornerAtom 3) ![1, -1, 0] = 0 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_one_two_four :
    gapForm (cornerAtom 1) (cornerAtom 2) (cornerAtom 4) ![1, -omegaRoot, 0] = -1 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_one_two_five :
    gapForm (cornerAtom 1) (cornerAtom 2) (cornerAtom 5) ![1, -omegaRoot ^ 2, 0] = -1 := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_one_three_four :
    gapForm (cornerAtom 1) (cornerAtom 3) (cornerAtom 4) ![1, omegaRoot ^ 2, -1] = 17 / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_one_three_five :
    gapForm (cornerAtom 1) (cornerAtom 3) (cornerAtom 5) ![1, omegaRoot, omegaRoot ^ 2 * (-1 + Complex.I)] = 16 / 3 - 7 / 3 * (rootTwoAmp * rootThreeAmp) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_one_four_five :
    gapForm (cornerAtom 1) (cornerAtom 4) (cornerAtom 5) ![1, 1, -omegaRoot ^ 2] = 17 / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_two_three_four :
    gapForm (cornerAtom 2) (cornerAtom 3) (cornerAtom 4) ![1, omegaRoot ^ 2, omegaRoot * (-1 + Complex.I)] = 16 / 3 - 7 / 3 * (rootTwoAmp * rootThreeAmp) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_two_three_five :
    gapForm (cornerAtom 2) (cornerAtom 3) (cornerAtom 5) ![1, omegaRoot, -omegaRoot] = 17 / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_two_four_five :
    gapForm (cornerAtom 2) (cornerAtom 4) (cornerAtom 5) ![1, 1, -omegaRoot ^ 2] = 17 / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

theorem cornerQuad_three_four_five :
    gapForm (cornerAtom 3) (cornerAtom 4) (cornerAtom 5) ![0, 0, 1] = -(1 / 4) := by
  rw [gapForm, Matrix.one_fin_three]
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.sub_apply, Matrix.add_apply, dotProduct, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
    Matrix.empty_val', Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add,
    map_neg, map_one, map_pow, map_zero, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj,
    rootTwoAmp_conj, rootThreeAmp_conj]
  corner_finish

/-! ## 7. No parallel pair -/

theorem cornerOverlap_one_zero : complexOverlap cornerDesign 1 0
    = complexOverlap cornerDesign 0 1 := complexOverlap_comm cornerDesign 1 0

theorem cornerOverlap_two_zero : complexOverlap cornerDesign 2 0
    = complexOverlap cornerDesign 0 2 := complexOverlap_comm cornerDesign 2 0

theorem cornerOverlap_two_one : complexOverlap cornerDesign 2 1
    = complexOverlap cornerDesign 1 2 := complexOverlap_comm cornerDesign 2 1

theorem cornerOverlap_four_three : complexOverlap cornerDesign 4 3
    = complexOverlap cornerDesign 3 4 := complexOverlap_comm cornerDesign 4 3

theorem cornerOverlap_five_three : complexOverlap cornerDesign 5 3
    = complexOverlap cornerDesign 3 5 := complexOverlap_comm cornerDesign 5 3

theorem cornerOverlap_five_four : complexOverlap cornerDesign 5 4
    = complexOverlap cornerDesign 4 5 := complexOverlap_comm cornerDesign 5 4

theorem cornerOverlap_three_zero : complexOverlap cornerDesign 3 0
    = complexOverlap cornerDesign 0 3 := complexOverlap_comm cornerDesign 3 0

theorem cornerOverlap_four_one : complexOverlap cornerDesign 4 1
    = complexOverlap cornerDesign 1 4 := complexOverlap_comm cornerDesign 4 1

theorem cornerOverlap_five_two : complexOverlap cornerDesign 5 2
    = complexOverlap cornerDesign 2 5 := complexOverlap_comm cornerDesign 5 2

theorem cornerOverlap_four_zero : complexOverlap cornerDesign 4 0
    = complexOverlap cornerDesign 0 4 := complexOverlap_comm cornerDesign 4 0

theorem cornerOverlap_five_zero : complexOverlap cornerDesign 5 0
    = complexOverlap cornerDesign 0 5 := complexOverlap_comm cornerDesign 5 0

theorem cornerOverlap_three_one : complexOverlap cornerDesign 3 1
    = complexOverlap cornerDesign 1 3 := complexOverlap_comm cornerDesign 3 1

theorem cornerOverlap_five_one : complexOverlap cornerDesign 5 1
    = complexOverlap cornerDesign 1 5 := complexOverlap_comm cornerDesign 5 1

theorem cornerOverlap_three_two : complexOverlap cornerDesign 3 2
    = complexOverlap cornerDesign 2 3 := complexOverlap_comm cornerDesign 3 2

theorem cornerOverlap_four_two : complexOverlap cornerDesign 4 2
    = complexOverlap cornerDesign 2 4 := complexOverlap_comm cornerDesign 4 2

/-- **CAUCHY-SCHWARZ IS STRICT AT EVERY PAIR.**  The fifteen overlaps are `25/9`,
`25/16`, `5/2` and `1`.  The three products of leverages are `64/9`, `169/16` and
`26/3`.  The two lists are disjoint. -/
theorem cornerOverlap_ne (leftLabel rightLabel : Fin 6) (hne : leftLabel ≠ rightLabel) :
    complexOverlap cornerDesign leftLabel rightLabel
      ≠ complexLeverage cornerDesign leftLabel * complexLeverage cornerDesign rightLabel := by
  fin_cases leftLabel <;> fin_cases rightLabel <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      cornerOverlap_zero_one, cornerOverlap_zero_two, cornerOverlap_one_two, cornerOverlap_three_four, cornerOverlap_three_five, cornerOverlap_four_five, cornerOverlap_zero_three, cornerOverlap_one_four, cornerOverlap_two_five, cornerOverlap_zero_four, cornerOverlap_zero_five, cornerOverlap_one_three, cornerOverlap_one_five, cornerOverlap_two_three, cornerOverlap_two_four, cornerOverlap_one_zero, cornerOverlap_two_zero, cornerOverlap_two_one, cornerOverlap_four_three, cornerOverlap_five_three, cornerOverlap_five_four, cornerOverlap_three_zero, cornerOverlap_four_one, cornerOverlap_five_two, cornerOverlap_four_zero, cornerOverlap_five_zero, cornerOverlap_three_one, cornerOverlap_five_one, cornerOverlap_three_two, cornerOverlap_four_two,
      cornerLeverage_zero, cornerLeverage_one, cornerLeverage_two, cornerLeverage_three, cornerLeverage_four, cornerLeverage_five] <;>
    first
      | exact absurd rfl hne
      | norm_num

/-- **THE DESIGN IS PRIMITIVE.**  A parallel pair saturates Cauchy-Schwarz, and no
pair of this design does. -/
theorem not_complexCornerTie_hasParallelPair : ¬ ComplexHasParallelPair cornerDesign := by
  rintro ⟨keptLabel, dropLabel, ratio, hne, hparallel⟩
  exact cornerOverlap_ne keptLabel dropLabel hne
    (overlap_eq_of_parallel (leftVec := cornerAtom keptLabel)
      (rightVec := cornerAtom dropLabel) hparallel)

/-! ## 8. The corner -/

/-- The three inside pair gap minors all vanish: that is the corner signature. -/
theorem cornerPairGapMinor_zero_one : complexPairGapMinor cornerDesign 0 1 = 0 := by
  rw [complexPairGapMinor, cornerLeverage_zero, cornerLeverage_one, cornerOverlap_zero_one]
  norm_num

theorem cornerPairGapMinor_zero_two : complexPairGapMinor cornerDesign 0 2 = 0 := by
  rw [complexPairGapMinor, cornerLeverage_zero, cornerLeverage_two, cornerOverlap_zero_two]
  norm_num

theorem cornerPairGapMinor_one_two : complexPairGapMinor cornerDesign 1 2 = 0 := by
  rw [complexPairGapMinor, cornerLeverage_one, cornerLeverage_two, cornerOverlap_one_two]
  norm_num

/-- **THE INSIDE ATOM SUM IS `diag (1, 1, 6)`.**  This one matrix carries the whole
corner: the gap is `5` times a rank-one projector on the third axis. -/
theorem cornerInsideSum :
    complexAtom (cornerAtom 0) + (complexAtom (cornerAtom 1) + complexAtom (cornerAtom 2))
      = !![1, 0, 0; 0, 1, 0; 0, 0, 6] := by
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, complexAtom,
      Matrix.vecMulVec_apply, Matrix.add_apply, Pi.star_apply, RCLike.star_def,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply, Matrix.empty_val',
      Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_pow,
      omegaRoot_conj_eq, omegaRoot_sq_conj, rootTwoAmp_conj, rootThreeAmp_conj] <;>
    corner_finish

/-- The corner gap as a scaled rank-one projector: `5 * u u*` with `u` the third axis. -/
theorem cornerGap_eq_smul :
    complexAtom (cornerAtom 0) + (complexAtom (cornerAtom 1) + complexAtom (cornerAtom 2)) - 1
      = ((5 : ℝ) : ℂ) • complexAtom ![0, 0, 1] := by
  rw [cornerInsideSum, Matrix.one_fin_three]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp only [complexAtom, Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.star_apply, RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val',
      Matrix.of_apply, Matrix.empty_val', Matrix.head_fin_const, map_zero, map_one,
      Complex.ofReal_ofNat] <;>
    norm_num

/-- The corner gap as a single rank-one atom, which makes it positive semidefinite. -/
theorem cornerGap_eq_atom :
    complexAtom (cornerAtom 0) + (complexAtom (cornerAtom 1) + complexAtom (cornerAtom 2)) - 1
      = complexAtom ![0, 0, rootFiveAmp] := by
  rw [cornerInsideSum, Matrix.one_fin_three]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp only [complexAtom, Matrix.vecMulVec_apply, Matrix.sub_apply, Pi.star_apply,
      RCLike.star_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply,
      Matrix.empty_val', Matrix.head_fin_const, map_zero, rootFiveAmp_conj] <;>
    corner_finish

/-- **THE CORNER TRIPLE DOMINATES.** -/
theorem complexCornerTieDominates : ComplexDominates cornerDesign {0, 1, 2} := by
  show ((∑ atomLabel ∈ ({0, 1, 2} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    cornerGap_eq_atom]
  exact complexAtom_posSemidef _

/-- **A COMPLEX CORNER DOMINATOR.**  The word-for-word transport of
`Gtz.HasCornerDominator`: a dominating triple whose gap is a positive multiple of a
rank-one projector on a unit axis. -/
def ComplexHasCornerDominator {m : ℕ} (D : ComplexWeightedDesign m 3) : Prop :=
  ∃ (selected : Finset (Fin m)) (scale : ℝ) (axis : Fin 3 → ℂ),
    selected.card = 3 ∧ ComplexDominates D selected ∧ star axis ⬝ᵥ axis = 1 ∧ 0 < scale
      ∧ (∑ atomLabel ∈ selected, complexAtom (D.atom atomLabel)) - 1
          = ((scale : ℝ) : ℂ) • complexAtom axis

/-- **THE FENCE.**  The design carries a corner dominator, with scale `5` and axis
the third coordinate vector. -/
theorem complexCornerTie_hasCornerDominator : ComplexHasCornerDominator cornerDesign := by
  refine ⟨{0, 1, 2}, 5, ![0, 0, 1], by decide, complexCornerTieDominates, ?_, by norm_num, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · show (∑ atomLabel ∈ ({0, 1, 2} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1 = ((5 : ℝ) : ℂ) • complexAtom ![0, 0, 1]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    exact cornerGap_eq_smul

/-! ## 9. No triple dominates strictly -/

theorem negOne_nonpos : (-1 : ℂ) ≤ 0 := by rw [Complex.le_def]; norm_num
theorem negQuarter_nonpos : (-(1 / 4) : ℂ) ≤ 0 := by rw [Complex.le_def]; norm_num

theorem cornerNotPosDef_zero_one_two :
    ¬ ((∑ atomLabel ∈ ({0, 1, 2} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, 0, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_one_two])

theorem cornerNotPosDef_zero_one_three :
    ¬ ((∑ atomLabel ∈ ({0, 1, 3} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, -1, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_one_three]; exact negOne_nonpos)

theorem cornerNotPosDef_zero_one_four :
    ¬ ((∑ atomLabel ∈ ({0, 1, 4} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, -omegaRoot, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_one_four]; exact negOne_nonpos)

theorem cornerNotPosDef_zero_one_five :
    ¬ ((∑ atomLabel ∈ ({0, 1, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, -omegaRoot ^ 2, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_one_five])

theorem cornerNotPosDef_zero_two_three :
    ¬ ((∑ atomLabel ∈ ({0, 2, 3} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, -1, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_two_three]; exact negOne_nonpos)

theorem cornerNotPosDef_zero_two_four :
    ¬ ((∑ atomLabel ∈ ({0, 2, 4} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, -omegaRoot, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_two_four])

theorem cornerNotPosDef_zero_two_five :
    ¬ ((∑ atomLabel ∈ ({0, 2, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, -omegaRoot ^ 2, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_two_five]; exact negOne_nonpos)

theorem cornerNotPosDef_zero_three_four :
    ¬ ((∑ atomLabel ∈ ({0, 3, 4} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, omegaRoot ^ 2, -1])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_three_four]; exact cornerValueA_nonpos)

theorem cornerNotPosDef_zero_three_five :
    ¬ ((∑ atomLabel ∈ ({0, 3, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, omegaRoot, -omegaRoot])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_three_five]; exact cornerValueA_nonpos)

theorem cornerNotPosDef_zero_four_five :
    ¬ ((∑ atomLabel ∈ ({0, 4, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, 1, -1 + Complex.I])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_zero_four_five]; exact cornerValueB_nonpos)

theorem cornerNotPosDef_one_two_three :
    ¬ ((∑ atomLabel ∈ ({1, 2, 3} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, -1, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_one_two_three])

theorem cornerNotPosDef_one_two_four :
    ¬ ((∑ atomLabel ∈ ({1, 2, 4} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, -omegaRoot, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_one_two_four]; exact negOne_nonpos)

theorem cornerNotPosDef_one_two_five :
    ¬ ((∑ atomLabel ∈ ({1, 2, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, -omegaRoot ^ 2, 0])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_one_two_five]; exact negOne_nonpos)

theorem cornerNotPosDef_one_three_four :
    ¬ ((∑ atomLabel ∈ ({1, 3, 4} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, omegaRoot ^ 2, -1])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_one_three_four]; exact cornerValueA_nonpos)

theorem cornerNotPosDef_one_three_five :
    ¬ ((∑ atomLabel ∈ ({1, 3, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, omegaRoot, omegaRoot ^ 2 * (-1 + Complex.I)])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_one_three_five]; exact cornerValueB_nonpos)

theorem cornerNotPosDef_one_four_five :
    ¬ ((∑ atomLabel ∈ ({1, 4, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, 1, -omegaRoot ^ 2])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_one_four_five]; exact cornerValueA_nonpos)

theorem cornerNotPosDef_two_three_four :
    ¬ ((∑ atomLabel ∈ ({2, 3, 4} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, omegaRoot ^ 2, omegaRoot * (-1 + Complex.I)])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_two_three_four]; exact cornerValueB_nonpos)

theorem cornerNotPosDef_two_three_five :
    ¬ ((∑ atomLabel ∈ ({2, 3, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, omegaRoot, -omegaRoot])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_two_three_five]; exact cornerValueA_nonpos)

theorem cornerNotPosDef_two_four_five :
    ¬ ((∑ atomLabel ∈ ({2, 4, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![1, 1, -omegaRoot ^ 2])
    (cornerProbe_ne_zero 0 (by norm_num)) (by rw [cornerQuad_two_four_five]; exact cornerValueA_nonpos)

theorem cornerNotPosDef_three_four_five :
    ¬ ((∑ atomLabel ∈ ({3, 4, 5} : Finset (Fin 6)),
      complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posDef_of_gapForm_nonpos (probe := ![0, 0, 1])
    (cornerProbe_ne_zero 2 (by simp)) (by rw [cornerQuad_three_four_five]; exact negQuarter_nonpos)

/-- The twenty triples of `Fin 6`, enumerated. -/
theorem cornerTriple_enum (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    selected = {0, 1, 2} ∨
        selected = {0, 1, 3} ∨
        selected = {0, 1, 4} ∨
        selected = {0, 1, 5} ∨
        selected = {0, 2, 3} ∨
        selected = {0, 2, 4} ∨
        selected = {0, 2, 5} ∨
        selected = {0, 3, 4} ∨
        selected = {0, 3, 5} ∨
        selected = {0, 4, 5} ∨
        selected = {1, 2, 3} ∨
        selected = {1, 2, 4} ∨
        selected = {1, 2, 5} ∨
        selected = {1, 3, 4} ∨
        selected = {1, 3, 5} ∨
        selected = {1, 4, 5} ∨
        selected = {2, 3, 4} ∨
        selected = {2, 3, 5} ∨
        selected = {2, 4, 5} ∨
        selected = {3, 4, 5} := by
  revert hcard
  revert selected
  decide

/-- **NO TRIPLE DOMINATES STRICTLY.**  Every one of the twenty gaps is nonpositive
at an explicit probe vector. -/
theorem complexCornerTie_noStrict (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    ¬ ((∑ atomLabel ∈ selected, complexAtom (cornerAtom atomLabel)) - 1).PosDef := by
  rcases cornerTriple_enum selected hcard with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cornerNotPosDef_zero_one_two
  · exact cornerNotPosDef_zero_one_three
  · exact cornerNotPosDef_zero_one_four
  · exact cornerNotPosDef_zero_one_five
  · exact cornerNotPosDef_zero_two_three
  · exact cornerNotPosDef_zero_two_four
  · exact cornerNotPosDef_zero_two_five
  · exact cornerNotPosDef_zero_three_four
  · exact cornerNotPosDef_zero_three_five
  · exact cornerNotPosDef_zero_four_five
  · exact cornerNotPosDef_one_two_three
  · exact cornerNotPosDef_one_two_four
  · exact cornerNotPosDef_one_two_five
  · exact cornerNotPosDef_one_three_four
  · exact cornerNotPosDef_one_three_five
  · exact cornerNotPosDef_one_four_five
  · exact cornerNotPosDef_two_three_four
  · exact cornerNotPosDef_two_three_five
  · exact cornerNotPosDef_two_four_five
  · exact cornerNotPosDef_three_four_five

/-- **THE DESIGN IS AN EXACT COMPLEX TIE.** -/
theorem complexCornerTie_isTie : ComplexIsTie cornerDesign := by
  refine ⟨⟨{0, 1, 2}, by decide, complexCornerTieDominates⟩, ?_⟩
  intro selected hcard
  exact complexCornerTie_noStrict selected hcard

/-! ## 10. The domination census -/

/-- The short leg of every rank-two dominator, `√6 * (-2/7 + 3i/14)`. -/
noncomputable def cornerLeg : ℂ :=
  rootTwoAmp * rootThreeAmp * (-(2 / 7) + 3 * Complex.I / 14)

/-- The long leg of every rank-two dominator, on the third axis. -/
noncomputable def cornerTail : Fin 3 → ℂ := ![0, 0, rootFourSixTwoAmp / 14]

/-- **ONE STRICTLY NEGATIVE READING REFUTES DOMINATION.** -/
theorem not_posSemidef_of_gapForm_neg {leftAtom midAtom rightAtom probe : Fin 3 → ℂ}
    (hlt : gapForm leftAtom midAtom rightAtom probe < 0) :
    ¬ (complexAtom leftAtom + (complexAtom midAtom + complexAtom rightAtom) - 1).PosSemidef := by
  intro hposSemidef
  exact absurd (lt_of_le_of_lt (hposSemidef.dotProduct_mulVec_nonneg probe) hlt) (lt_irrefl 0)

theorem negOne_neg : (-1 : ℂ) < 0 := by rw [Complex.lt_def]; norm_num
theorem negQuarter_neg : (-(1 / 4) : ℂ) < 0 := by rw [Complex.lt_def]; norm_num

theorem ofReal_neg_of_lt {value : ℝ} (hvalue : value < 0) : ((value : ℝ) : ℂ) < 0 := by
  rw [Complex.lt_def]
  exact ⟨by simpa using hvalue, by simp⟩

theorem cornerValueA_neg :
    (17 : ℂ) / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp) < 0 := by
  have hreal : (17 : ℝ) / 6 - 3 / 2 * Real.sqrt 2 - 1 / 3 * (Real.sqrt 2 * Real.sqrt 3) < 0 := by
    nlinarith [rootTwo_lower, rootSix_lower]
  have hcast : (17 : ℂ) / 6 - 3 / 2 * rootTwoAmp - 1 / 3 * (rootTwoAmp * rootThreeAmp)
      = (((17 : ℝ) / 6 - 3 / 2 * Real.sqrt 2 - 1 / 3 * (Real.sqrt 2 * Real.sqrt 3) : ℝ) : ℂ) := by
    rw [rootTwoAmp, rootThreeAmp]; push_cast; ring
  rw [hcast]; exact ofReal_neg_of_lt hreal

theorem cornerValueB_neg :
    (16 : ℂ) / 3 - 7 / 3 * (rootTwoAmp * rootThreeAmp) < 0 := by
  have hreal : (16 : ℝ) / 3 - 7 / 3 * (Real.sqrt 2 * Real.sqrt 3) < 0 := by
    nlinarith [rootSix_lower]
  have hcast : (16 : ℂ) / 3 - 7 / 3 * (rootTwoAmp * rootThreeAmp)
      = (((16 : ℝ) / 3 - 7 / 3 * (Real.sqrt 2 * Real.sqrt 3) : ℝ) : ℂ) := by
    rw [rootTwoAmp, rootThreeAmp]; push_cast; ring
  rw [hcast]; exact ofReal_neg_of_lt hreal

/-- The gap of `{1, 2, 3}` splits into two rank-one atoms, so it has rank two. -/
theorem cornerGapSplit_one_two_three :
    complexAtom (cornerAtom 1) + (complexAtom (cornerAtom 2)
      + complexAtom (cornerAtom 3)) - 1
      = complexAtom ![rootFortyTwoAmp / 6, rootFortyTwoAmp / 6 * (1),
          rootFortyTwoAmp / 6 * (cornerLeg)] + complexAtom cornerTail := by
  rw [Matrix.one_fin_three]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, cornerLeg, cornerTail, complexAtom,
    Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Pi.star_apply, RCLike.star_def,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply, Matrix.empty_val',
    Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add, map_neg, map_one, map_zero,
    map_pow, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj, rootTwoAmp_conj,
    rootThreeAmp_conj, rootFortyTwoAmp_conj, rootFourSixTwoAmp_conj] <;>
    corner_finish

theorem complexCornerTieDominates_one_two_three : ComplexDominates cornerDesign {1, 2, 3} := by
  show ((∑ atomLabel ∈ ({1, 2, 3} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    cornerGapSplit_one_two_three]
  exact (complexAtom_posSemidef _).add (complexAtom_posSemidef _)

/-- The gap of `{0, 2, 4}` splits into two rank-one atoms, so it has rank two. -/
theorem cornerGapSplit_zero_two_four :
    complexAtom (cornerAtom 0) + (complexAtom (cornerAtom 2)
      + complexAtom (cornerAtom 4)) - 1
      = complexAtom ![rootFortyTwoAmp / 6, rootFortyTwoAmp / 6 * (omegaRoot),
          rootFortyTwoAmp / 6 * (omegaRoot ^ 2 * cornerLeg)] + complexAtom cornerTail := by
  rw [Matrix.one_fin_three]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, cornerLeg, cornerTail, complexAtom,
    Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Pi.star_apply, RCLike.star_def,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply, Matrix.empty_val',
    Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add, map_neg, map_one, map_zero,
    map_pow, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj, rootTwoAmp_conj,
    rootThreeAmp_conj, rootFortyTwoAmp_conj, rootFourSixTwoAmp_conj] <;>
    corner_finish

theorem complexCornerTieDominates_zero_two_four : ComplexDominates cornerDesign {0, 2, 4} := by
  show ((∑ atomLabel ∈ ({0, 2, 4} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    cornerGapSplit_zero_two_four]
  exact (complexAtom_posSemidef _).add (complexAtom_posSemidef _)

/-- The gap of `{0, 1, 5}` splits into two rank-one atoms, so it has rank two. -/
theorem cornerGapSplit_zero_one_five :
    complexAtom (cornerAtom 0) + (complexAtom (cornerAtom 1)
      + complexAtom (cornerAtom 5)) - 1
      = complexAtom ![rootFortyTwoAmp / 6, rootFortyTwoAmp / 6 * (omegaRoot ^ 2),
          rootFortyTwoAmp / 6 * (omegaRoot * cornerLeg)] + complexAtom cornerTail := by
  rw [Matrix.one_fin_three]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
  simp only [cornerAtom_zero, cornerAtom_one, cornerAtom_two, cornerAtom_three,
    cornerAtom_four, cornerAtom_five, cornerLeg, cornerTail, complexAtom,
    Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Pi.star_apply, RCLike.star_def,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.of_apply, Matrix.empty_val',
    Matrix.head_fin_const, map_mul, map_div₀, map_ofNat, map_add, map_neg, map_one, map_zero,
    map_pow, Complex.conj_I, omegaRoot_conj_eq, omegaRoot_sq_conj, rootTwoAmp_conj,
    rootThreeAmp_conj, rootFortyTwoAmp_conj, rootFourSixTwoAmp_conj] <;>
    corner_finish

theorem complexCornerTieDominates_zero_one_five : ComplexDominates cornerDesign {0, 1, 5} := by
  show ((∑ atomLabel ∈ ({0, 1, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    cornerGapSplit_zero_one_five]
  exact (complexAtom_posSemidef _).add (complexAtom_posSemidef _)

theorem cornerNotDominates_zero_one_three : ¬ ComplexDominates cornerDesign {0, 1, 3} := by
  show ¬ ((∑ atomLabel ∈ ({0, 1, 3} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, -1, 0])
    (by rw [cornerQuad_zero_one_three]; exact negOne_neg)

theorem cornerNotDominates_zero_one_four : ¬ ComplexDominates cornerDesign {0, 1, 4} := by
  show ¬ ((∑ atomLabel ∈ ({0, 1, 4} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, -omegaRoot, 0])
    (by rw [cornerQuad_zero_one_four]; exact negOne_neg)

theorem cornerNotDominates_zero_two_three : ¬ ComplexDominates cornerDesign {0, 2, 3} := by
  show ¬ ((∑ atomLabel ∈ ({0, 2, 3} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, -1, 0])
    (by rw [cornerQuad_zero_two_three]; exact negOne_neg)

theorem cornerNotDominates_zero_two_five : ¬ ComplexDominates cornerDesign {0, 2, 5} := by
  show ¬ ((∑ atomLabel ∈ ({0, 2, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, -omegaRoot ^ 2, 0])
    (by rw [cornerQuad_zero_two_five]; exact negOne_neg)

theorem cornerNotDominates_zero_three_four : ¬ ComplexDominates cornerDesign {0, 3, 4} := by
  show ¬ ((∑ atomLabel ∈ ({0, 3, 4} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, omegaRoot ^ 2, -1])
    (by rw [cornerQuad_zero_three_four]; exact cornerValueA_neg)

theorem cornerNotDominates_zero_three_five : ¬ ComplexDominates cornerDesign {0, 3, 5} := by
  show ¬ ((∑ atomLabel ∈ ({0, 3, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, omegaRoot, -omegaRoot])
    (by rw [cornerQuad_zero_three_five]; exact cornerValueA_neg)

theorem cornerNotDominates_zero_four_five : ¬ ComplexDominates cornerDesign {0, 4, 5} := by
  show ¬ ((∑ atomLabel ∈ ({0, 4, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, 1, -1 + Complex.I])
    (by rw [cornerQuad_zero_four_five]; exact cornerValueB_neg)

theorem cornerNotDominates_one_two_four : ¬ ComplexDominates cornerDesign {1, 2, 4} := by
  show ¬ ((∑ atomLabel ∈ ({1, 2, 4} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, -omegaRoot, 0])
    (by rw [cornerQuad_one_two_four]; exact negOne_neg)

theorem cornerNotDominates_one_two_five : ¬ ComplexDominates cornerDesign {1, 2, 5} := by
  show ¬ ((∑ atomLabel ∈ ({1, 2, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, -omegaRoot ^ 2, 0])
    (by rw [cornerQuad_one_two_five]; exact negOne_neg)

theorem cornerNotDominates_one_three_four : ¬ ComplexDominates cornerDesign {1, 3, 4} := by
  show ¬ ((∑ atomLabel ∈ ({1, 3, 4} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, omegaRoot ^ 2, -1])
    (by rw [cornerQuad_one_three_four]; exact cornerValueA_neg)

theorem cornerNotDominates_one_three_five : ¬ ComplexDominates cornerDesign {1, 3, 5} := by
  show ¬ ((∑ atomLabel ∈ ({1, 3, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, omegaRoot, omegaRoot ^ 2 * (-1 + Complex.I)])
    (by rw [cornerQuad_one_three_five]; exact cornerValueB_neg)

theorem cornerNotDominates_one_four_five : ¬ ComplexDominates cornerDesign {1, 4, 5} := by
  show ¬ ((∑ atomLabel ∈ ({1, 4, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, 1, -omegaRoot ^ 2])
    (by rw [cornerQuad_one_four_five]; exact cornerValueA_neg)

theorem cornerNotDominates_two_three_four : ¬ ComplexDominates cornerDesign {2, 3, 4} := by
  show ¬ ((∑ atomLabel ∈ ({2, 3, 4} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, omegaRoot ^ 2, omegaRoot * (-1 + Complex.I)])
    (by rw [cornerQuad_two_three_four]; exact cornerValueB_neg)

theorem cornerNotDominates_two_three_five : ¬ ComplexDominates cornerDesign {2, 3, 5} := by
  show ¬ ((∑ atomLabel ∈ ({2, 3, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, omegaRoot, -omegaRoot])
    (by rw [cornerQuad_two_three_five]; exact cornerValueA_neg)

theorem cornerNotDominates_two_four_five : ¬ ComplexDominates cornerDesign {2, 4, 5} := by
  show ¬ ((∑ atomLabel ∈ ({2, 4, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![1, 1, -omegaRoot ^ 2])
    (by rw [cornerQuad_two_four_five]; exact cornerValueA_neg)

theorem cornerNotDominates_three_four_five : ¬ ComplexDominates cornerDesign {3, 4, 5} := by
  show ¬ ((∑ atomLabel ∈ ({3, 4, 5} : Finset (Fin 6)),
    complexAtom (cornerAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  exact not_posSemidef_of_gapForm_neg (probe := ![0, 0, 1])
    (by rw [cornerQuad_three_four_five]; exact negQuarter_neg)

/-- **THE CENSUS.**  Of the twenty triples of `Fin 6`, exactly FOUR dominate: the
corner `{0,1,2}` and the three triples `{0,1,5}`, `{0,2,4}`, `{1,2,3}` that keep two
corner labels and add the outside atom on the axis of the dropped one.  The other
sixteen carry a strictly negative reading at an explicit probe vector. -/
theorem complexCornerTie_dominates_iff {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    ComplexDominates cornerDesign selected
      ↔ selected = {0, 1, 2} ∨ selected = {0, 1, 5} ∨ selected = {0, 2, 4}
          ∨ selected = {1, 2, 3} := by
  constructor
  · intro hdominates
    rcases cornerTriple_enum selected hcard with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hdominates cornerNotDominates_zero_one_three
    · exact absurd hdominates cornerNotDominates_zero_one_four
    · exact Or.inr (Or.inl rfl)
    · exact absurd hdominates cornerNotDominates_zero_two_three
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hdominates cornerNotDominates_zero_two_five
    · exact absurd hdominates cornerNotDominates_zero_three_four
    · exact absurd hdominates cornerNotDominates_zero_three_five
    · exact absurd hdominates cornerNotDominates_zero_four_five
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd hdominates cornerNotDominates_one_two_four
    · exact absurd hdominates cornerNotDominates_one_two_five
    · exact absurd hdominates cornerNotDominates_one_three_four
    · exact absurd hdominates cornerNotDominates_one_three_five
    · exact absurd hdominates cornerNotDominates_one_four_five
    · exact absurd hdominates cornerNotDominates_two_three_four
    · exact absurd hdominates cornerNotDominates_two_three_five
    · exact absurd hdominates cornerNotDominates_two_four_five
    · exact absurd hdominates cornerNotDominates_three_four_five
  · rintro (rfl | rfl | rfl | rfl)
    · exact complexCornerTieDominates
    · exact complexCornerTieDominates_zero_one_five
    · exact complexCornerTieDominates_zero_two_four
    · exact complexCornerTieDominates_one_two_three

/-! ## 11. The general corner lemma -/

/-- The quadratic form of a rank-one atom is the squared modulus of one pairing. -/
theorem complexAtom_quadForm (atomVector probe : Fin 3 → ℂ) :
    star probe ⬝ᵥ (complexAtom atomVector *ᵥ probe)
      = (star probe ⬝ᵥ atomVector) * (star atomVector ⬝ᵥ probe) := by
  simp only [complexAtom, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Pi.star_apply, RCLike.star_def]
  ring

/-- A pairing and its reverse are complex conjugates. -/
theorem starDot_comm_conj (leftVec rightVec : Fin 3 → ℂ) :
    star leftVec ⬝ᵥ rightVec = (starRingEnd ℂ) (star rightVec ⬝ᵥ leftVec) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, RCLike.star_def, map_add,
    map_mul, Complex.conj_conj]
  ring

/-- **AT A CORNER, A TRIPLE THAT KEEPS TWO CORNER LABELS NEVER DOMINATES STRICTLY.**

Let the triple `{keptFirst, keptSecond, dropped}` carry a corner, so that its gap is
`scale * axis axis*`.  Replace `dropped` by any other atom `outside`.  The new gap is
`scale * axis axis* + outside outside* - dropped dropped*`.  A probe vector that is
orthogonal to the axis and to `outside` reads `-|<dropped, probe>|²` on it, which is
nonpositive.  Such a probe always exists, because two linear conditions on `ℂ³`
leave a nonzero solution.

`Gtz/Wave/CornerVacuity.lean` records this as a MEASUREMENT: the corner obstruction
at `(6,3)` lives in the ten triples that meet the corner in at most one label.  The
argument here is a proof of the complex half, and the same three lines work over
`ℝ`.  No tie, no primitivity, no all-heavy hypothesis and no size enter. -/
theorem complexCorner_two_inside_not_posDef {m : ℕ} (D : ComplexWeightedDesign m 3)
    (keptFirst keptSecond dropped outside : Fin m) (scale : ℝ) (axis probe : Fin 3 → ℂ)
    (hcorner : complexAtom (D.atom keptFirst) + (complexAtom (D.atom keptSecond)
        + complexAtom (D.atom dropped)) - 1 = ((scale : ℝ) : ℂ) • complexAtom axis)
    (hprobe : probe ≠ 0) (haxis : star axis ⬝ᵥ probe = 0)
    (houtside : star (D.atom outside) ⬝ᵥ probe = 0) :
    ¬ (complexAtom (D.atom keptFirst) + (complexAtom (D.atom keptSecond)
        + complexAtom (D.atom outside)) - 1).PosDef := by
  intro hposDef
  have hgap : complexAtom (D.atom keptFirst) + (complexAtom (D.atom keptSecond)
      + complexAtom (D.atom outside)) - 1
      = ((scale : ℝ) : ℂ) • complexAtom axis + complexAtom (D.atom outside)
        - complexAtom (D.atom dropped) := by
    rw [← hcorner]; abel
  have hvalue := hposDef.dotProduct_mulVec_pos hprobe
  rw [hgap, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
    complexAtom_quadForm, complexAtom_quadForm, complexAtom_quadForm, haxis, houtside,
    starDot_comm_conj probe (D.atom dropped)] at hvalue
  simp only [mul_zero, add_zero, zero_add, zero_sub] at hvalue
  have hnonneg : ∀ pairing : ℂ, (0 : ℂ) ≤ (starRingEnd ℂ) pairing * pairing := by
    intro pairing
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.zero_re]
      nlinarith [sq_nonneg pairing.re, sq_nonneg pairing.im]
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.zero_im]
      ring
  exact absurd (lt_of_lt_of_le hvalue
    (neg_nonpos.mpr (hnonneg (star (D.atom dropped) ⬝ᵥ probe)))) (lt_irrefl 0)

/-! ## 12. The fences -/

/-- **THE FENCE, IN ONE SENTENCE.**  `Gtz.cornerDesign` is a primitive, all-heavy
complex `(6,3)` tie that carries a corner dominator. -/
theorem complexCornerTie_fence :
    ComplexIsTie cornerDesign ∧ ¬ ComplexHasParallelPair cornerDesign
      ∧ (∀ atomLabel : Fin 6, (1 : ℂ) < complexLeverage cornerDesign atomLabel)
      ∧ ComplexHasCornerDominator cornerDesign :=
  ⟨complexCornerTie_isTie, not_complexCornerTie_hasParallelPair,
    complexCornerTie_allHeavy, complexCornerTie_hasCornerDominator⟩

/-- **THE COMPLEX TRANSPORT OF `Gtz.CornerSparseTripleStrictSixThree`.**  The real
statement asks that every primitive all-heavy `(6,3)` design with a corner carry a
strictly dominating triple that meets the corner in at most one label. -/
def ComplexCornerSparseTripleStrictSixThree : Prop :=
  ∀ D : ComplexWeightedDesign 6 3, ¬ ComplexHasParallelPair D →
    (∀ atomLabel : Fin 6, (1 : ℂ) < complexLeverage D atomLabel) →
    ∀ selected : Finset (Fin 6), selected.card = 3 → ∀ scale : ℝ, 0 < scale →
      ∀ axis : Fin 3 → ℂ, star axis ⬝ᵥ axis = 1 →
        (∑ atomLabel ∈ selected, complexAtom (D.atom atomLabel)) - 1
            = ((scale : ℝ) : ℂ) • complexAtom axis →
          ∃ sparse : Finset (Fin 6), sparse.card = 3 ∧ (sparse ∩ selected).card ≤ 1
            ∧ ((∑ atomLabel ∈ sparse, complexAtom (D.atom atomLabel)) - 1).PosDef

/-- **THE SPARSE-TRIPLE RESIDUAL IS FALSE OVER `ℂ`.**  This is the exact clause that
a real corner-vacuity proof must break at.  `Gtz.cornerDesign` satisfies every
hypothesis and refuses every conclusion, because no triple of it dominates
strictly. -/
theorem not_complexCornerSparseTripleStrictSixThree :
    ¬ ComplexCornerSparseTripleStrictSixThree := by
  intro hsparse
  obtain ⟨sparse, hcard, _, hposDef⟩ :=
    hsparse cornerDesign not_complexCornerTie_hasParallelPair complexCornerTie_allHeavy
      {0, 1, 2} (by decide) 5 (by norm_num) ![0, 0, 1]
      (by simp [dotProduct, Fin.sum_univ_three]) (by
        show (∑ atomLabel ∈ ({0, 1, 2} : Finset (Fin 6)),
          complexAtom (cornerAtom atomLabel)) - 1 = ((5 : ℝ) : ℂ) • complexAtom ![0, 0, 1]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        exact cornerGap_eq_smul)
  exact complexCornerTie_noStrict sparse hcard hposDef

/-- **THE COMPLEX TRANSPORT OF `Gtz.CornerStratumClosedSixThree` IS FALSE.**  A
corner-emptiness statement for primitive all-heavy ties has a complex counterexample,
so every proof of it must consume realness. -/
def ComplexCornerStratumClosedSixThree : Prop :=
  ∀ D : ComplexWeightedDesign 6 3, ComplexIsTie D → ¬ ComplexHasParallelPair D →
    (∀ atomLabel : Fin 6, (1 : ℂ) < complexLeverage D atomLabel) →
      ¬ ComplexHasCornerDominator D

theorem not_complexCornerStratumClosedSixThree : ¬ ComplexCornerStratumClosedSixThree :=
  fun hclosed => hclosed cornerDesign complexCornerTie_isTie
    not_complexCornerTie_hasParallelPair complexCornerTie_allHeavy
    complexCornerTie_hasCornerDominator

end Gtz
