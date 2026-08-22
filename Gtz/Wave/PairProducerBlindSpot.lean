/-
# The pair producer is NOT a complete law, and here is the certificate

`Gtz/Wave/OffPairMomentProducer.lean` turns six scalars of ONE pair into a
dominating triple.  Measured, it decides `95.3` percent of all-heavy `(6,3)`
designs, and `99.78` percent with the Sylvester discard.  The obvious question is
whether some sharpening reaches `100` percent and closes `Gtz.GtzWeighted 6 3`.

**It cannot, and this module proves it.**  The answer is not a measurement: it is
an exact identity plus one explicit design.

## The blind spot, exactly

`Gtz.pairProducer_necessary` — the firing inequality forces

    `(1 - t_z) x_y + (1 - t_y) x_z  <  2 (t_y + t_z) x_y x_z` ,

because the pair minor never exceeds the product of the two excesses.  At equal
weights and equal excesses that is `t (2 l - 1) > 1`, the rank-two Nesterenko
excess, one level up.

`Gtz.pairProducer_value_of_uniform` — at ANY `(6,3)` design with uniform weights
`1/6` and every leverage `3`, the off-pair moment is

    `Sigma_yz  =  -(2/3) (1 + p_yz ^ 2)` ,

STRICTLY NEGATIVE at every one of the fifteen pairs, whatever the geometry.  The
producer is silent on that whole family, and no sharpening that only discards
terms can help, because the discard bound
`x_y D_yze <= Q_yz Q_ye` is itself an equality only on a measure-zero set.

## The family is inhabited, and it contains designs that DO dominate

`Gtz.axisDoubleDesign` is the explicit member: three coordinate axes, each carrying
two atoms of squared length three, uniform weights `1/6`.  It is a genuine
weighted design (`Gtz.axisDoubleParseval`), it is all-heavy with every leverage
exactly `3` (`Gtz.axisDouble_leverage`), the producer is silent at every pair
(`Gtz.axisDouble_pairProducer_silent`) — and it HAS a dominating triple, namely one
atom from each axis, whose gap is `2 * 1` (`Gtz.axisDouble_dominates`).

  **`Gtz.pairProducer_not_complete`: there is an all-heavy `(6,3)` design with a
  dominating triple at which the producer's firing inequality fails at EVERY
  pair.**

So the producer is a genuine tool and a genuine partial decision procedure, and it
is NOT a proof of `Gtz.GtzWeighted 6 3`.  A successor must not spend a round
sharpening it.

## What the blind spot says about where to look

The silent family is exactly the one with NO LEVERAGE SPREAD.  Firing needs
`t_y (2 l_y - 1) > 1` in the equal case, and Parseval pins `sum_c t_c l_c = 3`, so
a design whose shares are all equal can never fire.  The producer reads spread and
nothing else.  Any complete law must read something the first moment of the atom
measure does not see — the second moment `sum_c t_c (g_c' P g_c) ^ 2` is not a
function of Parseval, which is exactly the obstruction recorded in
`scratchpad/NOTES-k1stratum.txt` under K1-D.

[MEASURED for the primitive case, double precision: the six icosahedral directions
scaled to squared length three, uniform weights, are a primitive `(6,3)` design of
the silent family whose leverages are all `3` and whose pair squared pairings are
all `9/5`, so `Sigma = -(2/3)(1 + 9/5) = -28/15` at every pair, while the triple
minor of a suitable triple is `+2.03`: a PRIMITIVE design that dominates and at
which the producer is silent.  The rational witness landed here is the axis design,
which is the same phenomenon without the golden ratio.]
-/
import Gtz.Wave.OffPairMomentProducer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the exact blind spot -/

/-- **THE FIRING INEQUALITY NEEDS LEVERAGE SPREAD.**  The pair minor never exceeds
the product of the two leverage excesses, so a firing pair must clear a bound in
which no pairing appears at all.  At equal weights and equal excesses this is
`t (2 l - 1) > 1`. -/
theorem pairProducer_necessary (D : WeightedDesign m 3) {y z : Fin m}
    (hfire : (leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1)
      < 2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)) :
    (1 - D.weight z) * (leverageOf (D.atom y) - 1)
        + (1 - D.weight y) * (leverageOf (D.atom z) - 1)
      < 2 * (D.weight y + D.weight z)
        * ((leverageOf (D.atom y) - 1) * (leverageOf (D.atom z) - 1)) := by
  have hcap : pairGapMinor (D.atom y) (D.atom z)
      ≤ (leverageOf (D.atom y) - 1) * (leverageOf (D.atom z) - 1) := by
    rw [pairGapMinor]
    nlinarith [sq_nonneg (D.atom y ⬝ᵥ D.atom z)]
  have hweight : 0 < D.weight y + D.weight z := by
    linarith [D.weight_pos y, D.weight_pos z]
  nlinarith [hcap, hweight, hfire]

/-- **THE PRODUCER IS SILENT WHERE THERE IS NO SPREAD.**  At uniform weights `1/6`
and every leverage `3` the off-pair moment is `-(2/3)(1 + p ^ 2)` at EVERY pair,
whatever the geometry of the design. -/
theorem pairProducer_value_of_uniform (D : WeightedDesign 6 3)
    (hweight : ∀ c : Fin 6, D.weight c = 1 / 6)
    (hleverage : ∀ c : Fin 6, leverageOf (D.atom c) = 3) (y z : Fin 6) :
    2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)
        - (leverageOf (D.atom y) - 1) - (leverageOf (D.atom z) - 1)
      = -(2 / 3) * (1 + (D.atom y ⬝ᵥ D.atom z) ^ 2) := by
  rw [pairGapMinor, hweight y, hweight z, hleverage y, hleverage z]
  ring

/-- **THE FIRING INEQUALITY FAILS THERE.**  The moment is strictly negative, so the
producer never fires on the uniform, spread-free family. -/
theorem pairProducer_silent_of_uniform (D : WeightedDesign 6 3)
    (hweight : ∀ c : Fin 6, D.weight c = 1 / 6)
    (hleverage : ∀ c : Fin 6, leverageOf (D.atom c) = 3) (y z : Fin 6) :
    ¬ ((leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1)
      < 2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)) := by
  have hvalue := pairProducer_value_of_uniform D hweight hleverage y z
  have hsq : (0 : ℝ) ≤ (D.atom y ⬝ᵥ D.atom z) ^ 2 := sq_nonneg _
  intro hfire
  linarith

/-! ## Part 2 — the family is inhabited: the axis design -/

/-- Three coordinate axes, each carrying two atoms of squared length three. -/
noncomputable def axisDoubleAtom : Fin 6 → Fin 3 → ℝ :=
  ![![Real.sqrt 3, 0, 0], ![Real.sqrt 3, 0, 0],
    ![0, Real.sqrt 3, 0], ![0, Real.sqrt 3, 0],
    ![0, 0, Real.sqrt 3], ![0, 0, Real.sqrt 3]]

theorem axisRootThree_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

theorem axisDoubleParseval :
    ∑ c : Fin 6, (1 / 6 : ℝ) • atomMatrix (axisDoubleAtom c) = 1 := by
  have hroot := axisRootThree_mul_self
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [Fin.sum_univ_six, axisDoubleAtom, atomMatrix, Matrix.vecMulVec_apply,
      Matrix.one_apply] <;>
    first
      | rfl
      | linarith [hroot]

/-- **THE AXIS DESIGN.**  Uniform weights, every leverage three, and Parseval on the
nose. -/
noncomputable def axisDoubleDesign : WeightedDesign 6 3 where
  atom := axisDoubleAtom
  weight := fun _ => 1 / 6
  weight_pos := fun _ => by norm_num
  weight_sum_one := by norm_num [Fin.sum_univ_six]
  isParseval := axisDoubleParseval

@[simp] theorem axisDoubleDesign_atom : axisDoubleDesign.atom = axisDoubleAtom := rfl

@[simp] theorem axisDoubleDesign_weight (c : Fin 6) : axisDoubleDesign.weight c = 1 / 6 := rfl

/-- Every leverage of the axis design is three, so it is all-heavy. -/
theorem axisDouble_leverage (c : Fin 6) : leverageOf (axisDoubleDesign.atom c) = 3 := by
  have hroot := axisRootThree_mul_self
  fin_cases c <;>
    simp [axisDoubleDesign, axisDoubleAtom, leverageOf, Fin.sum_univ_three] <;>
    nlinarith [hroot]

theorem axisDouble_allHeavy : AllHeavy axisDoubleDesign := by
  intro c
  rw [axisDouble_leverage c]
  norm_num

/-- The three axis representatives sum to `3 * 1`, so their gap is `2 * 1`. -/
theorem axisDouble_subsetSum :
    subsetSum axisDoubleDesign ({0, 2, 4} : Finset (Fin 6)) - 1 = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hroot := axisRootThree_mul_self
  rw [subsetSum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [axisDoubleDesign, axisDoubleAtom, atomMatrix, Matrix.vecMulVec_apply,
      Matrix.one_apply] <;>
    first
      | rfl
      | linarith [hroot]

/-- **THE AXIS DESIGN DOMINATES.**  One atom from each axis. -/
theorem axisDouble_dominates : Dominates axisDoubleDesign ({0, 2, 4} : Finset (Fin 6)) := by
  rw [Dominates, axisDouble_subsetSum]
  exact (Matrix.PosSemidef.one).smul (by norm_num : (0:ℝ) ≤ 2)

/-- **THE PRODUCER IS SILENT AT EVERY PAIR OF THE AXIS DESIGN.** -/
theorem axisDouble_pairProducer_silent (y z : Fin 6) :
    ¬ ((leverageOf (axisDoubleDesign.atom y) - 1) + (leverageOf (axisDoubleDesign.atom z) - 1)
      < 2 * (axisDoubleDesign.weight y + axisDoubleDesign.weight z)
          * pairGapMinor (axisDoubleDesign.atom y) (axisDoubleDesign.atom z)
        + axisDoubleDesign.weight y * (leverageOf (axisDoubleDesign.atom z) - 1)
        + axisDoubleDesign.weight z * (leverageOf (axisDoubleDesign.atom y) - 1)) :=
  pairProducer_silent_of_uniform axisDoubleDesign axisDoubleDesign_weight
    axisDouble_leverage y z

/-! ## Part 3 — the capstone -/

/-- **THE PAIR PRODUCER IS NOT A COMPLETE LAW AT `(6,3)`.**  There is an all-heavy
`(6,3)` design that carries a dominating triple and at which the producer's firing
inequality fails at every one of its thirty ordered pairs.

This is a kernel witness, not a measurement.  No sharpening of the off-pair moment
that only rescales or discards terms can reach `Gtz.GtzWeighted 6 3`, because the
moment itself is strictly negative at every pair of the whole uniform family. -/
theorem pairProducer_not_complete :
    ∃ D : WeightedDesign 6 3, AllHeavy D
      ∧ (∃ triple : Finset (Fin 6), triple.card = 3 ∧ Dominates D triple)
      ∧ ∀ y z : Fin 6,
          ¬ ((leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1)
            < 2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
              + D.weight y * (leverageOf (D.atom z) - 1)
              + D.weight z * (leverageOf (D.atom y) - 1)) :=
  ⟨axisDoubleDesign, axisDouble_allHeavy,
    ⟨{0, 2, 4}, by decide, axisDouble_dominates⟩, axisDouble_pairProducer_silent⟩

end Gtz
