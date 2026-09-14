import Gtz.Wave.IntegerRefuterWitnesses
import Gtz.Wave.IcosahedronPivotPlane

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

/-!
# The sign-blind pair closure is false: a kernel refuter

`Gtz.AtomBlindPairClosed` says that every blocked datum carries a heavy pivot and a pair with
two deflated diagonals that beat the square of the sign-blind bound
`|P'_cd| + theta |v_c| |v_d|`.  The record of 2026-09-13 found an exact rational class-58 chart
at mass `999999/1000000` where no pair passes at any heavy pivot.  This module lands a smaller
witness of the same shape and refutes the Prop in the kernel.

## The witness

Six integer directions `(39,-8,-5)`, `(26,30,-4)`, `(12,-38,-1)`, `(-13,15,35)`, `(0,22,-33)`,
`(26,7,30)`, the unique rational frame weights `w` with `sum w_c h_c h_c^T = I`, and scales of
denominator `10000` with total `9999/10000`.  The frame is the square-root frame
`sqrt(w_c) h_c` of `Gtz.IntegerRefuterWitnesses`.  At that frame:

* every pivot is heavy, with shifted diagonal between `0.29` and `0.36`,
* every pivot is blocked, with a spike budget slack of at least `0.10`,
* at every pivot and every pair of the other five slots the square of the sign-blind bound is
  larger than the product of the two deflated diagonals.  The least gap is `0.0089`, at pivot
  `4` and the pair `{1, 3}`.

So the conclusion of `Gtz.AtomBlindPairClosed` fails at every one of its one hundred and
twenty choices of pivot and ordered pair, and the Prop is false.

## The dictionary

Every quantity of the sign-blind cell is a rational expression in the frame weights, in the
scales and in the integer Gram of the directions, once the square roots pair up.  Layer 0
states this for any square-root frame: the kernel spike, the spike weight, the deflated
diagonal, the projected Gram and the square of the sign-blind bound.  The absolute values of
the bound carry the square roots as a common positive factor.

## What is landed

* Layer 0: the dictionary of the deflated plane under `Gtz.sqrtFrame`.
* Layer 1: the witness, its frame law, its heavy and blocked pivots.
* `Gtz.not_atomBlindPairClosed`.

## What is NOT claimed

Nothing here speaks about `Gtz.AtomBlockedPairClosed` or about `Gtz.AtomPivotPairClosed`.
At the witness the exact cell passes through acute pairs at every pivot, so the blocked
residue holds there.  The refutation only removes the sign-blind cell as a road to it.
-/

namespace Gtz

open Matrix

/- The six-entry tables of this module are read at index five through the tree's
`Gtz.foilCons6_5`, as in `Gtz.IntegerRefuterWitnesses`. -/
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  foilCons6_5

/-! ## Layer 0 — the deflated plane of a square-root frame -/

/-- The absolute value of a real square root is the square root. -/
theorem abs_realSqrt (x : ℝ) : |Real.sqrt x| = Real.sqrt x :=
  abs_of_nonneg (Real.sqrt_nonneg x)

/-- The kernel spike of the square-root frame. -/
theorem kernelSpike_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (pivot slot : Fin slotCount) :
    kernelSpike (sqrtFrame weight ray) pivot slot
      = Real.sqrt (weight pivot) * Real.sqrt (weight slot) * (ray pivot ⬝ᵥ ray slot) :=
  atomGram_sqrtFrame weight ray pivot slot

/-- The spike weight of the square-root frame is rational. -/
theorem pivotSpikeWeight_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ) (pivot : Fin slotCount)
    (hpivot : 0 ≤ weight pivot) :
    pivotSpikeWeight (sqrtFrame weight ray) scale pivot
      = scale pivot / (weight pivot * (ray pivot ⬝ᵥ ray pivot)
          * (weight pivot * (ray pivot ⬝ᵥ ray pivot) - scale pivot)) := by
  rw [pivotSpikeWeight, atomGram_sqrtFrame_self weight ray pivot hpivot,
    atomShiftedDiag_sqrtFrame weight ray scale pivot hpivot]

/-- **THE DEFLATED DIAGONAL OF THE SQUARE-ROOT FRAME IS RATIONAL.** -/
theorem deflatedGram_sqrtFrame_self {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (pivot slot : Fin slotCount) (hpivot : 0 ≤ weight pivot) (hslot : 0 ≤ weight slot) :
    deflatedGram (sqrtFrame weight ray) scale pivot slot slot
      = weight slot * (ray slot ⬝ᵥ ray slot)
        - weight pivot * weight slot * (ray pivot ⬝ᵥ ray slot) ^ 2
          / (weight pivot * (ray pivot ⬝ᵥ ray pivot) - scale pivot) := by
  rw [deflatedGram, atomGram_sqrtFrame_self weight ray slot hslot, atomGram_sqrtFrame,
    atomShiftedDiag_sqrtFrame weight ray scale pivot hpivot]
  have hrootPivot := Real.mul_self_sqrt hpivot
  have hrootSlot := Real.mul_self_sqrt hslot
  have hsq : Real.sqrt (weight pivot) * Real.sqrt (weight slot) * (ray pivot ⬝ᵥ ray slot)
        * (Real.sqrt (weight pivot) * Real.sqrt (weight slot) * (ray pivot ⬝ᵥ ray slot))
      = weight pivot * weight slot * (ray pivot ⬝ᵥ ray slot) ^ 2 := by
    linear_combination (Real.sqrt (weight slot) * Real.sqrt (weight slot)
      * (ray pivot ⬝ᵥ ray slot) ^ 2) * hrootPivot
      + (weight pivot * (ray pivot ⬝ᵥ ray slot) ^ 2) * hrootSlot
  rw [hsq]

/-- **THE PROJECTED GRAM OF THE SQUARE-ROOT FRAME.**  It carries the two square roots of
the pair as a common factor against a rational expression. -/
theorem projectedGram_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (pivot slotOne slotTwo : Fin slotCount)
    (hpivot : 0 < weight pivot) :
    projectedGram (sqrtFrame weight ray) pivot slotOne slotTwo
      = Real.sqrt (weight slotOne) * Real.sqrt (weight slotTwo)
        * (ray slotOne ⬝ᵥ ray slotTwo
          - (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)
            / (ray pivot ⬝ᵥ ray pivot)) := by
  rw [projectedGram, atomGram_sqrtFrame_self weight ray pivot hpivot.le, atomGram_sqrtFrame,
    atomGram_sqrtFrame, atomGram_sqrtFrame]
  have hrootPivot := Real.mul_self_sqrt hpivot.le
  have hfrac : Real.sqrt (weight pivot) * Real.sqrt (weight slotOne) * (ray pivot ⬝ᵥ ray slotOne)
        * (Real.sqrt (weight pivot) * Real.sqrt (weight slotTwo) * (ray pivot ⬝ᵥ ray slotTwo))
        / (weight pivot * (ray pivot ⬝ᵥ ray pivot))
      = Real.sqrt (weight slotOne) * Real.sqrt (weight slotTwo)
        * ((ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)
          / (ray pivot ⬝ᵥ ray pivot)) := by
    rw [show Real.sqrt (weight pivot) * Real.sqrt (weight slotOne) * (ray pivot ⬝ᵥ ray slotOne)
        * (Real.sqrt (weight pivot) * Real.sqrt (weight slotTwo) * (ray pivot ⬝ᵥ ray slotTwo))
        = weight pivot * (Real.sqrt (weight slotOne) * Real.sqrt (weight slotTwo)
          * ((ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo))) by
        linear_combination (Real.sqrt (weight slotOne) * Real.sqrt (weight slotTwo)
          * ((ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo))) * hrootPivot,
      mul_div_mul_left _ _ hpivot.ne', mul_div_assoc]
  rw [hfrac]
  ring

/-- The algebra of the sign-blind bound: the square roots pair up into the weights. -/
theorem blindBound_algebra (sp s1 s2 wp w1 w2 q x y θ : ℝ) (hp : sp * sp = wp)
    (h1 : s1 ^ 2 = w1) (h2 : s2 ^ 2 = w2) :
    (s1 * s2 * q + θ * (sp * s1 * x * (sp * s2 * y))) ^ 2
      = w1 * w2 * (q + θ * (wp * (x * y))) ^ 2 := by
  linear_combination (s2 ^ 2 * (q + θ * (wp * (x * y))) ^ 2) * h1
    + (w1 * (q + θ * (wp * (x * y))) ^ 2) * h2
    + ((2 * s1 * s2 * (q + θ * (wp * (x * y))) + s1 * s2 * θ * (x * y) * (sp * sp - wp))
        * (s1 * s2 * θ * (x * y))) * hp

/-- **THE SQUARE OF THE SIGN-BLIND BOUND OF THE SQUARE-ROOT FRAME IS RATIONAL.**  The bound
of a pair is the product of the two square roots of the pair against a rational expression in
the weights, the scales and the integer Gram, and its square is rational. -/
theorem blindBound_sqrtFrame {slotCount rank : ℕ} (weight : Fin slotCount → ℝ)
    (ray : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (pivot slotOne slotTwo : Fin slotCount) (hpivot : 0 < weight pivot)
    (hone : 0 ≤ weight slotOne) (htwo : 0 ≤ weight slotTwo) :
    (|projectedGram (sqrtFrame weight ray) pivot slotOne slotTwo|
        + pivotSpikeWeight (sqrtFrame weight ray) scale pivot
          * (|kernelSpike (sqrtFrame weight ray) pivot slotOne|
            * |kernelSpike (sqrtFrame weight ray) pivot slotTwo|)) ^ 2
      = weight slotOne * weight slotTwo
        * (|ray slotOne ⬝ᵥ ray slotTwo
              - (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo)
                / (ray pivot ⬝ᵥ ray pivot)|
            + scale pivot / (weight pivot * (ray pivot ⬝ᵥ ray pivot)
                * (weight pivot * (ray pivot ⬝ᵥ ray pivot) - scale pivot))
              * (weight pivot * (|ray pivot ⬝ᵥ ray slotOne| * |ray pivot ⬝ᵥ ray slotTwo|)))
          ^ 2 := by
  rw [projectedGram_sqrtFrame weight ray pivot slotOne slotTwo hpivot,
    kernelSpike_sqrtFrame, kernelSpike_sqrtFrame,
    pivotSpikeWeight_sqrtFrame weight ray scale pivot hpivot.le]
  simp only [abs_mul, abs_realSqrt]
  linear_combination blindBound_algebra (Real.sqrt (weight pivot)) (Real.sqrt (weight slotOne))
    (Real.sqrt (weight slotTwo)) (weight pivot) (weight slotOne) (weight slotTwo)
    |ray slotOne ⬝ᵥ ray slotTwo
      - (ray pivot ⬝ᵥ ray slotOne) * (ray pivot ⬝ᵥ ray slotTwo) / (ray pivot ⬝ᵥ ray pivot)|
    |ray pivot ⬝ᵥ ray slotOne| |ray pivot ⬝ᵥ ray slotTwo|
    (scale pivot / (weight pivot * (ray pivot ⬝ᵥ ray pivot)
      * (weight pivot * (ray pivot ⬝ᵥ ray pivot) - scale pivot)))
    (Real.mul_self_sqrt hpivot.le) (Real.sq_sqrt hone) (Real.sq_sqrt htwo)

/-! ## Layer 1 — the witness -/

/-- The six integer directions of the sign-blind refuter. -/
noncomputable def blindRefuterRay : Fin 6 → (Fin 3 → ℝ) :=
  ![![39, -8, -5], ![26, 30, -4], ![12, -38, -1], ![-13, 15, 35], ![0, 22, -33],
    ![26, 7, 30]]

/-- The frame weights of the sign-blind refuter: the unique solution of the six linear
equations `sum w_c h_c h_c^T = I`. -/
noncomputable def blindRefuterWeight : Fin 6 → ℝ :=
  ![4359700804 / 13923175755125, 14759 / 46254000, 29789 / 92918000,
    576410759 / 1836023176500, 22403 / 75262000, 47261242 / 153001931375]

/-- The scales of the sign-blind refuter, with total `9999 / 10000`. -/
noncomputable def blindRefuterScale : Fin 6 → ℝ :=
  ![1811 / 10000, 1683 / 10000, 1713 / 10000, 107 / 625, 1391 / 10000, 1689 / 10000]

/-- Every frame weight of the sign-blind refuter is positive. -/
theorem blindRefuterWeight_pos : ∀ slot, 0 < blindRefuterWeight slot := by
  intro slot
  fin_cases slot <;> norm_num [blindRefuterWeight]

/-- The frame weights of the sign-blind refuter are nonnegative. -/
theorem blindRefuterWeight_nonneg : ∀ slot, 0 ≤ blindRefuterWeight slot :=
  fun slot => (blindRefuterWeight_pos slot).le

/-- Every scale of the sign-blind refuter is positive. -/
theorem blindRefuterScale_pos : ∀ slot, 0 < blindRefuterScale slot := by
  intro slot
  fin_cases slot <;> norm_num [blindRefuterScale]

/-- The scales of the sign-blind refuter add up to `9999 / 10000`. -/
theorem blindRefuterScale_sum : (∑ slot, blindRefuterScale slot) = 9999 / 10000 := by
  simp [blindRefuterScale, Fin.sum_univ_six]
  norm_num

/-- The scale total of the sign-blind refuter is below one. -/
theorem blindRefuterScale_sum_lt_one : (∑ slot, blindRefuterScale slot) < 1 := by
  rw [blindRefuterScale_sum]
  norm_num

/-- **THE FRAME IDENTITY OF THE SIGN-BLIND REFUTER**, in bilinear form. -/
theorem blindRefuter_bilinear : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, blindRefuterWeight slot
      * ((blindRefuterRay slot ⬝ᵥ probe) * (blindRefuterRay slot ⬝ᵥ direction)))
      = probe ⬝ᵥ direction := by
  intro probe direction
  simp only [blindRefuterWeight, blindRefuterRay, dotProduct, Fin.sum_univ_six,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.tail_cons, Fin.isValue]
  ring

/-- **THE SQUARE-ROOT FRAME OF THE SIGN-BLIND REFUTER.** -/
noncomputable def blindRefuterFrame : Fin 6 → (Fin 3 → ℝ) :=
  sqrtFrame blindRefuterWeight blindRefuterRay

/-- The sign-blind refuter frame is a tight frame. -/
theorem blindRefuterFrame_frame : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, (blindRefuterFrame slot ⬝ᵥ probe) * (blindRefuterFrame slot ⬝ᵥ direction))
      = probe ⬝ᵥ direction :=
  sqrtFrame_frame_of_parseval blindRefuterWeight blindRefuterRay blindRefuterWeight_nonneg
    blindRefuter_bilinear

/-- The Gram diagonal of the sign-blind refuter frame. -/
theorem blindRefuterFrame_gram_self (slot : Fin 6) :
    atomGram blindRefuterFrame slot slot
      = blindRefuterWeight slot * (blindRefuterRay slot ⬝ᵥ blindRefuterRay slot) :=
  atomGram_sqrtFrame_self blindRefuterWeight blindRefuterRay slot (blindRefuterWeight_nonneg slot)

/-- The shifted diagonal of the sign-blind refuter frame. -/
theorem blindRefuterFrame_shiftedDiag (slot : Fin 6) :
    atomShiftedDiag blindRefuterFrame blindRefuterScale slot
      = blindRefuterWeight slot * (blindRefuterRay slot ⬝ᵥ blindRefuterRay slot)
        - blindRefuterScale slot :=
  atomShiftedDiag_sqrtFrame blindRefuterWeight blindRefuterRay blindRefuterScale slot
    (blindRefuterWeight_nonneg slot)

/-- **EVERY PIVOT OF THE SIGN-BLIND REFUTER IS HEAVY.** -/
theorem blindRefuterFrame_heavy : ∀ pivot : Fin 6,
    0 < atomShiftedDiag blindRefuterFrame blindRefuterScale pivot := by
  intro pivot
  rw [blindRefuterFrame_shiftedDiag]
  fin_cases pivot <;>
    norm_num [blindRefuterWeight, blindRefuterScale, blindRefuterRay, dotProduct,
      Fin.sum_univ_three]

/-- **THE SIGN-BLIND REFUTER IS BLOCKED**, in the form that the Prop consumes: every pivot of
positive shifted diagonal fails the spike budget. -/
theorem blindRefuterFrame_blocked : ∀ pivot : Fin 6,
    0 < atomShiftedDiag blindRefuterFrame blindRefuterScale pivot →
      atomShiftedDiag blindRefuterFrame blindRefuterScale pivot
        ≤ ((∑ slot, blindRefuterScale slot) - blindRefuterScale pivot)
            * atomShiftedDiag blindRefuterFrame blindRefuterScale pivot
          + 2 * blindRefuterScale pivot * (1 - atomGram blindRefuterFrame pivot pivot) := by
  intro pivot _
  rw [blindRefuterScale_sum, blindRefuterFrame_shiftedDiag, blindRefuterFrame_gram_self]
  fin_cases pivot <;>
    norm_num [blindRefuterWeight, blindRefuterScale, blindRefuterRay, dotProduct,
      Fin.sum_univ_three]

/-- The deflated diagonal of the sign-blind refuter frame, in rational form. -/
theorem blindRefuterFrame_deflatedDiag (pivot slot : Fin 6) :
    deflatedGram blindRefuterFrame blindRefuterScale pivot slot slot
      = blindRefuterWeight slot * (blindRefuterRay slot ⬝ᵥ blindRefuterRay slot)
        - blindRefuterWeight pivot * blindRefuterWeight slot
            * (blindRefuterRay pivot ⬝ᵥ blindRefuterRay slot) ^ 2
          / (blindRefuterWeight pivot * (blindRefuterRay pivot ⬝ᵥ blindRefuterRay pivot)
            - blindRefuterScale pivot) :=
  deflatedGram_sqrtFrame_self blindRefuterWeight blindRefuterRay blindRefuterScale pivot slot
    (blindRefuterWeight_nonneg pivot) (blindRefuterWeight_nonneg slot)

/-- The square of the sign-blind bound of the sign-blind refuter frame, in rational form. -/
theorem blindRefuterFrame_blindBound (pivot slotOne slotTwo : Fin 6) :
    (|projectedGram blindRefuterFrame pivot slotOne slotTwo|
        + pivotSpikeWeight blindRefuterFrame blindRefuterScale pivot
          * (|kernelSpike blindRefuterFrame pivot slotOne|
            * |kernelSpike blindRefuterFrame pivot slotTwo|)) ^ 2
      = blindRefuterWeight slotOne * blindRefuterWeight slotTwo
        * (|blindRefuterRay slotOne ⬝ᵥ blindRefuterRay slotTwo
              - (blindRefuterRay pivot ⬝ᵥ blindRefuterRay slotOne)
                * (blindRefuterRay pivot ⬝ᵥ blindRefuterRay slotTwo)
                / (blindRefuterRay pivot ⬝ᵥ blindRefuterRay pivot)|
            + blindRefuterScale pivot
                / (blindRefuterWeight pivot * (blindRefuterRay pivot ⬝ᵥ blindRefuterRay pivot)
                  * (blindRefuterWeight pivot * (blindRefuterRay pivot ⬝ᵥ blindRefuterRay pivot)
                    - blindRefuterScale pivot))
              * (blindRefuterWeight pivot
                * (|blindRefuterRay pivot ⬝ᵥ blindRefuterRay slotOne|
                  * |blindRefuterRay pivot ⬝ᵥ blindRefuterRay slotTwo|))) ^ 2 :=
  blindBound_sqrtFrame blindRefuterWeight blindRefuterRay blindRefuterScale pivot slotOne slotTwo
    (blindRefuterWeight_pos pivot) (blindRefuterWeight_nonneg slotOne)
    (blindRefuterWeight_nonneg slotTwo)

/-- **NO PAIR OF THE SIGN-BLIND REFUTER PASSES THE SIGN-BLIND CELL.**  At every pivot and
every ordered pair of the other five slots, the square of the sign-blind bound is at least the
product of the two deflated diagonals. -/
theorem blindRefuterFrame_no_blind_pair (pivot slotOne slotTwo : Fin 6) (hone : pivot ≠ slotOne)
    (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo) :
    ¬ ((|projectedGram blindRefuterFrame pivot slotOne slotTwo|
          + pivotSpikeWeight blindRefuterFrame blindRefuterScale pivot
            * (|kernelSpike blindRefuterFrame pivot slotOne|
              * |kernelSpike blindRefuterFrame pivot slotTwo|)) ^ 2
        < (deflatedGram blindRefuterFrame blindRefuterScale pivot slotOne slotOne
            - blindRefuterScale slotOne)
          * (deflatedGram blindRefuterFrame blindRefuterScale pivot slotTwo slotTwo
            - blindRefuterScale slotTwo)) := by
  rw [blindRefuterFrame_blindBound, blindRefuterFrame_deflatedDiag,
    blindRefuterFrame_deflatedDiag]
  fin_cases pivot <;> fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hone
      | exact absurd rfl htwo
      | exact absurd rfl hpair
      | norm_num [blindRefuterWeight, blindRefuterScale, blindRefuterRay, dotProduct,
          Fin.sum_univ_three]

/-- **THE SIGN-BLIND PAIR CLOSURE IS FALSE.**  The sign-blind refuter frame satisfies every
hypothesis of `Gtz.AtomBlindPairClosed`, and its conclusion fails at every pivot and every
pair. -/
theorem not_atomBlindPairClosed : ¬ AtomBlindPairClosed := by
  intro hblind
  obtain ⟨pivot, slotOne, slotTwo, hone, htwo, hpair, -, -, hbound⟩ :=
    hblind blindRefuterFrame blindRefuterScale blindRefuterScale_pos
      blindRefuterScale_sum_lt_one blindRefuterFrame_frame blindRefuterFrame_blocked
  exact blindRefuterFrame_no_blind_pair pivot slotOne slotTwo hone htwo hpair hbound

end Gtz
