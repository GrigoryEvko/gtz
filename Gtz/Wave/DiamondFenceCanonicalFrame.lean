/-
# The canonical diamond frame and the full fence obstruction

This module supplies the coordinate transport left open by
`Gtz.Wave.DiamondFenceTwoRayObstruction`.  An orthogonal representative of the
uniform `(5,3)` diamond has five atom lines

```
(0,0,sqrt 2),
(sqrt 10/2,0, sqrt 3/2),  (0,sqrt 10/2, sqrt 3/2),
(sqrt 10/2,0,-sqrt 3/2),  (0,sqrt 10/2,-sqrt 3/2).
```

For a proposed sixth atom `v`, put
`q = sqrt 10 * sqrt 3 * v₂`.  The five strict pair minors and six selected
mixed-triple determinants are exactly the thirteen scalar inequalities of
`Gtz.diamondFence_canonical_twoRay_false`.  Thus the two extreme-ray
overshoots cannot coexist with the caps and strict pair family.

The theorem here is a static, exact fence obstruction.  The differential
statement that a genuine escaping tie must overshoot both KKT rays is still a
separate first-order interface.
-/
import Gtz.Wave.DiamondFenceTwoRayObstruction
import Gtz.Design.TripleGramSylvester

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Gtz

open Matrix

/-- A simple orthogonal representative of the five diamond atom lines. -/
noncomputable def diamondFenceAtom : Fin 5 → Fin 3 → ℝ :=
  ![![0, 0, Real.sqrt 2],
    ![Real.sqrt 10 / 2, 0, Real.sqrt 3 / 2],
    ![0, Real.sqrt 10 / 2, Real.sqrt 3 / 2],
    ![Real.sqrt 10 / 2, 0, -(Real.sqrt 3 / 2)],
    ![0, Real.sqrt 10 / 2, -(Real.sqrt 3 / 2)]]

/-- The normal coordinate with all radicals cleared from the cap system. -/
noncomputable def diamondFenceNormalCoord (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt 10 * Real.sqrt 3 * v 2

theorem diamondFence_sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

theorem diamondFence_sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

theorem diamondFence_sqrt_ten_sq : Real.sqrt 10 ^ 2 = 10 :=
  Real.sq_sqrt (by norm_num)

theorem diamondFence_sqrt_three_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, diamondFence_sqrt_three_sq]

theorem diamondFence_sqrt_three_fourth : Real.sqrt 3 ^ 4 = 9 := by
  rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, diamondFence_sqrt_three_sq]
  norm_num

theorem diamondFence_sqrt_ten_cube : Real.sqrt 10 ^ 3 = 10 * Real.sqrt 10 := by
  rw [pow_succ, diamondFence_sqrt_ten_sq]

theorem diamondFence_sqrt_ten_fourth : Real.sqrt 10 ^ 4 = 100 := by
  rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, diamondFence_sqrt_ten_sq]
  norm_num

/-- The canonical atom frame is Parseval at uniform weight `1/5`. -/
theorem diamondFenceAtom_uniform_parseval :
    ∑ i : Fin 5, (1 / 5 : ℝ) • atomMatrix (diamondFenceAtom i) = 1 := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [diamondFenceAtom, atomMatrix, Fin.sum_univ_five,
      diamondFence_sqrt_two_sq, diamondFence_sqrt_three_sq,
      diamondFence_sqrt_ten_sq] <;>
    ring_nf <;>
    simp [diamondFence_sqrt_two_sq, diamondFence_sqrt_three_sq,
      diamondFence_sqrt_ten_sq] <;> ring

/-- The canonical orthogonal representative, packaged as a weighted design. -/
noncomputable def diamondFenceDesign : WeightedDesign 5 3 where
  atom := diamondFenceAtom
  weight := fun _ => 1 / 5
  weight_pos := by intro _; norm_num
  weight_sum_one := by simp [Fin.sum_univ_five]
  isParseval := diamondFenceAtom_uniform_parseval

@[simp] theorem diamondFenceDesign_atom : diamondFenceDesign.atom = diamondFenceAtom := rfl

@[simp] theorem diamondFenceDesign_weight (i : Fin 5) : diamondFenceDesign.weight i = 1 / 5 := rfl

/-- Clearing the normal coordinate squares gives `q² = 30 z²`. -/
theorem diamondFenceNormalCoord_sq (v : Fin 3 → ℝ) :
    diamondFenceNormalCoord v ^ 2 = 30 * (v 2) ^ 2 := by
  rw [diamondFenceNormalCoord]
  ring_nf
  rw [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq]
  ring

/-! ## Pair-minor coordinates -/

/-- The spine pair minor. -/
theorem thirty_mul_pairGapMinor_diamondFence_spine (v : Fin 3 → ℝ) :
    30 * pairGapMinor v (diamondFenceAtom 0)
      = 30 * (v 0) ^ 2 + 30 * (v 1) ^ 2 - diamondFenceNormalCoord v ^ 2 - 30 := by
  simp only [pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [diamondFenceNormalCoord_sq]
  nlinarith [diamondFence_sqrt_two_sq]

/-- The positive-normal first rim atom. -/
theorem twenty_mul_pairGapMinor_diamondFence_one (v : Fin 3 → ℝ) :
    20 * pairGapMinor v (diamondFenceAtom 1)
      = -5 * (v 0) ^ 2 - 10 * (v 0) * diamondFenceNormalCoord v
        + 45 * (v 1) ^ 2 + diamondFenceNormalCoord v ^ 2 - 45 := by
  simp [pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-- The positive-normal second rim atom. -/
theorem twenty_mul_pairGapMinor_diamondFence_two (v : Fin 3 → ℝ) :
    20 * pairGapMinor v (diamondFenceAtom 2)
      = 45 * (v 0) ^ 2 - 5 * (v 1) ^ 2
        - 10 * (v 1) * diamondFenceNormalCoord v
        + diamondFenceNormalCoord v ^ 2 - 45 := by
  simp [pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-- The negative-normal first rim atom. -/
theorem twenty_mul_pairGapMinor_diamondFence_three (v : Fin 3 → ℝ) :
    20 * pairGapMinor v (diamondFenceAtom 3)
      = -5 * (v 0) ^ 2 + 10 * (v 0) * diamondFenceNormalCoord v
        + 45 * (v 1) ^ 2 + diamondFenceNormalCoord v ^ 2 - 45 := by
  simp [pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-- The negative-normal second rim atom. -/
theorem twenty_mul_pairGapMinor_diamondFence_four (v : Fin 3 → ℝ) :
    20 * pairGapMinor v (diamondFenceAtom 4)
      = 45 * (v 0) ^ 2 - 5 * (v 1) ^ 2
        + 10 * (v 1) * diamondFenceNormalCoord v
        + diamondFenceNormalCoord v ^ 2 - 45 := by
  simp [pairGapMinor, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-! ## Mixed-triple cap coordinates -/

/-- The same-second-rim cap. -/
theorem thirty_mul_tripleGapDet_diamondFence_two_four (v : Fin 3 → ℝ) :
    30 * tripleGapDet (diamondFenceAtom 2) (diamondFenceAtom 4) v
      = 60 * (v 0) ^ 2 - 15 * (v 1) ^ 2
        - 4 * diamondFenceNormalCoord v ^ 2 - 60 := by
  simp [tripleGapDet, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-- The same-first-rim cap. -/
theorem thirty_mul_tripleGapDet_diamondFence_one_three (v : Fin 3 → ℝ) :
    30 * tripleGapDet (diamondFenceAtom 1) (diamondFenceAtom 3) v
      = 60 * (v 1) ^ 2 - 15 * (v 0) ^ 2
        - 4 * diamondFenceNormalCoord v ^ 2 - 60 := by
  simp [tripleGapDet, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-- Cross-rim cap `(-,+,+)`. -/
theorem forty_mul_tripleGapDet_diamondFence_one_two (v : Fin 3 → ℝ) :
    40 * tripleGapDet (diamondFenceAtom 1) (diamondFenceAtom 2) v
      = -3 * (15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 - 50 * (v 0) * (v 1)
        + 10 * diamondFenceNormalCoord v * (v 0)
        + 10 * diamondFenceNormalCoord v * (v 1)
        - diamondFenceNormalCoord v ^ 2 + 60) := by
  simp [tripleGapDet, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-- Cross-rim cap `(+,+,-)`. -/
theorem forty_mul_tripleGapDet_diamondFence_one_four (v : Fin 3 → ℝ) :
    40 * tripleGapDet (diamondFenceAtom 1) (diamondFenceAtom 4) v
      = -3 * (15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 + 50 * (v 0) * (v 1)
        + 10 * diamondFenceNormalCoord v * (v 0)
        - 10 * diamondFenceNormalCoord v * (v 1)
        - diamondFenceNormalCoord v ^ 2 + 60) := by
  simp [tripleGapDet, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-- Cross-rim cap `(+,-,+)`. -/
theorem forty_mul_tripleGapDet_diamondFence_two_three (v : Fin 3 → ℝ) :
    40 * tripleGapDet (diamondFenceAtom 2) (diamondFenceAtom 3) v
      = -3 * (15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 + 50 * (v 0) * (v 1)
        - 10 * diamondFenceNormalCoord v * (v 0)
        + 10 * diamondFenceNormalCoord v * (v 1)
        - diamondFenceNormalCoord v ^ 2 + 60) := by
  simp [tripleGapDet, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-- Cross-rim cap `(-,-,-)`. -/
theorem forty_mul_tripleGapDet_diamondFence_three_four (v : Fin 3 → ℝ) :
    40 * tripleGapDet (diamondFenceAtom 3) (diamondFenceAtom 4) v
      = -3 * (15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 - 50 * (v 0) * (v 1)
        - 10 * diamondFenceNormalCoord v * (v 0)
        - 10 * diamondFenceNormalCoord v * (v 1)
        - diamondFenceNormalCoord v ^ 2 + 60) := by
  simp [tripleGapDet, leverageOf, dotProduct, Fin.sum_univ_three,
    diamondFenceAtom, diamondFenceNormalCoord] <;>
  ring_nf <;>
  simp [diamondFence_sqrt_three_sq, diamondFence_sqrt_ten_sq,
    diamondFence_sqrt_three_cube, diamondFence_sqrt_three_fourth,
    diamondFence_sqrt_ten_cube, diamondFence_sqrt_ten_fourth] <;> ring

/-! ## The two extreme KKT-ray forms -/

/-- One extreme ray of the diamond KKT multiplier cone. -/
noncomputable def diamondFenceRayPlus : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 4, 1 / 12, 0;
     1 / 12, 1 / 4, 0;
     0, 0, 1 / 2]

/-- The other extreme ray; the off-diagonal rim sign is reversed. -/
noncomputable def diamondFenceRayMinus : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 4, -(1 / 12), 0;
     -(1 / 12), 1 / 4, 0;
     0, 0, 1 / 2]

theorem sixty_mul_diamondFenceRayPlus_form (v : Fin 3 → ℝ) :
    60 * (v ⬝ᵥ (diamondFenceRayPlus *ᵥ v))
      = 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 + 10 * (v 0) * (v 1)
        + diamondFenceNormalCoord v ^ 2 := by
  simp [diamondFenceRayPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [diamondFenceNormalCoord_sq]
  ring

theorem sixty_mul_diamondFenceRayMinus_form (v : Fin 3 → ℝ) :
    60 * (v ⬝ᵥ (diamondFenceRayMinus *ᵥ v))
      = 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 - 10 * (v 0) * (v 1)
        + diamondFenceNormalCoord v ^ 2 := by
  simp [diamondFenceRayMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [diamondFenceNormalCoord_sq]
  ring

/-! ## Assembly -/

/-- **THE STATIC CANONICAL DIAMOND FENCE IS CLOSED.**  A proposed sixth atom
cannot simultaneously satisfy both extreme KKT-ray overshoots, the six
selected mixed-triple caps, and strict pair minors against all five diamond
atoms. -/
theorem diamondFenceAtom_no_twoRay_escape
    (v : Fin 3 → ℝ)
    (hoverPlus :
      60 ≤ 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2
        + 10 * (v 0) * (v 1) + diamondFenceNormalCoord v ^ 2)
    (hoverMinus :
      60 ≤ 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2
        - 10 * (v 0) * (v 1) + diamondFenceNormalCoord v ^ 2)
    (hc24 : tripleGapDet (diamondFenceAtom 2) (diamondFenceAtom 4) v ≤ 0)
    (hc13 : tripleGapDet (diamondFenceAtom 1) (diamondFenceAtom 3) v ≤ 0)
    (hc12 : tripleGapDet (diamondFenceAtom 1) (diamondFenceAtom 2) v ≤ 0)
    (hc14 : tripleGapDet (diamondFenceAtom 1) (diamondFenceAtom 4) v ≤ 0)
    (hc23 : tripleGapDet (diamondFenceAtom 2) (diamondFenceAtom 3) v ≤ 0)
    (hc34 : tripleGapDet (diamondFenceAtom 3) (diamondFenceAtom 4) v ≤ 0)
    (hpair : ∀ i : Fin 5, 0 < pairGapMinor v (diamondFenceAtom i)) : False := by
  have hsX : 60 * (v 0) ^ 2 - 15 * (v 1) ^ 2
      - 4 * diamondFenceNormalCoord v ^ 2 ≤ 60 := by
    nlinarith [thirty_mul_tripleGapDet_diamondFence_two_four v]
  have hsY : 60 * (v 1) ^ 2 - 15 * (v 0) ^ 2
      - 4 * diamondFenceNormalCoord v ^ 2 ≤ 60 := by
    nlinarith [thirty_mul_tripleGapDet_diamondFence_one_three v]
  have hNPP : 0 ≤ 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 - 50 * (v 0) * (v 1)
      + 10 * diamondFenceNormalCoord v * (v 0)
      + 10 * diamondFenceNormalCoord v * (v 1)
      - diamondFenceNormalCoord v ^ 2 + 60 := by
    nlinarith [forty_mul_tripleGapDet_diamondFence_one_two v]
  have hPPN : 0 ≤ 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 + 50 * (v 0) * (v 1)
      + 10 * diamondFenceNormalCoord v * (v 0)
      - 10 * diamondFenceNormalCoord v * (v 1)
      - diamondFenceNormalCoord v ^ 2 + 60 := by
    nlinarith [forty_mul_tripleGapDet_diamondFence_one_four v]
  have hPNP : 0 ≤ 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 + 50 * (v 0) * (v 1)
      - 10 * diamondFenceNormalCoord v * (v 0)
      + 10 * diamondFenceNormalCoord v * (v 1)
      - diamondFenceNormalCoord v ^ 2 + 60 := by
    nlinarith [forty_mul_tripleGapDet_diamondFence_two_three v]
  have hNNN : 0 ≤ 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2 - 50 * (v 0) * (v 1)
      - 10 * diamondFenceNormalCoord v * (v 0)
      - 10 * diamondFenceNormalCoord v * (v 1)
      - diamondFenceNormalCoord v ^ 2 + 60 := by
    nlinarith [forty_mul_tripleGapDet_diamondFence_three_four v]
  have hp0 : 30 < 30 * (v 0) ^ 2 + 30 * (v 1) ^ 2
      - diamondFenceNormalCoord v ^ 2 := by
    nlinarith [thirty_mul_pairGapMinor_diamondFence_spine v, hpair 0]
  have hp1 : 45 < -5 * (v 0) ^ 2 - 10 * (v 0) * diamondFenceNormalCoord v
      + 45 * (v 1) ^ 2 + diamondFenceNormalCoord v ^ 2 := by
    nlinarith [twenty_mul_pairGapMinor_diamondFence_one v, hpair 1]
  have hp2 : 45 < 45 * (v 0) ^ 2 - 5 * (v 1) ^ 2
      - 10 * (v 1) * diamondFenceNormalCoord v + diamondFenceNormalCoord v ^ 2 := by
    nlinarith [twenty_mul_pairGapMinor_diamondFence_two v, hpair 2]
  have hp3 : 45 < -5 * (v 0) ^ 2 + 10 * (v 0) * diamondFenceNormalCoord v
      + 45 * (v 1) ^ 2 + diamondFenceNormalCoord v ^ 2 := by
    nlinarith [twenty_mul_pairGapMinor_diamondFence_three v, hpair 3]
  have hp4 : 45 < 45 * (v 0) ^ 2 - 5 * (v 1) ^ 2
      + 10 * (v 1) * diamondFenceNormalCoord v + diamondFenceNormalCoord v ^ 2 := by
    nlinarith [twenty_mul_pairGapMinor_diamondFence_four v, hpair 4]
  exact diamondFence_canonical_twoRay_false hoverPlus hoverMinus hsX hsY
    hNPP hPPN hPNP hNNN hp0 hp3 hp1 hp4 hp2

/-- The same obstruction with the two overshoots stated directly as readings
of the two extreme-ray matrices. -/
theorem diamondFenceAtom_no_twoRay_escape_of_rayForms
    (v : Fin 3 → ℝ)
    (hoverPlus : 1 ≤ v ⬝ᵥ (diamondFenceRayPlus *ᵥ v))
    (hoverMinus : 1 ≤ v ⬝ᵥ (diamondFenceRayMinus *ᵥ v))
    (hc24 : tripleGapDet (diamondFenceAtom 2) (diamondFenceAtom 4) v ≤ 0)
    (hc13 : tripleGapDet (diamondFenceAtom 1) (diamondFenceAtom 3) v ≤ 0)
    (hc12 : tripleGapDet (diamondFenceAtom 1) (diamondFenceAtom 2) v ≤ 0)
    (hc14 : tripleGapDet (diamondFenceAtom 1) (diamondFenceAtom 4) v ≤ 0)
    (hc23 : tripleGapDet (diamondFenceAtom 2) (diamondFenceAtom 3) v ≤ 0)
    (hc34 : tripleGapDet (diamondFenceAtom 3) (diamondFenceAtom 4) v ≤ 0)
    (hpair : ∀ i : Fin 5, 0 < pairGapMinor v (diamondFenceAtom i)) : False := by
  have hplus := sixty_mul_diamondFenceRayPlus_form v
  have hminus := sixty_mul_diamondFenceRayMinus_form v
  have hoverPlus' :
      60 ≤ 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2
        + 10 * (v 0) * (v 1) + diamondFenceNormalCoord v ^ 2 := by
    have hscaled : 60 ≤ 60 * (v ⬝ᵥ (diamondFenceRayPlus *ᵥ v)) := by
      nlinarith
    linarith
  have hoverMinus' :
      60 ≤ 15 * (v 0) ^ 2 + 15 * (v 1) ^ 2
        - 10 * (v 0) * (v 1) + diamondFenceNormalCoord v ^ 2 := by
    have hscaled : 60 ≤ 60 * (v ⬝ᵥ (diamondFenceRayMinus *ᵥ v)) := by
      nlinarith
    linarith
  exact diamondFenceAtom_no_twoRay_escape v hoverPlus' hoverMinus'
    hc24 hc13 hc12 hc14 hc23 hc34 hpair

end Gtz
