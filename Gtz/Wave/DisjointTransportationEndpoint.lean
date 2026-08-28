/-
# One exact transportation-endpoint move on the disjoint swap grid

The disjoint coexistence residual produces a nonnegative `3 x 3` multiplier
grid.  Once its row and column marginals are fixed, every non-endpoint support
contains an alternating rectangle.  On such a rectangle one may move mass in
either of the two alternating directions.  Choosing the direction from the
actual four costs, and moving until the first edge is exhausted,

* preserves all two row and two column marginals;
* keeps every mass nonnegative;
* kills at least one support edge; and
* does not increase the linear cost.

This module proves that one-cycle step exactly.  Iterating it and enumerating
the resulting bipartite forests remain the finite residual; no fixed Monge
orientation is asserted.
-/
import Gtz.Wave.DisjointSwapCycle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE SCALAR FOUR-CYCLE ELIMINATION STEP.**  The four masses are ordered
as

```
  mass11  mass12
  mass21  mass22.
```

The returned masses have the same four marginals, one vanished entry, and no
larger cost for the supplied four (completely arbitrary) edge prices. -/
theorem exists_nonincreasing_transportation_fourCycle_move
    {mass11 mass12 mass21 mass22 : ℝ}
    (hmass11 : 0 < mass11) (hmass12 : 0 < mass12)
    (hmass21 : 0 < mass21) (hmass22 : 0 < mass22)
    (cost11 cost12 cost21 cost22 : ℝ) :
    ∃ next11 next12 next21 next22 : ℝ,
      0 ≤ next11 ∧ 0 ≤ next12 ∧ 0 ≤ next21 ∧ 0 ≤ next22
        ∧ next11 + next12 = mass11 + mass12
        ∧ next21 + next22 = mass21 + mass22
        ∧ next11 + next21 = mass11 + mass21
        ∧ next12 + next22 = mass12 + mass22
        ∧ (next11 = 0 ∨ next12 = 0 ∨ next21 = 0 ∨ next22 = 0)
        ∧ next11 * cost11 + next12 * cost12
              + next21 * cost21 + next22 * cost22
            ≤ mass11 * cost11 + mass12 * cost12
              + mass21 * cost21 + mass22 * cost22 := by
  by_cases hslope : cost11 + cost22 ≤ cost12 + cost21
  · by_cases hmasses : mass12 ≤ mass21
    · refine ⟨mass11 + mass12, 0, mass21 - mass12, mass22 + mass12,
        by positivity, le_rfl, sub_nonneg.mpr hmasses, by positivity,
        by ring, by ring, by ring, by ring, Or.inr (Or.inl rfl), ?_⟩
      nlinarith
    · have hmasses' : mass21 ≤ mass12 := le_of_not_ge hmasses
      refine ⟨mass11 + mass21, mass12 - mass21, 0, mass22 + mass21,
        by positivity, sub_nonneg.mpr hmasses', le_rfl, by positivity,
        by ring, by ring, by ring, by ring, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      nlinarith
  · have hslope' : cost12 + cost21 < cost11 + cost22 := lt_of_not_ge hslope
    by_cases hmasses : mass11 ≤ mass22
    · refine ⟨0, mass12 + mass11, mass21 + mass11, mass22 - mass11,
        le_rfl, by positivity, by positivity, sub_nonneg.mpr hmasses,
        by ring, by ring, by ring, by ring, Or.inl rfl, ?_⟩
      nlinarith
    · have hmasses' : mass22 ≤ mass11 := le_of_not_ge hmasses
      refine ⟨mass11 - mass22, mass12 + mass22, mass21 + mass22, 0,
        sub_nonneg.mpr hmasses', by positivity, by positivity, le_rfl,
        by ring, by ring, by ring, by ring, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      nlinarith

/-- **THE PAIRED-SWAP SPECIALIZATION.**  Apply the scalar move to the four
paired determinant readings on any two-by-two rectangle of the disjoint swap
grid.  No sign or orientation hypothesis is required: the configuration's own
four costs select the direction. -/
theorem exists_nonincreasing_pairedSwap_fourCycle_move
    {mass11 mass12 mass21 mass22 : ℝ}
    (hmass11 : 0 < mass11) (hmass12 : 0 < mass12)
    (hmass21 : 0 < mass21) (hmass22 : 0 < mass22)
    (firstForm secondForm : Matrix (Fin 3) (Fin 3) ℝ)
    (addedFirst addedSecond removedFirst removedSecond : Fin 3 → ℝ) :
    ∃ next11 next12 next21 next22 : ℝ,
      0 ≤ next11 ∧ 0 ≤ next12 ∧ 0 ≤ next21 ∧ 0 ≤ next22
        ∧ next11 + next12 = mass11 + mass12
        ∧ next21 + next22 = mass21 + mass22
        ∧ next11 + next21 = mass11 + mass21
        ∧ next12 + next22 = mass12 + mass22
        ∧ (next11 = 0 ∨ next12 = 0 ∨ next21 = 0 ∨ next22 = 0)
        ∧ next11 * pairedSwapDetSum firstForm secondForm addedFirst removedFirst
              + next12 * pairedSwapDetSum firstForm secondForm addedFirst removedSecond
              + next21 * pairedSwapDetSum firstForm secondForm addedSecond removedFirst
              + next22 * pairedSwapDetSum firstForm secondForm addedSecond removedSecond
            ≤ mass11 * pairedSwapDetSum firstForm secondForm addedFirst removedFirst
              + mass12 * pairedSwapDetSum firstForm secondForm addedFirst removedSecond
              + mass21 * pairedSwapDetSum firstForm secondForm addedSecond removedFirst
              + mass22 * pairedSwapDetSum firstForm secondForm addedSecond removedSecond := by
  exact exists_nonincreasing_transportation_fourCycle_move
    hmass11 hmass12 hmass21 hmass22
    (pairedSwapDetSum firstForm secondForm addedFirst removedFirst)
    (pairedSwapDetSum firstForm secondForm addedFirst removedSecond)
    (pairedSwapDetSum firstForm secondForm addedSecond removedFirst)
    (pairedSwapDetSum firstForm secondForm addedSecond removedSecond)

/-! ## The chordless six-cycle -/

/-- The minimum of three scalars, named for the six-cycle move. -/
def transportationMinThree (first second third : ℝ) : ℝ :=
  min first (min second third)

theorem transportationMinThree_le_first (first second third : ℝ) :
    transportationMinThree first second third ≤ first :=
  min_le_left _ _

theorem transportationMinThree_le_second (first second third : ℝ) :
    transportationMinThree first second third ≤ second :=
  le_trans (min_le_right _ _) (min_le_left _ _)

theorem transportationMinThree_le_third (first second third : ℝ) :
    transportationMinThree first second third ≤ third :=
  le_trans (min_le_right _ _) (min_le_right _ _)

theorem transportationMinThree_nonneg {first second third : ℝ}
    (hfirst : 0 ≤ first) (hsecond : 0 ≤ second) (hthird : 0 ≤ third) :
    0 ≤ transportationMinThree first second third := by
  exact le_min hfirst (le_min hsecond hthird)

theorem transportationMinThree_eq_one (first second third : ℝ) :
    transportationMinThree first second third = first
      ∨ transportationMinThree first second third = second
      ∨ transportationMinThree first second third = third := by
  rcases le_total first (min second third) with hfirst | hrest
  · exact Or.inl (min_eq_left hfirst)
  · rw [transportationMinThree, min_eq_right hrest]
    rcases le_total second third with hsecond | hthird
    · exact Or.inr (Or.inl (min_eq_left hsecond))
    · exact Or.inr (Or.inr (min_eq_right hthird))

/-- **THE CHORDLESS SIX-CYCLE ELIMINATION STEP.**  The supported edges are

```
  mass11  mass12     0
       0  mass22  mass23
  mass31       0  mass33.
```

The two alternating edge classes are `{11,22,33}` and `{12,23,31}`.  Move in
the cheaper direction until the minimum mass in the subtracted class vanishes.
All three row and column marginals survive, as does nonnegativity. -/
theorem exists_nonincreasing_transportation_sixCycle_move
    {mass11 mass12 mass22 mass23 mass33 mass31 : ℝ}
    (hmass11 : 0 < mass11) (hmass12 : 0 < mass12)
    (hmass22 : 0 < mass22) (hmass23 : 0 < mass23)
    (hmass33 : 0 < mass33) (hmass31 : 0 < mass31)
    (cost11 cost12 cost22 cost23 cost33 cost31 : ℝ) :
    ∃ next11 next12 next22 next23 next33 next31 : ℝ,
      0 ≤ next11 ∧ 0 ≤ next12 ∧ 0 ≤ next22
        ∧ 0 ≤ next23 ∧ 0 ≤ next33 ∧ 0 ≤ next31
        ∧ next11 + next12 = mass11 + mass12
        ∧ next22 + next23 = mass22 + mass23
        ∧ next33 + next31 = mass33 + mass31
        ∧ next11 + next31 = mass11 + mass31
        ∧ next12 + next22 = mass12 + mass22
        ∧ next23 + next33 = mass23 + mass33
        ∧ (next11 = 0 ∨ next12 = 0 ∨ next22 = 0
          ∨ next23 = 0 ∨ next33 = 0 ∨ next31 = 0)
        ∧ next11 * cost11 + next12 * cost12 + next22 * cost22
              + next23 * cost23 + next33 * cost33 + next31 * cost31
            ≤ mass11 * cost11 + mass12 * cost12 + mass22 * cost22
              + mass23 * cost23 + mass33 * cost33 + mass31 * cost31 := by
  by_cases hslope : cost11 + cost22 + cost33 ≤ cost12 + cost23 + cost31
  · set step := transportationMinThree mass12 mass23 mass31 with hstep
    have hstepNonneg : 0 ≤ step := by
      rw [hstep]
      exact transportationMinThree_nonneg hmass12.le hmass23.le hmass31.le
    have hstep12 : step ≤ mass12 := by
      rw [hstep]
      exact transportationMinThree_le_first _ _ _
    have hstep23 : step ≤ mass23 := by
      rw [hstep]
      exact transportationMinThree_le_second _ _ _
    have hstep31 : step ≤ mass31 := by
      rw [hstep]
      exact transportationMinThree_le_third _ _ _
    have hzero := transportationMinThree_eq_one mass12 mass23 mass31
    rw [← hstep] at hzero
    refine ⟨mass11 + step, mass12 - step, mass22 + step, mass23 - step,
      mass33 + step, mass31 - step,
      by positivity, sub_nonneg.mpr hstep12, by positivity,
      sub_nonneg.mpr hstep23, by positivity, sub_nonneg.mpr hstep31,
      by ring, by ring, by ring, by ring, by ring, by ring, ?_, ?_⟩
    · rcases hzero with hzero | hzero | hzero
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))
    · nlinarith
  · have hslope' : cost12 + cost23 + cost31 < cost11 + cost22 + cost33 :=
      lt_of_not_ge hslope
    set step := transportationMinThree mass11 mass22 mass33 with hstep
    have hstepNonneg : 0 ≤ step := by
      rw [hstep]
      exact transportationMinThree_nonneg hmass11.le hmass22.le hmass33.le
    have hstep11 : step ≤ mass11 := by
      rw [hstep]
      exact transportationMinThree_le_first _ _ _
    have hstep22 : step ≤ mass22 := by
      rw [hstep]
      exact transportationMinThree_le_second _ _ _
    have hstep33 : step ≤ mass33 := by
      rw [hstep]
      exact transportationMinThree_le_third _ _ _
    have hzero := transportationMinThree_eq_one mass11 mass22 mass33
    rw [← hstep] at hzero
    refine ⟨mass11 - step, mass12 + step, mass22 - step, mass23 + step,
      mass33 - step, mass31 + step,
      sub_nonneg.mpr hstep11, by positivity, sub_nonneg.mpr hstep22,
      by positivity, sub_nonneg.mpr hstep33, by positivity,
      by ring, by ring, by ring, by ring, by ring, by ring, ?_, ?_⟩
    · rcases hzero with hzero | hzero | hzero
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
    · nlinarith

end Gtz
