import Gtz.Wave.SpikedRankTwoPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The argmax pivot — what the largest shifted diagonal buys

`Gtz.AtomLargestPivotPairClosed` asks the pivot of largest shifted diagonal `K_pp` to extend to
a deflated pair.  The numerics of 2026-09-11 found no failure in 20.4 million real charts, and
the trine, where every slot is such a pivot, refutes it over the complex numbers.  This module
lands what the maximality of `K_pp` buys as theorems, and it names the exact shape of the
residue that stays open.

**The pivot minor total.**  The pivot minors `m_c = K_pp K_cc - P_pc^2` of one pivot total
`K_pp (rank - W - K_pp) - P_pp (1 - P_pp)`, by the shifted diagonal total and the spike norm.
At the argmax pivot of a rank-three frame with scale mass `W < 1` the total is at least
`11/36`.

**Two good slots.**  At the argmax pivot at least two slots carry a positive pivot minor.  The
proof prices the total from below with `K_pp >= (3 - W)/6` and from above with
`m_c <= K_pp^2` at a good slot and `m_c <= 0` at a bad one, and the two prices collide.  The
count is sharp: the hunt of this module found charts with exactly two good slots at the argmax
pivot, and the rational refuter `Gtz.not_atomEveryPivotPairClosed` has a non-argmax pivot with
one.  With `P_pp < 1 - W/2` the same pricing gives three good slots.

**The good set contains the cross set.**  At the argmax pivot every slot whose shifted
diagonal exceeds its cross entry against the pivot is good, because `m_c >= K_cc^2 - P_pc^2`.

**The spike sits below the pivot.**  At any pivot with `1/3 < K_pp < 1` the spike trace
`w_p (1 - P_pp) / K_pp` is below `K_pp`, because `w_p (1 - P_pp) <= (1 - K_pp)^2 / 4 < K_pp^2`.
The argmax pivot has `K_pp > 1/3`, so the bound holds there without any further hypothesis, and
it fails at the refuter's pivot of shifted diagonal `1/20`.

**The energy form.**  The triple determinant through a pivot is the shifted diagonal of the
pivot against the pair minor of the other two slots, minus the ENERGY of the pivot against
that pair, `K_cc P_pd^2 + K_dd P_pc^2 - 2 P_pc P_pd P_cd`.  So the selected residue reads:
at the argmax pivot some pair of the other slots is positive definite and the energy of the
pivot against it is below `K_pp` times its minor.  `Gtz.AtomLargestPivotEnergyClosed` is that
reading, and it is equivalent to the pair residue by the two deflations of the triple
determinant, at the pivot and at the first slot of the pair.

**What did not close, with the witness.**  The pair extension total of the landed
`Gtz.atomTripleDet_pair_region_total_three` is negative at every pair of the icosahedron, at
`-0.052`, and at the argmax pivot of the rational refuter, at `-0.012`, although both work;
it is zero at every tight pair of the trine.  The top two slots by pivot minor fail as a pair
at the knife-edge witness of route A and at three to twenty-four percent of random charts.
The diagonal bound of the spike fails at the split ties.  The spike trace exceeds the diagonal
budget `1 - W + w_p` at a few charts per million.  No inequality in `K_pp`, the spike trace
and the spike norm separates the argmax pivot from the knife-edge failing pivot, because the
two differ by `0.07` percent of `K_pp` there.  So the mechanism is not a budget and not a
pricing, and the residue stays open in the energy form.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.sum_erase_atomPairMinor_eq` — **THE PIVOT MINOR TOTAL.**
* `Gtz.sum_erase_atomPairMinor_ge_of_argmax` — the total is at least `11/36` at the argmax
  pivot.
* `Gtz.atomPairMinor_ge_of_argmax`, `Gtz.atomPairMinor_pos_of_argmax_of_abs_lt` — the good
  set contains the cross set.
* `Gtz.two_le_card_filter_atomPairMinor_pos_of_argmax` — **TWO GOOD SLOTS.**
* `Gtz.three_le_card_filter_atomPairMinor_pos_of_argmax_of_diag_lt` — three good slots below
  the diagonal threshold.
* `Gtz.scale_mul_one_sub_diag_le_quarter_sq`, `Gtz.scale_mul_one_sub_diag_lt_sq_of_third`,
  `Gtz.spikeTrace_lt_shiftedDiag_of_third`, `Gtz.spikeTrace_lt_shiftedDiag_of_argmax` — **THE
  SPIKE SITS BELOW THE PIVOT.**
* `Gtz.atomPivotEnergy`, `Gtz.atomTripleDet_eq_shiftedDiag_mul_pairMinor_sub_energy`,
  `Gtz.atomTripleDet_pos_of_energy_lt` — **THE ENERGY FORM.**
* `Gtz.atomTripleDet_cycle`, `Gtz.atomPairMinor_swap` — the symmetries the deflations need.
* `Gtz.largestPivot_conclusion_of_energy` — the energy form gives the residue's conclusion.
* `Gtz.AtomLargestPivotEnergyClosed`, `Gtz.atomLargestPivotPairClosed_of_energy`,
  `Gtz.energy_of_atomLargestPivotPairClosed`, `Gtz.atomLargestPivotPairClosed_iff_energy`,
  `Gtz.gtzWeighted_six_three_of_largestPivotEnergy` — **THE SELECTED RESIDUE IN ENERGY FORM.**
-/

namespace Gtz

open Matrix

variable {slotCount rank : ℕ}

/-! ## Layer 0 — the pivot minor total -/

/-- **THE PIVOT MINOR TOTAL.**  The pivot minors of one pivot, summed over the other slots, are
the shifted diagonal of the pivot against the rank minus the scale mass minus that shifted
diagonal, minus the spike norm `P_pp (1 - P_pp)`. -/
theorem sum_erase_atomPairMinor_eq {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) (pivot : Fin slotCount) :
    (∑ slot ∈ Finset.univ.erase pivot, atomPairMinor atom scale pivot slot)
      = atomShiftedDiag atom scale pivot
          * ((rank : ℝ) - (∑ slot, scale slot) - atomShiftedDiag atom scale pivot)
        - atomGram atom pivot pivot * (1 - atomGram atom pivot pivot) := by
  classical
  have hsq := sum_erase_kernelSpike_sq hframe pivot
  simp only [kernelSpike] at hsq
  have herase : (∑ slot ∈ Finset.univ.erase pivot, atomShiftedDiag atom scale slot)
      = (∑ slot, atomShiftedDiag atom scale slot) - atomShiftedDiag atom scale pivot :=
    Finset.sum_erase_eq_sub (Finset.mem_univ pivot)
  rw [atomShiftedDiag_total hframe scale] at herase
  simp only [atomPairMinor]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, herase, hsq]

/-! ## Layer 1 — the argmax pivot of a rank-three frame on six slots -/

section ArgmaxSixThree

variable {atom : Fin 6 → (Fin 3 → ℝ)} {scale : Fin 6 → ℝ}

/-- **THE PIVOT MINOR FLOOR.**  At the argmax pivot the pivot minor total is at least `11/36`:
the total is `K_pp (3 - W - K_pp) - P_pp (1 - P_pp)`, the first term is at least
`5 (3 - W)^2 / 36 > 5/9` because `K_pp` lies between `(3 - W)/6` and one, and the second term
is at most one quarter. -/
theorem sum_erase_atomPairMinor_ge_of_argmax
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hscale : ∀ slot, 0 < scale slot) (hsmall : (∑ slot, scale slot) < 1) {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot) :
    11 / 36 ≤ ∑ slot ∈ Finset.univ.erase pivot, atomPairMinor atom scale pivot slot := by
  rw [sum_erase_atomPairMinor_eq hframe scale pivot]
  have hx := average_le_shiftedDiag_of_argmax hframe hmax
  have hlt := atomShiftedDiag_lt_one hframe hscale pivot
  have hP0 := atomGram_diag_nonneg atom pivot
  have hP1 := atomGram_diag_le_one hframe pivot
  push_cast
  have hprod : 0 ≤ (atomShiftedDiag atom scale pivot - (3 - ∑ slot, scale slot) / 6)
      * (5 * (3 - ∑ slot, scale slot) / 6 - atomShiftedDiag atom scale pivot) :=
    mul_nonneg (by linarith) (by linarith)
  have ha : 4 < (3 - ∑ slot, scale slot) ^ 2 := by nlinarith
  nlinarith [hprod, ha, sq_nonneg (atomGram atom pivot pivot - 1 / 2)]

/-- **THE GOOD SET CONTAINS THE CROSS SET.**  At the argmax pivot a slot of nonnegative shifted
diagonal has pivot minor at least its shifted diagonal squared minus its cross entry squared,
because `K_pp K_cc >= K_cc^2`. -/
theorem atomPairMinor_ge_of_argmax {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot)
    {slot : Fin 6} (hnonneg : 0 ≤ atomShiftedDiag atom scale slot) :
    atomShiftedDiag atom scale slot ^ 2 - atomGram atom pivot slot ^ 2
      ≤ atomPairMinor atom scale pivot slot := by
  simp only [atomPairMinor]
  nlinarith [mul_le_mul_of_nonneg_right (hmax slot) hnonneg]

/-- A slot whose shifted diagonal exceeds the absolute cross entry against the argmax pivot is
good. -/
theorem atomPairMinor_pos_of_argmax_of_abs_lt {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot)
    {slot : Fin 6} (hlt : |atomGram atom pivot slot| < atomShiftedDiag atom scale slot) :
    0 < atomPairMinor atom scale pivot slot := by
  have habs := abs_nonneg (atomGram atom pivot slot)
  have hsq : |atomGram atom pivot slot| ^ 2 < atomShiftedDiag atom scale slot ^ 2 := by
    nlinarith [habs, hlt]
  rw [sq_abs] at hsq
  have := atomPairMinor_ge_of_argmax hmax (le_trans habs hlt.le)
  linarith

/-- **TWO GOOD SLOTS.**  At the argmax pivot of a rank-three frame on six slots with positive
scales of total below one, at least two slots carry a positive pivot minor. -/
theorem two_le_card_filter_atomPairMinor_pos_of_argmax
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hscale : ∀ slot, 0 < scale slot) (hsmall : (∑ slot, scale slot) < 1) {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot) :
    2 ≤ ((Finset.univ.erase pivot).filter
      (fun slot => 0 < atomPairMinor atom scale pivot slot)).card := by
  classical
  have hx := average_le_shiftedDiag_of_argmax hframe hmax
  have hthird := shiftedDiag_pos_of_argmax hframe hsmall hmax
  have hx0 : 0 ≤ atomShiftedDiag atom scale pivot := by linarith
  have hlt := atomShiftedDiag_lt_one hframe hscale pivot
  have hP0 := atomGram_diag_nonneg atom pivot
  have hP1 := atomGram_diag_le_one hframe pivot
  have hw := hscale pivot
  have hxP : atomShiftedDiag atom scale pivot = atomGram atom pivot pivot - scale pivot := rfl
  have htot := sum_erase_atomPairMinor_eq hframe scale pivot
  push_cast at htot
  by_contra hcontra
  have hcard : ((Finset.univ.erase pivot).filter
      (fun slot => 0 < atomPairMinor atom scale pivot slot)).card ≤ 1 := by omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase pivot)
    (fun slot => 0 < atomPairMinor atom scale pivot slot) (atomPairMinor atom scale pivot)
  have hbad : (∑ slot ∈ (Finset.univ.erase pivot).filter
      (fun slot => ¬ 0 < atomPairMinor atom scale pivot slot),
        atomPairMinor atom scale pivot slot) ≤ 0 :=
    Finset.sum_nonpos fun slot hslot => not_lt.mp (Finset.mem_filter.mp hslot).2
  have hgood : (∑ slot ∈ (Finset.univ.erase pivot).filter
      (fun slot => 0 < atomPairMinor atom scale pivot slot), atomPairMinor atom scale pivot slot)
      ≤ (((Finset.univ.erase pivot).filter
          (fun slot => 0 < atomPairMinor atom scale pivot slot)).card : ℝ)
        * atomShiftedDiag atom scale pivot ^ 2 := by
    calc (∑ slot ∈ (Finset.univ.erase pivot).filter
          (fun slot => 0 < atomPairMinor atom scale pivot slot), atomPairMinor atom scale pivot slot)
        ≤ ∑ _slot ∈ (Finset.univ.erase pivot).filter
            (fun slot => 0 < atomPairMinor atom scale pivot slot),
              atomShiftedDiag atom scale pivot ^ 2 := by
          refine Finset.sum_le_sum fun slot _ => ?_
          simp only [atomPairMinor]
          nlinarith [mul_le_mul_of_nonneg_left (hmax slot) hx0, sq_nonneg (atomGram atom pivot slot)]
      _ = (((Finset.univ.erase pivot).filter
            (fun slot => 0 < atomPairMinor atom scale pivot slot)).card : ℝ)
          * atomShiftedDiag atom scale pivot ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcardR : (((Finset.univ.erase pivot).filter
      (fun slot => 0 < atomPairMinor atom scale pivot slot)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  have hsum : (∑ slot ∈ Finset.univ.erase pivot, atomPairMinor atom scale pivot slot)
      ≤ atomShiftedDiag atom scale pivot ^ 2 := by
    rw [← hsplit]
    nlinarith [hgood, hbad, hcardR, sq_nonneg (atomShiftedDiag atom scale pivot)]
  rw [htot] at hsum
  by_cases hleft : atomShiftedDiag atom scale pivot ≤ (3 - ∑ slot, scale slot) / 4
  · have hprod : 0 ≤ (atomShiftedDiag atom scale pivot - (3 - ∑ slot, scale slot) / 6)
        * (2 * (3 - ∑ slot, scale slot) / 3 - 2 * atomShiftedDiag atom scale pivot) :=
      mul_nonneg (by linarith) (by linarith)
    have ha : 4 < (3 - ∑ slot, scale slot) ^ 2 := by nlinarith
    nlinarith [hprod, ha, sq_nonneg (atomGram atom pivot pivot - 1 / 2), hsum]
  · push Not at hleft
    have hPpos : 0 < atomGram atom pivot pivot := by linarith
    have hprod : 0 < (atomGram atom pivot pivot - atomShiftedDiag atom scale pivot)
        * (2 * atomShiftedDiag atom scale pivot + 2 * atomGram atom pivot pivot
            - (3 - ∑ slot, scale slot)) :=
      mul_pos (by linarith) (by linarith)
    have hprod2 : 0 < atomGram atom pivot pivot * ((2 - ∑ slot, scale slot) - atomGram atom pivot pivot) :=
      mul_pos hPpos (by linarith)
    nlinarith [hprod, hprod2, hsum]

/-- **THREE GOOD SLOTS BELOW THE DIAGONAL THRESHOLD.**  At the argmax pivot with
`P_pp < 1 - W/2`, at least three slots carry a positive pivot minor. -/
theorem three_le_card_filter_atomPairMinor_pos_of_argmax_of_diag_lt
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hscale : ∀ slot, 0 < scale slot) (hsmall : (∑ slot, scale slot) < 1) {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot)
    (hdiag : atomGram atom pivot pivot < 1 - (∑ slot, scale slot) / 2) :
    3 ≤ ((Finset.univ.erase pivot).filter
      (fun slot => 0 < atomPairMinor atom scale pivot slot)).card := by
  classical
  have hx := average_le_shiftedDiag_of_argmax hframe hmax
  have hthird := shiftedDiag_pos_of_argmax hframe hsmall hmax
  have hx0 : 0 ≤ atomShiftedDiag atom scale pivot := by linarith
  have hlt := atomShiftedDiag_lt_one hframe hscale pivot
  have hP0 := atomGram_diag_nonneg atom pivot
  have hw := hscale pivot
  have hxP : atomShiftedDiag atom scale pivot = atomGram atom pivot pivot - scale pivot := rfl
  have htot := sum_erase_atomPairMinor_eq hframe scale pivot
  push_cast at htot
  by_contra hcontra
  have hcard : ((Finset.univ.erase pivot).filter
      (fun slot => 0 < atomPairMinor atom scale pivot slot)).card ≤ 2 := by omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase pivot)
    (fun slot => 0 < atomPairMinor atom scale pivot slot) (atomPairMinor atom scale pivot)
  have hbad : (∑ slot ∈ (Finset.univ.erase pivot).filter
      (fun slot => ¬ 0 < atomPairMinor atom scale pivot slot),
        atomPairMinor atom scale pivot slot) ≤ 0 :=
    Finset.sum_nonpos fun slot hslot => not_lt.mp (Finset.mem_filter.mp hslot).2
  have hgood : (∑ slot ∈ (Finset.univ.erase pivot).filter
      (fun slot => 0 < atomPairMinor atom scale pivot slot), atomPairMinor atom scale pivot slot)
      ≤ (((Finset.univ.erase pivot).filter
          (fun slot => 0 < atomPairMinor atom scale pivot slot)).card : ℝ)
        * atomShiftedDiag atom scale pivot ^ 2 := by
    calc (∑ slot ∈ (Finset.univ.erase pivot).filter
          (fun slot => 0 < atomPairMinor atom scale pivot slot), atomPairMinor atom scale pivot slot)
        ≤ ∑ _slot ∈ (Finset.univ.erase pivot).filter
            (fun slot => 0 < atomPairMinor atom scale pivot slot),
              atomShiftedDiag atom scale pivot ^ 2 := by
          refine Finset.sum_le_sum fun slot _ => ?_
          simp only [atomPairMinor]
          nlinarith [mul_le_mul_of_nonneg_left (hmax slot) hx0, sq_nonneg (atomGram atom pivot slot)]
      _ = (((Finset.univ.erase pivot).filter
            (fun slot => 0 < atomPairMinor atom scale pivot slot)).card : ℝ)
          * atomShiftedDiag atom scale pivot ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcardR : (((Finset.univ.erase pivot).filter
      (fun slot => 0 < atomPairMinor atom scale pivot slot)).card : ℝ) ≤ 2 := by
    exact_mod_cast hcard
  have hsum : (∑ slot ∈ Finset.univ.erase pivot, atomPairMinor atom scale pivot slot)
      ≤ 2 * atomShiftedDiag atom scale pivot ^ 2 := by
    rw [← hsplit]
    nlinarith [hgood, hbad, hcardR, sq_nonneg (atomShiftedDiag atom scale pivot)]
  rw [htot] at hsum
  have hPpos : 0 < atomGram atom pivot pivot := by linarith
  have hprod : 0 ≤ (atomGram atom pivot pivot - atomShiftedDiag atom scale pivot)
      * (3 * atomShiftedDiag atom scale pivot + 3 * atomGram atom pivot pivot
          - (3 - ∑ slot, scale slot)) :=
    mul_nonneg (by linarith) (by linarith)
  have hprod2 : 0 < atomGram atom pivot pivot
      * ((3 - ∑ slot, scale slot) - 1 - 2 * atomGram atom pivot pivot) :=
    mul_pos hPpos (by linarith)
  nlinarith [hprod, hprod2, hsum]

end ArgmaxSixThree

/-! ## Layer 2 — the spike sits below a pivot above one third -/

/-- The scale of a pivot against one minus its Gram diagonal is at most a quarter of the square
of one minus its shifted diagonal: the two factors `w_p` and `1 - P_pp` have sum `1 - K_pp`. -/
theorem scale_mul_one_sub_diag_le_quarter_sq (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) (pivot : Fin slotCount) :
    scale pivot * (1 - atomGram atom pivot pivot)
      ≤ (1 - atomShiftedDiag atom scale pivot) ^ 2 / 4 := by
  simp only [atomShiftedDiag]
  nlinarith [sq_nonneg (scale pivot - (1 - atomGram atom pivot pivot))]

/-- At a pivot with shifted diagonal strictly between one third and one, the scale against one
minus the Gram diagonal is below the square of the shifted diagonal. -/
theorem scale_mul_one_sub_diag_lt_sq_of_third (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hthird : 1 / 3 < atomShiftedDiag atom scale pivot) (hlt : atomShiftedDiag atom scale pivot < 1) :
    scale pivot * (1 - atomGram atom pivot pivot) < atomShiftedDiag atom scale pivot ^ 2 := by
  have h := scale_mul_one_sub_diag_le_quarter_sq atom scale pivot
  have hprod : 0 < (3 * atomShiftedDiag atom scale pivot - 1) * (atomShiftedDiag atom scale pivot + 1) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [h, hprod]

/-- **THE SPIKE SITS BELOW THE PIVOT.**  At a pivot with shifted diagonal strictly between one
third and one, the spike trace `w_p (1 - P_pp) / K_pp` is below `K_pp`. -/
theorem spikeTrace_lt_shiftedDiag_of_third {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0)
    (hthird : 1 / 3 < atomShiftedDiag atom scale pivot) (hlt : atomShiftedDiag atom scale pivot < 1) :
    pivotSpikeWeight atom scale pivot
        * (∑ slot ∈ Finset.univ.erase pivot, kernelSpike atom pivot slot ^ 2)
      < atomShiftedDiag atom scale pivot := by
  have hpos : 0 < atomShiftedDiag atom scale pivot := by linarith
  rw [pivotSpikeWeight_mul_sum_kernelSpike_sq hframe scale hdiag hpos.ne', div_lt_iff₀ hpos]
  have h := scale_mul_one_sub_diag_lt_sq_of_third atom scale hthird hlt
  rw [sq] at h
  exact h

/-- The spike sits below the argmax pivot of a rank-three frame on six slots. -/
theorem spikeTrace_lt_shiftedDiag_of_argmax {atom : Fin 6 → (Fin 3 → ℝ)} {scale : Fin 6 → ℝ}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hscale : ∀ slot, 0 < scale slot) (hsmall : (∑ slot, scale slot) < 1) {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot) :
    pivotSpikeWeight atom scale pivot
        * (∑ slot ∈ Finset.univ.erase pivot, kernelSpike atom pivot slot ^ 2)
      < atomShiftedDiag atom scale pivot := by
  have hthird := shiftedDiag_pos_of_argmax hframe hsmall hmax
  have hlt := atomShiftedDiag_lt_one hframe hscale pivot
  have hdiag : atomGram atom pivot pivot ≠ 0 := by
    have hw := hscale pivot
    simp only [atomShiftedDiag] at hthird
    exact ne_of_gt (by linarith)
  exact spikeTrace_lt_shiftedDiag_of_third hframe scale hdiag hthird hlt

/-! ## Layer 3 — the energy form of the triple determinant -/

/-- The ENERGY of a pivot against a pair: the adjugate form of the shifted pair block at the two
cross entries of the pivot. -/
def atomPivotEnergy (atom : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (pivot slotOne slotTwo : Fin slotCount) : ℝ :=
  atomShiftedDiag atom scale slotOne * atomGram atom pivot slotTwo ^ 2
    + atomShiftedDiag atom scale slotTwo * atomGram atom pivot slotOne ^ 2
    - 2 * atomGram atom pivot slotOne * atomGram atom pivot slotTwo * atomGram atom slotOne slotTwo

/-- **THE ENERGY FORM.**  The triple determinant through a pivot is the shifted diagonal of the
pivot against the pair minor of the two other slots, minus the energy of the pivot against that
pair: the cofactor expansion of the shifted block along the pivot. -/
theorem atomTripleDet_eq_shiftedDiag_mul_pairMinor_sub_energy (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) (pivot slotOne slotTwo : Fin slotCount) :
    atomTripleDet atom scale pivot slotOne slotTwo
      = atomShiftedDiag atom scale pivot * atomPairMinor atom scale slotOne slotTwo
        - atomPivotEnergy atom scale pivot slotOne slotTwo := by
  simp only [atomTripleDet, atomPairMinor, atomPivotEnergy]
  ring

/-- An energy below the shifted diagonal against the pair minor gives a positive triple
determinant. -/
theorem atomTripleDet_pos_of_energy_lt (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot slotOne slotTwo : Fin slotCount}
    (henergy : atomPivotEnergy atom scale pivot slotOne slotTwo
      < atomShiftedDiag atom scale pivot * atomPairMinor atom scale slotOne slotTwo) :
    0 < atomTripleDet atom scale pivot slotOne slotTwo := by
  rw [atomTripleDet_eq_shiftedDiag_mul_pairMinor_sub_energy]
  linarith

/-- The triple determinant is invariant under the cycle of its three slots. -/
theorem atomTripleDet_cycle (atom : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (slotOne slotTwo slotThree : Fin slotCount) :
    atomTripleDet atom scale slotOne slotTwo slotThree
      = atomTripleDet atom scale slotTwo slotThree slotOne := by
  simp only [atomTripleDet]
  rw [atomGram_comm atom slotTwo slotOne, atomGram_comm atom slotThree slotOne]
  ring

/-- The pair minor is symmetric in its two slots. -/
theorem atomPairMinor_swap (atom : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (slotOne slotTwo : Fin slotCount) :
    atomPairMinor atom scale slotOne slotTwo = atomPairMinor atom scale slotTwo slotOne := by
  simp only [atomPairMinor]
  rw [atomGram_comm atom slotTwo slotOne]
  ring

/-- **THE ENERGY FORM GIVES THE RESIDUE'S CONCLUSION.**  A positive pivot, a slot of positive
shifted diagonal, a positive pair minor and an energy below the pivot against that minor give
a positive pivot minor at the slot and the deflated pair inequality, by the deflation of the
triple determinant at the pivot and at the slot. -/
theorem largestPivot_conclusion_of_energy (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot slotOne slotTwo : Fin slotCount}
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hone : 0 < atomShiftedDiag atom scale slotOne)
    (hminor : 0 < atomPairMinor atom scale slotOne slotTwo)
    (henergy : atomPivotEnergy atom scale pivot slotOne slotTwo
      < atomShiftedDiag atom scale pivot * atomPairMinor atom scale slotOne slotTwo) :
    0 < atomPairMinor atom scale pivot slotOne
      ∧ atomPivotCross atom scale pivot slotOne slotTwo ^ 2
          < atomPairMinor atom scale pivot slotOne * atomPairMinor atom scale pivot slotTwo := by
  have hdet := atomTripleDet_pos_of_energy_lt atom scale henergy
  have hdefl := atomTripleDet_deflate atom scale pivot slotOne slotTwo
  have hdeflOne := atomTripleDet_deflate atom scale slotOne slotTwo pivot
  rw [← atomTripleDet_cycle atom scale pivot slotOne slotTwo,
    atomPairMinor_swap atom scale slotOne pivot] at hdeflOne
  have hmc : 0 < atomPairMinor atom scale pivot slotOne := by
    nlinarith [hdeflOne, sq_nonneg (atomPivotCross atom scale slotOne slotTwo pivot),
      mul_pos hone hdet, hminor]
  exact ⟨hmc, by nlinarith [hdefl, mul_pos hpivot hdet]⟩

/-! ## Layer 4 — the selected residue in energy form -/

/-- **THE LARGEST PIVOT ENERGY RESIDUE, REFUTED.**  At the argmax pivot some pair of the other
slots is positive definite, and the energy of the pivot against it is below the shifted diagonal
of the pivot against its minor.  Equivalent to `Gtz.AtomLargestPivotPairClosed`, which is FALSE
by the exact integer frame recorded in its docstring (2026-09-12), so this Prop is false too. -/
def AtomLargestPivotEnergyClosed : Prop :=
  ∀ (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ),
    (∀ slot, 0 < scale slot) →
    (∑ slot, scale slot) < 1 →
    (∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction) →
    ∀ pivot : Fin 6,
      (∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot) →
      ∃ slotOne slotTwo : Fin 6,
        pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
          ∧ 0 < atomShiftedDiag atom scale slotOne
          ∧ 0 < atomPairMinor atom scale slotOne slotTwo
          ∧ atomPivotEnergy atom scale pivot slotOne slotTwo
              < atomShiftedDiag atom scale pivot * atomPairMinor atom scale slotOne slotTwo

/-- The energy residue gives the pair residue. -/
theorem atomLargestPivotPairClosed_of_energy (henergy : AtomLargestPivotEnergyClosed) :
    AtomLargestPivotPairClosed := by
  intro atom scale hscale hsmall hframe pivot hmax
  obtain ⟨slotOne, slotTwo, hpone, hptwo, hne, hone, hminor, hlt⟩ :=
    henergy atom scale hscale hsmall hframe pivot hmax
  have hpivot : 0 < atomShiftedDiag atom scale pivot :=
    lt_trans (by norm_num) (shiftedDiag_pos_of_argmax hframe hsmall hmax)
  obtain ⟨hm, hx⟩ := largestPivot_conclusion_of_energy atom scale hpivot hone hminor hlt
  exact ⟨slotOne, slotTwo, hpone, hptwo, hne, hm, hx⟩

/-- The pair residue gives the energy residue, by the two deflations. -/
theorem energy_of_atomLargestPivotPairClosed (hpair : AtomLargestPivotPairClosed) :
    AtomLargestPivotEnergyClosed := by
  intro atom scale hscale hsmall hframe pivot hmax
  obtain ⟨slotOne, slotTwo, hpone, hptwo, hne, hm, hx⟩ :=
    hpair atom scale hscale hsmall hframe pivot hmax
  have hpivot : 0 < atomShiftedDiag atom scale pivot :=
    lt_trans (by norm_num) (shiftedDiag_pos_of_argmax hframe hsmall hmax)
  have hone : 0 < atomShiftedDiag atom scale slotOne := by
    have hm' := hm
    simp only [atomPairMinor] at hm'
    nlinarith [hm', sq_nonneg (atomGram atom pivot slotOne), hpivot]
  have hdefl := atomTripleDet_deflate atom scale pivot slotOne slotTwo
  have hdet : 0 < atomTripleDet atom scale pivot slotOne slotTwo := by
    nlinarith [hdefl, hx, hpivot]
  have hdeflOne := atomTripleDet_deflate atom scale slotOne slotTwo pivot
  rw [← atomTripleDet_cycle atom scale pivot slotOne slotTwo,
    atomPairMinor_swap atom scale slotOne pivot] at hdeflOne
  have hminor : 0 < atomPairMinor atom scale slotOne slotTwo := by
    nlinarith [hdeflOne, sq_nonneg (atomPivotCross atom scale slotOne slotTwo pivot),
      mul_pos hone hdet, hm]
  have hlt : atomPivotEnergy atom scale pivot slotOne slotTwo
      < atomShiftedDiag atom scale pivot * atomPairMinor atom scale slotOne slotTwo := by
    have := atomTripleDet_eq_shiftedDiag_mul_pairMinor_sub_energy atom scale pivot slotOne slotTwo
    linarith
  exact ⟨slotOne, slotTwo, hpone, hptwo, hne, hone, hminor, hlt⟩

/-- **THE TWO READINGS OF THE SELECTED RESIDUE ARE EQUIVALENT.** -/
theorem atomLargestPivotPairClosed_iff_energy :
    AtomLargestPivotPairClosed ↔ AtomLargestPivotEnergyClosed :=
  ⟨energy_of_atomLargestPivotPairClosed, atomLargestPivotPairClosed_of_energy⟩

/-- **THE `(6,3)` CELL FROM THE ENERGY RESIDUE.** -/
theorem gtzWeighted_six_three_of_largestPivotEnergy (henergy : AtomLargestPivotEnergyClosed) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_largestPivot (atomLargestPivotPairClosed_of_energy henergy)

end Gtz
