import Gtz.Wave.AtomPivotDeflation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The spiked rank-two pair: the deflated chart of a pivot as a plane frame minus a kernel spike

The pivot pair residue `Gtz.AtomPivotPairClosed` asks for a pivot of positive shifted
diagonal and a pair whose deflated block is positive definite.  This module gives the deflated
block a shape.  With `K = P - diag w` the shifted Gram, the Schur complement of `K` at the pivot
`p` is

    K / K_pp = P' - diag w' - theta v v^T,

where `P'` is the Gram of the atoms PROJECTED orthogonally to the pivot, a rank-two projector
on the five other slots, `v_c = <a_c, a_p>` is the KERNEL SPIKE, which lies in the kernel of
`P'` and has squared norm `P_pp (1 - P_pp)`, and `theta = w_p / (P_pp (P_pp - w_p))` is the
SPIKE WEIGHT.  So the third link of the Sylvester chain is a rank-two pair problem with a
rank-one spike in the kernel of the plane frame.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.deflatedGram`, `Gtz.projectedGram`, `Gtz.kernelSpike`, `Gtz.pivotSpikeWeight`,
  `Gtz.projectedAtom` — the four objects.
* `Gtz.atomPivotCross_eq_shiftedDiag_mul_deflatedGram`,
  `Gtz.atomPairMinor_eq_shiftedDiag_mul_deflatedDiag`,
  `Gtz.atomTripleDet_eq_shiftedDiag_mul_deflatedPairDet` — the deflated block of the atom
  program IS the Schur complement, entry by entry and at the determinant.
* `Gtz.projectedAtom_dotProduct` — the projected Gram is the Gram of the projected atoms.
* `Gtz.sum_erase_gram_mul`, `Gtz.sum_erase_gram_mul_right` — the frame law with one slot erased.
* `Gtz.sum_erase_kernelSpike_sq` — **THE SPIKE NORM** `P_pp (1 - P_pp)`.
* `Gtz.sum_erase_projectedGram_mul` — **THE PROJECTED GRAM IS IDEMPOTENT** on the erased slots.
* `Gtz.sum_erase_projectedGram_mul_kernelSpike` — **THE SPIKE IS IN THE KERNEL**.
* `Gtz.sum_erase_projectedGram_diag` — **THE PROJECTED GRAM HAS TRACE `rank - 1`**.
* `Gtz.deflatedGram_eq_projectedGram_sub_spike` — **THE DEFLATION IN CHART FORM**.
* `Gtz.deflatedPairDet_eq_free_sub_spike` — **THE MATRIX DETERMINANT LEMMA** of the deflated
  pair block: the spiked pair determinant is the spike-free one minus the spike weight times
  the adjugate form of the spike.
* `Gtz.pivotSpikeWeight_mul_sum_kernelSpike_sq` — the spike trace `w_p (1 - P_pp) / K_pp`.
* `Gtz.deflatedObstruction`, `Gtz.sum_erase_deflatedGram_sq`,
  `Gtz.sum_erase_deflatedObstruction` — **THE ROW SUMS OF THE SPIKED OBSTRUCTION** in closed
  form: the kernel property kills the cross term of the spike.
* `Gtz.sum_mul_sum_le_of_nonneg_offDiag` — **THE AM-GM CORE** of Case B for any symmetric
  obstruction with nonnegative off-diagonal entries.
* `Gtz.AtomEveryPivotPairClosed`, `Gtz.not_atomEveryPivotPairClosed` — **THE PER-PIVOT FORM OF
  THE RESIDUE IS FALSE**: a rational tight frame with scales of total `13/15` carries a pivot
  of shifted diagonal `1/20` that no pair extends.
* `Gtz.AtomLargestPivotPairClosed`, `Gtz.exists_argmax_shiftedDiag`,
  `Gtz.average_le_shiftedDiag_of_argmax`, `Gtz.shiftedDiag_pos_of_argmax`,
  `Gtz.atomPivotPairClosed_of_largestPivot`, `Gtz.gtzWeighted_six_three_of_largestPivot` —
  **THE SELECTED RESIDUE**: the pivot of largest shifted diagonal, its budget
  `K_pp >= (3 - W)/6 > 1/3`, and its bridge to the cell.
* `Gtz.spikeTrace_le_of_argmax` — at the selected pivot the spike trace is below
  `3 w_p (1 - P_pp)`.

## What the measurements decided (ledger 7z, route A, 2026-09-11)

Over the complex numbers no pivot works at the trine, at the count-14 crux or at the two
count-six chart points, although every one of them carries six to nine spike-free positive
definite deflated pairs: the spike eats each of them exactly.  Over the reals a pivot of
positive shifted diagonal lies in no positive definite triple at 3.6 percent of the pivots of
random charts, at shifted diagonals up to `0.5553` against a chart maximum `0.5557`, so no
threshold budget on `K_pp` makes a per-pivot rank-two statement true.  The pivot of LARGEST
shifted diagonal failed zero times in 16.9 million random charts, but on 2026-09-12 an
adversarial descent found a failure set of small measure and an exact integer frame refutes the
selected residue; the docstring of `Gtz.AtomLargestPivotPairClosed` records it.  The adjugate
certificate of Case B,
`tr(adj Omega . Psi) >= 0`, is negative at the icosahedron with the spike, where five pairs exist,
so the witness family of Case B does not transfer.  This module lands the algebra that does
transfer and names the residue that the data support.
-/

namespace Gtz

open Matrix

variable {slotCount rank : ℕ}

/-! ## Layer 0 — the deflated Gram and the atom program -/

/-- The DEFLATED GRAM of a pivot at two slots: the Gram entry minus the product of the two
cross entries against the pivot, divided by the shifted diagonal of the pivot.  It is the
Schur complement of the shifted Gram at the pivot, entry by entry. -/
noncomputable def deflatedGram (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) (pivot rowSlot colSlot : Fin slotCount) : ℝ :=
  atomGram atom rowSlot colSlot
    - atomGram atom pivot rowSlot * atomGram atom pivot colSlot
      / atomShiftedDiag atom scale pivot

theorem deflatedGram_comm (atom : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (pivot rowSlot colSlot : Fin slotCount) :
    deflatedGram atom scale pivot rowSlot colSlot = deflatedGram atom scale pivot colSlot rowSlot := by
  simp only [deflatedGram]
  rw [atomGram_comm atom rowSlot colSlot]
  ring

/-- **THE DEFLATED CROSS ENTRY IS THE SCHUR COMPLEMENT.** -/
theorem atomPivotCross_eq_shiftedDiag_mul_deflatedGram (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0) (rowSlot colSlot : Fin slotCount) :
    atomPivotCross atom scale pivot rowSlot colSlot
      = atomShiftedDiag atom scale pivot * deflatedGram atom scale pivot rowSlot colSlot := by
  simp only [atomPivotCross, deflatedGram]
  field_simp

/-- **THE PIVOT MINOR IS THE DEFLATED DIAGONAL.** -/
theorem atomPairMinor_eq_shiftedDiag_mul_deflatedDiag (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0) (slot : Fin slotCount) :
    atomPairMinor atom scale pivot slot
      = atomShiftedDiag atom scale pivot * (deflatedGram atom scale pivot slot slot - scale slot) := by
  simp only [atomPairMinor, deflatedGram]
  field_simp
  simp only [atomShiftedDiag]
  ring

/-- **THE TRIPLE DETERMINANT IS THE DEFLATED PAIR DETERMINANT.**  The Dodgson identity
`Gtz.atomTripleDet_deflate` divided by the shifted diagonal of the pivot. -/
theorem atomTripleDet_eq_shiftedDiag_mul_deflatedPairDet (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0) (slotOne slotTwo : Fin slotCount) :
    atomTripleDet atom scale pivot slotOne slotTwo
      = atomShiftedDiag atom scale pivot
        * ((deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
            * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)
          - deflatedGram atom scale pivot slotOne slotTwo ^ 2) := by
  have hdef := atomTripleDet_deflate atom scale pivot slotOne slotTwo
  rw [atomPairMinor_eq_shiftedDiag_mul_deflatedDiag atom scale hpivot slotOne,
    atomPairMinor_eq_shiftedDiag_mul_deflatedDiag atom scale hpivot slotTwo,
    atomPivotCross_eq_shiftedDiag_mul_deflatedGram atom scale hpivot slotOne slotTwo] at hdef
  refine mul_left_cancel₀ hpivot ?_
  rw [hdef]
  ring

/-! ## Layer 1 — the projected atoms, the projected Gram and the kernel spike -/

/-- The PROJECTED ATOM of a slot: the atom with its component along the pivot removed. -/
noncomputable def projectedAtom (atom : Fin slotCount → (Fin rank → ℝ))
    (pivot slot : Fin slotCount) : Fin rank → ℝ :=
  atom slot - (atomGram atom pivot slot / atomGram atom pivot pivot) • atom pivot

/-- The PROJECTED GRAM of a pivot: the Gram of the projected atoms. -/
noncomputable def projectedGram (atom : Fin slotCount → (Fin rank → ℝ))
    (pivot rowSlot colSlot : Fin slotCount) : ℝ :=
  atomGram atom rowSlot colSlot
    - atomGram atom pivot rowSlot * atomGram atom pivot colSlot / atomGram atom pivot pivot

/-- The KERNEL SPIKE of a pivot at a slot: the cross entry of the pivot with the slot. -/
def kernelSpike (atom : Fin slotCount → (Fin rank → ℝ)) (pivot slot : Fin slotCount) : ℝ :=
  atomGram atom pivot slot

/-- The SPIKE WEIGHT of a pivot: its scale over the product of its Gram diagonal and its
shifted diagonal. -/
noncomputable def pivotSpikeWeight (atom : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (pivot : Fin slotCount) : ℝ :=
  scale pivot / (atomGram atom pivot pivot * atomShiftedDiag atom scale pivot)

theorem projectedGram_comm (atom : Fin slotCount → (Fin rank → ℝ)) (pivot rowSlot colSlot : Fin slotCount) :
    projectedGram atom pivot rowSlot colSlot = projectedGram atom pivot colSlot rowSlot := by
  simp only [projectedGram]
  rw [atomGram_comm atom rowSlot colSlot]
  ring

/-- **THE PROJECTED GRAM IS THE GRAM OF THE PROJECTED ATOMS.** -/
theorem projectedAtom_dotProduct (atom : Fin slotCount → (Fin rank → ℝ)) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (rowSlot colSlot : Fin slotCount) :
    projectedAtom atom pivot rowSlot ⬝ᵥ projectedAtom atom pivot colSlot
      = projectedGram atom pivot rowSlot colSlot := by
  have hrow : atom rowSlot ⬝ᵥ atom pivot = atomGram atom pivot rowSlot :=
    dotProduct_comm _ _
  have hcol : atom pivot ⬝ᵥ atom colSlot = atomGram atom pivot colSlot := rfl
  have hpp : atom pivot ⬝ᵥ atom pivot = atomGram atom pivot pivot := rfl
  have hrc : atom rowSlot ⬝ᵥ atom colSlot = atomGram atom rowSlot colSlot := rfl
  simp only [projectedAtom, projectedGram, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hrow, hcol, hpp, hrc]
  field_simp
  ring

/-- **THE FRAME LAW WITH ONE SLOT ERASED**: the Gram product summed over the other slots. -/
theorem sum_erase_gram_mul {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (pivot rowSlot colSlot : Fin slotCount) :
    (∑ slot ∈ Finset.univ.erase pivot, atomGram atom rowSlot slot * atomGram atom slot colSlot)
      = atomGram atom rowSlot colSlot - atomGram atom rowSlot pivot * atomGram atom pivot colSlot := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ pivot)]
  congr 1
  have h := hframe (atom rowSlot) (atom colSlot)
  simp only [atomGram]
  rw [← h]
  exact Finset.sum_congr rfl fun slot _ => by rw [dotProduct_comm (atom rowSlot) (atom slot)]

/-- The erased frame law with the second factor transposed. -/
theorem sum_erase_gram_mul_right {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (pivot rowSlot colSlot : Fin slotCount) :
    (∑ slot ∈ Finset.univ.erase pivot, atomGram atom rowSlot slot * atomGram atom colSlot slot)
      = atomGram atom rowSlot colSlot - atomGram atom rowSlot pivot * atomGram atom pivot colSlot := by
  rw [← sum_erase_gram_mul hframe pivot rowSlot colSlot]
  exact Finset.sum_congr rfl fun slot _ => by rw [atomGram_comm atom colSlot slot]

/-- **THE SPIKE NORM.**  The kernel spike of a pivot has squared norm `P_pp (1 - P_pp)`. -/
theorem sum_erase_kernelSpike_sq {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (pivot : Fin slotCount) :
    (∑ slot ∈ Finset.univ.erase pivot, kernelSpike atom pivot slot ^ 2)
      = atomGram atom pivot pivot * (1 - atomGram atom pivot pivot) := by
  have h := sum_erase_gram_mul_right hframe pivot pivot pivot
  simp only [kernelSpike]
  rw [show (∑ slot ∈ Finset.univ.erase pivot, atomGram atom pivot slot ^ 2)
      = ∑ slot ∈ Finset.univ.erase pivot, atomGram atom pivot slot * atomGram atom pivot slot from
    Finset.sum_congr rfl fun slot _ => by ring, h]
  ring

/-- **THE PROJECTED GRAM IS IDEMPOTENT ON THE ERASED SLOTS.** -/
theorem sum_erase_projectedGram_mul {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0)
    (rowSlot colSlot : Fin slotCount) :
    (∑ slot ∈ Finset.univ.erase pivot,
        projectedGram atom pivot rowSlot slot * projectedGram atom pivot slot colSlot)
      = projectedGram atom pivot rowSlot colSlot := by
  have e1 := sum_erase_gram_mul hframe pivot rowSlot colSlot
  have e2 := sum_erase_gram_mul_right hframe pivot rowSlot pivot
  have e3 := sum_erase_gram_mul hframe pivot pivot colSlot
  have e4 := sum_erase_gram_mul_right hframe pivot pivot pivot
  have hexp : ∀ slot : Fin slotCount,
      projectedGram atom pivot rowSlot slot * projectedGram atom pivot slot colSlot
        = atomGram atom rowSlot slot * atomGram atom slot colSlot
          - (atomGram atom pivot colSlot / atomGram atom pivot pivot)
              * (atomGram atom rowSlot slot * atomGram atom pivot slot)
          - (atomGram atom pivot rowSlot / atomGram atom pivot pivot)
              * (atomGram atom pivot slot * atomGram atom slot colSlot)
          + (atomGram atom pivot rowSlot * atomGram atom pivot colSlot
              / atomGram atom pivot pivot ^ 2)
              * (atomGram atom pivot slot * atomGram atom pivot slot) := by
    intro slot
    simp only [projectedGram]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun slot _ => hexp slot, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, e1, e2, e3, e4]
  simp only [projectedGram]
  rw [atomGram_comm atom rowSlot pivot]
  field_simp
  ring

/-- **THE SPIKE IS IN THE KERNEL OF THE PROJECTED GRAM.** -/
theorem sum_erase_projectedGram_mul_kernelSpike {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0) (rowSlot : Fin slotCount) :
    (∑ slot ∈ Finset.univ.erase pivot,
        projectedGram atom pivot rowSlot slot * kernelSpike atom pivot slot) = 0 := by
  have e2 := sum_erase_gram_mul_right hframe pivot rowSlot pivot
  have e4 := sum_erase_gram_mul_right hframe pivot pivot pivot
  have hexp : ∀ slot : Fin slotCount,
      projectedGram atom pivot rowSlot slot * kernelSpike atom pivot slot
        = atomGram atom rowSlot slot * atomGram atom pivot slot
          - (atomGram atom pivot rowSlot / atomGram atom pivot pivot)
              * (atomGram atom pivot slot * atomGram atom pivot slot) := by
    intro slot
    simp only [projectedGram, kernelSpike]
    field_simp
  rw [Finset.sum_congr rfl fun slot _ => hexp slot, Finset.sum_sub_distrib, ← Finset.mul_sum,
    e2, e4, atomGram_comm atom rowSlot pivot]
  field_simp
  ring

/-- **THE PROJECTED GRAM HAS TRACE `rank - 1`.** -/
theorem sum_erase_projectedGram_diag {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0) :
    (∑ slot ∈ Finset.univ.erase pivot, projectedGram atom pivot slot slot) = (rank : ℝ) - 1 := by
  have e4 := sum_erase_gram_mul_right hframe pivot pivot pivot
  have htrace := atomGram_trace hframe
  have hexp : ∀ slot : Fin slotCount, projectedGram atom pivot slot slot
      = atomGram atom slot slot
        - (1 / atomGram atom pivot pivot) * (atomGram atom pivot slot * atomGram atom pivot slot) := by
    intro slot
    simp only [projectedGram]
    field_simp
  rw [Finset.sum_congr rfl fun slot _ => hexp slot, Finset.sum_sub_distrib, ← Finset.mul_sum, e4,
    Finset.sum_erase_eq_sub (Finset.mem_univ pivot), htrace]
  field_simp
  ring

/-! ## Layer 2 — the deflation in chart form and the matrix determinant lemma -/

/-- **THE DEFLATION IN CHART FORM.**  The deflated Gram is the projected Gram minus the spike
weight times the product of the two kernel spikes. -/
theorem deflatedGram_eq_projectedGram_sub_spike (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (rowSlot colSlot : Fin slotCount) :
    deflatedGram atom scale pivot rowSlot colSlot
      = projectedGram atom pivot rowSlot colSlot
        - pivotSpikeWeight atom scale pivot * (kernelSpike atom pivot rowSlot * kernelSpike atom pivot colSlot) := by
  have hshift : atomShiftedDiag atom scale pivot = atomGram atom pivot pivot - scale pivot := rfl
  simp only [deflatedGram, projectedGram, pivotSpikeWeight, kernelSpike]
  field_simp
  rw [hshift]
  ring

/-- **THE MATRIX DETERMINANT LEMMA OF THE DEFLATED PAIR BLOCK.**  The spiked pair determinant
is the spike-free pair determinant minus the spike weight times the adjugate form of the two
kernel spikes.  The square of the spike weight cancels. -/
theorem deflatedPairDet_eq_free_sub_spike (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (slotOne slotTwo : Fin slotCount) :
    (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
        * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)
      - deflatedGram atom scale pivot slotOne slotTwo ^ 2
    = ((projectedGram atom pivot slotOne slotOne - scale slotOne)
          * (projectedGram atom pivot slotTwo slotTwo - scale slotTwo)
        - projectedGram atom pivot slotOne slotTwo ^ 2)
      - pivotSpikeWeight atom scale pivot
        * (kernelSpike atom pivot slotOne ^ 2 * (projectedGram atom pivot slotTwo slotTwo - scale slotTwo)
          + kernelSpike atom pivot slotTwo ^ 2 * (projectedGram atom pivot slotOne slotOne - scale slotOne)
          - 2 * kernelSpike atom pivot slotOne * kernelSpike atom pivot slotTwo
              * projectedGram atom pivot slotOne slotTwo) := by
  rw [deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slotOne slotOne,
    deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slotTwo slotTwo,
    deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slotOne slotTwo]
  ring

/-- **THE SPIKE TRACE.**  The spike weight times the spike norm is `w_p (1 - P_pp) / K_pp`. -/
theorem pivotSpikeWeight_mul_sum_kernelSpike_sq {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0) :
    pivotSpikeWeight atom scale pivot * (∑ slot ∈ Finset.univ.erase pivot, kernelSpike atom pivot slot ^ 2)
      = scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot := by
  rw [sum_erase_kernelSpike_sq hframe pivot]
  simp only [pivotSpikeWeight]
  field_simp

/-! ## Layer 3 — the spiked obstruction and its row sums -/

/-- The DEFLATED OBSTRUCTION of two slots at a pivot: minus twice the deflated pair
determinant.  A pair of positive deflated diagonals is positive definite exactly when its
obstruction is negative.  On the diagonal the formula defines the extension that the row
sums use. -/
noncomputable def deflatedObstruction (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) (pivot rowSlot colSlot : Fin slotCount) : ℝ :=
  -2 * ((deflatedGram atom scale pivot rowSlot rowSlot - scale rowSlot)
      * (deflatedGram atom scale pivot colSlot colSlot - scale colSlot)
    - deflatedGram atom scale pivot rowSlot colSlot ^ 2)

theorem deflatedObstruction_comm (atom : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    (pivot rowSlot colSlot : Fin slotCount) :
    deflatedObstruction atom scale pivot rowSlot colSlot
      = deflatedObstruction atom scale pivot colSlot rowSlot := by
  simp only [deflatedObstruction]
  rw [deflatedGram_comm atom scale pivot rowSlot colSlot]
  ring

/-- **THE SQUARE ROW OF THE DEFLATED GRAM.**  On the erased slots the deflated Gram squares to
the projected Gram plus the spike weight squared times the spike norm times the spike
square: the cross terms vanish because the spike is in the kernel. -/
theorem sum_erase_deflatedGram_sq {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (rowSlot : Fin slotCount) :
    (∑ slot ∈ Finset.univ.erase pivot, deflatedGram atom scale pivot rowSlot slot ^ 2)
      = projectedGram atom pivot rowSlot rowSlot
        + pivotSpikeWeight atom scale pivot ^ 2
          * (atomGram atom pivot pivot * (1 - atomGram atom pivot pivot))
          * kernelSpike atom pivot rowSlot ^ 2 := by
  have hidem := sum_erase_projectedGram_mul hframe hdiag rowSlot rowSlot
  have hker := sum_erase_projectedGram_mul_kernelSpike hframe hdiag rowSlot
  have hnorm := sum_erase_kernelSpike_sq hframe pivot
  have hexp : ∀ slot : Fin slotCount, deflatedGram atom scale pivot rowSlot slot ^ 2
      = projectedGram atom pivot rowSlot slot * projectedGram atom pivot slot rowSlot
        - (2 * pivotSpikeWeight atom scale pivot * kernelSpike atom pivot rowSlot)
            * (projectedGram atom pivot rowSlot slot * kernelSpike atom pivot slot)
        + (pivotSpikeWeight atom scale pivot ^ 2 * kernelSpike atom pivot rowSlot ^ 2)
            * kernelSpike atom pivot slot ^ 2 := by
    intro slot
    rw [deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot rowSlot slot,
      projectedGram_comm atom pivot slot rowSlot]
    ring
  rw [Finset.sum_congr rfl fun slot _ => hexp slot, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hidem, hker, hnorm]
  ring

/-- **THE ROW SUMS OF THE SPIKED OBSTRUCTION.**  Over the erased slots the obstruction of a
slot sums to a closed form in its projected diagonal, its spike, the spike trace and the
scale mass: the cross term of the spike drops out because the spike is in the kernel of the
plane frame.  This is the Case B row-sum collapse with the spike, and it is where the
balance identities of Case B enter. -/
theorem sum_erase_deflatedObstruction {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (rowSlot : Fin slotCount) :
    (∑ slot ∈ Finset.univ.erase pivot, deflatedObstruction atom scale pivot rowSlot slot)
      = 2 * (projectedGram atom pivot rowSlot rowSlot
            + pivotSpikeWeight atom scale pivot ^ 2
              * (atomGram atom pivot pivot * (1 - atomGram atom pivot pivot))
              * kernelSpike atom pivot rowSlot ^ 2)
        - 2 * (deflatedGram atom scale pivot rowSlot rowSlot - scale rowSlot)
          * (((rank : ℝ) - 1)
              - scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot
              - ∑ slot ∈ Finset.univ.erase pivot, scale slot) := by
  have hsq := sum_erase_deflatedGram_sq hframe scale hdiag hpivot rowSlot
  have hdiagsum : (∑ slot ∈ Finset.univ.erase pivot,
      (deflatedGram atom scale pivot slot slot - scale slot))
      = ((rank : ℝ) - 1)
          - scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot
          - ∑ slot ∈ Finset.univ.erase pivot, scale slot := by
    have hexp : ∀ slot : Fin slotCount, deflatedGram atom scale pivot slot slot - scale slot
        = projectedGram atom pivot slot slot - pivotSpikeWeight atom scale pivot * kernelSpike atom pivot slot ^ 2
          - scale slot := by
      intro slot
      rw [deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slot slot]
      ring
    rw [Finset.sum_congr rfl fun slot _ => hexp slot, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_erase_projectedGram_diag hframe hdiag,
      pivotSpikeWeight_mul_sum_kernelSpike_sq hframe scale hdiag hpivot]
  have hexp : ∀ slot : Fin slotCount, deflatedObstruction atom scale pivot rowSlot slot
      = 2 * deflatedGram atom scale pivot rowSlot slot ^ 2
        - (2 * (deflatedGram atom scale pivot rowSlot rowSlot - scale rowSlot))
            * (deflatedGram atom scale pivot slot slot - scale slot) := by
    intro slot
    simp only [deflatedObstruction]
    ring
  rw [Finset.sum_congr rfl fun slot _ => hexp slot, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hsq, hdiagsum]

/-! ## Layer 4 — the AM-GM core of Case B, for any obstruction -/

/-- **THE AM-GM CORE.**  For a symmetric obstruction with nonnegative off-diagonal entries on a
region, the quadratic form of any vector is at most the row sums against the squares of the
vector.  This is the first step of Case B of `Gtz.exists_dominating_pair_of_heavy`, with the
design and the balance removed. -/
theorem sum_mul_sum_le_of_nonneg_offDiag {region : Finset (Fin slotCount)}
    {obstruction : Fin slotCount → Fin slotCount → ℝ}
    (hsymm : ∀ rowSlot colSlot, obstruction rowSlot colSlot = obstruction colSlot rowSlot)
    (hnonneg : ∀ rowSlot ∈ region, ∀ colSlot ∈ region, rowSlot ≠ colSlot →
      0 ≤ obstruction rowSlot colSlot)
    (probe : Fin slotCount → ℝ) :
    (∑ rowSlot ∈ region, ∑ colSlot ∈ region,
        probe rowSlot * probe colSlot * obstruction rowSlot colSlot)
      ≤ ∑ rowSlot ∈ region, probe rowSlot ^ 2 * ∑ colSlot ∈ region, obstruction rowSlot colSlot := by
  have hterm : ∀ rowSlot ∈ region, ∀ colSlot ∈ region,
      probe rowSlot * probe colSlot * obstruction rowSlot colSlot
        ≤ (probe rowSlot ^ 2 + probe colSlot ^ 2) / 2 * obstruction rowSlot colSlot := by
    intro rowSlot hrow colSlot hcol
    rcases eq_or_ne rowSlot colSlot with rfl | hne
    · exact le_of_eq (by ring)
    · have hob := hnonneg rowSlot hrow colSlot hcol hne
      have hsq : 0 ≤ (probe rowSlot - probe colSlot) ^ 2 := sq_nonneg _
      nlinarith
  calc (∑ rowSlot ∈ region, ∑ colSlot ∈ region,
          probe rowSlot * probe colSlot * obstruction rowSlot colSlot)
      ≤ ∑ rowSlot ∈ region, ∑ colSlot ∈ region,
          (probe rowSlot ^ 2 + probe colSlot ^ 2) / 2 * obstruction rowSlot colSlot :=
        Finset.sum_le_sum fun rowSlot hrow => Finset.sum_le_sum fun colSlot hcol =>
          hterm rowSlot hrow colSlot hcol
    _ = ∑ rowSlot ∈ region, probe rowSlot ^ 2 * ∑ colSlot ∈ region, obstruction rowSlot colSlot := by
        have hsplit : ∀ rowSlot colSlot : Fin slotCount,
            (probe rowSlot ^ 2 + probe colSlot ^ 2) / 2 * obstruction rowSlot colSlot
              = probe rowSlot ^ 2 * obstruction rowSlot colSlot / 2
                + probe colSlot ^ 2 * obstruction colSlot rowSlot / 2 := by
          intro rowSlot colSlot
          rw [hsymm colSlot rowSlot]
          ring
        rw [Finset.sum_congr rfl fun rowSlot _ => Finset.sum_congr rfl fun colSlot _ =>
          hsplit rowSlot colSlot]
        rw [Finset.sum_congr rfl fun rowSlot _ => Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_comm (f := fun rowSlot colSlot => probe colSlot ^ 2 * obstruction colSlot rowSlot / 2)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun rowSlot _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun colSlot _ => ?_
        ring

/-! ## Layer 5 — the per-pivot form of the residue is false -/

/-- **THE EVERY-PIVOT FORM OF THE PIVOT PAIR RESIDUE.**  Every pivot of positive shifted
diagonal extends to a deflated pair.  This is FALSE, by `Gtz.not_atomEveryPivotPairClosed`. -/
def AtomEveryPivotPairClosed : Prop :=
  ∀ (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ),
    (∀ slot, 0 < scale slot) →
    (∑ slot, scale slot) < 1 →
    (∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction) →
    ∀ pivot : Fin 6, 0 < atomShiftedDiag atom scale pivot →
      ∃ slotOne slotTwo : Fin 6,
        pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
          ∧ 0 < atomPairMinor atom scale pivot slotOne
          ∧ atomPivotCross atom scale pivot slotOne slotTwo ^ 2
              < atomPairMinor atom scale pivot slotOne * atomPairMinor atom scale pivot slotTwo

/-- The every-pivot form implies the pivot pair residue, through the light pivot. -/
theorem atomPivotPairClosed_of_everyPivot (hevery : AtomEveryPivotPairClosed) :
    AtomPivotPairClosed := by
  intro atom scale hpos hsmall hframe
  obtain ⟨pivot, hpivot⟩ := exists_pivot_shiftedDiag_pos hframe hpos Finset.univ_nonempty hsmall
  obtain ⟨slotOne, slotTwo, hone, htwo, hne, hminor, hdeflate⟩ :=
    hevery atom scale hpos hsmall hframe pivot hpivot
  exact ⟨pivot, slotOne, slotTwo, hone, htwo, hne, hpivot, hminor, hdeflate⟩

/-- The HALF FRAME: six rational atoms with two nonzero coordinates of size one half, a tight
frame of rank three with every Gram diagonal equal to one half. -/
noncomputable def halfFrame : Fin 6 → (Fin 3 → ℝ) :=
  ![![1/2, 1/2, 0], ![1/2, -1/2, 0], ![1/2, 0, 1/2], ![1/2, 0, -1/2], ![0, 1/2, 1/2], ![0, 1/2, -1/2]]

/-- The REFUTER SCALES: `9/20` at the pivot and `1/12` at the five other slots, total `13/15`. -/
noncomputable def refuterScale : Fin 6 → ℝ :=
  ![9/20, 1/12, 1/12, 1/12, 1/12, 1/12]

theorem halfFrame_frame : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, (halfFrame slot ⬝ᵥ probe) * (halfFrame slot ⬝ᵥ direction)) = probe ⬝ᵥ direction := by
  intro probe direction
  simp only [halfFrame, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val, Fin.isValue]
  ring

theorem refuterScale_pos : ∀ slot, 0 < refuterScale slot := by
  intro slot
  fin_cases slot <;> norm_num [refuterScale]

theorem refuterScale_sum : (∑ slot, refuterScale slot) = 13 / 15 := by
  simp only [refuterScale, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, Fin.isValue]
  norm_num

theorem halfFrame_shiftedDiag_zero : atomShiftedDiag halfFrame refuterScale 0 = 1 / 20 := by
  simp only [atomShiftedDiag, atomGram, halfFrame, refuterScale, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Fin.isValue]
  norm_num

/-- Every pivot minor of the first slot against a slot other than the second is negative. -/
theorem halfFrame_pairMinor_neg (slot : Fin 6) (hzero : slot ≠ 0) (hone : slot ≠ 1) :
    atomPairMinor halfFrame refuterScale 0 slot < 0 := by
  fin_cases slot
  · exact absurd rfl hzero
  · exact absurd rfl hone
  all_goals
    simp only [atomPairMinor, atomShiftedDiag, atomGram, halfFrame, refuterScale, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Fin.isValue]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- **THE PER-PIVOT FORM IS FALSE.**  At the half frame with the refuter scales the first slot
has shifted diagonal `1/20`, its pivot minor against the second slot is `1/48`, and its pivot
minor against every other slot is `-1/24`: no pair extends it.  So the pivot pair residue
cannot be proved pivot by pivot, and a proof must select its pivot. -/
theorem not_atomEveryPivotPairClosed : ¬ AtomEveryPivotPairClosed := by
  intro hevery
  obtain ⟨slotOne, slotTwo, hone, htwo, hne, hminor, hdeflate⟩ :=
    hevery halfFrame refuterScale refuterScale_pos (by rw [refuterScale_sum]; norm_num)
      halfFrame_frame 0 (by rw [halfFrame_shiftedDiag_zero]; norm_num)
  by_cases hfirst : slotOne = 1
  · subst hfirst
    have hneg := halfFrame_pairMinor_neg slotTwo (Ne.symm htwo) (Ne.symm hne)
    have hprod : atomPairMinor halfFrame refuterScale 0 1 * atomPairMinor halfFrame refuterScale 0 slotTwo < 0 :=
      mul_neg_of_pos_of_neg hminor hneg
    linarith [sq_nonneg (atomPivotCross halfFrame refuterScale 0 1 slotTwo)]
  · exact absurd hminor (not_lt.mpr (halfFrame_pairMinor_neg slotOne (Ne.symm hone) hfirst).le)

/-! ## Layer 6 — the selected residue: the pivot of largest shifted diagonal -/

/-- **THE LARGEST PIVOT PAIR RESIDUE, REFUTED.**  The statement says that the pivot of largest
shifted diagonal extends to a deflated pair.  It is FALSE.  The exact frame with atoms
`(3,-1,-1), (2,-1,3), (1,3,3), (1,2,-1), (-3,1,1), (-1,-3,2)` over `5` and scales
`(4, 18, 44, 20, 4, 34) / 125` has the unique maximal slot `2` at shifted diagonal `52/125`, and
no ordered pair of the other slots passes; the largest triple determinant through that slot is
`-31/390625` (2026-09-12, exact rational arithmetic).  The random screen of 16.9 million charts
missed a failure set of small measure.  The Prop stays as the record of the selected shape, and
its bridge to the cell stays a valid implication from a false hypothesis.  The selection-free
`Gtz.AtomPivotPairClosed` is not refuted. -/
def AtomLargestPivotPairClosed : Prop :=
  ∀ (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ),
    (∀ slot, 0 < scale slot) →
    (∑ slot, scale slot) < 1 →
    (∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction) →
    ∀ pivot : Fin 6,
      (∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot) →
      ∃ slotOne slotTwo : Fin 6,
        pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
          ∧ 0 < atomPairMinor atom scale pivot slotOne
          ∧ atomPivotCross atom scale pivot slotOne slotTwo ^ 2
              < atomPairMinor atom scale pivot slotOne * atomPairMinor atom scale pivot slotTwo

/-- A slot of largest shifted diagonal exists. -/
theorem exists_argmax_shiftedDiag (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ) :
    ∃ pivot : Fin 6, ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot := by
  obtain ⟨pivot, -, hmax⟩ := Finset.exists_max_image Finset.univ (atomShiftedDiag atom scale)
    Finset.univ_nonempty
  exact ⟨pivot, fun slot => hmax slot (Finset.mem_univ slot)⟩

/-- **THE BUDGET OF THE SELECTED PIVOT.**  The largest shifted diagonal is at least the
average `(3 - W)/6`. -/
theorem average_le_shiftedDiag_of_argmax {atom : Fin 6 → (Fin 3 → ℝ)} {scale : Fin 6 → ℝ}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot) :
    (3 - ∑ slot, scale slot) / 6 ≤ atomShiftedDiag atom scale pivot := by
  have htotal := atomShiftedDiag_total hframe scale
  have hbound : (∑ slot, atomShiftedDiag atom scale slot) ≤ 6 * atomShiftedDiag atom scale pivot := by
    calc (∑ slot, atomShiftedDiag atom scale slot)
        ≤ ∑ _slot : Fin 6, atomShiftedDiag atom scale pivot := Finset.sum_le_sum fun slot _ => hmax slot
      _ = 6 * atomShiftedDiag atom scale pivot := by simp
  rw [htotal] at hbound
  push_cast at hbound
  linarith

/-- The selected pivot has a shifted diagonal above one third, hence positive. -/
theorem shiftedDiag_pos_of_argmax {atom : Fin 6 → (Fin 3 → ℝ)} {scale : Fin 6 → ℝ}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hsmall : (∑ slot, scale slot) < 1) {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot) :
    1 / 3 < atomShiftedDiag atom scale pivot := by
  have h := average_le_shiftedDiag_of_argmax hframe hmax
  linarith

/-- **THE SELECTED RESIDUE CLOSES THE PIVOT PAIR RESIDUE.** -/
theorem atomPivotPairClosed_of_largestPivot (hlargest : AtomLargestPivotPairClosed) :
    AtomPivotPairClosed := by
  intro atom scale hpos hsmall hframe
  obtain ⟨pivot, hmax⟩ := exists_argmax_shiftedDiag atom scale
  obtain ⟨slotOne, slotTwo, hone, htwo, hne, hminor, hdeflate⟩ :=
    hlargest atom scale hpos hsmall hframe pivot hmax
  exact ⟨pivot, slotOne, slotTwo, hone, htwo, hne,
    lt_trans (by norm_num) (shiftedDiag_pos_of_argmax hframe hsmall hmax), hminor, hdeflate⟩

/-- **THE `(6,3)` CELL FROM THE SELECTED RESIDUE.** -/
theorem gtzWeighted_six_three_of_largestPivot (hlargest : AtomLargestPivotPairClosed) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_pivotPair (atomPivotPairClosed_of_largestPivot hlargest)

/-- **THE SPIKE AT THE SELECTED PIVOT IS SMALL.**  Its trace is below `3 w_p (1 - P_pp)`. -/
theorem spikeTrace_le_of_argmax {atom : Fin 6 → (Fin 3 → ℝ)} {scale : Fin 6 → ℝ}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (hpos : ∀ slot, 0 < scale slot) (hsmall : (∑ slot, scale slot) < 1) {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot) :
    pivotSpikeWeight atom scale pivot * (∑ slot ∈ Finset.univ.erase pivot, kernelSpike atom pivot slot ^ 2)
      ≤ 3 * scale pivot * (1 - atomGram atom pivot pivot) := by
  have hthird := shiftedDiag_pos_of_argmax hframe hsmall hmax
  have hpivot : atomShiftedDiag atom scale pivot ≠ 0 := by linarith
  have hdiag : atomGram atom pivot pivot ≠ 0 := by
    have : scale pivot < atomGram atom pivot pivot := by
      have := hpos pivot
      simp only [atomShiftedDiag] at hthird
      linarith
    linarith [hpos pivot]
  rw [pivotSpikeWeight_mul_sum_kernelSpike_sq hframe scale hdiag hpivot]
  have hle : atomGram atom pivot pivot ≤ 1 := by
    have hsum := sum_erase_kernelSpike_sq hframe pivot
    have hnn : 0 ≤ ∑ slot ∈ Finset.univ.erase pivot, kernelSpike atom pivot slot ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hsum] at hnn
    have hPpos : 0 < atomGram atom pivot pivot := by
      have hp := hpos pivot
      simp only [atomShiftedDiag] at hthird
      linarith
    nlinarith
  have hnum : 0 ≤ scale pivot * (1 - atomGram atom pivot pivot) :=
    mul_nonneg (hpos pivot).le (by linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Gtz
