import Gtz.Wave.ArgmaxPivotMechanism
import Gtz.Wave.AtomCoherentTriangle
import Gtz.Wave.PivotSchurLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The spiked plane: the refutation of the selected pivot, and the algebra of the plane frame

The selected residue `Gtz.AtomLargestPivotPairClosed` asks the pivot of largest shifted
diagonal to extend to a deflated pair.  IT IS FALSE.  This module lands the refutation.  It
also lands the algebra of the deflated plane that survives the refutation.

**The refuter.**  Six atoms of integer entries over five, and six scales of integer numerators
over `125`, make a tight frame of rank three with a scale total of `124/125`.  The maximal
shifted diagonal is `52/125` at slot `1`, and it is unique with a gap of `1/125`.  Each one of
the ten triple determinants through that slot is strictly negative, and the largest is
`-31/390625`.  So no pair extends the maximal pivot.  The energy form falls with it, by the
landed equivalence `Gtz.atomLargestPivotPairClosed_of_energy`.  The EXISTENTIAL form over the
maximal slots falls with it as well, because the maximal slot of the refuter is unique.  The
selection-free `Gtz.AtomPivotPairClosed` survives: four of the six pivots of the refuter do
extend.

**The plane frame.**  The projected atom of a slot at a pivot IS the plane shadow of that slot
against the atom of the pivot.  That bridge joins two layers of the tree that shared no
declaration: the shadow layer of `Gtz.Wave.PivotSchurLift` and the spiked layer of
`Gtz.Wave.SpikedRankTwoPair`.  Through the bridge the landed shadow frame law and the landed
charge law read as the planar Parseval and as the vector dependency of the erased slots, which
is the form the spiked layer consumes.  No spanning argument is necessary.

**The acute gauge.**  The sign that makes each Gram entry of a slot against the pivot
nonnegative keeps the frame law, and it keeps each quantity of the pair test.  The gauge is the
`Gtz.atomSwitch` gauge of the tree, read at one pivot.

**The pair totals.**  Over the ordered pairs of the other slots the pair determinant of the
projected Gram totals `(rank - 1)^2 - (rank - 1)`, and the adjugate form of the spike totals
`2 (rank - 1)` against the spike norm.  The diagonal terms vanish in each.  So the spiked pair
total is `2 - 4 e` at rank three, with `e` the spike trace.  THAT IS THE SOURCE OF THE CONSTANT
TWO in the spike budget `2 e + W' <= 1` of the numerical record.

**The sign-blind deflated cell.**  A pair whose deflated diagonals have a product above the
square of the modulus bound on the deflated cross entry has a positive triple determinant.  The
bound splits the deflated cross entry into the planar part and the spike part, and it reads
each magnitude alone.  So the cell never reads the orientation of the triangle.

## What the measurements decided, and what stays open

The argmax selection failed zero times in 16.9 million random charts.  An adversarial descent
of 2026-09-12 found the failure set, and the exact frame of this module refutes the selection.
No random screen decides a statement of this kind.

The sign-blind cell of this module CONTAINS the landed modulus cell
`Gtz.atomTripleDet_pos_of_modulusEnergy_raw`, and it is strictly wider.  The two cells fire
exactly when the triple determinant is more than `4 max(T, 0)`, with `T = x y z` for the
landed cell and `T = c Pi x y` for the cell of this module, where `x = G_pc`, `y = G_pd`,
`z = G_cd`, `G = G_pp`, `c = scale_p / G` in `[0, 1)` and `Pi = z - x y / G`.  The value
`c Pi x y = c x y z - c (x y)^2 / G` is at most `max(x y z, 0)`, so the threshold of this
module is never more than the landed one.  At the pivot of largest shifted diagonal, over
400000 pairs of random charts at each of the scale totals `0.30`, `0.70` and `0.99`, the new
cell fires at 11892, 9123 and 7829 pairs where the landed cell is silent, and the landed cell
fires at no pair where the new cell is silent (audit of 2026-09-12, 26 million pairs over
every pivot of positive shifted diagonal).  Neither cell ever fired at a pair of nonpositive
triple determinant (2026-09-12, 1.2 million pairs).

Neither cell closes the cell of the program.  A real chart of scale total `0.99999988` has no
pivot that satisfies either the sign-blind cell or the spike budget, and the residue holds
there with a margin of `0.01751180707970`, read as the deflated block determinant
`M_cc M_dd - M_cd^2` at the best pair, while the raw pair slack at the same point is
`0.001941744486579` (2026-09-12, 256 bits).

Both cells fail at the trine at the crux scale, so both pass the complex kill test.  Over the
pairs of each pivot the new cell has a best margin of `-6.3266812e-03`.  The landed cell fires
at no triple there, and its best margin is exactly zero.  The residue margin at the trine is
exactly zero as well (2026-09-12, 256 bits).

The spike budget `2 e + W' <= 1` is not proved.  Its constant is exactly two, its boundary
carries zero slack at each point, and its coverage deficit is exactly one third at the
equal-share chart.  Over the complex field it is false, at a chart of scale total `0.8998`.  It
is recorded here and it is not landed as a Prop, because it does not close the cell.

The hypothesis `(∑ slot, scale slot) < 1` of the residue cannot be relaxed to `≤ 1`.  At every
one of the 1630 uniform split ties of the record no pivot extends strictly, with a best slack
over all pivots of at most `1.9e-78` (audit of 2026-09-12, 256 bits).  Eight of the ten
deflated pair determinants at the argmax pivot are exactly zero at the twenty cited endpoints,
at every tie of type D and at 712 of the 965 ties of type A, and at no tie of types B and C,
so that count is a property of the tie type and not of every tie.  Those ties are numerical and no exact realization
is on the record, so that statement stays in this text and it is not a theorem here.  The one
cheap rational candidate fails: `Gtz.halfFrame` at the uniform scale `1/6` has a scale total of
exactly one, and it has four positive definite triples.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.argmaxRefuterFrame`, `Gtz.argmaxRefuterScale` and their six laws,
  `Gtz.not_atomLargestPivotPairClosed`, `Gtz.not_atomLargestPivotEnergyClosed`,
  `Gtz.AtomSomeLargestPivotPairClosed`, `Gtz.not_atomSomeLargestPivotPairClosed` —
  **THE SELECTED RESIDUE IS FALSE IN EACH OF ITS THREE FORMS.**
* `Gtz.projectedAtom_eq_planeShadow`, `Gtz.projectedAtom_self_eq_zero`,
  `Gtz.sum_erase_projectedAtom_frame`, `Gtz.sum_erase_kernelSpike_smul_projectedAtom` —
  **THE PLANE FRAME AND ITS VECTOR DEPENDENCY, THROUGH THE SHADOW BRIDGE.**
* `Gtz.sum_erase_deflatedDiag` — **THE DEFLATED DIAGONAL TOTAL.**
* `Gtz.acuteSign` and its four laws, `Gtz.exists_pivotPair_of_acuteSign` —
  **THE ACUTE GAUGE IS FREE.**
* `Gtz.sum_erase_sum_erase_projectedPairDet`, `Gtz.sum_erase_sum_erase_spikePairForm`,
  `Gtz.sum_erase_sum_erase_spikedPairDet`, `Gtz.sum_erase_sum_erase_deflatedGram_sq` —
  **THE FOUR PAIR TOTALS.**
* `Gtz.pivotSpikeWeight_nonneg`, `Gtz.atomTripleDet_pos_of_deflatedModulus`,
  `Gtz.exists_deflated_pair_of_deflatedModulus` — **THE SIGN-BLIND DEFLATED CELL.**
-/

namespace Gtz

open Matrix

variable {slotCount rank : ℕ}

/-! ## Layer 0 — the refutation of the selected residue -/

/-- The REFUTER FRAME of the selected residue: six atoms of integer entries over five.  Slot
`4` is the negative of slot `0`, so the two are antiparallel. -/
noncomputable def argmaxRefuterFrame : Fin 6 → (Fin 3 → ℝ) :=
  ![![3/5, -1/5, -1/5], ![2/5, -1/5, 3/5], ![1/5, 3/5, 3/5],
    ![1/5, 2/5, -1/5], ![-3/5, 1/5, 1/5], ![-1/5, -3/5, 2/5]]

/-- The REFUTER SCALES of the selected residue: six integer numerators over `125`. -/
noncomputable def argmaxRefuterScale : Fin 6 → ℝ :=
  ![4/125, 18/125, 44/125, 20/125, 4/125, 34/125]

/-- **THE REFUTER IS A TIGHT FRAME.**  The frame residual is exactly zero. -/
theorem argmaxRefuterFrame_frame : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, (argmaxRefuterFrame slot ⬝ᵥ probe) * (argmaxRefuterFrame slot ⬝ᵥ direction))
      = probe ⬝ᵥ direction := by
  intro probe direction
  simp only [argmaxRefuterFrame, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val, Fin.isValue]
  ring

/-- Each refuter scale is positive. -/
theorem argmaxRefuterScale_pos : ∀ slot, 0 < argmaxRefuterScale slot := by
  intro slot
  fin_cases slot <;> norm_num [argmaxRefuterScale]

/-- The refuter scales total `124/125`, which is below one. -/
theorem argmaxRefuterScale_sum : (∑ slot, argmaxRefuterScale slot) = 124 / 125 := by
  simp only [argmaxRefuterScale, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, Fin.isValue]
  norm_num

/-- **THE SIX SHIFTED DIAGONALS OF THE REFUTER.**  Their values are
`(51, 52, 51, 10, 51, 36) / 125`. -/
theorem argmaxRefuterFrame_shiftedDiag (slot : Fin 6) :
    atomShiftedDiag argmaxRefuterFrame argmaxRefuterScale slot
      = ![51/125, 52/125, 51/125, 10/125, 51/125, 36/125] slot := by
  fin_cases slot <;>
    simp only [atomShiftedDiag, atomGram, argmaxRefuterFrame, argmaxRefuterScale, dotProduct,
      Fin.sum_univ_three, Fin.isValue] <;>
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The shifted diagonal of the maximal slot of the refuter is `52/125`. -/
theorem argmaxRefuterFrame_shiftedDiag_one :
    atomShiftedDiag argmaxRefuterFrame argmaxRefuterScale 1 = 52 / 125 := by
  simp only [atomShiftedDiag, atomGram, argmaxRefuterFrame, argmaxRefuterScale, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Fin.isValue]
  norm_num

/-- **SLOT `1` OF THE REFUTER IS MAXIMAL.** -/
theorem argmaxRefuterFrame_argmax (slot : Fin 6) :
    atomShiftedDiag argmaxRefuterFrame argmaxRefuterScale slot
      ≤ atomShiftedDiag argmaxRefuterFrame argmaxRefuterScale 1 := by
  fin_cases slot <;>
    simp only [atomShiftedDiag, atomGram, argmaxRefuterFrame, argmaxRefuterScale, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Fin.isValue] <;>
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- **THE MAXIMAL SLOT OF THE REFUTER IS UNIQUE.**  The gap to the next slot is `1/125`.  So
the existential form of the selected residue over the maximal slots has no room. -/
theorem argmaxRefuterFrame_argmax_unique {pivot : Fin 6}
    (hmax : ∀ slot, atomShiftedDiag argmaxRefuterFrame argmaxRefuterScale slot
      ≤ atomShiftedDiag argmaxRefuterFrame argmaxRefuterScale pivot) :
    pivot = 1 := by
  have h := hmax 1
  rw [argmaxRefuterFrame_shiftedDiag 1, argmaxRefuterFrame_shiftedDiag pivot] at h
  fin_cases pivot
  · exfalso; norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  · rfl
  · exfalso; norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  · exfalso; norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  · exfalso; norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  · exfalso; norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h

/-- **EACH TRIPLE DETERMINANT THROUGH THE MAXIMAL SLOT IS NEGATIVE.**  The ten values are
`-2448/1953125`, `-31/390625`, `-18848/1953125`, `-603/1953125`, `-9151/390625`,
`-2448/1953125`, `-101403/1953125`, `-31/390625`, `-11936/390625` and `-603/1953125`.  The
largest is `-31/390625`. -/
theorem argmaxRefuterFrame_tripleDet_neg (slotOne slotTwo : Fin 6)
    (hone : (1 : Fin 6) ≠ slotOne) (htwo : (1 : Fin 6) ≠ slotTwo) (hne : slotOne ≠ slotTwo) :
    atomTripleDet argmaxRefuterFrame argmaxRefuterScale 1 slotOne slotTwo < 0 := by
  fin_cases slotOne <;> fin_cases slotTwo <;>
    first
      | exact absurd rfl hone
      | exact absurd rfl htwo
      | exact absurd rfl hne
      | (simp only [atomTripleDet, atomShiftedDiag, atomGram, argmaxRefuterFrame,
           argmaxRefuterScale, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
           Fin.isValue]
         norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons])

/-- **THE SELECTED RESIDUE IS FALSE.**  The pivot of largest shifted diagonal does not always
extend to a deflated pair.  The bridge `Gtz.gtzWeighted_six_three_of_largestPivot` stays a
valid implication, and its hypothesis is now known to be false. -/
theorem not_atomLargestPivotPairClosed : ¬ AtomLargestPivotPairClosed := by
  intro hlargest
  obtain ⟨c, d, hpc, hpd, hcd, hminor, hcross⟩ :=
    hlargest argmaxRefuterFrame argmaxRefuterScale argmaxRefuterScale_pos
      (by rw [argmaxRefuterScale_sum]; norm_num) argmaxRefuterFrame_frame 1
      argmaxRefuterFrame_argmax
  have hdod := atomTripleDet_deflate argmaxRefuterFrame argmaxRefuterScale 1 c d
  have hpivot : 0 < atomShiftedDiag argmaxRefuterFrame argmaxRefuterScale 1 := by
    rw [argmaxRefuterFrame_shiftedDiag_one]; norm_num
  have hdet : 0 < atomTripleDet argmaxRefuterFrame argmaxRefuterScale 1 c d := by
    by_contra hnot
    push Not at hnot
    nlinarith [hdod, hcross, hpivot]
  exact absurd hdet (not_lt.mpr (argmaxRefuterFrame_tripleDet_neg c d hpc hpd hcd).le)

/-- **THE ENERGY FORM OF THE SELECTED RESIDUE IS FALSE**, by the landed equivalence. -/
theorem not_atomLargestPivotEnergyClosed : ¬ AtomLargestPivotEnergyClosed := by
  intro h
  exact not_atomLargestPivotPairClosed (atomLargestPivotPairClosed_of_energy h)

/-- **THE EXISTENTIAL FORM OF THE SELECTED RESIDUE.**  It asks SOME slot of maximal shifted
diagonal to extend to a deflated pair.  It is weaker than `Gtz.AtomLargestPivotPairClosed` and
it still closes the cell. -/
def AtomSomeLargestPivotPairClosed : Prop :=
  ∀ (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ),
    (∀ slot, 0 < scale slot) →
    (∑ slot, scale slot) < 1 →
    (∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction) →
    ∃ pivot slotOne slotTwo : Fin 6,
      (∀ slot, atomShiftedDiag atom scale slot ≤ atomShiftedDiag atom scale pivot)
        ∧ pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < atomPairMinor atom scale pivot slotOne
        ∧ atomPivotCross atom scale pivot slotOne slotTwo ^ 2
            < atomPairMinor atom scale pivot slotOne * atomPairMinor atom scale pivot slotTwo

/-- **THE EXISTENTIAL FORM CLOSES THE PIVOT PAIR RESIDUE.** -/
theorem atomPivotPairClosed_of_someLargestPivot
    (hsome : AtomSomeLargestPivotPairClosed) : AtomPivotPairClosed := by
  intro atom scale hpos hsmall hframe
  obtain ⟨pivot, slotOne, slotTwo, hmax, hone, htwo, hne, hminor, hcross⟩ :=
    hsome atom scale hpos hsmall hframe
  exact ⟨pivot, slotOne, slotTwo, hone, htwo, hne,
    lt_trans (by norm_num) (shiftedDiag_pos_of_argmax hframe hsmall hmax), hminor, hcross⟩

/-- **THE EXISTENTIAL FORM OF THE SELECTED RESIDUE IS FALSE.**  The same refuter kills it,
because its maximal slot is unique. -/
theorem not_atomSomeLargestPivotPairClosed : ¬ AtomSomeLargestPivotPairClosed := by
  intro hsome
  obtain ⟨pivot, c, d, hmax, hpc, hpd, hcd, hminor, hcross⟩ :=
    hsome argmaxRefuterFrame argmaxRefuterScale argmaxRefuterScale_pos
      (by rw [argmaxRefuterScale_sum]; norm_num) argmaxRefuterFrame_frame
  have hone : pivot = 1 := argmaxRefuterFrame_argmax_unique hmax
  subst hone
  have hdod := atomTripleDet_deflate argmaxRefuterFrame argmaxRefuterScale 1 c d
  have hpivot : 0 < atomShiftedDiag argmaxRefuterFrame argmaxRefuterScale 1 := by
    rw [argmaxRefuterFrame_shiftedDiag_one]; norm_num
  have hdet : 0 < atomTripleDet argmaxRefuterFrame argmaxRefuterScale 1 c d := by
    by_contra hnot
    push Not at hnot
    nlinarith [hdod, hcross, hpivot]
  exact absurd hdet (not_lt.mpr (argmaxRefuterFrame_tripleDet_neg c d hpc hpd hcd).le)

/-! ## Layer 1 — the plane frame and its vector dependency -/

/-- **THE SHADOW BRIDGE.**  The projected atom of a slot at a pivot IS the plane shadow of that
slot against the atom of the pivot.  The bridge joins the shadow layer of
`Gtz.Wave.PivotSchurLift` to the spiked layer of `Gtz.Wave.SpikedRankTwoPair`. -/
theorem projectedAtom_eq_planeShadow (atom : Fin slotCount → (Fin rank → ℝ))
    (pivot slot : Fin slotCount) :
    projectedAtom atom pivot slot = planeShadow (atom pivot) (atom slot) := by
  funext index
  simp only [projectedAtom, planeShadow_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    atomGram]
  rw [dotProduct_comm (atom slot) (atom pivot)]

/-- The projected atom of the pivot itself vanishes. -/
theorem projectedAtom_self_eq_zero {atom : Fin slotCount → (Fin rank → ℝ)}
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0) :
    projectedAtom atom pivot pivot = 0 := by
  funext index
  simp only [projectedAtom, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    div_self hdiag, one_mul, sub_self]

/-- The plane shadow of the pivot atom against itself vanishes. -/
theorem planeShadow_pivot_self_eq_zero {atom : Fin slotCount → (Fin rank → ℝ)}
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0) :
    planeShadow (atom pivot) (atom pivot) = 0 := by
  rw [← projectedAtom_eq_planeShadow]
  exact projectedAtom_self_eq_zero hdiag

/-- **THE PLANAR PARSEVAL ON THE ERASED SLOTS.**  The projected atoms of the other slots are a
tight frame of the hyperplane orthogonal to the atom of the pivot.  This is the landed
`Gtz.shadow_frame_law` read through the shadow bridge, in the erased form that the spiked layer
consumes. -/
theorem sum_erase_projectedAtom_frame {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0)
    (probe direction : Fin rank → ℝ)
    (hprobe : atom pivot ⬝ᵥ probe = 0) (hdirection : atom pivot ⬝ᵥ direction = 0) :
    (∑ slot ∈ Finset.univ.erase pivot,
        (projectedAtom atom pivot slot ⬝ᵥ probe)
          * (projectedAtom atom pivot slot ⬝ᵥ direction))
      = probe ⬝ᵥ direction := by
  have hfull : (∑ slot, (planeShadow (atom pivot) (atom slot) ⬝ᵥ probe)
        * (planeShadow (atom pivot) (atom slot) ⬝ᵥ direction)) = probe ⬝ᵥ direction :=
    shadow_frame_law hframe pivot probe direction
      (by rw [dotProduct_comm]; exact hprobe) (by rw [dotProduct_comm]; exact hdirection)
  simp only [projectedAtom_eq_planeShadow]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ pivot), hfull,
    planeShadow_pivot_self_eq_zero hdiag, zero_dotProduct, zero_mul, sub_zero]

/-- **THE VECTOR DEPENDENCY.**  The kernel spike is a dependency of the projected atoms of the
other slots.  This is the landed `Gtz.sum_charge_smul_shadow` read through the shadow bridge.
The tree carried only the Gram form of this law, at
`Gtz.sum_erase_projectedGram_mul_kernelSpike`.  No spanning argument is necessary. -/
theorem sum_erase_kernelSpike_smul_projectedAtom {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0) :
    (∑ slot ∈ Finset.univ.erase pivot,
        kernelSpike atom pivot slot • projectedAtom atom pivot slot) = 0 := by
  have hfull := sum_charge_smul_shadow hframe hdiag
  simp only [kernelSpike, projectedAtom_eq_planeShadow]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ pivot), hfull,
    planeShadow_pivot_self_eq_zero hdiag, smul_zero, sub_zero]

/-- **THE DEFLATED DIAGONAL TOTAL.**  The trace law of the deflated plane.  The tree carried
this only as an unnamed step inside the proof of `Gtz.sum_erase_deflatedObstruction`. -/
theorem sum_erase_deflatedDiag {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0) :
    (∑ slot ∈ Finset.univ.erase pivot,
        (deflatedGram atom scale pivot slot slot - scale slot))
      = ((rank : ℝ) - 1)
        - scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot
        - ∑ slot ∈ Finset.univ.erase pivot, scale slot := by
  have hexp : ∀ slot : Fin slotCount, deflatedGram atom scale pivot slot slot - scale slot
      = projectedGram atom pivot slot slot
        - pivotSpikeWeight atom scale pivot * kernelSpike atom pivot slot ^ 2
        - scale slot := by
    intro slot
    rw [deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slot slot]
    ring
  rw [Finset.sum_congr rfl fun slot _ => hexp slot, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_erase_projectedGram_diag hframe hdiag,
    pivotSpikeWeight_mul_sum_kernelSpike_sq hframe scale hdiag hpivot]

/-! ## Layer 2 — the acute gauge -/

/-- The ACUTE SIGN of a slot at a pivot: the sign that makes the Gram entry of the slot against
the pivot nonnegative.  The tree carried this gauge only inside two proofs of
`Gtz.Wave.WideSpectralAtomForm`. -/
noncomputable def acuteSign (atom : Fin slotCount → (Fin rank → ℝ))
    (pivot slot : Fin slotCount) : ℝ :=
  if 0 ≤ atomGram atom pivot slot then 1 else -1

/-- The acute sign squares to one, so it is a gauge of `Gtz.atomSwitch`. -/
theorem acuteSign_sq (atom : Fin slotCount → (Fin rank → ℝ)) (pivot slot : Fin slotCount) :
    acuteSign atom pivot slot ^ 2 = 1 := by
  simp only [acuteSign]
  split_ifs <;> norm_num

/-- The acute sign of the pivot against itself is one, because a Gram diagonal is
nonnegative. -/
theorem acuteSign_self (atom : Fin slotCount → (Fin rank → ℝ)) (pivot : Fin slotCount) :
    acuteSign atom pivot pivot = 1 := by
  simp only [acuteSign]
  split_ifs with hsign
  · rfl
  · exact absurd (atomGram_diag_nonneg atom pivot) hsign

/-- **THE ACUTE GAUGE MAKES THE PIVOT ROW NONNEGATIVE.**  In the switched family each Gram
entry of a slot against the pivot is the magnitude of the original entry. -/
theorem atomGram_atomSwitch_acuteSign (atom : Fin slotCount → (Fin rank → ℝ))
    (pivot slot : Fin slotCount) :
    atomGram (atomSwitch atom (acuteSign atom pivot)) pivot slot
      = |atomGram atom pivot slot| := by
  rw [atomGram_atomSwitch, acuteSign_self, one_mul]
  simp only [acuteSign]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

/-- **THE ACUTE GAUGE KEEPS THE FRAME LAW.**  So a switched datum is again a datum of the
residue. -/
theorem frame_atomSwitch_acuteSign {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (pivot : Fin slotCount) (probe direction : Fin rank → ℝ) :
    (∑ slot, (atomSwitch atom (acuteSign atom pivot) slot ⬝ᵥ probe)
        * (atomSwitch atom (acuteSign atom pivot) slot ⬝ᵥ direction))
      = probe ⬝ᵥ direction :=
  frame_atomSwitch (fun slot => acuteSign_sq atom pivot slot) hframe probe direction

/-- **THE ACUTE GAUGE IS FREE.**  A deflated pair of the switched family is a deflated pair of
the original family.  So a certificate may read the acute gauge at no cost. -/
theorem exists_pivotPair_of_acuteSign {atom : Fin slotCount → (Fin rank → ℝ)}
    {scale : Fin slotCount → ℝ} {pivot slotOne slotTwo : Fin slotCount}
    (hminor : 0 < atomPairMinor (atomSwitch atom (acuteSign atom pivot)) scale pivot slotOne)
    (hcross : atomPivotCross (atomSwitch atom (acuteSign atom pivot))
            scale pivot slotOne slotTwo ^ 2
        < atomPairMinor (atomSwitch atom (acuteSign atom pivot)) scale pivot slotOne
          * atomPairMinor (atomSwitch atom (acuteSign atom pivot)) scale pivot slotTwo) :
    0 < atomPairMinor atom scale pivot slotOne
      ∧ atomPivotCross atom scale pivot slotOne slotTwo ^ 2
          < atomPairMinor atom scale pivot slotOne
            * atomPairMinor atom scale pivot slotTwo := by
  rw [atomPairMinor_atomSwitch atom scale (acuteSign_sq atom pivot pivot)
    (acuteSign_sq atom pivot slotOne)] at hminor
  rw [atomPivotCross_atomSwitch atom scale (acuteSign_sq atom pivot pivot),
    sign_pair_mul_sq (acuteSign_sq atom pivot slotOne) (acuteSign_sq atom pivot slotTwo),
    atomPairMinor_atomSwitch atom scale (acuteSign_sq atom pivot pivot)
      (acuteSign_sq atom pivot slotOne),
    atomPairMinor_atomSwitch atom scale (acuteSign_sq atom pivot pivot)
      (acuteSign_sq atom pivot slotTwo)] at hcross
  exact ⟨hminor, hcross⟩

/-! ## Layer 3 — the pair totals of the deflated plane -/

/-- **THE PROJECTED PAIR TOTAL.**  Cauchy-Binet on the plane frame: over the ordered pairs of
the other slots the pair determinant of the projected Gram totals `(rank - 1)^2 - (rank - 1)`.
The diagonal terms vanish, so no restriction to distinct slots is necessary. -/
theorem sum_erase_sum_erase_projectedPairDet {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0) :
    (∑ rowSlot ∈ Finset.univ.erase pivot, ∑ colSlot ∈ Finset.univ.erase pivot,
        (projectedGram atom pivot rowSlot rowSlot * projectedGram atom pivot colSlot colSlot
          - projectedGram atom pivot rowSlot colSlot ^ 2))
      = ((rank : ℝ) - 1) ^ 2 - ((rank : ℝ) - 1) := by
  have htrace := sum_erase_projectedGram_diag hframe (atom := atom) hdiag
  have hsquare : ∀ rowSlot : Fin slotCount,
      (∑ colSlot ∈ Finset.univ.erase pivot, projectedGram atom pivot rowSlot colSlot ^ 2)
        = projectedGram atom pivot rowSlot rowSlot := by
    intro rowSlot
    rw [← sum_erase_projectedGram_mul hframe hdiag rowSlot rowSlot]
    exact Finset.sum_congr rfl fun colSlot _ => by
      rw [sq, projectedGram_comm atom pivot colSlot rowSlot]
  have hrow : ∀ rowSlot : Fin slotCount,
      (∑ colSlot ∈ Finset.univ.erase pivot,
          (projectedGram atom pivot rowSlot rowSlot * projectedGram atom pivot colSlot colSlot
            - projectedGram atom pivot rowSlot colSlot ^ 2))
        = projectedGram atom pivot rowSlot rowSlot * ((rank : ℝ) - 1)
          - projectedGram atom pivot rowSlot rowSlot := by
    intro rowSlot
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htrace, hsquare rowSlot]
  rw [Finset.sum_congr rfl fun rowSlot _ => hrow rowSlot, Finset.sum_sub_distrib,
    ← Finset.sum_mul, htrace]
  ring

/-- **THE SPIKE PAIR TOTAL.**  Over the ordered pairs of the other slots the adjugate form of
the spike totals `2 (rank - 1)` against the spike norm.  The cross term vanishes, because the
spike lies in the kernel of the plane frame. -/
theorem sum_erase_sum_erase_spikePairForm {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {pivot : Fin slotCount} (hdiag : atomGram atom pivot pivot ≠ 0) :
    (∑ rowSlot ∈ Finset.univ.erase pivot, ∑ colSlot ∈ Finset.univ.erase pivot,
        (kernelSpike atom pivot rowSlot ^ 2 * projectedGram atom pivot colSlot colSlot
          + kernelSpike atom pivot colSlot ^ 2 * projectedGram atom pivot rowSlot rowSlot
          - 2 * kernelSpike atom pivot rowSlot * kernelSpike atom pivot colSlot
              * projectedGram atom pivot rowSlot colSlot))
      = 2 * ((rank : ℝ) - 1)
        * (atomGram atom pivot pivot * (1 - atomGram atom pivot pivot)) := by
  have htrace := sum_erase_projectedGram_diag hframe (atom := atom) hdiag
  have hnorm := sum_erase_kernelSpike_sq hframe (atom := atom) pivot
  have hrow : ∀ rowSlot : Fin slotCount,
      (∑ colSlot ∈ Finset.univ.erase pivot,
          (kernelSpike atom pivot rowSlot ^ 2 * projectedGram atom pivot colSlot colSlot
            + kernelSpike atom pivot colSlot ^ 2 * projectedGram atom pivot rowSlot rowSlot
            - 2 * kernelSpike atom pivot rowSlot * kernelSpike atom pivot colSlot
                * projectedGram atom pivot rowSlot colSlot))
        = kernelSpike atom pivot rowSlot ^ 2 * ((rank : ℝ) - 1)
          + (atomGram atom pivot pivot * (1 - atomGram atom pivot pivot))
            * projectedGram atom pivot rowSlot rowSlot := by
    intro rowSlot
    have hcross : (∑ colSlot ∈ Finset.univ.erase pivot,
        2 * kernelSpike atom pivot rowSlot * kernelSpike atom pivot colSlot
          * projectedGram atom pivot rowSlot colSlot) = 0 := by
      have hfactor : (∑ colSlot ∈ Finset.univ.erase pivot,
          2 * kernelSpike atom pivot rowSlot * kernelSpike atom pivot colSlot
            * projectedGram atom pivot rowSlot colSlot)
          = (2 * kernelSpike atom pivot rowSlot)
            * ∑ colSlot ∈ Finset.univ.erase pivot,
                (projectedGram atom pivot rowSlot colSlot * kernelSpike atom pivot colSlot) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun colSlot _ => by ring
      rw [hfactor, sum_erase_projectedGram_mul_kernelSpike hframe hdiag rowSlot, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      htrace, hnorm, hcross, sub_zero]
  rw [Finset.sum_congr rfl fun rowSlot _ => hrow rowSlot, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hnorm, htrace]
  ring

/-- **THE SPIKED PAIR TOTAL, AND THE SOURCE OF THE CONSTANT TWO.**  At rank three the right
side is `2 - 4 e`, with `e` the spike trace.  The square of the spike weight cancels pointwise,
so the total is the projected total minus the spike weight times the spike total. -/
theorem sum_erase_sum_erase_spikedPairDet {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0) :
    (∑ rowSlot ∈ Finset.univ.erase pivot, ∑ colSlot ∈ Finset.univ.erase pivot,
        ((projectedGram atom pivot rowSlot rowSlot
            - pivotSpikeWeight atom scale pivot * kernelSpike atom pivot rowSlot ^ 2)
          * (projectedGram atom pivot colSlot colSlot
            - pivotSpikeWeight atom scale pivot * kernelSpike atom pivot colSlot ^ 2)
          - (projectedGram atom pivot rowSlot colSlot
            - pivotSpikeWeight atom scale pivot
                * (kernelSpike atom pivot rowSlot * kernelSpike atom pivot colSlot)) ^ 2))
      = (((rank : ℝ) - 1) ^ 2 - ((rank : ℝ) - 1))
        - 2 * ((rank : ℝ) - 1)
          * (scale pivot * (1 - atomGram atom pivot pivot)
              / atomShiftedDiag atom scale pivot) := by
  have hrow : ∀ rowSlot : Fin slotCount,
      (∑ colSlot ∈ Finset.univ.erase pivot,
          ((projectedGram atom pivot rowSlot rowSlot
              - pivotSpikeWeight atom scale pivot * kernelSpike atom pivot rowSlot ^ 2)
            * (projectedGram atom pivot colSlot colSlot
              - pivotSpikeWeight atom scale pivot * kernelSpike atom pivot colSlot ^ 2)
            - (projectedGram atom pivot rowSlot colSlot
              - pivotSpikeWeight atom scale pivot
                  * (kernelSpike atom pivot rowSlot * kernelSpike atom pivot colSlot)) ^ 2))
        = (∑ colSlot ∈ Finset.univ.erase pivot,
            (projectedGram atom pivot rowSlot rowSlot * projectedGram atom pivot colSlot colSlot
              - projectedGram atom pivot rowSlot colSlot ^ 2))
          - pivotSpikeWeight atom scale pivot
            * ∑ colSlot ∈ Finset.univ.erase pivot,
                (kernelSpike atom pivot rowSlot ^ 2 * projectedGram atom pivot colSlot colSlot
                  + kernelSpike atom pivot colSlot ^ 2
                      * projectedGram atom pivot rowSlot rowSlot
                  - 2 * kernelSpike atom pivot rowSlot * kernelSpike atom pivot colSlot
                      * projectedGram atom pivot rowSlot colSlot) := by
    intro rowSlot
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun colSlot _ => by ring
  rw [Finset.sum_congr rfl fun rowSlot _ => hrow rowSlot, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_erase_sum_erase_projectedPairDet hframe hdiag,
    sum_erase_sum_erase_spikePairForm hframe hdiag]
  have hspike := pivotSpikeWeight_mul_sum_kernelSpike_sq hframe scale hdiag hpivot
  rw [sum_erase_kernelSpike_sq hframe pivot] at hspike
  linear_combination (-2 * ((rank : ℝ) - 1)) * hspike

/-- **THE SQUARE TOTAL OF THE DEFLATED GRAM.**  Over the ordered pairs of the other slots the
square of the deflated Gram totals `rank - 1` plus the square of the spike trace. -/
theorem sum_erase_sum_erase_deflatedGram_sq {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0) :
    (∑ rowSlot ∈ Finset.univ.erase pivot, ∑ colSlot ∈ Finset.univ.erase pivot,
        deflatedGram atom scale pivot rowSlot colSlot ^ 2)
      = ((rank : ℝ) - 1)
        + (scale pivot * (1 - atomGram atom pivot pivot)
            / atomShiftedDiag atom scale pivot) ^ 2 := by
  have hspike := pivotSpikeWeight_mul_sum_kernelSpike_sq hframe scale hdiag hpivot
  rw [sum_erase_kernelSpike_sq hframe pivot] at hspike
  rw [Finset.sum_congr rfl fun rowSlot _ =>
      sum_erase_deflatedGram_sq hframe scale hdiag hpivot rowSlot,
    Finset.sum_add_distrib, sum_erase_projectedGram_diag hframe hdiag, ← Finset.mul_sum,
    sum_erase_kernelSpike_sq hframe pivot]
  linear_combination (pivotSpikeWeight atom scale pivot
      * (atomGram atom pivot pivot * (1 - atomGram atom pivot pivot))
    + scale pivot * (1 - atomGram atom pivot pivot)
        / atomShiftedDiag atom scale pivot) * hspike

/-! ## Layer 4 — the sign-blind deflated cell -/

/-- The spike weight is nonnegative at a live pivot of nonnegative scale. -/
theorem pivotSpikeWeight_nonneg {atom : Fin slotCount → (Fin rank → ℝ)}
    {scale : Fin slotCount → ℝ} {pivot : Fin slotCount}
    (hscale : 0 ≤ scale pivot) (hdiag : 0 ≤ atomGram atom pivot pivot)
    (hpivot : 0 ≤ atomShiftedDiag atom scale pivot) :
    0 ≤ pivotSpikeWeight atom scale pivot :=
  div_nonneg hscale (mul_nonneg hdiag hpivot)

/-- **THE SIGN-BLIND DEFLATED CELL.**  A pair whose deflated diagonals have a product above the
square of the modulus bound on the deflated cross entry has a positive triple determinant.  The
bound splits the deflated cross entry into the planar part and the spike part, and it reads
each magnitude alone.  So the cell never reads the orientation of the triangle.  It needs no
sign hypothesis on the two deflated diagonals, because a positive product of a larger bound is
already enough. -/
theorem atomTripleDet_pos_of_deflatedModulus {atom : Fin slotCount → (Fin rank → ℝ)}
    {scale : Fin slotCount → ℝ} {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot)
    (hbound : (|projectedGram atom pivot slotOne slotTwo|
          + pivotSpikeWeight atom scale pivot
            * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|)) ^ 2
        < (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
          * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)) :
    0 < atomTripleDet atom scale pivot slotOne slotTwo := by
  have hne : atomShiftedDiag atom scale pivot ≠ 0 := ne_of_gt hpivot
  have hsplit := deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hne slotOne slotTwo
  have habs : |deflatedGram atom scale pivot slotOne slotTwo|
      ≤ |projectedGram atom pivot slotOne slotTwo|
        + pivotSpikeWeight atom scale pivot
          * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|) := by
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hspike]
  have hsq : deflatedGram atom scale pivot slotOne slotTwo ^ 2
      ≤ (|projectedGram atom pivot slotOne slotTwo|
          + pivotSpikeWeight atom scale pivot
            * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|)) ^ 2 := by
    rw [← sq_abs (deflatedGram atom scale pivot slotOne slotTwo), sq, sq]
    exact mul_self_le_mul_self (abs_nonneg _) habs
  rw [atomTripleDet_eq_shiftedDiag_mul_deflatedPairDet atom scale hne slotOne slotTwo]
  exact mul_pos hpivot (by linarith)

/-- **THE SIGN-BLIND CELL IN THE FORM THE RESIDUE CONSUMES.**  The sign of the FIRST deflated
diagonal is necessary here, and only there, because `Gtz.AtomPivotPairClosed` asks for a
positive pair minor at the first slot.  A positive triple determinant alone does not give a
positive definite block, because two negative diagonals also give a positive determinant. -/
theorem exists_deflated_pair_of_deflatedModulus {atom : Fin slotCount → (Fin rank → ℝ)}
    {scale : Fin slotCount → ℝ} {pivot slotOne slotTwo : Fin slotCount}
    (hp1 : pivot ≠ slotOne) (hp2 : pivot ≠ slotTwo) (h12 : slotOne ≠ slotTwo)
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot)
    (hone : 0 < deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
    (hbound : (|projectedGram atom pivot slotOne slotTwo|
          + pivotSpikeWeight atom scale pivot
            * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|)) ^ 2
        < (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
          * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)) :
    ∃ carrier rowSlot colSlot : Fin slotCount,
      carrier ≠ rowSlot ∧ carrier ≠ colSlot ∧ rowSlot ≠ colSlot
        ∧ 0 < atomShiftedDiag atom scale carrier
        ∧ 0 < atomPairMinor atom scale carrier rowSlot
        ∧ atomPivotCross atom scale carrier rowSlot colSlot ^ 2
            < atomPairMinor atom scale carrier rowSlot
              * atomPairMinor atom scale carrier colSlot := by
  refine ⟨pivot, slotOne, slotTwo, hp1, hp2, h12, hpivot, ?_, ?_⟩
  · rw [atomPairMinor_eq_shiftedDiag_mul_deflatedDiag atom scale (ne_of_gt hpivot) slotOne]
    exact mul_pos hpivot hone
  · exact deflated_pair_of_tripleDet_pos hpivot
      (atomTripleDet_pos_of_deflatedModulus hdiag hpivot hspike hbound)

end Gtz
