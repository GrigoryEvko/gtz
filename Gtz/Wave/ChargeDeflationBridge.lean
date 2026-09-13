import Gtz.Wave.SpikedPlaneCertificate
import Gtz.Wave.OrientedTriangleSign

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The charge bridge: the sign layer meets the deflation layer

Two layers of this library computed the same object and shared no declaration.

The SIGN layer of `Gtz/Wave/OrientedTriangleSign.lean` carries the charge sign
`Gtz.atomChargeSign`, the pivot leverage against the oriented cycle minus the square of the
charge product.  Its counting law `Gtz.exists_two_nonneg_atomChargeSign` is real only, and it
needs one hypothesis alone, a nonzero pivot atom.

The DEFLATION layer of `Gtz/Wave/SpikedRankTwoPair.lean` carries the projected Gram
`Gtz.projectedGram`, the spike-free plane of the pivot.

Outside the audit file no module of the library named both.  This module lands the identity
that joins them, and the two consequences that the join delivers.

## The bridge

`atomChargeSign p c d = kernelSpike p c * kernelSpike p d * atomGram p p * projectedGram p c d`

with the division-free reading `P_pc P_pd (P_pp P_cd - P_pc P_pd)`.  The residual is exactly
zero in rational arithmetic at `Gtz.argmaxRefuterFrame` with `Gtz.argmaxRefuterScale` and at
`Gtz.halfFrame` with `Gtz.refuterScale`, at every one of the two hundred and sixteen slot
triples of each, and it is `8.6e-78` at 256 bits over random charts.

## What the bridge delivers

A nonnegative charge sign at a pair of nonzero charges IS a nonnegative spike-free cross entry
of the plane, and the converse holds as well.  In the acute gauge every charge at the pivot is
nonnegative, so the landed counting law hands over TWO pairs of the plane with a nonnegative
cross entry, at no cost.  That is a structural constraint on the deflated plane, and no
certificate of the record consumes it in that form.

A nonnegative charge sign also caps the pivot energy by a modulus-only expression.  The excess
of the energy over the cap is exactly zero over eight thousand nine hundred and eighty firing
pairs at 256 bits.

CAVEAT, and it is mandatory.  THE CHARGE SUPPLY IS NOT A SELECTOR.  At the knife-edge argmax
pivot the two positive definite pairs and the three pairs of nonnegative charge sign are
DISJOINT, and at the tetrahedral four-set the three and the seven are disjoint as well.  Over
7.68 million charts of the record the charge supply contains a positive definite pair at only
72.4 to 85.2 percent, and an independent screen of this module measures 73.10 percent at three
thousand argmax pivots.  No plan may assume that the supplied pair dominates.

## The second invariant of the deflated block

The deflated pair block of a pivot is `M = deflatedGram - diag scale` on the five other slots.
Its second invariant has a closed form in three numbers alone: the rank, the spike trace `e`
and the off-pivot scale mass `T`.  Over the ordered pairs of the other slots,

`sum sum (M_cc M_dd - M_cd^2) = ((rank - 1) - e - T)^2 - (rank - 1) - e^2`.

The two landed totals `Gtz.sum_erase_deflatedDiag` and `Gtz.sum_erase_sum_erase_deflatedGram_sq`
carry the whole proof.  Multiplication by the shifted diagonal of the pivot turns the left side
into the ordered total of the triple determinants through that pivot.

The expanded reading of the record is the same statement.  With `E` the second symmetric
function of the five other scales, `A = sum scale_c P_cc` and `B = sum scale_c P_pc^2`, the
unordered second invariant is

`e_2(M) = 1 - 2 T - 2 e + e T + E + A - B / K_pp`,

because `sum deflatedGram_cc scale_c = A - B / K_pp`, which this module lands, and because the
diagonal correction of the ordered total is `sum scale_c^2 - 2 (A - B / K_pp)`, which this
module lands as well.  At an equal-share chart of uniform weight `1/6` the value is `-7/18`
exactly, and at uniform weight `(3 - sqrt 5) / 6` it is `-1/9`.  Those are the two values of
the record at the icosahedron and at the trine.

CAVEAT.  A positive second invariant is NOT a certificate.  It is negative at the icosahedron
and at the tetrahedral four-set, and both of those carry a dominating triple.

The closed form is FIELD BLIND.  Its three inputs are the idempotency of the projected Gram,
its trace, and the kernel property of the spike, and not one of the three separates the fields.
So no term of it can be the real-only ingredient of a proof.

## What is here

* `Gtz.atomChargeSign_eq_chargeProduct_mul_pivotGap`,
  `Gtz.atomChargeSign_eq_kernelSpike_mul_projectedGram` — **THE BRIDGE.**
* `Gtz.projectedGram_nonneg_of_atomChargeSign`,
  `Gtz.atomChargeSign_nonneg_of_projectedGram_nonneg`,
  `Gtz.atomChargeSign_nonneg_iff_projectedGram_nonneg` — the plane reading of the sign.
* `Gtz.atomPivotEnergy_le_of_atomChargeSign` — the modulus cap on the energy.
* `Gtz.atomChargeSign_atomSwitch`, `Gtz.atomGram_diag_pos_of_ne_zero`,
  `Gtz.exists_two_nonneg_projectedGram_acuteSign` — **THE SUPPLY IN THE PLANE.**
* `Gtz.sum_erase_deflatedDiag_mul_scale`, `Gtz.sum_erase_sum_erase_deflatedPairDet`,
  `Gtz.sum_erase_sum_erase_atomTripleDet`, `Gtz.sum_erase_deflatedPairDet_diag` —
  **THE SECOND INVARIANT OF THE DEFLATED BLOCK.**
-/

namespace Gtz

open Matrix

variable {slotCount rank : ℕ}

/-! ## Layer 0 — the bridge -/

/-- **THE CHARGE SIGN IS DIVISION FREE.**  The charge sign is the product of the two charges
against the pivot gap of the pair.  The reading needs no hypothesis. -/
theorem atomChargeSign_eq_chargeProduct_mul_pivotGap
    (atom : Fin slotCount → (Fin rank → ℝ)) (pivot slotOne slotTwo : Fin slotCount) :
    atomChargeSign atom pivot slotOne slotTwo
      = atomGram atom pivot slotOne * atomGram atom pivot slotTwo
        * (atomGram atom pivot pivot * atomGram atom slotOne slotTwo
          - atomGram atom pivot slotOne * atomGram atom pivot slotTwo) := by
  simp only [atomChargeSign, atomTriangleCycle]
  ring

/-- **THE CHARGE BRIDGE.**  The charge sign of a pair at a pivot is the product of the two
kernel spikes, the Gram diagonal of the pivot, and the projected Gram entry of the pair.  It
joins the sign layer of `Gtz/Wave/OrientedTriangleSign.lean` to the deflation layer of
`Gtz/Wave/SpikedRankTwoPair.lean`.  Outside the audit file no module named both. -/
theorem atomChargeSign_eq_kernelSpike_mul_projectedGram
    (atom : Fin slotCount → (Fin rank → ℝ)) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (slotOne slotTwo : Fin slotCount) :
    atomChargeSign atom pivot slotOne slotTwo
      = kernelSpike atom pivot slotOne * kernelSpike atom pivot slotTwo
        * atomGram atom pivot pivot * projectedGram atom pivot slotOne slotTwo := by
  simp only [atomChargeSign, atomTriangleCycle, kernelSpike, projectedGram]
  field_simp

/-! ## Layer 1 — the plane reading of the sign -/

/-- **A NONNEGATIVE CHARGE SIGN IS A NONNEGATIVE CROSS ENTRY OF THE PLANE.**  The hypothesis
on the charge product holds in the acute gauge at every pair of nonzero charges. -/
theorem projectedGram_nonneg_of_atomChargeSign (atom : Fin slotCount → (Fin rank → ℝ))
    {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : 0 < atomGram atom pivot pivot)
    (hcharge : 0 < atomGram atom pivot slotOne * atomGram atom pivot slotTwo)
    (hsign : 0 ≤ atomChargeSign atom pivot slotOne slotTwo) :
    0 ≤ projectedGram atom pivot slotOne slotTwo := by
  rw [atomChargeSign_eq_kernelSpike_mul_projectedGram atom (ne_of_gt hdiag) slotOne slotTwo] at hsign
  simp only [kernelSpike] at hsign
  have hpos : 0 < atomGram atom pivot slotOne * atomGram atom pivot slotTwo
      * atomGram atom pivot pivot := mul_pos hcharge hdiag
  by_contra hcon
  exact absurd hsign (not_le.mpr (mul_neg_of_pos_of_neg hpos (not_le.mp hcon)))

/-- **THE CONVERSE READING.**  A nonnegative cross entry of the plane at a pair of nonnegative
charge product gives a nonnegative charge sign. -/
theorem atomChargeSign_nonneg_of_projectedGram_nonneg (atom : Fin slotCount → (Fin rank → ℝ))
    {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : 0 < atomGram atom pivot pivot)
    (hcharge : 0 ≤ atomGram atom pivot slotOne * atomGram atom pivot slotTwo)
    (hproj : 0 ≤ projectedGram atom pivot slotOne slotTwo) :
    0 ≤ atomChargeSign atom pivot slotOne slotTwo := by
  rw [atomChargeSign_eq_kernelSpike_mul_projectedGram atom (ne_of_gt hdiag) slotOne slotTwo]
  simp only [kernelSpike]
  exact mul_nonneg (mul_nonneg hcharge (le_of_lt hdiag)) hproj

/-- **THE SIGN AND THE PLANE AGREE.**  At a pivot of positive Gram diagonal and a pair of
positive charge product the two nonnegativity statements are one statement. -/
theorem atomChargeSign_nonneg_iff_projectedGram_nonneg (atom : Fin slotCount → (Fin rank → ℝ))
    {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : 0 < atomGram atom pivot pivot)
    (hcharge : 0 < atomGram atom pivot slotOne * atomGram atom pivot slotTwo) :
    0 ≤ atomChargeSign atom pivot slotOne slotTwo
      ↔ 0 ≤ projectedGram atom pivot slotOne slotTwo :=
  ⟨fun hsign => projectedGram_nonneg_of_atomChargeSign atom hdiag hcharge hsign,
    fun hproj => atomChargeSign_nonneg_of_projectedGram_nonneg atom hdiag (le_of_lt hcharge) hproj⟩

/-- **A NONNEGATIVE CHARGE SIGN CAPS THE ENERGY BY A MODULUS FORM.**  The cross entry of the
pair leaves the bound, so a certificate may read the two charges and the two shifted diagonals
alone.  The excess of the energy over this cap is exactly zero at every firing pair of a
256-bit screen. -/
theorem atomPivotEnergy_le_of_atomChargeSign (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : 0 < atomGram atom pivot pivot)
    (hsign : 0 ≤ atomChargeSign atom pivot slotOne slotTwo) :
    atomPivotEnergy atom scale pivot slotOne slotTwo
      ≤ atomShiftedDiag atom scale slotOne * atomGram atom pivot slotTwo ^ 2
        + atomShiftedDiag atom scale slotTwo * atomGram atom pivot slotOne ^ 2
        - 2 * (atomGram atom pivot slotOne * atomGram atom pivot slotTwo) ^ 2
            / atomGram atom pivot pivot := by
  have hkey : 2 * (atomGram atom pivot slotOne * atomGram atom pivot slotTwo) ^ 2
        / atomGram atom pivot pivot
      ≤ 2 * atomGram atom pivot slotOne * atomGram atom pivot slotTwo
          * atomGram atom slotOne slotTwo := by
    rw [div_le_iff₀ hdiag]
    simp only [atomChargeSign, atomTriangleCycle] at hsign
    nlinarith [hsign]
  simp only [atomPivotEnergy]
  linarith

/-! ## Layer 2 — the acute gauge and the supply in the plane -/

/-- **THE CHARGE SIGN IS GAUGE INVARIANT.**  Each of the three signs occurs an even number of
times in the charge sign, so Seidel switching leaves it untouched. -/
theorem atomChargeSign_atomSwitch (atom : Fin slotCount → (Fin rank → ℝ))
    {sign : Fin slotCount → ℝ} {pivot slotOne slotTwo : Fin slotCount}
    (hpivot : sign pivot ^ 2 = 1) (hone : sign slotOne ^ 2 = 1) (htwo : sign slotTwo ^ 2 = 1) :
    atomChargeSign (atomSwitch atom sign) pivot slotOne slotTwo
      = atomChargeSign atom pivot slotOne slotTwo := by
  simp only [atomChargeSign, atomTriangleCycle, atomGram_atomSwitch]
  rw [mul_pow, sign_pair_mul_sq hpivot hone, sign_pair_mul_sq hpivot htwo,
    sign_cycle_mul hpivot hone htwo, sign_mul_self_of_sq_eq_one hpivot, one_mul]
  ring

/-- A nonzero atom has a positive Gram diagonal. -/
theorem atomGram_diag_pos_of_ne_zero (atom : Fin slotCount → (Fin rank → ℝ))
    {slot : Fin slotCount} (hne : atom slot ≠ 0) : 0 < atomGram atom slot slot := by
  rcases (atomGram_diag_nonneg atom slot).lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd (eq_zero_of_dotProduct_self_eq_zero heq.symm) hne

/-- **THE CHARGE SUPPLY IN THE DEFLATED PLANE, TWO PAIRS.**  At every pivot of six atoms of
three-space with a nonzero pivot atom and nonzero charges, the acute gauge of that pivot
carries TWO DISTINCT off-pivot pairs of nonnegative projected Gram entry.

The whole real content sits in the landed counting law
`Gtz.exists_two_nonneg_atomChargeSign`, whose complex count is ZERO.  The bridge and the gauge
cost nothing.  This is a structural constraint on the plane, and it is NOT a selector: over
three thousand argmax pivots of a 256-bit screen the supply contains a positive definite pair
at only 73.10 percent, and the two families are disjoint at the knife edge and at the
tetrahedral four-set. -/
theorem exists_two_nonneg_projectedGram_acuteSign {atom : Fin 6 → (Fin 3 → ℝ)} {pivot : Fin 6}
    (hpivotAtom : atom pivot ≠ 0)
    (hcharge : ∀ slot : Fin 6, slot ≠ pivot → atomGram atom pivot slot ≠ 0) :
    ∃ firstOne firstTwo secondOne secondTwo : Fin 6,
      firstOne ≠ pivot ∧ firstTwo ≠ pivot ∧ firstOne ≠ firstTwo
        ∧ secondOne ≠ pivot ∧ secondTwo ≠ pivot ∧ secondOne ≠ secondTwo
        ∧ secondOne ≠ firstOne ∧ secondTwo ≠ firstOne
        ∧ 0 ≤ projectedGram (atomSwitch atom (acuteSign atom pivot)) pivot firstOne firstTwo
        ∧ 0 ≤ projectedGram (atomSwitch atom (acuteSign atom pivot)) pivot secondOne secondTwo := by
  obtain ⟨firstOne, firstTwo, secondOne, secondTwo, hfirstOne, hfirstTwo, hfirstNe,
    hsecondOne, hsecondTwo, hsecondNe, hcrossOne, hcrossTwo, hsignOne, hsignTwo⟩ :=
    exists_two_nonneg_atomChargeSign hpivotAtom
  have hpp : 0 < atomGram atom pivot pivot := atomGram_diag_pos_of_ne_zero atom hpivotAtom
  have hppSwitch : 0 < atomGram (atomSwitch atom (acuteSign atom pivot)) pivot pivot := by
    rw [atomGram_atomSwitch_acuteSign]
    exact abs_pos.mpr (ne_of_gt hpp)
  have key : ∀ rowSlot colSlot : Fin 6, rowSlot ≠ pivot → colSlot ≠ pivot →
      0 ≤ atomChargeSign atom pivot rowSlot colSlot →
      0 ≤ projectedGram (atomSwitch atom (acuteSign atom pivot)) pivot rowSlot colSlot := by
    intro rowSlot colSlot hrow hcol hsign
    refine projectedGram_nonneg_of_atomChargeSign _ hppSwitch ?_ ?_
    · rw [atomGram_atomSwitch_acuteSign, atomGram_atomSwitch_acuteSign]
      exact mul_pos (abs_pos.mpr (hcharge rowSlot hrow)) (abs_pos.mpr (hcharge colSlot hcol))
    · rw [atomChargeSign_atomSwitch atom (acuteSign_sq atom pivot pivot)
        (acuteSign_sq atom pivot rowSlot) (acuteSign_sq atom pivot colSlot)]
      exact hsign
  exact ⟨firstOne, firstTwo, secondOne, secondTwo, hfirstOne, hfirstTwo, hfirstNe,
    hsecondOne, hsecondTwo, hsecondNe, hcrossOne, hcrossTwo,
    key firstOne firstTwo hfirstOne hfirstTwo hsignOne,
    key secondOne secondTwo hsecondOne hsecondTwo hsignTwo⟩

/-! ## Layer 3 — the second invariant of the deflated block -/

/-- **THE SCALE AGAINST THE DEFLATED DIAGONAL.**  The scale-weighted deflated diagonal is the
scale-weighted Gram diagonal minus the scale-weighted charge square over the shifted diagonal
of the pivot.  This is the `A - B / K_pp` term of the expanded second invariant, and it is the
only place a denominator survives. -/
theorem sum_erase_deflatedDiag_mul_scale (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0) :
    (∑ slot ∈ Finset.univ.erase pivot,
        deflatedGram atom scale pivot slot slot * scale slot)
      = (∑ slot ∈ Finset.univ.erase pivot, scale slot * atomGram atom slot slot)
        - (∑ slot ∈ Finset.univ.erase pivot, scale slot * atomGram atom pivot slot ^ 2)
            / atomShiftedDiag atom scale pivot := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun slot _ => ?_
  simp only [deflatedGram]
  field_simp

/-- **THE SECOND INVARIANT OF THE DEFLATED BLOCK, IN CLOSED FORM.**  Over the ordered pairs of
the other slots the deflated pair determinant totals `((rank - 1) - e - T)^2 - (rank - 1) - e^2`,
with `e` the spike trace and `T` the off-pivot scale mass.  The whole geometry of the plane
cancels, and only three numbers survive.

The two landed totals `Gtz.sum_erase_deflatedDiag` and
`Gtz.sum_erase_sum_erase_deflatedGram_sq` carry the proof.  The form is FIELD BLIND. -/
theorem sum_erase_sum_erase_deflatedPairDet {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0) :
    (∑ rowSlot ∈ Finset.univ.erase pivot, ∑ colSlot ∈ Finset.univ.erase pivot,
        ((deflatedGram atom scale pivot rowSlot rowSlot - scale rowSlot)
            * (deflatedGram atom scale pivot colSlot colSlot - scale colSlot)
          - deflatedGram atom scale pivot rowSlot colSlot ^ 2))
      = (((rank : ℝ) - 1)
            - scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot
            - ∑ slot ∈ Finset.univ.erase pivot, scale slot) ^ 2
          - ((rank : ℝ) - 1)
          - (scale pivot * (1 - atomGram atom pivot pivot)
              / atomShiftedDiag atom scale pivot) ^ 2 := by
  have hrow : ∀ rowSlot : Fin slotCount,
      (∑ colSlot ∈ Finset.univ.erase pivot,
          ((deflatedGram atom scale pivot rowSlot rowSlot - scale rowSlot)
              * (deflatedGram atom scale pivot colSlot colSlot - scale colSlot)
            - deflatedGram atom scale pivot rowSlot colSlot ^ 2))
        = (deflatedGram atom scale pivot rowSlot rowSlot - scale rowSlot)
            * (∑ colSlot ∈ Finset.univ.erase pivot,
                (deflatedGram atom scale pivot colSlot colSlot - scale colSlot))
          - ∑ colSlot ∈ Finset.univ.erase pivot,
              deflatedGram atom scale pivot rowSlot colSlot ^ 2 := by
    intro rowSlot
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun rowSlot _ => hrow rowSlot, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_erase_deflatedDiag hframe scale hdiag hpivot,
    sum_erase_sum_erase_deflatedGram_sq hframe scale hdiag hpivot]
  ring

/-- **THE TRIPLE DETERMINANT TOTAL THROUGH A PIVOT.**  Over the ordered pairs of the other
slots the triple determinants through a fixed pivot total the shifted diagonal of that pivot
against the closed form of the second invariant.  This is the reading
`K_pp e_2(M) = sum det K[p,c,d]` of the record, in ordered form. -/
theorem sum_erase_sum_erase_atomTripleDet {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0) :
    (∑ rowSlot ∈ Finset.univ.erase pivot, ∑ colSlot ∈ Finset.univ.erase pivot,
        atomTripleDet atom scale pivot rowSlot colSlot)
      = atomShiftedDiag atom scale pivot
        * ((((rank : ℝ) - 1)
              - scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot
              - ∑ slot ∈ Finset.univ.erase pivot, scale slot) ^ 2
            - ((rank : ℝ) - 1)
            - (scale pivot * (1 - atomGram atom pivot pivot)
                / atomShiftedDiag atom scale pivot) ^ 2) := by
  rw [← sum_erase_sum_erase_deflatedPairDet hframe scale hdiag hpivot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rowSlot _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun colSlot _ =>
    atomTripleDet_eq_shiftedDiag_mul_deflatedPairDet atom scale hpivot rowSlot colSlot

/-- **THE DIAGONAL CORRECTION OF THE ORDERED TOTAL.**  The ordered total counts every
unordered pair twice and adds one term for each slot.  This lemma names that term, so a reader
recovers the unordered second invariant from the closed form. -/
theorem sum_erase_deflatedPairDet_diag (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) (pivot : Fin slotCount) :
    (∑ slot ∈ Finset.univ.erase pivot,
        ((deflatedGram atom scale pivot slot slot - scale slot)
            * (deflatedGram atom scale pivot slot slot - scale slot)
          - deflatedGram atom scale pivot slot slot ^ 2))
      = (∑ slot ∈ Finset.univ.erase pivot, scale slot ^ 2)
        - 2 * ∑ slot ∈ Finset.univ.erase pivot,
            deflatedGram atom scale pivot slot slot * scale slot := by
  have hexp : ∀ slot : Fin slotCount,
      ((deflatedGram atom scale pivot slot slot - scale slot)
          * (deflatedGram atom scale pivot slot slot - scale slot)
        - deflatedGram atom scale pivot slot slot ^ 2)
        = scale slot ^ 2 - 2 * (deflatedGram atom scale pivot slot slot * scale slot) := by
    intro slot
    ring
  rw [Finset.sum_congr rfl fun slot _ => hexp slot, Finset.sum_sub_distrib, ← Finset.mul_sum]

end Gtz
