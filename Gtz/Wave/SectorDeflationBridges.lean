import Gtz.Wave.ChargeDeflationBridge
import Gtz.Wave.CornerBadTriangleMerge
import Gtz.Quantitative.SectorMagnitudes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The sector meets the deflated plane, and the sign meets the stratum

Two bridges of the record are on paper and not in the tree.  This module lands them.  Each
one is a sign statement, and each one has no loss.

## Bridge one: an incoherent triangle through the pivot is an obtuse deflated pair

At a pivot `p` the deflated plane has the projected Gram `P'_cd = P_cd - P_pc P_pd / P_pp`.
The triangle `{p, c, d}` is INCOHERENT when the cycle `P_pc P_pd P_cd` is negative.  Then
`P_pc P_pd P'_cd = P_pc P_pd P_cd - (P_pc P_pd)^2 / P_pp` is negative as well, because the
second term is a square over a positive number.  In the acute gauge of the pivot the two
charges are nonnegative, so the projected entry itself is negative: the pair is OBTUSE.
Through the landed bridge `Gtz.atomChargeSign_eq_kernelSpike_mul_projectedGram` the same fact
reads as a negative charge sign, and that reading has no gauge and no division.

The tree has a different obtuse statement.
`Gtz.isPairwiseObtuse_baseSwitchedDesign_of_incoherent` reads THREE incoherent triangles
through one base and makes four ATOMS pairwise obtuse in the base gauge.  Bridge one reads
ONE incoherent triangle and makes one PROJECTED pair obtuse in the pivot gauge.  The two
statements use different declarations.

On an obtuse pair the deflated cross entry divides into two parts with no cancellation:
`|M_cd| = |P'_cd| + theta |v_c| |v_d|`.  Here `theta` is the spike weight and `v` is the
kernel spike.  So the sign-blind deflated cell `Gtz.atomTripleDet_pos_of_deflatedModulus` has no
loss there.  `Gtz.atomTripleDet_pos_iff_deflatedModulus_of_obtuse` is that equivalence.

Calibration.  At the exact blocked refuter `Gtz.argmaxRefuterFrame` every extending pair is an
incoherent triangle through its pivot, so bridge one applies to every one of them.  At the
icosahedron on the whole blocked range the five extending pairs of a pivot are acute, so
bridge one supplies no extending pair there.  Bridge one is a reading, not a selector.

## Bridge two: a strictly incoherent dominator is generic

With `p q r` the three surpluses and `u v w` the three pairings, the gap determinant reads
`p q r - p w^2 - q v^2 - r u^2 + 2 u v w = r (p q - u^2) - p w^2 - q v^2 + 2 u v w`.
When the triangle product `u v w` is negative and one pair minor is nonpositive, each term
is nonpositive.  The last term is negative, so the determinant is negative.  The tree has
the weak sibling `Gtz.pairMinorForm_nonneg_of_tripleDetForm_nonneg_of_product_nonpos`, at a
nonpositive product and a strictly negative pair minor.  The strict product makes all three
pair minors STRICTLY positive.  That is the stratum statement.  A strictly incoherent
dominator has no vanishing inside pair minor, so it is not anchored and it is not a corner,
and `Gtz.HasGenericDominator` holds.  At nonvanishing pairings the converse reads: a
dominator with a vanishing inside pair minor is COHERENT.  The anchored package and the
corner package are coherent-triangle problems.

The same algebra at the atom program says that an extending pair at a pivot of negative
cycle has three positive pair minors.

## What is here

* `Gtz.atomGram_diag_pos_of_cross_ne_zero`, `Gtz.atomGram_ne_zero_of_cycle_ne_zero` — two
  helpers.
* `Gtz.atomChargeSign_neg_of_cycle_neg`, `Gtz.projectedGram_neg_of_atomChargeSign_neg`,
  `Gtz.atomGram_mul_projectedGram_neg_of_cycle_neg`,
  `Gtz.projectedGram_acuteSign_neg_of_cycle_neg` — **BRIDGE ONE, ATOM FORM.**
* `Gtz.atomTriangleCycle_eq_atomPairingProduct`,
  `Gtz.atomTriangleCycle_neg_of_tripleParity_neg_one`,
  `Gtz.atomTriangleCycle_neg_of_sectorIncoherent`,
  `Gtz.projectedGram_acuteSign_neg_of_sectorIncoherent`,
  `Gtz.atomChargeSign_neg_of_sectorIncoherent` — **BRIDGE ONE, SECTOR FORM.**
* `Gtz.abs_sub_eq_abs_add_abs_of_mul_nonpos`, `Gtz.abs_deflatedGram_of_obtuse`,
  `Gtz.atomTripleDet_pos_iff_deflatedModulus_of_obtuse`,
  `Gtz.atomTripleDet_pos_iff_deflatedModulus_of_cycle_neg` — **THE SIGN-BLIND CELL HAS NO
  LOSS ON AN OBTUSE PAIR.**
* `Gtz.tripleDetForm_neg_of_product_neg_of_pairMinorForm_nonpos`,
  `Gtz.forall_pairMinorForm_pos_of_tripleDetForm_nonneg_of_product_neg`,
  `Gtz.forall_atomPairMinor_pos_of_tripleDet_nonneg_of_cycle_neg` — **BRIDGE TWO, FORM
  AND ATOM FORM.**
* `Gtz.forall_pairGapMinor_pos_of_dominates_of_product_neg`,
  `Gtz.hasGenericDominator_of_dominates_of_product_neg`,
  `Gtz.hasGenericDominator_of_dominates_of_sectorIncoherent`,
  `Gtz.tripleParity_eq_one_of_dominates_of_pairGapMinor_nonpos` — **BRIDGE TWO, DESIGN
  FORM.**

## Vacuity

Every statement is unconditional algebra on a family of vectors, or on a design with a
dominating triple.  The hypotheses of bridge one hold at the extending pairs of the refuter
`Gtz.argmaxRefuterFrame`.  The hypotheses of bridge two hold at every incoherent dominator of
the record.
-/

namespace Gtz

open Matrix

variable {slotCount rank : ℕ}

/-! ## Layer 0 — two helpers on the Gram -/

/-- A nonzero cross entry of the Gram gives a positive diagonal entry at the pivot.  This
is the Cauchy-Schwarz law `Gtz.atomGram_sq_le_diag_mul` read at a nonzero entry. -/
theorem atomGram_diag_pos_of_cross_ne_zero (atom : Fin slotCount → (Fin rank → ℝ))
    {pivot slot : Fin slotCount} (hne : atomGram atom pivot slot ≠ 0) :
    0 < atomGram atom pivot pivot := by
  have hcauchy := atomGram_sq_le_diag_mul atom pivot slot
  have hsq : 0 < atomGram atom pivot slot ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  rcases (atomGram_diag_nonneg atom pivot).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    rw [← heq, zero_mul] at hcauchy
    linarith

/-- A nonzero cycle has three nonzero edges.  The tree has the positive case as
`Gtz.atomGram_ne_zero_of_cycle_pos`. -/
theorem atomGram_ne_zero_of_cycle_ne_zero (atom : Fin slotCount → (Fin rank → ℝ))
    {slotOne slotTwo slotThree : Fin slotCount}
    (hcycle : atomTriangleCycle atom slotOne slotTwo slotThree ≠ 0) :
    atomGram atom slotOne slotTwo ≠ 0 ∧ atomGram atom slotOne slotThree ≠ 0
      ∧ atomGram atom slotTwo slotThree ≠ 0 := by
  rw [atomTriangleCycle] at hcycle
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hcycle),
    right_ne_zero_of_mul (left_ne_zero_of_mul hcycle), right_ne_zero_of_mul hcycle⟩

/-! ## Layer 1 — bridge one, the sector to the deflated plane -/

/-- **A NEGATIVE CYCLE IS A NEGATIVE CHARGE SIGN.**  The charge sign is the pivot diagonal
against the cycle minus the square of the charge product.  A negative cycle makes the first
term nonpositive and the second one strictly negative.  No hypothesis on the pivot is
necessary, because a Gram diagonal is nonnegative.  This is the contrapositive of the landed
`Gtz.atomTriangleCycle_pos_of_atomChargeSign`, with the nonzero charges taken from the
cycle. -/
theorem atomChargeSign_neg_of_cycle_neg (atom : Fin slotCount → (Fin rank → ℝ))
    {pivot slotOne slotTwo : Fin slotCount}
    (hcycle : atomTriangleCycle atom pivot slotOne slotTwo < 0) :
    atomChargeSign atom pivot slotOne slotTwo < 0 := by
  have hcharge : atomGram atom pivot slotOne * atomGram atom pivot slotTwo ≠ 0 := by
    intro hzero
    rw [atomTriangleCycle, hzero, zero_mul] at hcycle
    exact lt_irrefl 0 hcycle
  have hsq : 0 < (atomGram atom pivot slotOne * atomGram atom pivot slotTwo) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hcharge))
  have hdiag := atomGram_diag_nonneg atom pivot
  rw [atomChargeSign]
  nlinarith [mul_nonneg hdiag (neg_nonneg.mpr hcycle.le), hsq]

/-- **A NEGATIVE CHARGE SIGN IS A NEGATIVE CROSS ENTRY OF THE PLANE.**  The mirror of the
landed `Gtz.projectedGram_nonneg_of_atomChargeSign`.  The hypothesis on the charge product
holds in the acute gauge at every pair of nonzero charges. -/
theorem projectedGram_neg_of_atomChargeSign_neg (atom : Fin slotCount → (Fin rank → ℝ))
    {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : 0 < atomGram atom pivot pivot)
    (hcharge : 0 < atomGram atom pivot slotOne * atomGram atom pivot slotTwo)
    (hsign : atomChargeSign atom pivot slotOne slotTwo < 0) :
    projectedGram atom pivot slotOne slotTwo < 0 := by
  rw [atomChargeSign_eq_kernelSpike_mul_projectedGram atom (ne_of_gt hdiag) slotOne slotTwo]
    at hsign
  simp only [kernelSpike] at hsign
  have hpos : 0 < atomGram atom pivot slotOne * atomGram atom pivot slotTwo
      * atomGram atom pivot pivot := mul_pos hcharge hdiag
  by_contra hcon
  exact absurd hsign (not_lt.mpr (mul_nonneg hpos.le (not_lt.mp hcon)))

/-- **BRIDGE ONE, GAUGE FREE.**  An incoherent triangle through the pivot makes the charge
product against the projected entry negative.  In the pivot gauge the charge product is
positive, so the projected pair is obtuse.  The statement has no gauge and no division. -/
theorem atomGram_mul_projectedGram_neg_of_cycle_neg (atom : Fin slotCount → (Fin rank → ℝ))
    {pivot slotOne slotTwo : Fin slotCount}
    (hcycle : atomTriangleCycle atom pivot slotOne slotTwo < 0) :
    atomGram atom pivot slotOne * atomGram atom pivot slotTwo
      * projectedGram atom pivot slotOne slotTwo < 0 := by
  have hedges := atomGram_ne_zero_of_cycle_ne_zero atom hcycle.ne
  have hdiag : 0 < atomGram atom pivot pivot := atomGram_diag_pos_of_cross_ne_zero atom hedges.1
  have hsign := atomChargeSign_neg_of_cycle_neg atom hcycle
  rw [atomChargeSign_eq_kernelSpike_mul_projectedGram atom (ne_of_gt hdiag) slotOne slotTwo]
    at hsign
  simp only [kernelSpike] at hsign
  by_contra hcon
  have hnonneg := not_lt.mp hcon
  nlinarith [mul_nonneg hnonneg hdiag.le, hsign]

/-- **BRIDGE ONE, IN THE PIVOT GAUGE.**  An incoherent triangle through the pivot is an
OBTUSE pair of the deflated plane, in the acute gauge of that pivot.  The gauge is the landed
`Gtz.acuteSign`.  The charge sign is gauge invariant, so the proof reads the sector through
the charge sign only. -/
theorem projectedGram_acuteSign_neg_of_cycle_neg (atom : Fin slotCount → (Fin rank → ℝ))
    {pivot slotOne slotTwo : Fin slotCount}
    (hcycle : atomTriangleCycle atom pivot slotOne slotTwo < 0) :
    projectedGram (atomSwitch atom (acuteSign atom pivot)) pivot slotOne slotTwo < 0 := by
  have hedges := atomGram_ne_zero_of_cycle_ne_zero atom hcycle.ne
  have hdiag : 0 < atomGram atom pivot pivot := atomGram_diag_pos_of_cross_ne_zero atom hedges.1
  have hdiagSwitch : 0 < atomGram (atomSwitch atom (acuteSign atom pivot)) pivot pivot := by
    rw [atomGram_atomSwitch_acuteSign]
    exact abs_pos.mpr (ne_of_gt hdiag)
  have hchargeSwitch : 0 < atomGram (atomSwitch atom (acuteSign atom pivot)) pivot slotOne
      * atomGram (atomSwitch atom (acuteSign atom pivot)) pivot slotTwo := by
    rw [atomGram_atomSwitch_acuteSign, atomGram_atomSwitch_acuteSign]
    exact mul_pos (abs_pos.mpr hedges.1) (abs_pos.mpr hedges.2.1)
  have hsign : atomChargeSign (atomSwitch atom (acuteSign atom pivot)) pivot slotOne slotTwo
      < 0 := by
    rw [atomChargeSign_atomSwitch atom (acuteSign_sq atom pivot pivot)
      (acuteSign_sq atom pivot slotOne) (acuteSign_sq atom pivot slotTwo)]
    exact atomChargeSign_neg_of_cycle_neg atom hcycle
  exact projectedGram_neg_of_atomChargeSign_neg _ hdiagSwitch hchargeSwitch hsign

/-! ## Layer 2 — bridge one in the sector vocabulary of a design -/

/-- The triangle cycle of the atoms of a design is the pairing product of the design. -/
theorem atomTriangleCycle_eq_atomPairingProduct {m : ℕ} (D : WeightedDesign m 3)
    (pivot slotOne slotTwo : Fin m) :
    atomTriangleCycle D.atom pivot slotOne slotTwo
      = atomPairing D pivot slotOne * atomPairing D pivot slotTwo
        * atomPairing D slotOne slotTwo := rfl

/-- **AN INCOHERENT TRIANGLE AT NONVANISHING PAIRINGS HAS A NEGATIVE CYCLE.**  The parity
gives the oriented product by `Gtz.tripleParity_mul_abs_atomPairingProduct`, and a parity
of `-1` at a nonzero product makes that product negative. -/
theorem atomTriangleCycle_neg_of_tripleParity_neg_one {m : ℕ} (D : WeightedDesign m 3)
    {pivot slotOne slotTwo : Fin m}
    (hparity : tripleParity D pivot slotOne slotTwo = -1)
    (hpc : atomPairing D pivot slotOne ≠ 0) (hpd : atomPairing D pivot slotTwo ≠ 0)
    (hcd : atomPairing D slotOne slotTwo ≠ 0) :
    atomTriangleCycle D.atom pivot slotOne slotTwo < 0 := by
  have hcarry := tripleParity_mul_abs_atomPairingProduct D pivot slotOne slotTwo
  rw [hparity, neg_one_mul] at hcarry
  have hne : atomPairing D pivot slotOne * atomPairing D pivot slotTwo
      * atomPairing D slotOne slotTwo ≠ 0 := mul_ne_zero (mul_ne_zero hpc hpd) hcd
  have habs : 0 < |atomPairing D pivot slotOne * atomPairing D pivot slotTwo
      * atomPairing D slotOne slotTwo| := abs_pos.mpr hne
  rw [atomTriangleCycle_eq_atomPairingProduct]
  linarith [hcarry, habs]

/-- The `(6,3)` sector form: the three parities come from the link word by
`Gtz.sectorIncoherent_linkWordOf`. -/
theorem atomTriangleCycle_neg_of_sectorIncoherent (D : WeightedDesign 6 3)
    {pivot slotOne slotTwo : Fin 6}
    (hsector : sectorIncoherent (linkWordOf D) pivot slotOne slotTwo = true)
    (hpc : atomPairing D pivot slotOne ≠ 0) (hpd : atomPairing D pivot slotTwo ≠ 0)
    (hcd : atomPairing D slotOne slotTwo ≠ 0) :
    atomTriangleCycle D.atom pivot slotOne slotTwo < 0 := by
  have hdict := sectorIncoherent_linkWordOf D pivot slotOne slotTwo
  rw [hsector] at hdict
  exact atomTriangleCycle_neg_of_tripleParity_neg_one D (of_decide_eq_true hdict.symm) hpc hpd hcd

/-- **BRIDGE ONE, SECTOR FORM.**  The two-graph of a `(6,3)` design reads a triangle as
incoherent, and its pairings do not vanish.  Then the triangle is an obtuse pair of the
deflated plane of its pivot, in the acute gauge of that pivot. -/
theorem projectedGram_acuteSign_neg_of_sectorIncoherent (D : WeightedDesign 6 3)
    {pivot slotOne slotTwo : Fin 6}
    (hsector : sectorIncoherent (linkWordOf D) pivot slotOne slotTwo = true)
    (hpc : atomPairing D pivot slotOne ≠ 0) (hpd : atomPairing D pivot slotTwo ≠ 0)
    (hcd : atomPairing D slotOne slotTwo ≠ 0) :
    projectedGram (atomSwitch D.atom (acuteSign D.atom pivot)) pivot slotOne slotTwo < 0 :=
  projectedGram_acuteSign_neg_of_cycle_neg D.atom
    (atomTriangleCycle_neg_of_sectorIncoherent D hsector hpc hpd hcd)

/-- **BRIDGE ONE, CHARGE FORM.**  The same triangle has a negative charge sign, with no
gauge. -/
theorem atomChargeSign_neg_of_sectorIncoherent (D : WeightedDesign 6 3)
    {pivot slotOne slotTwo : Fin 6}
    (hsector : sectorIncoherent (linkWordOf D) pivot slotOne slotTwo = true)
    (hpc : atomPairing D pivot slotOne ≠ 0) (hpd : atomPairing D pivot slotTwo ≠ 0)
    (hcd : atomPairing D slotOne slotTwo ≠ 0) :
    atomChargeSign D.atom pivot slotOne slotTwo < 0 :=
  atomChargeSign_neg_of_cycle_neg D.atom
    (atomTriangleCycle_neg_of_sectorIncoherent D hsector hpc hpd hcd)

/-! ## Layer 3 — the sign-blind cell has no loss on an obtuse pair -/

/-- For two numbers of nonpositive product, the modulus of the difference is the sum of the
two moduli. -/
theorem abs_sub_eq_abs_add_abs_of_mul_nonpos {left right : ℝ} (hprod : left * right ≤ 0) :
    |left - right| = |left| + |right| := by
  rcases le_or_gt 0 left with hleft | hleft <;> rcases le_or_gt 0 right with hright | hright
  · have hzero : left * right = 0 := le_antisymm hprod (mul_nonneg hleft hright)
    rcases mul_eq_zero.mp hzero with hcase | hcase
    · rw [hcase, zero_sub, abs_neg, abs_zero, zero_add]
    · rw [hcase, sub_zero, abs_zero, add_zero]
  · rw [abs_of_nonneg hleft, abs_of_neg hright, abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_neg hleft, abs_of_nonneg hright, abs_of_nonpos (by linarith)]
    ring
  · exact absurd hprod (not_le.mpr (mul_pos_of_neg_of_neg hleft hright))

/-- **NO CANCELLATION ON AN OBTUSE PAIR.**  The charge product against the projected entry
is nonpositive.  Then the modulus of the deflated cross entry divides into two parts.  The
parts are the modulus of the projected entry and the spike weight against the two charge
moduli.  So the bound that the sign-blind cell reads is the deflated cross entry itself. -/
theorem abs_deflatedGram_of_obtuse (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot)
    (hobtuse : atomGram atom pivot slotOne * atomGram atom pivot slotTwo
      * projectedGram atom pivot slotOne slotTwo ≤ 0) :
    |deflatedGram atom scale pivot slotOne slotTwo|
      = |projectedGram atom pivot slotOne slotTwo|
        + pivotSpikeWeight atom scale pivot
          * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|) := by
  rw [deflatedGram_eq_projectedGram_sub_spike atom scale hdiag hpivot slotOne slotTwo]
  have hprod : projectedGram atom pivot slotOne slotTwo
      * (pivotSpikeWeight atom scale pivot
        * (kernelSpike atom pivot slotOne * kernelSpike atom pivot slotTwo)) ≤ 0 := by
    have hrewrite : projectedGram atom pivot slotOne slotTwo
        * (pivotSpikeWeight atom scale pivot
          * (kernelSpike atom pivot slotOne * kernelSpike atom pivot slotTwo))
        = pivotSpikeWeight atom scale pivot
          * (atomGram atom pivot slotOne * atomGram atom pivot slotTwo
            * projectedGram atom pivot slotOne slotTwo) := by
      simp only [kernelSpike]
      ring
    rw [hrewrite]
    exact mul_nonpos_of_nonneg_of_nonpos hspike hobtuse
  rw [abs_sub_eq_abs_add_abs_of_mul_nonpos hprod, abs_mul, abs_mul, abs_of_nonneg hspike]

/-- **THE SIGN-BLIND CELL HAS NO LOSS ON AN OBTUSE PAIR.**  At a live pivot of nonnegative
spike weight, an obtuse pair has a positive triple determinant IF AND ONLY IF the modulus
bound holds.  The bound is the one of `Gtz.atomTripleDet_pos_of_deflatedModulus`.  On an
acute pair the cell can be silent at a positive determinant.  This equivalence says that
the loss occurs only at the acute pairs. -/
theorem atomTripleDet_pos_iff_deflatedModulus_of_obtuse (atom : Fin slotCount → (Fin rank → ℝ))
    (scale : Fin slotCount → ℝ) {pivot slotOne slotTwo : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0) (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot)
    (hobtuse : atomGram atom pivot slotOne * atomGram atom pivot slotTwo
      * projectedGram atom pivot slotOne slotTwo ≤ 0) :
    0 < atomTripleDet atom scale pivot slotOne slotTwo
      ↔ (|projectedGram atom pivot slotOne slotTwo|
          + pivotSpikeWeight atom scale pivot
            * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|)) ^ 2
        < (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
          * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo) := by
  rw [atomTripleDet_eq_shiftedDiag_mul_deflatedPairDet atom scale (ne_of_gt hpivot) slotOne
      slotTwo,
    ← abs_deflatedGram_of_obtuse atom scale hdiag (ne_of_gt hpivot) hspike hobtuse, sq_abs,
    mul_pos_iff_of_pos_left hpivot, sub_pos]

/-- **THE TWO BRIDGES CONNECT.**  The pivot is live and its spike weight is nonnegative,
and the triangle through the pivot is incoherent.  Then the pair has a positive triple
determinant IF AND ONLY IF the sign-blind modulus bound holds. -/
theorem atomTripleDet_pos_iff_deflatedModulus_of_cycle_neg
    (atom : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    {pivot slotOne slotTwo : Fin slotCount}
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hspike : 0 ≤ pivotSpikeWeight atom scale pivot)
    (hcycle : atomTriangleCycle atom pivot slotOne slotTwo < 0) :
    0 < atomTripleDet atom scale pivot slotOne slotTwo
      ↔ (|projectedGram atom pivot slotOne slotTwo|
          + pivotSpikeWeight atom scale pivot
            * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|)) ^ 2
        < (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
          * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo) :=
  atomTripleDet_pos_iff_deflatedModulus_of_obtuse atom scale
    (ne_of_gt (atomGram_diag_pos_of_cross_ne_zero atom
      (atomGram_ne_zero_of_cycle_ne_zero atom hcycle.ne).1))
    hpivot hspike (atomGram_mul_projectedGram_neg_of_cycle_neg atom hcycle).le

/-! ## Layer 4 — bridge two, the sign to the stratum -/

/-- **A NEGATIVE PRODUCT AND A NONPOSITIVE PAIR MINOR GIVE A NEGATIVE DETERMINANT.**  The
determinant is the third surplus against the first pair minor, minus two squares, plus twice
the product.  Under the hypotheses each term is nonpositive and the last one is negative.
The surpluses only need to be nonnegative.  The tree has the weak sibling
`Gtz.pairMinorForm_nonneg_of_tripleDetForm_nonneg_of_product_nonpos`, which reads a
nonpositive product and a NEGATIVE pair minor. -/
theorem tripleDetForm_neg_of_product_neg_of_pairMinorForm_nonpos
    {p q r u v w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hproduct : u * v * w < 0) (hminor : pairMinorForm p q u ≤ 0) :
    tripleDetForm p q r u v w < 0 := by
  rw [pairMinorForm] at hminor
  rw [tripleDetForm]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hminor, mul_nonneg hp (sq_nonneg w),
    mul_nonneg hq (sq_nonneg v)]

/-- **BRIDGE TWO, FORM.**  A nonnegative determinant at a negative product makes all three
pair minors STRICTLY positive.  The landed
`Gtz.exists_pairMinorForm_pos_of_tripleDetForm_nonneg_of_product_nonpos` gives one strictly
positive minor at a nonpositive product. -/
theorem forall_pairMinorForm_pos_of_tripleDetForm_nonneg_of_product_neg
    {p q r u v w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hproduct : u * v * w < 0) (hdet : 0 ≤ tripleDetForm p q r u v w) :
    0 < pairMinorForm p q u ∧ 0 < pairMinorForm p r v ∧ 0 < pairMinorForm q r w := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    exact absurd hdet (not_le.mpr
      (tripleDetForm_neg_of_product_neg_of_pairMinorForm_nonpos hp hq hr hproduct
        (not_lt.mp hcon)))
  · by_contra hcon
    rw [← tripleDetForm_swap_second_third] at hdet
    exact absurd hdet (not_le.mpr
      (tripleDetForm_neg_of_product_neg_of_pairMinorForm_nonpos hp hr hq
        (by nlinarith [hproduct]) (not_lt.mp hcon)))
  · by_contra hcon
    rw [← tripleDetForm_rotate] at hdet
    exact absurd hdet (not_le.mpr
      (tripleDetForm_neg_of_product_neg_of_pairMinorForm_nonpos hq hr hp
        (by nlinarith [hproduct]) (not_lt.mp hcon)))

/-- **BRIDGE TWO AT THE ATOM PROGRAM.**  Three slots of nonnegative shifted diagonal, a
negative cycle and a nonnegative triple determinant have three positive pair minors.  At a
pivot this says that an extending pair with an incoherent triangle through the pivot has
both pivot minors and its own minor positive. -/
theorem forall_atomPairMinor_pos_of_tripleDet_nonneg_of_cycle_neg
    (atom : Fin slotCount → (Fin rank → ℝ)) (scale : Fin slotCount → ℝ)
    {slotOne slotTwo slotThree : Fin slotCount}
    (hone : 0 ≤ atomShiftedDiag atom scale slotOne)
    (htwo : 0 ≤ atomShiftedDiag atom scale slotTwo)
    (hthree : 0 ≤ atomShiftedDiag atom scale slotThree)
    (hcycle : atomTriangleCycle atom slotOne slotTwo slotThree < 0)
    (hdet : 0 ≤ atomTripleDet atom scale slotOne slotTwo slotThree) :
    0 < atomPairMinor atom scale slotOne slotTwo
      ∧ 0 < atomPairMinor atom scale slotOne slotThree
      ∧ 0 < atomPairMinor atom scale slotTwo slotThree := by
  have hform : atomTripleDet atom scale slotOne slotTwo slotThree
      = tripleDetForm (atomShiftedDiag atom scale slotOne) (atomShiftedDiag atom scale slotTwo)
          (atomShiftedDiag atom scale slotThree) (atomGram atom slotOne slotTwo)
          (atomGram atom slotOne slotThree) (atomGram atom slotTwo slotThree) := by
    rw [atomTripleDet, tripleDetForm]
    ring
  rw [hform] at hdet
  rw [atomTriangleCycle] at hcycle
  obtain ⟨honeTwo, honeThree, htwoThree⟩ :=
    forall_pairMinorForm_pos_of_tripleDetForm_nonneg_of_product_neg hone htwo hthree hcycle hdet
  simp only [pairMinorForm] at honeTwo honeThree htwoThree
  refine ⟨?_, ?_, ?_⟩ <;> rw [atomPairMinor] <;> assumption

/-- **A STRICTLY INCOHERENT DOMINATOR HAS THREE POSITIVE INSIDE PAIR MINORS.**  The gap
determinant of a dominator is nonnegative by `Gtz.tripleGapDet_nonneg_of_dominates`, and
each member is heavy by `Gtz.one_le_leverage_of_mem_dominating_triple`.  The negative product
then makes every pair minor positive.  No all-heavy hypothesis is necessary. -/
theorem forall_pairGapMinor_pos_of_dominates_of_product_neg {m : ℕ} (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hproduct : atomPairing D x y * atomPairing D x z * atomPairing D y z < 0)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m))) :
    0 < pairGapMinor (D.atom x) (D.atom y) ∧ 0 < pairGapMinor (D.atom x) (D.atom z)
      ∧ 0 < pairGapMinor (D.atom y) (D.atom z) := by
  have hdet := tripleGapDet_nonneg_of_dominates D hxy hxz hyz hdom
  rw [tripleGapDet_eq_tripleDetForm] at hdet
  have hx := one_le_leverage_of_mem_dominating_triple D hxy hxz hyz hdom
  have hy : 1 ≤ leverageOf (D.atom y) := by
    refine one_le_leverage_of_mem_dominating_triple D hxy.symm hyz hxz ?_
    rwa [show ({y, x, z} : Finset (Fin m)) = {x, y, z} from by
      ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
  have hz : 1 ≤ leverageOf (D.atom z) := by
    refine one_le_leverage_of_mem_dominating_triple D hxz.symm hyz.symm hxy ?_
    rwa [show ({z, x, y} : Finset (Fin m)) = {x, y, z} from by
      ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
  simp only [atomPairing] at hproduct
  obtain ⟨hXY, hXZ, hYZ⟩ := forall_pairMinorForm_pos_of_tripleDetForm_nonneg_of_product_neg
    (by linarith) (by linarith) (by linarith) hproduct hdet
  simp only [pairMinorForm] at hXY hXZ hYZ
  refine ⟨?_, ?_, ?_⟩ <;> rw [pairGapMinor] <;> assumption

/-- **BRIDGE TWO, DESIGN FORM.**  A dominating triple with a negative pairing product is a
generic dominator: it is not anchored and it is not a corner.  At an all-heavy design an
anchored dominator holds exactly one vanishing inside pair minor, and a corner holds three.
That count is `Gtz.card_vanishing_inside_eq_zero_or_one_or_three`.  This triple holds
none. -/
theorem hasGenericDominator_of_dominates_of_product_neg {m : ℕ} (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hproduct : atomPairing D x y * atomPairing D x z * atomPairing D y z < 0)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m))) :
    HasGenericDominator D := by
  obtain ⟨hXY, hXZ, hYZ⟩ :=
    forall_pairGapMinor_pos_of_dominates_of_product_neg D hxy hxz hyz hproduct hdom
  exact ⟨x, y, z, hxy, hxz, hyz, hdom, hXY, hXZ, hYZ⟩

/-- **BRIDGE TWO, SECTOR FORM.**  A dominating triple that the two-graph of a `(6,3)` design
reads as incoherent, at nonvanishing pairings, is a generic dominator.  The nonvanishing
hypothesis is load-bearing.  A vanishing pairing sends the product to zero, and a dominator
with a vanishing pairing can be anchored. -/
theorem hasGenericDominator_of_dominates_of_sectorIncoherent (D : WeightedDesign 6 3)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxyne : atomPairing D x y ≠ 0) (hxzne : atomPairing D x z ≠ 0)
    (hyzne : atomPairing D y z ≠ 0)
    (hsector : sectorIncoherent (linkWordOf D) x y z = true)
    (hdom : Dominates D ({x, y, z} : Finset (Fin 6))) :
    HasGenericDominator D := by
  have hcycle := atomTriangleCycle_neg_of_sectorIncoherent D hsector hxyne hxzne hyzne
  rw [atomTriangleCycle_eq_atomPairingProduct] at hcycle
  exact hasGenericDominator_of_dominates_of_product_neg D hxy hxz hyz hcycle hdom

/-- **A DOMINATOR WITH A VANISHING INSIDE PAIR MINOR IS COHERENT, AT NONVANISHING
PAIRINGS.**  This is the contrapositive of bridge two.  The product is nonzero.  A negative
product makes every pair minor positive, so the product is positive and the parity is `+1`.
So every anchored dominator and every corner dominator of a design without vanishing
pairings is a coherent triangle. -/
theorem tripleParity_eq_one_of_dominates_of_pairGapMinor_nonpos {m : ℕ} (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hne : atomPairing D x y * atomPairing D x z * atomPairing D y z ≠ 0)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m)))
    (hminor : pairGapMinor (D.atom x) (D.atom y) ≤ 0
      ∨ pairGapMinor (D.atom x) (D.atom z) ≤ 0
      ∨ pairGapMinor (D.atom y) (D.atom z) ≤ 0) :
    tripleParity D x y z = 1 := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exfalso
    obtain ⟨hXY, hXZ, hYZ⟩ :=
      forall_pairGapMinor_pos_of_dominates_of_product_neg D hxy hxz hyz hneg hdom
    rcases hminor with hcase | hcase | hcase <;> linarith
  · exact tripleParity_eq_one_of_pos_atomPairingProduct D hpos

end Gtz
