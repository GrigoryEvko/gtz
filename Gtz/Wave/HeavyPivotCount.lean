import Gtz.Wave.AtomPivotDeflation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The heavy pivot count — the floor of every counting argument, and the gap it leaves

`Gtz.AtomPivotPairClosed` (`Gtz/Wave/AtomPivotDeflation.lean`) asks that
SOME slot of positive shifted diagonal extends to a deflated pair.  A slot
of positive shifted diagonal is a HEAVY slot.  The tree proves that one
heavy slot exists, at `Gtz.exists_pivot_shiftedDiag_pos`.  It does not
prove how MANY exist.

Every selection rule that names one pivot is dead.  The record holds
twenty five scalar rules, each refuted by an exact or a `256`-bit witness,
and one witness refutes ten of them at once.  A proof of the residue must
therefore COUNT: it must show that the heavy slots cannot all fail.  This
module supplies the floor of that count, and it prices the gap that
remains.

## The floor

At rank three, with positive scales of total less than one, at least THREE
slots are heavy.  The proof is two budgets the tree already owns.  The
shifted diagonals total `rank - mass`, by `Gtz.atomShiftedDiag_total`.
Each one is less than one, by `Gtz.atomShiftedDiag_lt_one`.  A set whose
members are each less than one and whose total is more than two has at
least three members.  The docstring of `Gtz.atomShiftedDiag_total` states
the fact in prose.  No declaration of the tree states it.

## The gap, and it is exactly one

The general bound is `Gtz.card_heavySlots_gt_of_frame`:

  `card (heavy slots) > rank - mass`.

At rank three below mass one that gives three.  It NEVER gives four, at
any positive mass, because `card > 3` asks for `mass ≤ 0`.  So the floor
of three is the whole of what the shifted diagonal budget can pay.

Against that floor the record measures a CEILING of three simultaneous
failures, over four hundred and sixty three million charts of two
independent censuses and against every adversary.  Three heavy slots with
three failures is consistent with both numbers.  So the measured ceiling
is exactly ONE TOO LARGE to close the cell.

`Gtz.atomPivotPairClosed_of_heavyFailureCap_two` prices that statement.  A
cap of TWO simultaneous failures closes the `(6,3)` cell outright.  A cap
of three does not.  `Gtz.atomPivotPairClosed_of_failure_lt_heavy` gives
the sharp form, which asks only that fewer heavy slots fail than exist.

## What is here

* `Gtz.AtomPivotExtends` — one pivot carries a deflated pair.
* `Gtz.heavyMass_ge` — the heavy slots carry the whole shifted diagonal budget.
* `Gtz.card_heavySlots_gt_of_frame` — the general floor, at every rank.
* `Gtz.three_le_card_heavySlots` — the floor of three at rank three.
* `Gtz.exists_three_heavy_slots` — the floor as three distinct slots.
* `Gtz.AtomHeavyFailureCap` — the counting law as a Prop, with a cap.
* `Gtz.atomPivotPairClosed_of_failure_lt_heavy` — the sharp bridge.
* `Gtz.atomPivotPairClosed_of_heavyFailureCap_two` — the cap of two closes the cell.
* `Gtz.gtzWeighted_six_three_of_heavyFailureCap_two` — and carries to the target.
-/

namespace Gtz

/-- **ONE PIVOT EXTENDS.**  The body of `Gtz.AtomPivotPairClosed` at a
fixed pivot: two further slots whose first pivot minor is positive and
whose deflated cross entry is smaller than the product of the two pivot
minors. -/
def AtomPivotExtends (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ)
    (pivot : Fin 6) : Prop :=
  ∃ slotOne slotTwo : Fin 6,
    pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
      ∧ 0 < atomPairMinor atom scale pivot slotOne
      ∧ atomPivotCross atom scale pivot slotOne slotTwo ^ 2
          < atomPairMinor atom scale pivot slotOne
            * atomPairMinor atom scale pivot slotTwo

open scoped Classical in
/-- **THE HEAVY MASS.**  The shifted diagonals of the heavy slots of a
frame total at least the rank minus the scale mass.  The light slots
contribute nothing positive, so the heavy slots carry the whole budget. -/
theorem heavyMass_ge {slotCount rank : ℕ} {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    (scale : Fin slotCount → ℝ) :
    ((rank : ℝ) - ∑ slot, scale slot)
      ≤ ∑ slot ∈ Finset.univ.filter (fun slot => 0 < atomShiftedDiag atom scale slot),
          atomShiftedDiag atom scale slot := by
  classical
  have htotal := atomShiftedDiag_total hframe scale
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun slot => 0 < atomShiftedDiag atom scale slot) (atomShiftedDiag atom scale)
  have hnonpos : (∑ slot ∈ Finset.univ.filter
      (fun slot => ¬ 0 < atomShiftedDiag atom scale slot),
        atomShiftedDiag atom scale slot) ≤ 0 :=
    Finset.sum_nonpos fun slot hslot => not_lt.mp (Finset.mem_filter.mp hslot).2
  linarith [htotal, hsplit, hnonpos]

open scoped Classical in
/-- **THE HEAVY COUNT EXCEEDS THE HEAVY MASS.**  Every shifted diagonal of
a frame with positive scales is less than one, so the number of heavy
slots is more than the rank minus the scale mass.

This is the whole of what the shifted diagonal budget pays.  At rank three
below mass one it gives three.  It gives four only at mass zero or less,
which positive scales forbid. -/
theorem card_heavySlots_gt_of_frame {slotCount rank : ℕ}
    {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {scale : Fin slotCount → ℝ} (hscale : ∀ slot, 0 < scale slot)
    (hmass : (∑ slot, scale slot) < (rank : ℝ)) :
    ((rank : ℝ) - ∑ slot, scale slot)
      < ((Finset.univ.filter (fun slot => 0 < atomShiftedDiag atom scale slot)).card : ℝ) := by
  classical
  have hmassLe := heavyMass_ge hframe scale
  have hne : (Finset.univ.filter
      (fun slot => 0 < atomShiftedDiag atom scale slot)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    rw [hcon, Finset.sum_empty] at hmassLe
    linarith
  have hlt : (∑ slot ∈ Finset.univ.filter
      (fun slot => 0 < atomShiftedDiag atom scale slot), atomShiftedDiag atom scale slot)
      < ∑ _slot ∈ Finset.univ.filter
          (fun slot => 0 < atomShiftedDiag atom scale slot), (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne
      (fun slot _ => atomShiftedDiag_lt_one hframe hscale slot)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
  linarith

open scoped Classical in
/-- **THE FLOOR OF THREE.**  A rank-three frame with positive scales of
total less than one carries at least THREE heavy slots.

This is the floor of every counting argument for
`Gtz.AtomPivotPairClosed`.  The tree states it in the docstring of
`Gtz.atomShiftedDiag_total` and proves it nowhere. -/
theorem three_le_card_heavySlots {slotCount : ℕ} {atom : Fin slotCount → (Fin 3 → ℝ)}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {scale : Fin slotCount → ℝ} (hscale : ∀ slot, 0 < scale slot)
    (hsmall : (∑ slot, scale slot) < 1) :
    3 ≤ (Finset.univ.filter (fun slot => 0 < atomShiftedDiag atom scale slot)).card := by
  classical
  have hmass : (∑ slot, scale slot) < ((3 : ℕ) : ℝ) := by push_cast; linarith
  have hkey := card_heavySlots_gt_of_frame hframe hscale hmass
  push_cast at hkey
  have hreal : (2 : ℝ)
      < ((Finset.univ.filter
        (fun slot => 0 < atomShiftedDiag atom scale slot)).card : ℝ) := by linarith
  have hnat : 2 < (Finset.univ.filter
      (fun slot => 0 < atomShiftedDiag atom scale slot)).card := by exact_mod_cast hreal
  omega

/-- **THREE DISTINCT HEAVY SLOTS.**  The floor of three in the form a
selection argument consumes. -/
theorem exists_three_heavy_slots {slotCount : ℕ} {atom : Fin slotCount → (Fin 3 → ℝ)}
    (hframe : ∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {scale : Fin slotCount → ℝ} (hscale : ∀ slot, 0 < scale slot)
    (hsmall : (∑ slot, scale slot) < 1) :
    ∃ slotOne slotTwo slotThree : Fin slotCount,
      slotOne ≠ slotTwo ∧ slotOne ≠ slotThree ∧ slotTwo ≠ slotThree
        ∧ 0 < atomShiftedDiag atom scale slotOne
        ∧ 0 < atomShiftedDiag atom scale slotTwo
        ∧ 0 < atomShiftedDiag atom scale slotThree := by
  classical
  obtain ⟨chosen, hsubset, hcard⟩ :=
    Finset.exists_subset_card_eq (three_le_card_heavySlots hframe hscale hsmall)
  obtain ⟨slotOne, slotTwo, slotThree, hone, htwo, hthree, hset⟩ :=
    Finset.card_eq_three.mp hcard
  have hmemOne : slotOne ∈ Finset.univ.filter
      (fun slot => 0 < atomShiftedDiag atom scale slot) :=
    hsubset (by rw [hset]; simp)
  have hmemTwo : slotTwo ∈ Finset.univ.filter
      (fun slot => 0 < atomShiftedDiag atom scale slot) :=
    hsubset (by rw [hset]; simp)
  have hmemThree : slotThree ∈ Finset.univ.filter
      (fun slot => 0 < atomShiftedDiag atom scale slot) :=
    hsubset (by rw [hset]; simp)
  exact ⟨slotOne, slotTwo, slotThree, hone, htwo, hthree,
    (Finset.mem_filter.mp hmemOne).2, (Finset.mem_filter.mp hmemTwo).2,
    (Finset.mem_filter.mp hmemThree).2⟩

open scoped Classical in
/-- **THE SHARP BRIDGE.**  If at one datum fewer heavy slots FAIL than
exist, then that datum carries a pivot and a pair.  This is the exact
counting statement the residue needs at one chart. -/
theorem exists_pivotPair_of_failure_lt_heavy {atom : Fin 6 → (Fin 3 → ℝ)}
    {scale : Fin 6 → ℝ}
    (hlt : (Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot
        ∧ ¬ AtomPivotExtends atom scale pivot)).card
      < (Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot)).card) :
    ∃ pivot slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < atomShiftedDiag atom scale pivot
        ∧ 0 < atomPairMinor atom scale pivot slotOne
        ∧ atomPivotCross atom scale pivot slotOne slotTwo ^ 2
            < atomPairMinor atom scale pivot slotOne
              * atomPairMinor atom scale pivot slotTwo := by
  classical
  have hsub : (Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot
      ∧ ¬ AtomPivotExtends atom scale pivot))
      ⊆ Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot) := by
    intro pivot hpivot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ pivot,
      (Finset.mem_filter.mp hpivot).2.1⟩
  have hss : (Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot
      ∧ ¬ AtomPivotExtends atom scale pivot))
      ⊂ Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot) :=
    ⟨hsub, fun hcon => absurd (Finset.card_le_card hcon) (by omega)⟩
  obtain ⟨pivot, hmem, hnot⟩ := (Finset.ssubset_iff_of_subset hsub).mp hss
  have hheavy : 0 < atomShiftedDiag atom scale pivot := (Finset.mem_filter.mp hmem).2
  have hext : AtomPivotExtends atom scale pivot := by
    by_contra hcon
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ pivot, hheavy, hcon⟩)
  obtain ⟨slotOne, slotTwo, hone, htwo, hne, hminor, hcross⟩ := hext
  exact ⟨pivot, slotOne, slotTwo, hone, htwo, hne, hheavy, hminor, hcross⟩

open scoped Classical in
/-- **THE COUNTING LAW.**  At most `cap` heavy slots of a rank-three frame
with positive scales of total less than one fail to extend.

The record measures `cap = 3` over four hundred and sixty three million
charts of two independent censuses and against every adversary, with four
simultaneous failures never reached.  The approach to four is degenerate:
at the best adversarial point of the record the fourth candidate is a slot
whose shifted diagonal has collapsed to `+6.647e-06` and which extends
with margin `+1.14e-11`. -/
def AtomHeavyFailureCap (cap : ℕ) : Prop :=
  ∀ (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ),
    (∀ slot, 0 < scale slot) →
    (∑ slot, scale slot) < 1 →
    (∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction) →
    (Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot
      ∧ ¬ AtomPivotExtends atom scale pivot)).card ≤ cap

open scoped Classical in
/-- **A CAP OF TWO CLOSES THE PIVOT PAIR RESIDUE.**  Three heavy slots
always exist, so a ceiling of two simultaneous failures leaves one heavy
slot that extends.

A cap of THREE does NOT close it.  The floor of three and a ceiling of
three meet exactly, and the shifted diagonal budget pays no more, because
`Gtz.card_heavySlots_gt_of_frame` gives four only at mass zero.  So the
measured ceiling of the record is one too large, and the counting route
needs a cap of two, or the sharp form
`Gtz.exists_pivotPair_of_failure_lt_heavy` at every datum. -/
theorem atomPivotPairClosed_of_heavyFailureCap_two
    (hcap : AtomHeavyFailureCap 2) : AtomPivotPairClosed := by
  classical
  intro atom scale hscale hsmall hframe
  have hfloor := three_le_card_heavySlots hframe hscale hsmall
  have hbad := hcap atom scale hscale hsmall hframe
  exact exists_pivotPair_of_failure_lt_heavy (by omega)

open scoped Classical in
/-- **THE `(6,3)` CELL FROM A CAP OF TWO.**  The counting law with a cap
of two carries all the way to the weighted target. -/
theorem gtzWeighted_six_three_of_heavyFailureCap_two
    (hcap : AtomHeavyFailureCap 2) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_pivotPair (atomPivotPairClosed_of_heavyFailureCap_two hcap)

open scoped Classical in
/-- **THE EXTEND FLOOR.**  At least `floor` heavy slots of a rank-three
frame with positive scales of total less than one extend to a deflated
pair.

This is the counting law read from the other side, and the measurement
prefers it.  A census of two million four hundred thousand charts of this
fork gives `failing ≤ heavy - 3` at EVERY heavy count: three heavy slots
carry no failure at all, four carry at most one, five carry at most two,
and six carry at most three.  So the measured floor is THREE, not one.
A dedicated adversary of the record drove the third largest heavy margin
no lower than `+2.00e-07`. -/
def AtomHeavyExtendFloor (floor : ℕ) : Prop :=
  ∀ (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ),
    (∀ slot, 0 < scale slot) →
    (∑ slot, scale slot) < 1 →
    (∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction) →
    floor ≤ (Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot
      ∧ AtomPivotExtends atom scale pivot)).card

open scoped Classical in
/-- **THE HEAVY SLOTS SPLIT.**  Every heavy slot either extends or fails,
so the two counts total the heavy count.  This is the accounting that
turns a failure ceiling into an extend floor and back. -/
theorem card_heavy_split (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ) :
    (Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot
        ∧ AtomPivotExtends atom scale pivot)).card
      + (Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot
        ∧ ¬ AtomPivotExtends atom scale pivot)).card
      = (Finset.univ.filter (fun pivot => 0 < atomShiftedDiag atom scale pivot)).card := by
  classical
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  exact Finset.card_filter_add_card_filter_not _

open scoped Classical in
/-- **AN EXTEND FLOOR OF ONE CLOSES THE PIVOT PAIR RESIDUE.** -/
theorem atomPivotPairClosed_of_heavyExtendFloor_one
    (hfloor : AtomHeavyExtendFloor 1) : AtomPivotPairClosed := by
  classical
  intro atom scale hscale hsmall hframe
  obtain ⟨pivot, hmem⟩ :=
    Finset.card_pos.mp (hfloor atom scale hscale hsmall hframe)
  obtain ⟨-, hheavy, slotOne, slotTwo, hone, htwo, hne, hminor, hcross⟩ :=
    Finset.mem_filter.mp hmem
  exact ⟨pivot, slotOne, slotTwo, hone, htwo, hne, hheavy, hminor, hcross⟩

open scoped Classical in
/-- **THE TWO READINGS MEET AT THE FLOOR OF THREE.**  A failure cap of two
gives an extend floor of one, because three heavy slots always exist.  A
failure cap of three gives nothing, which is the exact price of the gap. -/
theorem atomHeavyExtendFloor_one_of_heavyFailureCap_two
    (hcap : AtomHeavyFailureCap 2) : AtomHeavyExtendFloor 1 := by
  classical
  intro atom scale hscale hsmall hframe
  have hfloor := three_le_card_heavySlots hframe hscale hsmall
  have hbad := hcap atom scale hscale hsmall hframe
  have hsplit := card_heavy_split atom scale
  omega

open scoped Classical in
/-- **THE `(6,3)` CELL FROM AN EXTEND FLOOR OF ONE.** -/
theorem gtzWeighted_six_three_of_heavyExtendFloor_one
    (hfloor : AtomHeavyExtendFloor 1) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_pivotPair (atomPivotPairClosed_of_heavyExtendFloor_one hfloor)

end Gtz
