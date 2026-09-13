import Gtz.Wave.SpikedPlaneCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The corner of the spike budget

The landed engine `Gtz.exists_deflated_pair_of_pivot_budget` takes the division-free budget
`(W - t_p) K_pp + 2 t_p (1 - P_pp) < K_pp`, which reads `2 e + W' < 1` at a heavy pivot, with
`e` the spike trace and `W'` the scale mass off the pivot.  The constant two of that budget has
a source, and the source is a pair of totals over the deflated plane.  This module lands the
CORNER of the budget, which is the one endpoint of the law that is a theorem today.

**The mechanism.**  Over the ordered pairs of the other slots the deflated plane carries two
totals.  The diagonal of the deflated block totals `(rank - 1) - e - W'`, by the landed
`Gtz.sum_erase_deflatedDiag`.  The square of the deflated Gram totals `(rank - 1) + e^2`, by
the landed `Gtz.sum_erase_sum_erase_deflatedGram_sq`.  A block whose diagonal total is large
against its square total carries a positive definite pair.  At `W' = 0` and rank three the
corner reads `2 e < 1`, which is the budget at its corner, so the constant two of the budget
is the ratio of these two totals and nothing else.

**The core is finite and division free.**  `Gtz.exists_pair_of_diagonal_total_sq_gt` takes a
finite region, a diagonal that each matching entry dominates, a positive diagonal total, and a
square total below the square of that diagonal total.  It returns two distinct slots of
positive diagonal whose product beats the square of the entry between them.  The proof needs no
frame law, no spectral theorem and no field.  It restricts the totals to the slots of POSITIVE
diagonal, and it bounds the resulting double sum by the full one.

**Why this route.**  The record proves the same corner from Cauchy interlacing: the matrix
`P - lam u u^T` has spectrum `(1, 1, 1 - lam, 0, ...)` at a rank three projector `P` and a unit
`u` in its range, so at most one eigenvalue is negative, and every principal submatrix inherits
that.  Mathlib carries NO eigenvalue interlacing of a Hermitian matrix at a principal
submatrix, so that route needs a large detour.  The route of this module avoids the spectrum
altogether.  Each proof is FIELD BLIND, so the real field of the campaign is not spent here.

## What the measurements decided

The corner law fired at 8125 of 16449 heavy pivots over seven shapes of slot count and rank,
and its conclusion failed at no pivot (audit of 2026-09-13, 256 bits).  The two totals
reproduce with an error of at most `1.5e-72` over those pivots, and EXACTLY at
`Gtz.argmaxRefuterFrame` with `Gtz.argmaxRefuterScale`.

The corner is SHARP in the spike trace.  At `W' = 0` and rank three the two hypotheses hold
exactly when `2 e < 1`, which `Gtz.corner_zero_offPivot_iff` proves.  It is LOSSY in the scale
mass.  At `e = 0` and rank three it asks `W' < 2 - Real.sqrt 2 = 0.5857864376`, against the
true bound one of the landed plane theorem `Gtz.chartGtz_five_two`.  So the corner covers the
spike direction of the budget and not the scale direction, and the landed engine stays the
stronger statement off the corner.

The corner fires at NO pivot of `Gtz.argmaxRefuterFrame`, whose six values of `2 e + W'` are
`1336/1275`, `1873/1625`, `448/425`, `484/125`, `1336/1275` and `349/225`.  Every one is above
one, so the refuter sits far outside the budget and outside its corner.

At rank two the corner never fires, over 3813 heavy pivots of two shapes.  The hypothesis
`((rank - 1) - e - W')^2 > (rank - 1) + e^2` needs a rank of at least three at a positive scale
mass.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.exists_pair_of_diagonal_total_sq_gt` — **THE FINITE CORE**, division free, field blind,
  and free of every frame hypothesis.
* `Gtz.exists_deflated_pair_of_cornerTotal` — the core at the deflated block of a pivot.
* `Gtz.exists_deflated_pair_of_cornerBudget` — **THE CORNER LAW IN CLOSED FORM**, through the
  two landed totals.
* `Gtz.exists_pivotPair_of_cornerBudget` — the corner in the shape that
  `Gtz.AtomPivotPairClosed` consumes.
* `Gtz.corner_zero_offPivot_iff` — **THE SHARP ENDPOINT**: at rank three and zero scale mass
  off the pivot the corner reads `2 e < 1`.
-/

namespace Gtz

open Matrix

variable {slotCount rank : ℕ}

/-! ## Layer 0 — the finite core -/

/-- **THE FINITE CORE OF THE CORNER.**  Let a finite region carry a diagonal and a symmetric
table of entries, and let each diagonal value sit at or below its own matching entry.  If the
diagonal total is positive, and if the total of the squared entries over the ordered pairs sits
below the square of that diagonal total, then two distinct slots of the region have a positive
diagonal each and a product above the square of the entry between them.

The proof restricts both totals to the slots of POSITIVE diagonal.  The square of the
restricted diagonal total is the double sum of the products, each product is at or below the
square of its entry when no pair works, and the restricted double sum of squares sits at or
below the full one.  The statement needs no frame law, no spectral theorem and no field. -/
theorem exists_pair_of_diagonal_total_sq_gt {index : Type*} [DecidableEq index]
    (region : Finset index) (diagonal : index → ℝ) (entry : index → index → ℝ)
    (hdominate : ∀ slot ∈ region, diagonal slot ≤ entry slot slot)
    (hpositive : 0 < ∑ slot ∈ region, diagonal slot)
    (hgap : (∑ rowSlot ∈ region, ∑ colSlot ∈ region, entry rowSlot colSlot ^ 2)
      < (∑ slot ∈ region, diagonal slot) ^ 2) :
    ∃ rowSlot ∈ region, ∃ colSlot ∈ region,
      rowSlot ≠ colSlot ∧ 0 < diagonal rowSlot ∧ 0 < diagonal colSlot
        ∧ entry rowSlot colSlot ^ 2 < diagonal rowSlot * diagonal colSlot := by
  classical
  by_contra hno
  set good := region.filter (fun slot => 0 < diagonal slot) with hgooddef
  have hsub : good ⊆ region := Finset.filter_subset _ _
  have hblock : ∀ rowSlot ∈ good, ∀ colSlot ∈ good,
      diagonal rowSlot * diagonal colSlot ≤ entry rowSlot colSlot ^ 2 := by
    intro rowSlot hrow colSlot hcol
    have hrowMem := Finset.mem_filter.mp hrow
    have hcolMem := Finset.mem_filter.mp hcol
    rcases eq_or_ne rowSlot colSlot with rfl | hne
    · have hlow : 0 < diagonal rowSlot := hrowMem.2
      have hhigh : diagonal rowSlot ≤ entry rowSlot rowSlot := hdominate rowSlot hrowMem.1
      nlinarith
    · by_contra hlt
      exact hno ⟨rowSlot, hrowMem.1, colSlot, hcolMem.1, hne, hrowMem.2, hcolMem.2,
        not_le.mp hlt⟩
  have hsplit : (∑ slot ∈ region \ good, diagonal slot) + ∑ slot ∈ good, diagonal slot
      = ∑ slot ∈ region, diagonal slot := Finset.sum_sdiff hsub
  have hnonpos : (∑ slot ∈ region \ good, diagonal slot) ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro slot hslot
    have hmem := Finset.mem_sdiff.mp hslot
    refine not_lt.mp ?_
    intro hpos
    exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hpos⟩)
  have hge : (∑ slot ∈ region, diagonal slot) ≤ ∑ slot ∈ good, diagonal slot := by linarith
  have hexpand : (∑ slot ∈ good, diagonal slot) * (∑ slot ∈ good, diagonal slot)
      = ∑ rowSlot ∈ good, ∑ colSlot ∈ good, diagonal rowSlot * diagonal colSlot := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun rowSlot _ => Finset.mul_sum _ _ _
  have hbound : (∑ rowSlot ∈ good, ∑ colSlot ∈ good, diagonal rowSlot * diagonal colSlot)
      ≤ ∑ rowSlot ∈ good, ∑ colSlot ∈ good, entry rowSlot colSlot ^ 2 :=
    Finset.sum_le_sum fun rowSlot hrow =>
      Finset.sum_le_sum fun colSlot hcol => hblock rowSlot hrow colSlot hcol
  have houter : (∑ rowSlot ∈ good, ∑ colSlot ∈ good, entry rowSlot colSlot ^ 2)
      ≤ ∑ rowSlot ∈ region, ∑ colSlot ∈ region, entry rowSlot colSlot ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun rowSlot _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun colSlot _ _ => sq_nonneg _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun rowSlot _ _ =>
      Finset.sum_nonneg fun colSlot _ => sq_nonneg _
  have hsquare : (∑ slot ∈ region, diagonal slot) * (∑ slot ∈ region, diagonal slot)
      ≤ (∑ slot ∈ good, diagonal slot) * (∑ slot ∈ good, diagonal slot) :=
    mul_self_le_mul_self (le_of_lt hpositive) hge
  rw [sq] at hgap
  linarith [hexpand, hbound, houter, hsquare]

/-! ## Layer 1 — the core at the deflated block of a pivot -/

/-- **THE CORNER AT THE DEFLATED BLOCK.**  The finite core read at the deflated block of a
pivot.  The block diagonal is the deflated Gram diagonal minus the scale, and the block entries
are the deflated Gram entries.  A nonnegative scale makes each block diagonal value sit at or
below its own deflated Gram diagonal value, which is the one hypothesis the core asks for. -/
theorem exists_deflated_pair_of_cornerTotal {atom : Fin slotCount → (Fin rank → ℝ)}
    {scale : Fin slotCount → ℝ} {pivot : Fin slotCount} (hscale : ∀ slot, 0 ≤ scale slot)
    (hpositive : 0 < ∑ slot ∈ Finset.univ.erase pivot,
      (deflatedGram atom scale pivot slot slot - scale slot))
    (hgap : (∑ rowSlot ∈ Finset.univ.erase pivot, ∑ colSlot ∈ Finset.univ.erase pivot,
          deflatedGram atom scale pivot rowSlot colSlot ^ 2)
      < (∑ slot ∈ Finset.univ.erase pivot,
          (deflatedGram atom scale pivot slot slot - scale slot)) ^ 2) :
    ∃ slotOne slotTwo : Fin slotCount,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < deflatedGram atom scale pivot slotOne slotOne - scale slotOne
        ∧ 0 < deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo
        ∧ deflatedGram atom scale pivot slotOne slotTwo ^ 2
            < (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
              * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo) := by
  classical
  obtain ⟨slotOne, hone, slotTwo, htwo, hne, hposOne, hposTwo, hpair⟩ :=
    exists_pair_of_diagonal_total_sq_gt (Finset.univ.erase pivot)
      (fun slot => deflatedGram atom scale pivot slot slot - scale slot)
      (fun rowSlot colSlot => deflatedGram atom scale pivot rowSlot colSlot)
      (fun slot _ => by linarith [hscale slot]) hpositive hgap
  exact ⟨slotOne, slotTwo, (Finset.mem_erase.mp hone).1.symm,
    (Finset.mem_erase.mp htwo).1.symm, hne, hposOne, hposTwo, hpair⟩

/-! ## Layer 2 — the corner law in closed form -/

/-- **THE CORNER LAW IN CLOSED FORM.**  The two landed totals turn the corner of Layer 1 into a
statement about three scalars: the rank, the spike trace and the scale mass off the pivot.  The
spike trace is `scale pivot * (1 - P_pp) / K_pp`, exactly the quantity the landed budget
`Gtz.exists_deflated_pair_of_pivot_budget` reads.  At rank three and zero scale mass off the
pivot the two hypotheses read `2 e < 1`, by `Gtz.corner_zero_offPivot_iff`. -/
theorem exists_deflated_pair_of_cornerBudget {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {scale : Fin slotCount → ℝ} (hscale : ∀ slot, 0 ≤ scale slot) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : atomShiftedDiag atom scale pivot ≠ 0)
    (hpositive : 0 < ((rank : ℝ) - 1)
      - scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot
      - ∑ slot ∈ Finset.univ.erase pivot, scale slot)
    (hgap : ((rank : ℝ) - 1)
        + (scale pivot * (1 - atomGram atom pivot pivot)
            / atomShiftedDiag atom scale pivot) ^ 2
      < (((rank : ℝ) - 1)
          - scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot
          - ∑ slot ∈ Finset.univ.erase pivot, scale slot) ^ 2) :
    ∃ slotOne slotTwo : Fin slotCount,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < deflatedGram atom scale pivot slotOne slotOne - scale slotOne
        ∧ 0 < deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo
        ∧ deflatedGram atom scale pivot slotOne slotTwo ^ 2
            < (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
              * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo) := by
  have hdiagTotal := sum_erase_deflatedDiag hframe scale hdiag hpivot
  have hsquareTotal := sum_erase_sum_erase_deflatedGram_sq hframe scale hdiag hpivot
  refine exists_deflated_pair_of_cornerTotal hscale ?_ ?_
  · rw [hdiagTotal]; exact hpositive
  · rw [hdiagTotal, hsquareTotal]; exact hgap

/-! ## Layer 3 — the corner in the shape the residue consumes -/

/-- **THE CORNER IN THE SHAPE THE RESIDUE CONSUMES.**  The corner law delivers the existential
body of `Gtz.AtomPivotPairClosed` at the pivot it is read at.  The pivot minor is the shifted
diagonal times the deflated block diagonal, and the triple determinant is the shifted diagonal
times the deflated pair determinant, so a positive shifted diagonal carries each sign across. -/
theorem exists_pivotPair_of_cornerBudget {atom : Fin slotCount → (Fin rank → ℝ)}
    (hframe : ∀ probe direction : Fin rank → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
    {scale : Fin slotCount → ℝ} (hscale : ∀ slot, 0 ≤ scale slot) {pivot : Fin slotCount}
    (hdiag : atomGram atom pivot pivot ≠ 0)
    (hpivot : 0 < atomShiftedDiag atom scale pivot)
    (hpositive : 0 < ((rank : ℝ) - 1)
      - scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot
      - ∑ slot ∈ Finset.univ.erase pivot, scale slot)
    (hgap : ((rank : ℝ) - 1)
        + (scale pivot * (1 - atomGram atom pivot pivot)
            / atomShiftedDiag atom scale pivot) ^ 2
      < (((rank : ℝ) - 1)
          - scale pivot * (1 - atomGram atom pivot pivot) / atomShiftedDiag atom scale pivot
          - ∑ slot ∈ Finset.univ.erase pivot, scale slot) ^ 2) :
    ∃ carrier rowSlot colSlot : Fin slotCount,
      carrier ≠ rowSlot ∧ carrier ≠ colSlot ∧ rowSlot ≠ colSlot
        ∧ 0 < atomShiftedDiag atom scale carrier
        ∧ 0 < atomPairMinor atom scale carrier rowSlot
        ∧ atomPivotCross atom scale carrier rowSlot colSlot ^ 2
            < atomPairMinor atom scale carrier rowSlot
              * atomPairMinor atom scale carrier colSlot := by
  have hne : atomShiftedDiag atom scale pivot ≠ 0 := ne_of_gt hpivot
  obtain ⟨slotOne, slotTwo, hp1, hp2, h12, hposOne, _, hpair⟩ :=
    exists_deflated_pair_of_cornerBudget hframe hscale hdiag hne hpositive hgap
  refine ⟨pivot, slotOne, slotTwo, hp1, hp2, h12, hpivot, ?_, ?_⟩
  · rw [atomPairMinor_eq_shiftedDiag_mul_deflatedDiag atom scale hne slotOne]
    exact mul_pos hpivot hposOne
  · refine deflated_pair_of_tripleDet_pos hpivot ?_
    rw [atomTripleDet_eq_shiftedDiag_mul_deflatedPairDet atom scale hne slotOne slotTwo]
    exact mul_pos hpivot (by linarith)

/-! ## Layer 4 — the sharp endpoint -/

/-- **THE SHARP ENDPOINT, AND THE SOURCE OF THE CONSTANT TWO.**  At rank three and zero scale
mass off the pivot the two hypotheses of the corner law hold exactly when twice the spike trace
sits below one.  That is the budget `2 e + W' < 1` of the landed engine at `W' = 0`, so the
constant two of the budget is the ratio of the two totals of the deflated plane and nothing
else.  The corner is sharp in this direction.  It is LOSSY in the scale mass: at a zero spike
trace it asks `W' < 2 - Real.sqrt 2`, against the true bound one of the landed plane theorem
`Gtz.chartGtz_five_two`. -/
theorem corner_zero_offPivot_iff (spikeTrace : ℝ) :
    (0 < (2 : ℝ) - spikeTrace ∧ (2 : ℝ) + spikeTrace ^ 2 < ((2 : ℝ) - spikeTrace) ^ 2)
      ↔ 2 * spikeTrace < 1 := by
  constructor
  · rintro ⟨_, hgap⟩
    nlinarith
  · intro hsmall
    refine ⟨by linarith, by nlinarith⟩

end Gtz
