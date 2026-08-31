/-
# Two fences on the leverage package of the pair family

This module fences two consequences of the pair family that turn out to need
NO pair family at all.  Both are true, and neither carries information.  The
module also names the part of the package that survives.

## Fence one: the plain ceiling is an all-heavy statement

`Gtz.leverage_le_leverageTotal_sub_five_of_pairMinorNonneg` caps every leverage
of a primitive tie by the leverage total less five.  That cap says exactly that
the OTHER five leverages total at least five, which the all-heavy law gives on
its own.  `Gtz.leverage_le_leverageTotal_sub_five_of_allHeavy` proves the same
cap from all-heavy alone, with no pair family and no tie.

## Fence two: the numeric floor is superseded

`Gtz.leverageTotal_ge_of_pairMinorNonneg` floors the leverage total of a
primitive tie at `10.85`.  The landed
`Gtz.twelve_lt_sum_leverage_of_isPrimitiveDesign_of_isTie` already floors it at
twelve, with no pair family.  `Gtz.leverageTotal_ge_of_isTie` proves the same
`10.85` with no pair family, so the spectral route buys no number.

The measured minimum of the leverage total over all-heavy `(6,3)` designs is
exactly twelve, at three atoms of leverage three and share one together with
three atoms of leverage one and vanishing weight.  No numeric floor from the
pair family can pass twelve through the spectral chain, because the chain
closes at `(15 + 3 sqrt 5) / 2`.

## What survives

The pair-family package keeps two statements that all-heavy does NOT give:

* the pairing cap `Gtz.sum_erase_sq_pairing_le_of_pairMinorNonneg`, which caps
  the off-diagonal pairing row of every atom
* the sharp ceiling `Gtz.leverage_mul_one_sub_share_le_of_pairMinorNonneg`,
  which couples the leverage of an atom to its own share.  It forbids an atom
  of large leverage and small share, and `Gtz.half_share_leverage_bound` states
  that exclusion in product form.

The exact totals `Gtz.sum_offDiag_pairGapMinor_sixThree` and
`Gtz.sum_offDiag_weighted_pairGapMinor_sixThree` also survive, because they
carry no sign hypothesis.
-/
import Gtz.Wave.LeverageCeiling
import Gtz.Wave.TotalGapSpectralFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-! ## 1. Fence one: the plain ceiling needs no pair family -/

/-- **THE PLAIN CEILING IS AN ALL-HEAVY STATEMENT.**  Every leverage of an
all-heavy `(6,3)` design is at most the leverage total less five, because the
other five leverages each pass one.  No tie hypothesis, no pair family. -/
theorem leverage_le_leverageTotal_sub_five_of_allHeavy (D : WeightedDesign 6 3)
    (hheavy : AllHeavy D) (a : Fin 6) :
    leverageOf (D.atom a) ≤ (∑ c, leverageOf (D.atom c)) - 5 := by
  classical
  have hcard : (Finset.univ.erase a).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have herase : ∑ c ∈ Finset.univ.erase a, leverageOf (D.atom c)
      = (∑ c, leverageOf (D.atom c)) - leverageOf (D.atom a) :=
    Finset.sum_erase_eq_sub (Finset.mem_univ a)
  have hge : (5 : ℝ) ≤ ∑ c ∈ Finset.univ.erase a, leverageOf (D.atom c) := by
    calc (5 : ℝ) = ∑ _c ∈ Finset.univ.erase a, (1 : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
      _ ≤ _ := Finset.sum_le_sum fun c _ => (hheavy c).le
  rw [herase] at hge
  linarith

/-! ## 2. Fence two: the numeric floor needs no pair family -/

/-- **THE NUMERIC FLOOR IS SUPERSEDED.**  The landed twelve floor gives the
`10.85` of the spectral route with no pair family.  The spectral chain closes
at `(15 + 3 sqrt 5) / 2`, which is less than twelve, so no pair-family floor
built on that chain can carry information. -/
theorem leverageTotal_ge_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) :
    (1085 : ℝ) / 100 ≤ ∑ c, leverageOf (D.atom c) := by
  have h := twelve_lt_sum_leverage_of_isPrimitiveDesign_of_isTie D hprimitive htie
  linarith

/-! ## 3. What survives: the share exclusion -/

/-- **A HALF-SHARE ATOM PAYS ITS LEVERAGE TWICE.**  At a primitive `(6,3)` tie
the pair family forbids an atom of large leverage and small share.  When the
share of an atom is at most one half, twice its leverage excess times the
leverage room of the other atoms already covers its leverage.  This is the
sharp ceiling in product form, and all-heavy alone does NOT give it. -/
theorem half_share_leverage_bound (hpair : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (a : Fin 6) (hshare : 2 * (D.weight a * leverageOf (D.atom a)) ≤ 1) :
    leverageOf (D.atom a)
      ≤ 2 * (leverageOf (D.atom a) - 1)
          * ((∑ c, leverageOf (D.atom c)) - 5 - leverageOf (D.atom a)) := by
  have hsharp := leverage_mul_one_sub_share_le_of_pairMinorNonneg hpair D htie hprimitive a
  have hlev : (0 : ℝ) ≤ leverageOf (D.atom a) := leverageOf_nonneg (D.atom a)
  nlinarith [hsharp, hlev, hshare]

end Gtz
