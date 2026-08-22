/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.DualityMonotone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The duality reduction as an equivalence, and its partner made explicit

`Gtz.hingeHoldsAtSize_six_three_of_lt_sq_det_chartGap` already carries the
reduction: a one-sided strict bound on the primitive stratum closes the hinge.
This module adds the two pieces that theorem does not expose.

First the PARTNER.  The reduction inlines the involution twice.  Stated on its
own, it says that every primitive `(6,3)` tie has a primitive partner tie of the
same weights on the low side of the duality invariant.  That is the object the
corner and K1 lanes want to name, and it is reusable without the bound.

Second the CONVERSE.  The hinge empties the primitive stratum, so the bound holds
there for nothing.  With the reduction this makes the two statements EQUIVALENT,
which records that the reduction spends no strength.

The unrestricted cell halvings were deleted on 2026-08-22.  Each concluded
`¬ IsTie D` at every design of its cell, and `Gtz.sixSplitDiamondDesign_isTie`
inhabits the `(6, 3)` cell, so the hypothesis was unsatisfiable.  The hinge does
not ask for a cell without ties.  It asks for a cell without PRIMITIVE ties, and
the split diamond carries a parallel pair.
-/

namespace Gtz

open Matrix Finset

/-- **THE PRIMITIVE PARTNER.**  Every primitive `(6,3)` tie has a partner primitive
tie of the same cell, with the same weights, whose squared chart-gap determinant
does not exceed the pair mass.

The two squared determinants multiply to the squared pair mass, so they cannot
both exceed it.  The partner is the design itself on the low side, and the sharp
design otherwise. -/
theorem exists_partner_isPrimitiveDesign_isTie_sq_det_chartGap_le_sixThree
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ∃ E : WeightedDesign 6 3, IsPrimitiveDesign E ∧ IsTie E
      ∧ (∀ c, E.weight c = D.weight c)
      ∧ (chartGapOfDesign E).det ^ 2 ≤ ∏ c, E.weight c * (1 - E.weight c) := by
  classical
  have hsix : (2 : ℕ) ≤ 6 := by norm_num
  obtain ⟨N⟩ := exists_naimarkDual D (r := 3) (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N hsix
  have hmassPos : 0 < ∏ c, D.weight c * (1 - D.weight c) := prod_pairMass_pos D hsix
  by_cases hlow : (chartGapOfDesign D).det ^ 2 ≤ ∏ c, D.weight c * (1 - D.weight c)
  · exact ⟨D, hprimitive, htie, fun _ => rfl, hlow⟩
  · push Not at hlow
    refine ⟨naimarkSharpDesign F hsix,
      isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie D N F hsix
        hprimitive htie,
      (isTie_naimarkSharpDesign_iff_sixThree D F hsix).mpr htie, fun _ => rfl, ?_⟩
    have hmassE : (∏ c, (naimarkSharpDesign F hsix).weight c
        * (1 - (naimarkSharpDesign F hsix).weight c))
        = ∏ c, D.weight c * (1 - D.weight c) := rfl
    rw [hmassE]
    have hkey := sq_det_chartGap_mul_sq_det_chartGap_sixThree D F hsix
    nlinarith [hkey, hmassPos, hlow,
      sq_nonneg (chartGapOfDesign (naimarkSharpDesign F hsix)).det]

/-- **THE CONVERSE OF THE REDUCTION.**  The hinge empties the primitive stratum, so
every statement about a primitive tie holds there. -/
theorem lt_sq_det_chartGap_of_hingeHoldsAtSize_six_three
    (hhinge : HingeHoldsAtSize 6 3) :
    ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
      (∏ c, D.weight c * (1 - D.weight c)) < (chartGapOfDesign D).det ^ 2 := by
  intro D hprimitive htie
  exact absurd (hhinge D htie) ((isPrimitiveDesign_iff_not_hasParallelPair D).mp hprimitive)

/-- **THE REDUCTION IS AN EQUIVALENCE**, so it spends no strength.  The forward
direction is `Gtz.hingeHoldsAtSize_six_three_of_lt_sq_det_chartGap`. -/
theorem hingeHoldsAtSize_six_three_iff_lt_sq_det_chartGap :
    HingeHoldsAtSize 6 3 ↔
      ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → IsTie D →
        (∏ c, D.weight c * (1 - D.weight c)) < (chartGapOfDesign D).det ^ 2 :=
  ⟨lt_sq_det_chartGap_of_hingeHoldsAtSize_six_three,
    hingeHoldsAtSize_six_three_of_lt_sq_det_chartGap⟩

end Gtz
