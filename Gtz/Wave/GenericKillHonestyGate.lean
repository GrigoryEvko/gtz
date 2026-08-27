import Gtz.Wave.CornerBadTriangleMerge
import Gtz.Design.StratumEmptinessLedger
import Gtz.Wave.PrimitiveTiePackage

/-!
# The honesty gate of the generic entry

The campaign's open surface lists `Gtz.GenericStratumClosedSixThree` beside the
two minor families.  This module settles its difficulty class.

**The verdict.**  The generic entry is implied by the hinge outright, with no
selector: the hinge hands the parallel pair that the entry's conclusion asks
for.  And under the selector the converse holds: a tie without a parallel pair
is primitive, the selector supplies a generic dominator, and the entry turns it
into a parallel pair — a contradiction that proves the hinge.  So:

- Unconditionally, the generic entry is AT MOST as hard as the hinge.
- Under `Gtz.GenericDominatorSelectorSixThree`, the generic entry IS the hinge.

The practical reading: the two minor families give the selector through the
landed support chain, so a proof of the families converts the generic entry
into the FULL remaining content of the conjecture.  The entry is not a smaller
third sub-problem beside the families.  The honest open surface is: the two
families, plus the hinge restricted to ties with a generic dominator — and the
families make that restriction empty of content.
-/

namespace Gtz

/-- **THE GENERIC ENTRY FOLLOWS FROM THE HINGE, WITH NO SELECTOR.**  The hinge
hands every tie a parallel pair, which is the entry's conclusion. -/
theorem genericStratumClosedSixThree_of_hingeHoldsAtSize
    (hhinge : HingeHoldsAtSize 6 3) : GenericStratumClosedSixThree := by
  intro D htie _ _ _ _ _ _ _ _ _ _ _ _
  exact hhinge D htie

/-- **UNDER THE SELECTOR, THE GENERIC ENTRY GIVES THE HINGE.**  A tie without a
parallel pair is primitive, primitivity forces heaviness, the selector supplies
a generic dominator, and the entry turns it into a parallel pair. -/
theorem hingeHoldsAtSize_of_genericStratumClosed_of_selector
    (hselect : GenericDominatorSelectorSixThree)
    (hkill : GenericStratumClosedSixThree) : HingeHoldsAtSize 6 3 := by
  intro D htie
  by_contra hnopair
  have hprimitive : IsPrimitiveDesign D :=
    (isPrimitiveDesign_iff_not_hasParallelPair D).mpr hnopair
  have hheavy : AllHeavy D := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie
  obtain ⟨x, y, z, hxy, hxz, hyz, hdom, hxyMinor, hxzMinor, hyzMinor⟩ :=
    hselect D htie hprimitive hheavy
  exact hnopair
    (hkill D htie hprimitive hheavy x y z hxy hxz hyz hdom hxyMinor hxzMinor hyzMinor)

/-- **THE HONESTY GATE.**  Under the selector, the generic entry and the hinge
are one statement.  A proof of the two minor families gives the selector, so
the entry then carries the full remaining content of the conjecture. -/
theorem genericStratumClosedSixThree_iff_hingeHoldsAtSize_of_selector
    (hselect : GenericDominatorSelectorSixThree) :
    GenericStratumClosedSixThree ↔ HingeHoldsAtSize 6 3 :=
  ⟨hingeHoldsAtSize_of_genericStratumClosed_of_selector hselect,
    genericStratumClosedSixThree_of_hingeHoldsAtSize⟩

end Gtz
