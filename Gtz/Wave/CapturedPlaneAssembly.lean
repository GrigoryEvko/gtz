/-
# The captured-plane assembly: the two weak families give the hinge

This module composes the capture and the two branch kills into the campaign
theorem.  The two weak minor families force the hinge at `(6,3)`, with no
stratum entry and no selector.

**The chain.**  Take a primitive `(6,3)` tie that satisfies the two families.
The landed Theorem D gives the support law at the tie, and the landed pincer
gives strict positivity of all fifteen pair minors.  The landed capture
(`Gtz.exists_dependent_of_pairMinorNonneg_of_coMinorNonneg`) then forces a
DEPENDENT triple.  The frame trichotomy
(`Gtz.captured_line_or_proportional`) splits the dependent triple into two
branches.  The collinear branch dies by
`Gtz.captured_line_branch_false`.  The proportional branch dies by
`Gtz.captured_proportional_branch_false`, through the definitional bridge
between the two conic vocabularies.  No branch survives.  A primitive
`(6,3)` tie under the two families does not exist.

**The consequences.**  `Gtz.hingeHoldsAtSize_six_three_of_pairMinorNonneg_of_coMinorNonneg`
lands the hinge from the two families.  With the landed
`Gtz.gtzWeighted_six_three_of_hinge` the cell follows:
`Gtz.gtzWeighted_six_three_of_pairMinorNonneg_of_coMinorNonneg`.  This
retires the generic-entry hypothesis of the earlier route
`Gtz.gtzWeighted_six_three_of_pairMinorNonneg_of_coMinorNonneg_of_generic`.
The open surface of the `(6,3)` campaign is the two families alone.
-/
import Gtz.Wave.CapturedPlaneFrame
import Gtz.Wave.CapturedPlaneLineKill
import Gtz.Wave.CapturedPlaneProportionalKill
import Gtz.Reduction.ParallelFreeReach

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-- The first conic of the frame module and the first conic of the
proportional module are the same matrix.  The two modules define the same
polynomial object on raw vectors. -/
theorem capturedQOne_eq_capturedConicOne (D : WeightedDesign 6 3)
    (x y z : Fin 6) :
    capturedQOne (D.atom x) (D.atom y) (D.atom z) = capturedConicOne D x y z :=
  rfl

/-- The second conic of the frame module and the second conic of the
proportional module are the same matrix. -/
theorem capturedQTwo_eq_capturedConicTwo (D : WeightedDesign 6 3)
    (x y z : Fin 6) :
    capturedQTwo (D.atom x) (D.atom y) (D.atom z) = capturedConicTwo D x y z :=
  rfl

/-- **The captured-plane kill.**  A primitive `(6,3)` tie with the support
law at the design and strict pair minors at the design carries no dependent
triple.  The frame trichotomy splits the dependent triple, and the two
branch kills close the two horns. -/
theorem captured_plane_false (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    (hminor : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0) : False := by
  rcases captured_line_or_proportional D htie hprim hlaw hminor hxy hxz hyz hdep with
    hline | ⟨ρ, hρ, hprop⟩
  · exact captured_line_branch_false D htie hprim hlaw hminor hxy hxz hyz hdep hline
  · refine captured_proportional_branch_false D htie hprim hlaw hminor hxy hxz hyz hdep
      ρ hρ ?_
    rw [capturedQTwo_eq_capturedConicTwo, capturedQOne_eq_capturedConicOne]
    exact hprop

/-- **No primitive tie under the two families.**  The families give the
support law and the strict pair family at every primitive `(6,3)` tie.  The
capture forces a dependent triple.  The kill refuses it. -/
theorem not_isTie_isPrimitive_of_pairMinorNonneg_of_coMinorNonneg
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D) : False := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hdep⟩ :=
    exists_dependent_of_pairMinorNonneg_of_coMinorNonneg D htie hprim hminor hco
  exact captured_plane_false D htie hprim
    (supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg hminor hco D htie hprim)
    (fun a b hab =>
      pairMinorPositiveSixThree_of_pairMinorNonneg_of_coMinorNonneg hminor hco
        D htie hprim a b hab)
    hxy hxz hyz hdep

/-- **THE ASSEMBLY.  The two weak minor families give the hinge.**  Every
`(6,3)` tie under the families carries a parallel pair.  No stratum Prop, no
selector, and no generic entry appears. -/
theorem hingeHoldsAtSize_six_three_of_pairMinorNonneg_of_coMinorNonneg
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree) :
    HingeHoldsAtSize 6 3 := by
  intro D htie
  by_contra hnp
  exact not_isTie_isPrimitive_of_pairMinorNonneg_of_coMinorNonneg hminor hco
    D htie ((isPrimitiveDesign_iff_not_hasParallelPair D).mpr hnp)

/-- **The two weak minor families give the cell.**  The hinge closes the
cell through the landed reduction. -/
theorem gtzWeighted_six_three_of_pairMinorNonneg_of_coMinorNonneg
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_hinge
    (hingeHoldsAtSize_six_three_of_pairMinorNonneg_of_coMinorNonneg hminor hco)

end Gtz
