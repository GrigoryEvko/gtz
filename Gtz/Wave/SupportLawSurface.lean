/-
# The open surface is ONE Prop: the support law

The campaign carried the open surface as TWO Props, the pair family
`Gtz.PairMinorNonnegSixThree` and the co-minor family
`Gtz.CoMinorNonnegSixThree`. This module shows that the landed chain closes
from the support law `Gtz.SupportLawSixThree` ALONE, and that the two families
enter only through it.

## The collapse

Every input of the landed captured-plane contradiction comes from the support
law:

* the law itself is the first input
* the strict pair statement is the landed
  `Gtz.pairMinorPositiveSixThree_of_supportLaw`
* the dependent triple is the landed `Gtz.exists_dependent_triple_of_supportLaw`.

So `Gtz.gtzWeighted_six_three_of_supportLaw` closes the cell from one Prop.
The two-family route factors through it.

## The weakened family

The landed domination step consumes the three pair minors of a triple only
through their SUM, which is the second invariant of the triple gap. This module
replaces the fifteen pointwise conditions of the pair family by the twenty sum
conditions of `Gtz.SecondInvariantNonnegSixThree`. The pair family implies the
new family, so the new surface is strictly weaker and the theorem
`Gtz.gtzWeighted_six_three_of_secondInvariantNonneg_of_coMinorNonneg` is
strictly stronger.
-/
import Gtz.Wave.CapturedPlaneAssembly
import Gtz.Wave.WeightedDetCapture
import Gtz.Wave.LeverageSpectralFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-! ## 1. The surface as one Prop -/

/-- **NO PRIMITIVE TIE UNDER THE SUPPORT LAW.**  Every input of the landed
captured-plane contradiction comes from the law alone. -/
theorem not_isTie_isPrimitive_of_supportLaw (hlaw : SupportLawSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D) : False := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hdep⟩ :=
    exists_dependent_triple_of_supportLaw hlaw D htie hprim
  exact captured_plane_false D htie hprim (hlaw D htie hprim)
    (fun a b hab => pairMinorPositiveSixThree_of_supportLaw hlaw D htie hprim a b hab)
    hxy hxz hyz hdep

/-- **THE HINGE FROM THE LAW ALONE.** -/
theorem hingeHoldsAtSize_six_three_of_supportLaw (hlaw : SupportLawSixThree) :
    HingeHoldsAtSize 6 3 := by
  intro D htie
  by_contra hnp
  exact not_isTie_isPrimitive_of_supportLaw hlaw D htie
    ((isPrimitiveDesign_iff_not_hasParallelPair D).mpr hnp)

/-- **THE CELL FROM THE LAW ALONE.**  The open surface of the `(6,3)` campaign
is ONE Prop, not two. -/
theorem gtzWeighted_six_three_of_supportLaw (hlaw : SupportLawSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_hinge (hingeHoldsAtSize_six_three_of_supportLaw hlaw)

/-! ## 2. The weakened second-invariant family -/

/-- **THE SECOND-INVARIANT FAMILY.**  At a primitive `(6,3)` tie every triple
gap has a nonnegative second invariant.  The pair family implies this, because
the second invariant of a triple gap is the sum of the three pair minors. -/
def SecondInvariantNonnegSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      0 ≤ secondInvariantOfThree (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1)

/-- **THE PAIR FAMILY IS STRICTLY STRONGER.** -/
theorem secondInvariantNonnegSixThree_of_pairMinorNonneg
    (hpair : PairMinorNonnegSixThree) : SecondInvariantNonnegSixThree := by
  intro D htie hprim x y z hxy hxz hyz
  rw [secondInvariantOfThree_gap_eq_pairGapMinor_sum D hxy hxz hyz]
  have h1 := hpair D htie hprim x y hxy
  have h2 := hpair D htie hprim x z hxz
  have h3 := hpair D htie hprim y z hyz
  linarith

/-- **THE DOMINATION STEP ON THE SUM.**  At a `(6,3)` tie a triple with a
nonnegative second invariant and a nonnegative gap determinant dominates.  The
tie supplies the trace leaf, and the three elementary symmetric functions of
the gap are then all nonnegative. -/
theorem dominates_of_isTie_of_secondInvariant_nonneg_of_gapDet_nonneg
    (D : WeightedDesign 6 3) (htie : IsTie D) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsecond : 0 ≤ secondInvariantOfThree
      (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1))
    (hdet : 0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det) :
    Dominates D ({x, y, z} : Finset (Fin 6)) := by
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have htrace := sixThree_trace_gap_nonneg_of_isTie D htie hcard
  rw [Matrix.trace_fin_three] at htrace
  simp only [secondInvariantOfThree] at hsecond
  exact posSemidef_three_of_elementarySymmetric
    (subsetSum_sub_one_transpose D ({x, y, z} : Finset (Fin 6))) htrace hsecond hdet

/-- **THE LAW FROM THE WEAKENED FAMILIES.** -/
theorem supportLawSixThree_of_secondInvariantNonneg_of_coMinorNonneg
    (hsecond : SecondInvariantNonnegSixThree) (hco : CoMinorNonnegSixThree) :
    SupportLawSixThree := by
  intro D htie hprim x y z hxy hxz hyz hbr
  exact dominates_of_isTie_of_secondInvariant_nonneg_of_gapDet_nonneg D htie hxy hxz hyz
    (hsecond D htie hprim x y z hxy hxz hyz)
    (hco D htie hprim x y z hxy hxz hyz hbr)

/-- **THE CELL FROM THE WEAKENED FAMILIES.**  Strictly stronger than the landed
two-family route, because the pair family implies the second-invariant family
and not the other way. -/
theorem gtzWeighted_six_three_of_secondInvariantNonneg_of_coMinorNonneg
    (hsecond : SecondInvariantNonnegSixThree) (hco : CoMinorNonnegSixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_supportLaw
    (supportLawSixThree_of_secondInvariantNonneg_of_coMinorNonneg hsecond hco)

/-! ## 3. The determinant cap on the sum -/

/-- **THE DETERMINANT CAP ON THE SUM.**  At a `(6,3)` tie a triple with a
nonnegative second invariant has a nonpositive gap determinant.  A positive one
would dominate strictly, and the tie forbids that.  No primitivity and no
family. -/
theorem gapDet_nonpos_of_isTie_of_secondInvariant_nonneg
    (D : WeightedDesign 6 3) (htie : IsTie D) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsecond : 0 ≤ secondInvariantOfThree
      (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1)) :
    (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  refine htie.2 ({x, y, z} : Finset (Fin 6)) hcard ?_
  refine posDef_gap_of_secondInvariant_of_det_of_isTie_sixThree D htie hcard ?_ hpos
  rwa [secondInvariantThree_eq_secondInvariantOfThree]

end Gtz
