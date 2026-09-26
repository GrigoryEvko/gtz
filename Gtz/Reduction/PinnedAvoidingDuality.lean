/-
# The sharp duality exchanges the pinned and the avoiding ties

A tie is PINNED at an atom when every dominating subset contains that atom (`Gtz.IsPinnedAt`), and
AVOIDING at the atom when every dominating subset misses it (`Gtz.IsAvoidingAt`). The sharp Naimark
dual carries domination of a subset to domination of the complementary subset
(`Gtz.dominates_iff_dominates_naimarkSharpDesign_compl_finset`). So the sharp dual of a tie pinned
at `x` is a tie avoiding `x`, and the sharp dual of a tie avoiding `x` is a tie pinned at `x`.

## What this settles at `(6,3)`

The cell `(6,3)` is self-dual, and the tie and the primitivity transport across the duality
(`Gtz.isTie_naimarkSharpDesign_iff_sixThree`,
`Gtz.isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie`). The conjecture excludes
avoiding ties (`Gtz.noAvoidingTieAt_of_gtzWeighted`). So it also excludes pinned ties. With the
converse of `Gtz.Reduction.PinnedParallelPair`, four statements are EQUIVALENT:

* `GtzWeighted 6 3`,
* no `(6,3)` tie is pinned (`Gtz.NoPinnedTieAt 6 3`),
* no `(6,3)` tie is avoiding (`Gtz.NoAvoidingTieAt 6 3`),
* no primitive `(6,3)` tie is pinned (`Gtz.NoPrimitivePinnedTieSixThree`), and the same for avoiding.

So the pinned target of Stage J is not stronger than the cell. It IS the cell, read at its ties.

## The general form

At every size `m` and ranks `k + r = m`, the absence of avoiding ties at rank `r` gives the absence of
pinned ties at rank `k`, and the reverse. The pinned reduction then carries the conjecture at
`(m, m - k)` and at rank `k - 1` to the conjecture at `(m, k)`. This agrees with the landed weighted
complement duality, so it is a consistency check and not a new route.
-/
import Mathlib
import Gtz.Reduction.PinnedParallelPair
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.NaimarkDualExistence
import Gtz.Wave.SharpDesignInvolution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

variable {m k r : ℕ}

/-! ## 1. The exchange of the two shapes -/

/-- **A PINNED TIE HAS AN AVOIDING SHARP DUAL.** A dominating `r`-subset `S` of the sharp design has
a dominating complement in the design. The complement contains the pin, so `S` misses it. -/
theorem isAvoidingAt_naimarkSharpDesign_of_isPinnedAt {D : WeightedDesign m k}
    {N : NaimarkDual D r} (F : SharpFrame N) (hm : 2 ≤ m) {x : Fin m} (hpin : IsPinnedAt D x) :
    IsAvoidingAt (naimarkSharpDesign F hm) x := by
  intro S hcard hdom hx
  have hcardCompl : Sᶜ.card = k := card_compl_of_naimark' (N := N) hcard
  have hdomD : Dominates D Sᶜ :=
    (dominates_iff_dominates_naimarkSharpDesign_compl_finset F hm Sᶜ hcardCompl).mpr
      (by rwa [compl_compl])
  exact (Finset.mem_compl.mp (hpin Sᶜ hcardCompl hdomD)) hx

/-- **AN AVOIDING TIE HAS A PINNED SHARP DUAL.** A dominating `r`-subset `S` of the sharp design has
a dominating complement in the design. The complement misses the atom, so `S` contains it. -/
theorem isPinnedAt_naimarkSharpDesign_of_isAvoidingAt {D : WeightedDesign m k}
    {N : NaimarkDual D r} (F : SharpFrame N) (hm : 2 ≤ m) {x : Fin m}
    (havoid : IsAvoidingAt D x) : IsPinnedAt (naimarkSharpDesign F hm) x := by
  intro S hcard hdom
  have hcardCompl : Sᶜ.card = k := card_compl_of_naimark' (N := N) hcard
  have hdomD : Dominates D Sᶜ :=
    (dominates_iff_dominates_naimarkSharpDesign_compl_finset F hm Sᶜ hcardCompl).mpr
      (by rwa [compl_compl])
  by_contra hx
  exact havoid Sᶜ hcardCompl hdomD (Finset.mem_compl.mpr hx)

/-! ## 2. The general exchange of the two absence statements -/

/-- **NO AVOIDING TIE AT THE DUAL RANK GIVES NO PINNED TIE.** At ranks `k + r = m`, the absence of
avoiding ties of rank `r` gives the absence of pinned ties of rank `k`. -/
theorem noPinnedTieAt_of_noAvoidingTieAt_dual (hr : k + r = m) (hm : 2 ≤ m)
    (havoid : NoAvoidingTieAt m r) : NoPinnedTieAt m k := by
  intro D htie x hpin
  obtain ⟨N⟩ := exists_naimarkDual D hr
  obtain ⟨F⟩ := exists_sharpFrame N hm
  exact havoid _ (isTie_naimarkSharpDesign_of_isTie F hm htie) x
    (isAvoidingAt_naimarkSharpDesign_of_isPinnedAt F hm hpin)

/-- **NO PINNED TIE AT THE DUAL RANK GIVES NO AVOIDING TIE.** -/
theorem noAvoidingTieAt_of_noPinnedTieAt_dual (hr : k + r = m) (hm : 2 ≤ m)
    (hpinned : NoPinnedTieAt m r) : NoAvoidingTieAt m k := by
  intro D htie x havoid
  obtain ⟨N⟩ := exists_naimarkDual D hr
  obtain ⟨F⟩ := exists_sharpFrame N hm
  exact hpinned _ (isTie_naimarkSharpDesign_of_isTie F hm htie) x
    (isPinnedAt_naimarkSharpDesign_of_isAvoidingAt F hm havoid)

/-- **THE CONJECTURE AT THE DUAL RANK EXCLUDES PINNED TIES.** At ranks `k + r = m`, the conjecture
at `(m, r)` excludes avoiding ties of rank `r`, so it excludes pinned ties of rank `k`. -/
theorem noPinnedTieAt_of_gtzWeighted_dual (hr : k + r = m) (hm : 2 ≤ m)
    (hgtz : GtzWeighted m r) : NoPinnedTieAt m k :=
  noPinnedTieAt_of_noAvoidingTieAt_dual hr hm (noAvoidingTieAt_of_gtzWeighted hgtz)

/-! ## 3. The cell `(6,3)`: four equivalent statements -/

private theorem two_le_six : (2 : ℕ) ≤ 6 := by norm_num

/-- **THE CONJECTURE EXCLUDES PINNED `(6,3)` TIES.** The sharp dual of a pinned `(6,3)` tie is an
avoiding `(6,3)` tie, and the conjecture excludes avoiding ties. -/
theorem noPinnedTieAt_six_three_of_gtzWeighted (hgtz : GtzWeighted 6 3) : NoPinnedTieAt 6 3 :=
  noPinnedTieAt_of_gtzWeighted_dual (by norm_num) two_le_six hgtz

/-- **THE CELL IS THE ABSENCE OF PINNED TIES.** -/
theorem gtzWeighted_six_three_iff_noPinnedTieAt : GtzWeighted 6 3 ↔ NoPinnedTieAt 6 3 :=
  ⟨noPinnedTieAt_six_three_of_gtzWeighted,
    fun h => gtzWeighted_of_forall_isTie_not_dominatorsPinnedAt (by norm_num) gtz_rank_two h⟩

/-- **THE CELL IS THE ABSENCE OF AVOIDING TIES.** -/
theorem gtzWeighted_six_three_iff_noAvoidingTieAt : GtzWeighted 6 3 ↔ NoAvoidingTieAt 6 3 :=
  ⟨noAvoidingTieAt_of_gtzWeighted, fun h =>
    gtzWeighted_six_three_iff_noPinnedTieAt.mpr
      (noPinnedTieAt_of_noAvoidingTieAt_dual (by norm_num) two_le_six h)⟩

/-- No primitive `(6,3)` tie is avoiding. -/
def NoPrimitiveAvoidingTieSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → ∀ x : Fin 6, ¬ IsAvoidingAt D x

/-- **A PRIMITIVE PINNED TIE HAS A PRIMITIVE AVOIDING SHARP DUAL.** -/
theorem exists_primitive_avoiding_of_primitive_pinned (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D) {x : Fin 6} (hpin : IsPinnedAt D x) :
    ∃ E : WeightedDesign 6 3, IsTie E ∧ IsPrimitiveDesign E ∧ IsAvoidingAt E x := by
  obtain ⟨N⟩ := exists_naimarkDual D (r := 3) (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N two_le_six
  exact ⟨naimarkSharpDesign F two_le_six,
    (isTie_naimarkSharpDesign_iff_sixThree D F two_le_six).mpr htie,
    isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie D N F two_le_six hprim htie,
    isAvoidingAt_naimarkSharpDesign_of_isPinnedAt F two_le_six hpin⟩

/-- **A PRIMITIVE AVOIDING TIE HAS A PRIMITIVE PINNED SHARP DUAL.** -/
theorem exists_primitive_pinned_of_primitive_avoiding (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D) {x : Fin 6} (havoid : IsAvoidingAt D x) :
    ∃ E : WeightedDesign 6 3, IsTie E ∧ IsPrimitiveDesign E ∧ IsPinnedAt E x := by
  obtain ⟨N⟩ := exists_naimarkDual D (r := 3) (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N two_le_six
  exact ⟨naimarkSharpDesign F two_le_six,
    (isTie_naimarkSharpDesign_iff_sixThree D F two_le_six).mpr htie,
    isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie D N F two_le_six hprim htie,
    isPinnedAt_naimarkSharpDesign_of_isAvoidingAt F two_le_six havoid⟩

/-- **THE TWO PRIMITIVE TARGETS AGREE.** -/
theorem noPrimitivePinnedTie_iff_noPrimitiveAvoidingTie :
    NoPrimitivePinnedTieSixThree ↔ NoPrimitiveAvoidingTieSixThree := by
  constructor
  · intro hpinned D htie hprim x havoid
    obtain ⟨E, htieE, hprimE, hpinE⟩ := exists_primitive_pinned_of_primitive_avoiding D htie hprim havoid
    exact hpinned E htieE hprimE x hpinE
  · intro havoiding D htie hprim x hpin
    obtain ⟨E, htieE, hprimE, havoidE⟩ := exists_primitive_avoiding_of_primitive_pinned D htie hprim hpin
    exact havoiding E htieE hprimE x havoidE

/-- **THE CELL IS THE ABSENCE OF PRIMITIVE PINNED TIES.** The pinned target of Stage J is exactly the
conjecture at `(6,3)`, not a strengthening. -/
theorem gtzWeighted_six_three_iff_noPrimitivePinnedTie :
    GtzWeighted 6 3 ↔ NoPrimitivePinnedTieSixThree :=
  ⟨fun hgtz D htie _ x => noPinnedTieAt_six_three_of_gtzWeighted hgtz D htie x,
    gtzWeighted_six_three_of_noPrimitivePinnedTie⟩

/-- **THE CELL IS THE ABSENCE OF PRIMITIVE AVOIDING TIES.** -/
theorem gtzWeighted_six_three_iff_noPrimitiveAvoidingTie :
    GtzWeighted 6 3 ↔ NoPrimitiveAvoidingTieSixThree :=
  gtzWeighted_six_three_iff_noPrimitivePinnedTie.trans noPrimitivePinnedTie_iff_noPrimitiveAvoidingTie

end Gtz
