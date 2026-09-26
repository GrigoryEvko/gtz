/-
# The pinned shape is the cell at every size

A tie is PINNED at an atom when every dominating subset holds that atom (`Gtz.IsPinnedAt`). The
module `Gtz.Reduction.PinnedAvoidingDuality` shows that the sharp Naimark dual exchanges the
pinned and the avoiding shapes between the ranks `k` and `m - k`. The landed complement duality
`Gtz.gtzWeighted_dual_iff` moves the conjecture between the same two ranks. The two facts together
give the absence of pinned ties from the conjecture at the SAME rank, at every size.

## Results

* `Gtz.noPinnedTieAt_of_gtzWeighted`: the conjecture at `(m, k)` excludes pinned ties of size `m`
  and rank `k`, for `1 ≤ k` and `k + 1 ≤ m`.
* `Gtz.gtzWeighted_iff_noPinnedTieAt`: with the conjecture one rank down, the cell `(m, k)` is
  EQUIVALENT to the absence of pinned ties.
* `Gtz.gtzWeighted_iff_noAvoidingTieAt_dual`: the same cell is the absence of avoiding ties at the
  dual rank `m - k`.
* `Gtz.gtzWeighted_seven_three_iff_noPinnedTieAt` and
  `Gtz.gtzWeighted_seven_three_iff_noAvoidingTieAt_seven_four`: the two forms at `(7,3)`. The
  `(7,4)` side comes from the landed complement duality, so no new `(7,4)` input is necessary.
* `Gtz.gtzWeighted_succ_iff_noPrimitivePinnedTieAt` and
  `Gtz.gtzWeighted_succ_iff_primitiveTieNormalFormAt_of_smaller`: the tower step of
  `Gtz.Reduction.RankThreeTower` without its pin-free premise one size down. The smaller cells
  supply that premise.

## Placement

This file imports the two Stage K modules. It must land after both of them.
-/
import Gtz.Reduction.PinnedAvoidingDuality
import Gtz.Reduction.RankThreeTower

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

variable {m k : ℕ}

/-! ## 1. The conjecture excludes the pinned shape at every size -/

/-- **THE CONJECTURE EXCLUDES PINNED TIES AT EVERY SIZE.** The complement duality moves the
conjecture to the rank `m - k`. There it excludes avoiding ties, and the sharp dual of a pinned
tie of rank `k` is an avoiding tie of rank `m - k`. -/
theorem noPinnedTieAt_of_gtzWeighted (hk : 1 ≤ k) (hkm : k + 1 ≤ m) (hgtz : GtzWeighted m k) :
    NoPinnedTieAt m k :=
  noPinnedTieAt_of_gtzWeighted_dual (r := m - k) (by omega) (by omega)
    ((gtzWeighted_dual_iff m k hk hkm).mp hgtz)

/-- **THE CELL IS THE ABSENCE OF PINNED TIES, AT EVERY SIZE.** The converse half is the pinned
first hit `Gtz.gtzWeighted_of_forall_isTie_not_dominatorsPinnedAt`. -/
theorem gtzWeighted_iff_noPinnedTieAt (hk : 2 ≤ k) (hkm : k + 1 ≤ m)
    (hlower : GtzWeightedAll (k - 1)) : GtzWeighted m k ↔ NoPinnedTieAt m k :=
  ⟨noPinnedTieAt_of_gtzWeighted (by omega) hkm,
    gtzWeighted_of_forall_isTie_not_dominatorsPinnedAt hk hlower⟩

/-- **THE CELL IS THE ABSENCE OF AVOIDING TIES AT THE DUAL RANK.** -/
theorem gtzWeighted_iff_noAvoidingTieAt_dual (hk : 2 ≤ k) (hkm : k + 1 ≤ m)
    (hlower : GtzWeightedAll (k - 1)) : GtzWeighted m k ↔ NoAvoidingTieAt m (m - k) :=
  ⟨fun hgtz => noAvoidingTieAt_of_gtzWeighted ((gtzWeighted_dual_iff m k (by omega) hkm).mp hgtz),
    fun havoid => gtzWeighted_of_forall_isTie_not_dominatorsPinnedAt hk hlower
      (noPinnedTieAt_of_noAvoidingTieAt_dual (by omega) (by omega) havoid)⟩

/-! ## 2. Rank three, and the cell `(7,3)` -/

/-- **EVERY CELL OF RANK THREE IS THE ABSENCE OF PINNED TIES**, from size four on. -/
theorem gtzWeighted_three_iff_noPinnedTieAt (hm : 4 ≤ m) : GtzWeighted m 3 ↔ NoPinnedTieAt m 3 :=
  gtzWeighted_iff_noPinnedTieAt (by norm_num) (by omega) gtz_rank_two

/-- **THE CELL `(7,3)` IS THE ABSENCE OF PINNED `(7,3)` TIES.** The `(7,4)` side of the sharp
duality is the landed complement duality. -/
theorem gtzWeighted_seven_three_iff_noPinnedTieAt : GtzWeighted 7 3 ↔ NoPinnedTieAt 7 3 :=
  gtzWeighted_three_iff_noPinnedTieAt (by norm_num)

/-- **THE CELL `(7,3)` IS THE ABSENCE OF AVOIDING `(7,4)` TIES.** -/
theorem gtzWeighted_seven_three_iff_noAvoidingTieAt_seven_four :
    GtzWeighted 7 3 ↔ NoAvoidingTieAt 7 4 :=
  gtzWeighted_iff_noAvoidingTieAt_dual (m := 7) (k := 3) (by norm_num) (by norm_num) gtz_rank_two

/-! ## 3. The tower step without the pin-free premise one size down -/

/-- **THE TOWER STEP FROM THE SMALLER CELLS ALONE.** Given the smaller cells and the conjecture one
rank down, the cell of size `m + 1` is EQUIVALENT to the primitive pinned target at that size. -/
theorem gtzWeighted_succ_iff_noPrimitivePinnedTieAt (hk : 2 ≤ k) (hkm : k + 1 ≤ m)
    (hlower : GtzWeightedAll (k - 1))
    (hsmaller : ∀ smallSize, smallSize < m + 1 → GtzWeighted smallSize k) :
    GtzWeighted (m + 1) k ↔ NoPrimitivePinnedTieAt (m + 1) k :=
  ⟨fun hgtz => noPrimitivePinnedTieAt_of_noPinnedTieAt
      (noPinnedTieAt_of_gtzWeighted (by omega) (by omega) hgtz),
    gtzWeighted_succ_of_noPrimitivePinnedTieAt hk hlower hsmaller
      (noPinnedTieAt_of_gtzWeighted (by omega) hkm (hsmaller m (by omega)))⟩

/-- **THE PRIMITIVE TIE-NORMAL FORM FROM THE SMALLER CELLS ALONE.** Given the smaller cells, the
cell of size `m + 1` is EQUIVALENT to the primitive tie-normal form at that size. -/
theorem gtzWeighted_succ_iff_primitiveTieNormalFormAt_of_smaller (hk : 1 ≤ k) (hkm : k + 1 ≤ m)
    (hsmaller : ∀ smallSize, smallSize < m + 1 → GtzWeighted smallSize k) :
    GtzWeighted (m + 1) k ↔ PrimitiveTieNormalFormAt (m + 1) k :=
  gtzWeighted_succ_iff_primitiveTieNormalFormAt hk hsmaller
    (noPinnedTieAt_of_gtzWeighted hk hkm (hsmaller m (by omega)))

end Gtz
