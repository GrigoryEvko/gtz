/-
# The rank-three tower from primitive pinned ties

A tie is PINNED at an atom `x` when every dominating `k`-subset holds `x`
(`Gtz.IsPinnedAt`). The pinned first hit of `Gtz.Reduction.PinnedParallelPair` gives the
conjecture at `(m, k)` from the absence of pinned ties of size `m`. This module removes the
parallel pairs from that hypothesis at every size, and it stacks the result into a tower.

## 1. The stress laws at every size

`Gtz.exists_posDef_of_stress_sum_ne_zero_of_smaller`: a design that carries a stress of nonzero
coordinate sum has a STRICT dominator, granted the conjecture at every smaller size. The proof
is the shipped `(6,3)` proof of `Gtz.exists_posDef_sixThree_of_stress_sum_ne_zero` with the
general stress walk `Gtz.exists_dominating_of_stress` in place of the `(6,3)` walk. So at a tie
every stress has coordinate sum zero (`Gtz.sum_eq_zero_of_stress_of_isTie_of_smaller`), and a
parallel pair of a tie has a unit ratio (`Gtz.sq_eq_one_of_parallel_of_isTie_of_smaller`).

## 2. A tie with a parallel pair has neither shape, at every size

A tie of size `m + 1` with a parallel pair merges to a tie of size `m`
(`Gtz.isTie_mergedParallelDesign`). The unit ratio lets a merged dominator lift through either
atom of the pair. So a pin upstairs gives a pin downstairs, or a direct contradiction when the pin
is in the pair (`Gtz.not_isPinnedAt_of_isTie_of_parallel_of_smaller`). The avoiding twin needs
only the smaller cell (`Gtz.not_isAvoidingAt_of_isTie_of_parallel_of_smaller`).

## 3. The tower

`Gtz.NoPrimitivePinnedTieAt m k`: no primitive tie of size `m` is pinned. At rank three the
landed `Gtz.rank_three_iff_six_three` makes the size-six cell the whole of rank three, so:
- `Gtz.gtzWeightedAll_three_of_noPrimitivePinnedTieSixThree`: the target at size six gives every
  size of rank three, and `Gtz.gtzOriginal_rank_three_of_noPrimitivePinnedTieSixThree` gives the
  1997 statement. The every-size form is a corollary.
- `Gtz.gtzWeighted_six_three_and_noPinnedTieAt_of_noPrimitivePinnedTieAt`: the size-six target also
  excludes every pinned `(6,3)` tie, primitive or not.
- `Gtz.noPrimitivePinnedTieAt_of_hingeHoldsAtSize`: the hinge implies the target at every size.
- `Gtz.gtzWeighted_succ_iff_primitiveTieNormalFormAt`: at size `m + 1`, with the smaller cells and
  no pinned tie one size down, the conjecture holds if and only if no primitive tie has a
  proximal common normal of its dominating caps.
-/
import Mathlib
import Gtz.Reduction.PinnedParallelPair

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. The stress laws at every size -/

/-- **A STRESS OF NONZERO SUM STRICTLY DOMINATES, AT EVERY SIZE.** Granted the conjecture at every
smaller size of the same rank, a design with a stress whose coordinate sum is not zero has a
`k`-subset that dominates strictly. The walk along the stress loses mass strictly, and the
general stress walk closes the shrunk design one size down. -/
theorem exists_posDef_of_stress_sum_ne_zero_of_smaller (hk : 1 ≤ k)
    (hsmaller : ∀ smallSize, smallSize < m → GtzWeighted smallSize k)
    (design : WeightedDesign m k) {stress : Fin m → ℝ} (hnonzero : stress ≠ 0)
    (hstress : (∑ c, stress c • atomMatrix (design.atom c)) = 0)
    (hsumNe : (∑ c, stress c) ≠ 0) :
    ∃ selected : Finset (Fin m), selected.card = k ∧ (subsetSum design selected - 1).PosDef := by
  classical
  have hsizePos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hzero | hpos
    · subst hzero
      exact absurd (funext fun c => Fin.elim0 c) hnonzero
    · exact hpos
  obtain ⟨oriented, horientedNonzero, horientedStress, horientedSumPos⟩ :
      ∃ oriented : Fin m → ℝ, oriented ≠ 0
        ∧ (∑ c, oriented c • atomMatrix (design.atom c)) = 0 ∧ 0 < ∑ c, oriented c := by
    rcases lt_or_gt_of_ne hsumNe with hneg | hpos
    · refine ⟨-stress, neg_ne_zero.mpr hnonzero, ?_, ?_⟩
      · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hstress, neg_zero]
      · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
        linarith
    · exact ⟨stress, hnonzero, hstress, hpos⟩
  obtain ⟨step, hstepPos, hstepped⟩ := exists_safeStep design hsizePos oriented
  set shrunk := stressWalkedDesign design oriented step hsizePos hstepped horientedStress
    with hshrunk
  have hmassPos : 0 < ∑ d, (design.weight d - step * oriented d) :=
    Finset.sum_pos (fun d _ => hstepped d) ⟨⟨0, hsizePos⟩, Finset.mem_univ _⟩
  have hmassLaw : (∑ d, (design.weight d - step * oriented d))
      = 1 - step * ∑ d, oriented d := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, design.weight_sum_one]
  have hmassLtOne : (∑ d, (design.weight d - step * oriented d)) < 1 := by
    rw [hmassLaw]
    nlinarith
  obtain ⟨selected, hcard, hdominates⟩ :=
    exists_dominating_of_stress hk hsmaller shrunk horientedNonzero
      (stress_stressWalkedDesign design oriented step hsizePos hstepped horientedStress)
  refine ⟨selected, hcard, ?_⟩
  refine posDef_sub_one_of_smul_sub_one hmassPos hmassLtOne ?_
  have hsums := subsetSum_stressWalkedDesign design oriented step hsizePos hstepped
    horientedStress selected
  rw [← hsums]
  exact hdominates

/-- **EVERY STRESS OF A TIE HAS COORDINATE SUM ZERO, AT EVERY SIZE**, granted the smaller cells. -/
theorem sum_eq_zero_of_stress_of_isTie_of_smaller (hk : 1 ≤ k)
    (hsmaller : ∀ smallSize, smallSize < m → GtzWeighted smallSize k)
    (design : WeightedDesign m k) (htie : IsTie design) {stress : Fin m → ℝ}
    (hnonzero : stress ≠ 0) (hstress : (∑ c, stress c • atomMatrix (design.atom c)) = 0) :
    (∑ c, stress c) = 0 := by
  by_contra hsumNe
  obtain ⟨selected, hcard, hposDef⟩ :=
    exists_posDef_of_stress_sum_ne_zero_of_smaller hk hsmaller design hnonzero hstress hsumNe
  exact htie.2 selected hcard hposDef

/-- **A PARALLEL PAIR OF A TIE HAS UNIT RATIO, AT EVERY SIZE**, granted the smaller cells. The pair
makes the stress `e_drop - ratio² e_kept`, whose coordinate sum `1 - ratio²` must vanish. -/
theorem sq_eq_one_of_parallel_of_isTie_of_smaller (hk : 1 ≤ k)
    (hsmaller : ∀ smallSize, smallSize < m → GtzWeighted smallSize k)
    (design : WeightedDesign m k) (htie : IsTie design) {keptLabel dropLabel : Fin m}
    {ratio : ℝ} (hdistinct : keptLabel ≠ dropLabel)
    (hparallel : design.atom dropLabel = ratio • design.atom keptLabel) :
    ratio ^ 2 = 1 := by
  classical
  set stress : Fin m → ℝ := fun c =>
    (if c = dropLabel then (1 : ℝ) else 0) - (if c = keptLabel then ratio ^ 2 else 0)
    with hstressDef
  have hnonzero : stress ≠ 0 := by
    intro hzero
    have hentry : stress dropLabel = 0 := congrFun hzero dropLabel
    rw [hstressDef] at hentry
    simp only [ite_eq_right (Ne.symm hdistinct)] at hentry
    norm_num at hentry
  have hstressParseval : (∑ c, stress c • atomMatrix (design.atom c)) = 0 := by
    have hdrop : atomMatrix (design.atom dropLabel)
        = ratio ^ 2 • atomMatrix (design.atom keptLabel) := by
      rw [hparallel, atomMatrix_smul]
    have hpointwise : ∀ c, stress c • atomMatrix (design.atom c)
        = (if c = dropLabel then (1 : ℝ) else 0) • atomMatrix (design.atom c)
          - (if c = keptLabel then ratio ^ 2 else 0) • atomMatrix (design.atom c) := by
      intro c
      rw [hstressDef, sub_smul]
    rw [Finset.sum_congr rfl fun c _ => hpointwise c, Finset.sum_sub_distrib]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true]
    rw [hdrop, one_smul, sub_self]
  have hsumZero :=
    sum_eq_zero_of_stress_of_isTie_of_smaller hk hsmaller design htie hnonzero hstressParseval
  have hsumValue : (∑ c, stress c) = 1 - ratio ^ 2 := by
    rw [hstressDef]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true]
  rw [hsumValue] at hsumZero
  linarith

/-! ## 2. A tie with a parallel pair has neither shape, at every size -/

/-- **A TIE WITH A PARALLEL PAIR IS NEVER PINNED, AT EVERY SIZE.** Granted the conjecture at every
smaller size and the absence of pinned ties one size down. The tie merges to a tie one size down,
the unit ratio lifts a merged dominator through either atom of the pair, and a pin upstairs gives
a pin downstairs. -/
theorem not_isPinnedAt_of_isTie_of_parallel_of_smaller (hk : 1 ≤ k)
    (hsmaller : ∀ smallSize, smallSize < m + 1 → GtzWeighted smallSize k)
    (hdown : NoPinnedTieAt m k) (D : WeightedDesign (m + 1) k) (htie : IsTie D)
    {keptLabel dropLabel : Fin (m + 1)} {ratio : ℝ} (hdistinct : keptLabel ≠ dropLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel) (x : Fin (m + 1)) :
    ¬ IsPinnedAt D x := by
  classical
  intro hpin
  have hsq := sq_eq_one_of_parallel_of_isTie_of_smaller hk hsmaller D htie hdistinct hparallel
  obtain ⟨keptIndex, hkeptIndex⟩ := Fin.exists_succAbove_eq hdistinct
  set merged := mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel
    with hmerged
  have htieMerged : IsTie merged := isTie_mergedParallelDesign D
    (hsmaller m (Nat.lt_succ_self m)) htie hdistinct hparallel keptIndex hkeptIndex
  by_cases hxpair : x = keptLabel ∨ x = dropLabel
  · obtain ⟨C, hcardC, hdomC⟩ := htieMerged.1
    by_cases hkeptMem : keptIndex ∈ C
    · have hother : (if x = keptLabel then dropLabel else keptLabel) = keptLabel
          ∨ (if x = keptLabel then dropLabel else keptLabel) = dropLabel := by
        split_ifs <;> simp
      have hlift := dominates_insert_of_mergedParallel_of_sq_eq_one D keptLabel dropLabel ratio
        keptIndex hkeptIndex hparallel hsq hkeptMem hdomC hother
      have hmem := hpin _ (by rw [card_insert_restImage keptLabel dropLabel keptIndex hkeptIndex
        hkeptMem hother, hcardC]) hlift
      rcases Finset.mem_insert.mp hmem with hisother | hisrest
      · split_ifs at hisother with hkept
        · exact hdistinct (hkept.symm.trans hisother)
        · rcases hxpair with hiskept | hisdrop
          · exact hkept hiskept
          · exact hdistinct (hisother.symm.trans hisdrop)
      · exact not_mem_restImage_of_pair keptLabel dropLabel keptIndex hkeptIndex C hxpair hisrest
    · have hlift := dominates_image_of_mergedParallel_of_not_mem D keptLabel dropLabel ratio
        keptIndex hkeptIndex hparallel hkeptMem hdomC
      have hmem := hpin _ (by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective,
        hcardC]) hlift
      obtain ⟨index, hindexMem, hindexEq⟩ := Finset.mem_image.mp hmem
      rcases hxpair with hiskept | hisdrop
      · rw [hiskept, ← hkeptIndex] at hindexEq
        exact hkeptMem ((Fin.succAbove_right_injective hindexEq) ▸ hindexMem)
      · exact (Fin.succAbove_ne dropLabel index) (hindexEq.trans hisdrop)
  · push Not at hxpair
    obtain ⟨xIndex, hxIndex⟩ := Fin.exists_succAbove_eq hxpair.2
    apply hdown merged htieMerged xIndex
    intro C hcardC hdomC
    by_cases hkeptMem : keptIndex ∈ C
    · have hlift := dominates_insert_of_mergedParallel_of_sq_eq_one D keptLabel dropLabel ratio
        keptIndex hkeptIndex hparallel hsq hkeptMem hdomC (Or.inl rfl)
      have hmem := hpin _ (by rw [card_insert_restImage keptLabel dropLabel keptIndex hkeptIndex
        hkeptMem (Or.inl rfl), hcardC]) hlift
      rcases Finset.mem_insert.mp hmem with hiskept | hisrest
      · exact absurd hiskept hxpair.1
      · obtain ⟨index, hindexMem, hindexEq⟩ := Finset.mem_image.mp hisrest
        have hsame : index = xIndex :=
          Fin.succAbove_right_injective (hindexEq.trans hxIndex.symm)
        exact hsame ▸ Finset.mem_of_mem_erase hindexMem
    · have hlift := dominates_image_of_mergedParallel_of_not_mem D keptLabel dropLabel ratio
        keptIndex hkeptIndex hparallel hkeptMem hdomC
      have hmem := hpin _ (by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective,
        hcardC]) hlift
      obtain ⟨index, hindexMem, hindexEq⟩ := Finset.mem_image.mp hmem
      have hsame : index = xIndex :=
        Fin.succAbove_right_injective (hindexEq.trans hxIndex.symm)
      exact hsame ▸ hindexMem

/-- **A TIE WITH A PARALLEL PAIR IS NEVER AVOIDING, AT EVERY SIZE.** Granted the conjecture at
every smaller size. The merged tie one size down has a dominator through every atom (the kernel
covering law), and the unit ratio lifts it through the avoided atom. -/
theorem not_isAvoidingAt_of_isTie_of_parallel_of_smaller (hk : 1 ≤ k)
    (hsmaller : ∀ smallSize, smallSize < m + 1 → GtzWeighted smallSize k)
    (D : WeightedDesign (m + 1) k) (htie : IsTie D)
    {keptLabel dropLabel : Fin (m + 1)} {ratio : ℝ} (hdistinct : keptLabel ≠ dropLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel) (x : Fin (m + 1)) :
    ¬ IsAvoidingAt D x := by
  classical
  intro havoid
  have hsq := sq_eq_one_of_parallel_of_isTie_of_smaller hk hsmaller D htie hdistinct hparallel
  obtain ⟨keptIndex, hkeptIndex⟩ := Fin.exists_succAbove_eq hdistinct
  set merged := mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel
    with hmerged
  have hdownCell : GtzWeighted m k := hsmaller m (Nat.lt_succ_self m)
  have htieMerged : IsTie merged := isTie_mergedParallelDesign D hdownCell htie hdistinct
    hparallel keptIndex hkeptIndex
  have hcover := exists_dominating_mem_of_gtzWeighted hdownCell merged htieMerged
  by_cases hxpair : x = keptLabel ∨ x = dropLabel
  · obtain ⟨C, hcardC, hkeptMem, hdomC⟩ := hcover keptIndex
    have hlift := dominates_insert_of_mergedParallel_of_sq_eq_one D keptLabel dropLabel ratio
      keptIndex hkeptIndex hparallel hsq hkeptMem hdomC hxpair
    exact havoid _ (by rw [card_insert_restImage keptLabel dropLabel keptIndex hkeptIndex
      hkeptMem hxpair, hcardC]) hlift (Finset.mem_insert_self _ _)
  · push Not at hxpair
    obtain ⟨xIndex, hxIndex⟩ := Fin.exists_succAbove_eq hxpair.2
    have hxIndexNe : xIndex ≠ keptIndex := by
      intro hsame
      exact hxpair.1 (by rw [← hxIndex, hsame, hkeptIndex])
    obtain ⟨C, hcardC, hxMem, hdomC⟩ := hcover xIndex
    by_cases hkeptMem : keptIndex ∈ C
    · have hlift := dominates_insert_of_mergedParallel_of_sq_eq_one D keptLabel dropLabel ratio
        keptIndex hkeptIndex hparallel hsq hkeptMem hdomC (Or.inl rfl)
      refine havoid _ (by rw [card_insert_restImage keptLabel dropLabel keptIndex hkeptIndex
        hkeptMem (Or.inl rfl), hcardC]) hlift ?_
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨xIndex, ?_, hxIndex⟩)
      exact Finset.mem_erase.mpr ⟨hxIndexNe, hxMem⟩
    · have hlift := dominates_image_of_mergedParallel_of_not_mem D keptLabel dropLabel ratio
        keptIndex hkeptIndex hparallel hkeptMem hdomC
      exact havoid _ (by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective,
        hcardC]) hlift (Finset.mem_image.mpr ⟨xIndex, hxMem, hxIndex⟩)

/-! ## 3. The primitive target and the step -/

/-- **THE PRIMITIVE PIN-FREE TARGET AT SIZE `m`.** No primitive tie of size `m` and rank `k` is
pinned. At `(6,3)` it is `Gtz.NoPrimitivePinnedTieSixThree`. -/
def NoPrimitivePinnedTieAt (m k : ℕ) : Prop :=
  ∀ D : WeightedDesign m k, IsTie D → IsPrimitiveDesign D → ∀ x : Fin m, ¬ IsPinnedAt D x

/-- The size-six target is the landed `(6,3)` target. -/
theorem noPrimitivePinnedTieAt_six_three_iff :
    NoPrimitivePinnedTieAt 6 3 ↔ NoPrimitivePinnedTieSixThree :=
  Iff.rfl

/-- The absence of all pinned ties contains the primitive target. -/
theorem noPrimitivePinnedTieAt_of_noPinnedTieAt (hno : NoPinnedTieAt m k) :
    NoPrimitivePinnedTieAt m k :=
  fun D htie _ x => hno D htie x

/-- **THE STEP.** At size `m + 1`, granted the smaller cells and no pinned tie one size down, the
primitive target gives the absence of every pinned tie: a pinned tie is primitive or has a
parallel pair, and the second kind does not exist. -/
theorem noPinnedTieAt_succ_of_noPrimitivePinnedTieAt (hk : 1 ≤ k)
    (hsmaller : ∀ smallSize, smallSize < m + 1 → GtzWeighted smallSize k)
    (hdown : NoPinnedTieAt m k) (hprimitive : NoPrimitivePinnedTieAt (m + 1) k) :
    NoPinnedTieAt (m + 1) k := by
  intro D htie x hpin
  by_cases hprim : IsPrimitiveDesign D
  · exact hprimitive D htie hprim x hpin
  · obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ :=
      exists_parallel_of_not_isPrimitiveDesign hprim
    exact not_isPinnedAt_of_isTie_of_parallel_of_smaller hk hsmaller hdown D htie hdistinct
      hparallel x hpin

/-- **THE STEP AS AN EQUIVALENCE.** Granted the smaller cells and no pinned tie one size down, the
absence of pinned ties at size `m + 1` is the primitive target at size `m + 1`. -/
theorem noPinnedTieAt_succ_iff_noPrimitivePinnedTieAt (hk : 1 ≤ k)
    (hsmaller : ∀ smallSize, smallSize < m + 1 → GtzWeighted smallSize k)
    (hdown : NoPinnedTieAt m k) :
    NoPinnedTieAt (m + 1) k ↔ NoPrimitivePinnedTieAt (m + 1) k :=
  ⟨noPrimitivePinnedTieAt_of_noPinnedTieAt,
    noPinnedTieAt_succ_of_noPrimitivePinnedTieAt hk hsmaller hdown⟩

/-- **THE CELL STEP.** At rank `k ≥ 2`, with rank `k - 1` known, the smaller cells, and no pinned tie
one size down, the primitive target at size `m + 1` gives the cell at size `m + 1`. -/
theorem gtzWeighted_succ_of_noPrimitivePinnedTieAt (hk : 2 ≤ k)
    (hlower : GtzWeightedAll (k - 1))
    (hsmaller : ∀ smallSize, smallSize < m + 1 → GtzWeighted smallSize k)
    (hdown : NoPinnedTieAt m k) (hprimitive : NoPrimitivePinnedTieAt (m + 1) k) :
    GtzWeighted (m + 1) k :=
  gtzWeighted_of_forall_isTie_not_dominatorsPinnedAt hk hlower
    (noPinnedTieAt_succ_of_noPrimitivePinnedTieAt (by omega) hsmaller hdown hprimitive)

/-! ## 4. The tower at rank three

The landed `Gtz.rank_three_iff_six_three` says that every size of rank three follows from the
cell `(6,3)` alone, because `(6,3)` is the Veronese top at rank three. So the primitive target at
size six is the whole content: the tower needs no size-seven input. -/

/-- **NO TIE OF SIZE FIVE AND RANK THREE IS PINNED** (the landed
`Gtz.not_dominatorsPinnedAt_of_isTie_fiveThree`, in the `NoPinnedTieAt` form). -/
theorem noPinnedTieAt_five_three : NoPinnedTieAt 5 3 :=
  fun D htie x => not_dominatorsPinnedAt_of_isTie_fiveThree D htie x

/-- Every cell of rank three up to size five, as a smaller-cell family. -/
private theorem gtzWeighted_three_of_le_five {smallSize : ℕ} (hsize : smallSize ≤ 5) :
    GtzWeighted smallSize 3 :=
  gtzWeighted_of_le_five smallSize 3 (by norm_num) hsize

/-- **THE `(6,3)` STEP WITH ITS PIN-FREE COROLLARY.** The primitive target at size six gives the
cell `(6,3)` and the absence of EVERY pinned `(6,3)` tie. -/
theorem gtzWeighted_six_three_and_noPinnedTieAt_of_noPrimitivePinnedTieAt
    (hsix : NoPrimitivePinnedTieAt 6 3) : GtzWeighted 6 3 ∧ NoPinnedTieAt 6 3 := by
  have hsmaller : ∀ smallSize, smallSize < 5 + 1 → GtzWeighted smallSize 3 :=
    fun smallSize hlt => gtzWeighted_three_of_le_five (by omega)
  exact ⟨gtzWeighted_succ_of_noPrimitivePinnedTieAt (m := 5) (by norm_num) gtz_rank_two
      hsmaller noPinnedTieAt_five_three hsix,
    noPinnedTieAt_succ_of_noPrimitivePinnedTieAt (m := 5) (by norm_num) hsmaller
      noPinnedTieAt_five_three hsix⟩

/-- **EVERY SIZE OF RANK THREE FROM THE PRIMITIVE TARGET AT SIZE SIX.** The target gives the cell
`(6,3)` (`Gtz.gtzWeighted_six_three_of_noPrimitivePinnedTie`), and the landed
`Gtz.gtzWeightedAll_three_of_six_three` lifts the cell to every size. -/
theorem gtzWeightedAll_three_of_noPrimitivePinnedTieSixThree
    (hsix : NoPrimitivePinnedTieSixThree) : GtzWeightedAll 3 :=
  gtzWeightedAll_three_of_six_three (gtzWeighted_six_three_of_noPrimitivePinnedTie hsix)

/-- **THE 1997 STATEMENT AT RANK THREE FROM THE PRIMITIVE TARGET AT SIZE SIX.** -/
theorem gtzOriginal_rank_three_of_noPrimitivePinnedTieSixThree
    (hsix : NoPrimitivePinnedTieSixThree) : ∀ n, 0 < n → GtzOriginal n 3 :=
  original_of_weighted 3 (gtzWeightedAll_three_of_noPrimitivePinnedTieSixThree hsix)

/-- **THE EVERY-SIZE FORM.** The target at every size from six on gives every size of rank three,
through its size-six instance. -/
theorem gtzWeightedAll_three_of_forall_noPrimitivePinnedTieAt
    (hprimitive : ∀ size, 6 ≤ size → NoPrimitivePinnedTieAt size 3) : GtzWeightedAll 3 :=
  gtzWeightedAll_three_of_noPrimitivePinnedTieSixThree (hprimitive 6 le_rfl)

/-- **UNDER THE TARGET AT EVERY SIZE, NO TIE OF RANK THREE IS PINNED FROM SIZE FIVE ON.** The
conjecture holds at every size, so the step runs at every size above five. -/
theorem noPinnedTieAt_three_of_forall_noPrimitivePinnedTieAt
    (hprimitive : ∀ size, 6 ≤ size → NoPrimitivePinnedTieAt size 3) :
    ∀ size, 5 ≤ size → NoPinnedTieAt size 3 := by
  have hall := gtzWeightedAll_three_of_forall_noPrimitivePinnedTieAt hprimitive
  intro size hsize
  induction size, hsize using Nat.le_induction with
  | base => exact noPinnedTieAt_five_three
  | succ size hsize ih =>
      exact noPinnedTieAt_succ_of_noPrimitivePinnedTieAt (by norm_num)
        (fun smallSize _ => hall smallSize) ih (hprimitive (size + 1) (by omega))

/-! ## 5. The link to the hinge -/

/-- **THE HINGE IMPLIES THE PRIMITIVE TARGET, AT EVERY SIZE AND RANK.** Under the hinge every tie
has a parallel pair, so no tie is primitive. -/
theorem noPrimitivePinnedTieAt_of_hingeHoldsAtSize (hhinge : HingeHoldsAtSize m k) :
    NoPrimitivePinnedTieAt m k := by
  intro D htie hprim x
  obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ := hhinge D htie
  exact absurd hparallel (hprim keptLabel dropLabel ratio hdistinct)

/-! ## 6. The primitive tie-normal form at every size -/

/-- **THE PRIMITIVE TIE-NORMAL FORM AT SIZE `m`.** No primitive tie of size `m` has a proximal
common normal of its dominating caps. At `(6,3)` it is `Gtz.PrimitiveTieNormalFormSixThree`. -/
def PrimitiveTieNormalFormAt (m k : ℕ) : Prop :=
  ∀ D : WeightedDesign m k, IsTie D → IsPrimitiveDesign D → ¬ HasProximalCommonNormal D

/-- The size-six form is the landed `(6,3)` form. -/
theorem primitiveTieNormalFormAt_six_three_iff :
    PrimitiveTieNormalFormAt 6 3 ↔ PrimitiveTieNormalFormSixThree :=
  Iff.rfl

/-- **THE TIE-NORMAL FORM NEEDS ONLY PRIMITIVE TIES, AT EVERY SIZE.** At size `m + 1`, granted the
smaller cells and no pinned tie one size down, the conjecture holds if and only if no primitive tie
has a proximal common normal. The tie that a failure produces has a proximal normal of its
covered set, so its dominators are pinned or avoiding, so it has no parallel pair. -/
theorem gtzWeighted_succ_iff_primitiveTieNormalFormAt (hk : 1 ≤ k)
    (hsmaller : ∀ smallSize, smallSize < m + 1 → GtzWeighted smallSize k)
    (hdown : NoPinnedTieAt m k) :
    GtzWeighted (m + 1) k ↔ PrimitiveTieNormalFormAt (m + 1) k := by
  constructor
  · intro hgtz D _ _
    exact not_hasProximalCommonNormal_of_gtzWeighted hgtz D
  · intro hnormal
    by_contra hfail
    obtain ⟨D, htie, hcovered⟩ := exists_isTie_hasProximalCoveredNormal_of_not_gtzWeighted hfail
    by_cases hprim : IsPrimitiveDesign D
    · exact hnormal D htie hprim (hasProximalCommonNormal_of_hasProximalCoveredNormal hcovered)
    · obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ :=
        exists_parallel_of_not_isPrimitiveDesign hprim
      obtain ⟨direction, hne, hsum, hall⟩ := hcovered
      have hshape := pinned_or_avoiding_of_upper direction
        (exists_ne_of_ne_zero_of_sum_eq_zero direction hne hsum)
        (fun C => C.card = k ∧ Dominates D C) (fun C hC => hC.1)
        (fun C hC c hc y hy => le_of_mem_of_not_mem_of_proximal D C hC.2 direction
          (fun newWeight hpos hsumOne hdom => hall newWeight hpos hsumOne ⟨C, hC.1, hdom⟩)
          c hc y hy)
      rcases hshape with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact not_isPinnedAt_of_isTie_of_parallel_of_smaller hk hsmaller hdown D htie hdistinct
          hparallel x (fun C hcard hdom => hx C ⟨hcard, hdom⟩)
      · exact not_isAvoidingAt_of_isTie_of_parallel_of_smaller hk hsmaller D htie hdistinct
          hparallel x (fun C hcard hdom => hx C ⟨hcard, hdom⟩)

end Gtz
