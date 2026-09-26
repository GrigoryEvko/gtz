/-
# A failure of the conjecture gives a pinned tie, and a pinned tie is primitive

A tie is PINNED at an atom `x` when every dominating `k`-subset contains `x`, and AVOIDING at
`x` when every dominating `k`-subset misses `x`.

## The pinned first hit

`Gtz.exists_reweight_isTie_isPinnedAt_of_not_hasDominatingSubset`: at rank `k ≥ 2`, with the
conjecture one rank down, a design with no dominating `k`-subset has a reweighting at the same
chart that is a tie pinned at a long atom. The theorem names the new weights, and
`Gtz.exists_isTie_dominatorsPinnedAt_of_not_hasDominatingSubset` is its short form. The weight of
the long atom moves onto one other
atom. A subset that misses the long atom only loses reading along this move. The polar cover of
the long atom (`Gtz.exists_polarCover_margin`) and the polar Schur producer
(`Gtz.posDef_insert_of_polarCover`) give a strict dominator near the end of the move. The first
covered point is the tie. So `Gtz.gtzWeighted_of_forall_isTie_not_dominatorsPinnedAt`: the
conjecture at `(m, k)` follows from the absence of pinned ties of size `m`. The avoiding shape
of `Gtz.exists_isTie_pinned_or_avoiding_of_not_gtzWeighted` is not necessary.

## A tie with a parallel pair has neither shape

1. A corank-one tie is total (`Gtz.corankOne_isTie_dominates`), so no `(4,3)` tie is pinned.
2. A primitive `(5,3)` tie is never pinned. Take a dominating triple `{x, u, v}` through the
   pin `x`. Its bracket is nonzero, so the normal `a_u ⨯₃ a_v` is nonzero. A triple that misses
   `x` has a zero bracket, because the landed support law makes a triple with a nonzero bracket
   dominate. So every atom other than `x` is orthogonal to the normal, and the pole lemma
   `Gtz.not_isTie_of_solePole` says that the design is not a tie.
3. A `(5,3)` tie with a parallel pair merges to a `(4,3)` tie, which is total. The lift of the
   merged triple that misses the pin dominates upstairs and misses the pin.
4. A `(5,3)` tie is never avoiding, by the kernel covering law and `GtzWeighted 5 3`.
5. A `(6,3)` tie with a parallel pair has a unit ratio
   (`Gtz.sq_eq_one_of_parallel_of_isTie_sixThree`), so the two lifts of a merged dominator
   dominate. It merges to a `(5,3)` tie. A pin or an avoided atom upstairs gives one downstairs,
   or a direct contradiction when the atom is in the pair.

## The consequences at `(6,3)`

`Gtz.gtzWeighted_six_three_of_noPrimitivePinnedTie`: the weighted conjecture at `(6,3)` follows
from `Gtz.NoPrimitivePinnedTieSixThree`, the absence of PRIMITIVE pinned ties. The hinge implies
that absence (`Gtz.noPrimitivePinnedTie_of_hinge`).
`Gtz.gtzWeighted_six_three_iff_primitiveTieNormalForm`: the conjecture holds if and only if no
primitive tie has a proximal common normal of its dominating caps.
-/
import Mathlib
import Gtz.Reduction.TieNormalForm
import Gtz.Reduction.SplitTransfer
import Gtz.Wave.BandTieTower
import Gtz.Ties.TotalTieCorankOne
import Gtz.Ties.RankTwoTieStructure
import Gtz.Design.NearPencilTransport
import Gtz.Quantitative.HingeStressNarrowing
import Gtz.Reduction.Reductions
import Gtz.Reduction.PolarCoverDescent
import Gtz.Reduction.CoplanarTieReduction

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. The two shapes

The pinned shape `Gtz.IsPinnedAt` and the avoiding shape `Gtz.IsAvoidingAt` come from
`Gtz.Reduction.CoplanarTieReduction`. -/

/-! ## 2. The lift of a merged dominator, with its subset -/

/-- **THE LIFT OFF THE MERGED ATOM.** A dominator of the merged design that misses the merged
atom lifts literally: the image under `succAbove` has the same atom sum. -/
theorem dominates_image_of_mergedParallel_of_not_mem (D : WeightedDesign (m + 1) k)
    (keptLabel dropLabel : Fin (m + 1)) (ratio : ℝ) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel)
    {mergedSubset : Finset (Fin m)} (hkeptMem : keptIndex ∉ mergedSubset)
    (hdominates : Dominates
      (mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel)
      mergedSubset) :
    Dominates D (mergedSubset.image dropLabel.succAbove) := by
  classical
  have hembedInjective : Function.Injective dropLabel.succAbove := Fin.succAbove_right_injective
  have hsumEq : subsetSum D (mergedSubset.image dropLabel.succAbove)
      = subsetSum (mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex
          hparallel) mergedSubset := by
    rw [subsetSum, subsetSum, Finset.sum_image
      (fun left _ right _ hcast => hembedInjective hcast)]
    refine Finset.sum_congr rfl fun index hindex => ?_
    rw [mergedParallelDesign_atom_of_ne D keptLabel dropLabel ratio hkeptIndex hparallel
      (fun hiskept => hkeptMem (hiskept ▸ hindex))]
  show (subsetSum D (mergedSubset.image dropLabel.succAbove) - 1).PosSemidef
  rw [hsumEq]
  exact hdominates

/-- The rest image of a subset that holds the merged atom misses both atoms of the pair. -/
theorem not_mem_restImage_of_pair (keptLabel dropLabel : Fin (m + 1)) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel) (mergedSubset : Finset (Fin m))
    {label : Fin (m + 1)} (hlabel : label = keptLabel ∨ label = dropLabel) :
    label ∉ (mergedSubset.erase keptIndex).image dropLabel.succAbove := by
  classical
  rw [Finset.mem_image]
  rintro ⟨index, hindexMem, hindexEq⟩
  rcases hlabel with hiskept | hisdrop
  · rw [hiskept, ← hkeptIndex] at hindexEq
    exact (Finset.mem_erase.mp hindexMem).1 (Fin.succAbove_right_injective hindexEq)
  · exact (Fin.succAbove_ne dropLabel index) (hindexEq.trans hisdrop)

/-- The lift through the merged atom has the size of the merged subset. -/
theorem card_insert_restImage (keptLabel dropLabel : Fin (m + 1)) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel) {mergedSubset : Finset (Fin m)}
    (hkeptMem : keptIndex ∈ mergedSubset) {label : Fin (m + 1)}
    (hlabel : label = keptLabel ∨ label = dropLabel) :
    (insert label ((mergedSubset.erase keptIndex).image dropLabel.succAbove)).card
      = mergedSubset.card := by
  classical
  have hcardPos : 0 < mergedSubset.card := Finset.card_pos.mpr ⟨keptIndex, hkeptMem⟩
  rw [Finset.card_insert_of_notMem
      (not_mem_restImage_of_pair keptLabel dropLabel keptIndex hkeptIndex mergedSubset hlabel),
    Finset.card_image_of_injective _ Fin.succAbove_right_injective,
    Finset.card_erase_of_mem hkeptMem]
  omega

/-- **THE LIFT THROUGH THE MERGED ATOM.** A dominator of the merged design that holds the
merged atom lifts to a dominator upstairs through the longer atom of the pair. -/
theorem exists_longer_dominates_insert_of_mergedParallel (D : WeightedDesign (m + 1) k)
    (keptLabel dropLabel : Fin (m + 1)) (ratio : ℝ) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel)
    {mergedSubset : Finset (Fin m)} (hkeptMem : keptIndex ∈ mergedSubset)
    (hdominates : Dominates
      (mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel)
      mergedSubset) :
    ∃ longerLabel : Fin (m + 1), (longerLabel = keptLabel ∨ longerLabel = dropLabel) ∧
      Dominates D
        (insert longerLabel ((mergedSubset.erase keptIndex).image dropLabel.succAbove)) := by
  classical
  set mergedDesign :=
    mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel
    with hmergedDesign
  have hembedInjective : Function.Injective dropLabel.succAbove := Fin.succAbove_right_injective
  obtain ⟨longerLabel, hlongerCase, hlongerPsd⟩ :=
    exists_longerParallelLabel D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel
  set restImage := (mergedSubset.erase keptIndex).image dropLabel.succAbove with hrestImage
  have hlongerNotMem : longerLabel ∉ restImage :=
    not_mem_restImage_of_pair keptLabel dropLabel keptIndex hkeptIndex mergedSubset hlongerCase
  refine ⟨longerLabel, hlongerCase, ?_⟩
  have hrestSum : ∑ c ∈ restImage, atomMatrix (D.atom c)
      = ∑ index ∈ mergedSubset.erase keptIndex, atomMatrix (mergedDesign.atom index) := by
    rw [hrestImage, Finset.sum_image (fun left _ right _ hcast => hembedInjective hcast)]
    refine Finset.sum_congr rfl fun index hindex => ?_
    rw [hmergedDesign, mergedParallelDesign_atom_of_ne D keptLabel dropLabel ratio
      hkeptIndex hparallel (Finset.mem_erase.mp hindex).1]
  have hupperSum : subsetSum D (insert longerLabel restImage)
      = subsetSum mergedDesign mergedSubset
        + (atomMatrix (D.atom longerLabel) - atomMatrix (mergedDesign.atom keptIndex)) := by
    rw [subsetSum, subsetSum, Finset.sum_insert hlongerNotMem, hrestSum,
      ← Finset.sum_erase_add mergedSubset
        (fun index => atomMatrix (mergedDesign.atom index)) hkeptMem]
    abel
  show (subsetSum D (insert longerLabel restImage) - 1).PosSemidef
  rw [hupperSum, show subsetSum mergedDesign mergedSubset
      + (atomMatrix (D.atom longerLabel) - atomMatrix (mergedDesign.atom keptIndex)) - 1
    = (subsetSum mergedDesign mergedSubset - 1)
      + (atomMatrix (D.atom longerLabel) - atomMatrix (mergedDesign.atom keptIndex)) from by abel]
  exact Matrix.PosSemidef.add hdominates hlongerPsd

/-- **BOTH LIFTS AT A UNIT RATIO.** When the pair has a unit ratio, the merged atom IS the kept
atom and the dropped atom has the same dyad, so a dominator through the merged atom lifts
through EITHER atom of the pair with the same atom sum. -/
theorem dominates_insert_of_mergedParallel_of_sq_eq_one (D : WeightedDesign (m + 1) k)
    (keptLabel dropLabel : Fin (m + 1)) (ratio : ℝ) (keptIndex : Fin m)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel) (hsq : ratio ^ 2 = 1)
    {mergedSubset : Finset (Fin m)} (hkeptMem : keptIndex ∈ mergedSubset)
    (hdominates : Dominates
      (mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel)
      mergedSubset)
    {label : Fin (m + 1)} (hlabel : label = keptLabel ∨ label = dropLabel) :
    Dominates D (insert label ((mergedSubset.erase keptIndex).image dropLabel.succAbove)) := by
  classical
  set mergedDesign :=
    mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel
    with hmergedDesign
  have hembedInjective : Function.Injective dropLabel.succAbove := Fin.succAbove_right_injective
  set restImage := (mergedSubset.erase keptIndex).image dropLabel.succAbove with hrestImage
  have hlabelNotMem : label ∉ restImage :=
    not_mem_restImage_of_pair keptLabel dropLabel keptIndex hkeptIndex mergedSubset hlabel
  have hweightSumPos : 0 < D.weight keptLabel + D.weight dropLabel := by
    linarith [D.weight_pos keptLabel, D.weight_pos dropLabel]
  have hscaleOne : mergeScaleSq (D.weight keptLabel) (D.weight dropLabel) ratio = 1 := by
    rw [mergeScaleSq, hsq, mul_one, div_self hweightSumPos.ne']
  have hmergedAtom : mergedDesign.atom keptIndex = D.atom keptLabel := by
    rw [hmergedDesign, mergedParallelDesign_atom_kept, hscaleOne, Real.sqrt_one, one_smul]
  have hlabelDyad : atomMatrix (D.atom label) = atomMatrix (mergedDesign.atom keptIndex) := by
    rw [hmergedAtom]
    rcases hlabel with hiskept | hisdrop
    · rw [hiskept]
    · rw [hisdrop, hparallel, atomMatrix_smul, hsq, one_smul]
  have hrestSum : ∑ c ∈ restImage, atomMatrix (D.atom c)
      = ∑ index ∈ mergedSubset.erase keptIndex, atomMatrix (mergedDesign.atom index) := by
    rw [hrestImage, Finset.sum_image (fun left _ right _ hcast => hembedInjective hcast)]
    refine Finset.sum_congr rfl fun index hindex => ?_
    rw [hmergedDesign, mergedParallelDesign_atom_of_ne D keptLabel dropLabel ratio
      hkeptIndex hparallel (Finset.mem_erase.mp hindex).1]
  have hsumEq : subsetSum D (insert label restImage) = subsetSum mergedDesign mergedSubset := by
    rw [subsetSum, subsetSum, Finset.sum_insert hlabelNotMem, hrestSum, hlabelDyad,
      ← Finset.sum_erase_add mergedSubset
        (fun index => atomMatrix (mergedDesign.atom index)) hkeptMem]
    abel
  show (subsetSum D (insert label restImage) - 1).PosSemidef
  rw [hsumEq]
  exact hdominates

/-! ## 3. No tie of size five is pinned -/

/-- The bracket is the scalar triple product. -/
theorem tripleBracket_eq_dotProduct_cross (leftVec midVec rightVec : Fin 3 → ℝ) :
    tripleBracket leftVec midVec rightVec = leftVec ⬝ᵥ (midVec ⨯₃ rightVec) := by
  rw [triple_product_eq_det]
  rfl

/-- **A PRIMITIVE `(5,3)` TIE IS NEVER PINNED.** The normal of the two other atoms of a
dominating triple through the pin is orthogonal to every atom except the pin, by the support
law, and the pole lemma forbids that at a tie. -/
theorem not_dominatorsPinnedAt_of_isTie_fiveThree_of_isPrimitive (D : WeightedDesign 5 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D) (x : Fin 5) : ¬ IsPinnedAt D x := by
  classical
  intro hpin
  obtain ⟨T, hcard, hdom⟩ := htie.1
  have hx : x ∈ T := hpin T hcard hdom
  have hcardErase : (T.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hcard]
  obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hcardErase
  have hu : u ∈ T.erase x := by rw [hpair]; simp
  have hv : v ∈ T.erase x := by rw [hpair]; simp
  have hux : u ≠ x := (Finset.mem_erase.mp hu).1
  have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
  have hT : T = {x, u, v} := by rw [← Finset.insert_erase hx, hpair]
  set normalVec : Fin 3 → ℝ := D.atom u ⨯₃ D.atom v with hnormal
  have hnormalNe : normalVec ≠ 0 := by
    intro hzero
    have hbracket : atomBracket D x u v = 0 := by
      rw [atomBracket, tripleBracket_eq_dotProduct_cross]
      change D.atom x ⬝ᵥ normalVec = 0
      rw [hzero, dotProduct_zero]
    have hnot := not_dominates_of_commonOrthogonal D _
      (hasCommonOrthogonal_of_atomBracket_eq_zero D x u v hbracket)
    rw [hT] at hdom
    exact hnot hdom
  have hplanar : ∀ label, label ≠ x → D.atom label ⬝ᵥ normalVec = 0 := by
    intro y hyx
    by_cases hyu : y = u
    · rw [hyu, hnormal]; exact dot_self_cross _ _
    by_cases hyv : y = v
    · rw [hyv, hnormal]; exact dot_cross_self _ _
    have hbracketZero : tripleBracket (D.atom u) (D.atom v) (D.atom y) = 0 := by
      by_contra hbr
      have hdomUVY := supportLawFiveThree_holds D htie hprim u v y huv (Ne.symm hyu)
        (Ne.symm hyv) hbr
      have hcardUVY : ({u, v, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_eq_three]
        exact ⟨u, v, y, huv, Ne.symm hyu, Ne.symm hyv, rfl⟩
      have hmem := hpin _ hcardUVY hdomUVY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact hux h.symm
      · exact hvx h.symm
      · exact hyx h.symm
    rw [tripleBracket_eq_dotProduct_cross] at hbracketZero
    rw [hnormal, triple_product_permutation]
    exact hbracketZero
  exact not_isTie_of_solePole (by norm_num) D x hnormalNe hplanar htie

/-- A design that is not primitive has a parallel pair. -/
theorem exists_parallel_of_not_isPrimitiveDesign {size rank : ℕ} {D : WeightedDesign size rank}
    (hprim : ¬ IsPrimitiveDesign D) :
    ∃ (keptLabel dropLabel : Fin size) (ratio : ℝ),
      keptLabel ≠ dropLabel ∧ D.atom dropLabel = ratio • D.atom keptLabel := by
  unfold IsPrimitiveDesign at hprim
  push Not at hprim
  exact hprim

/-- **NO `(5,3)` TIE IS PINNED.** The primitive case is the support law with the pole lemma. A
parallel pair merges to a `(4,3)` tie, which is total, and the lift of the triple that misses
the pin dominates upstairs and misses it too. -/
theorem not_dominatorsPinnedAt_of_isTie_fiveThree (D : WeightedDesign 5 3) (htie : IsTie D)
    (x : Fin 5) : ¬ IsPinnedAt D x := by
  classical
  by_cases hprim : IsPrimitiveDesign D
  · exact not_dominatorsPinnedAt_of_isTie_fiveThree_of_isPrimitive D htie hprim x
  intro hpin
  obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ :=
    exists_parallel_of_not_isPrimitiveDesign hprim
  obtain ⟨keptIndex, hkeptIndex⟩ := Fin.exists_succAbove_eq hdistinct
  have htieMerged := isTie_mergedParallelDesign D
    (gtzWeighted_of_le_five 4 3 (by norm_num) (by norm_num)) htie hdistinct hparallel
    keptIndex hkeptIndex
  have htotal : ∀ C : Finset (Fin 4), C.card = 3 →
      Dominates (mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex
        hparallel) C :=
    fun C hC => corankOne_isTie_dominates (k := 3) (by norm_num) _ htieMerged hC
  by_cases hxpair : x = keptLabel ∨ x = dropLabel
  · -- the merged triple that misses the merged atom lifts and misses the whole pair
    have hcardC : (Finset.univ.erase keptIndex : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hlift := dominates_image_of_mergedParallel_of_not_mem D keptLabel dropLabel ratio
      keptIndex hkeptIndex hparallel (Finset.notMem_erase keptIndex Finset.univ)
      (htotal _ hcardC)
    have hmem := hpin _ (by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective,
      hcardC]) hlift
    obtain ⟨index, hindexMem, hindexEq⟩ := Finset.mem_image.mp hmem
    rcases hxpair with hiskept | hisdrop
    · rw [hiskept, ← hkeptIndex] at hindexEq
      exact (Finset.mem_erase.mp hindexMem).1 (Fin.succAbove_right_injective hindexEq)
    · exact (Fin.succAbove_ne dropLabel index) (hindexEq.trans hisdrop)
  · push Not at hxpair
    obtain ⟨xIndex, hxIndex⟩ := Fin.exists_succAbove_eq hxpair.2
    have hxIndexNe : xIndex ≠ keptIndex := by
      intro hsame
      exact hxpair.1 (by rw [← hxIndex, hsame, hkeptIndex])
    have hcardC : (Finset.univ.erase xIndex : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hkeptMem : keptIndex ∈ (Finset.univ.erase xIndex : Finset (Fin 4)) :=
      Finset.mem_erase.mpr ⟨Ne.symm hxIndexNe, Finset.mem_univ _⟩
    obtain ⟨longerLabel, hlongerCase, hlift⟩ :=
      exists_longer_dominates_insert_of_mergedParallel D keptLabel dropLabel ratio keptIndex
        hkeptIndex hparallel hkeptMem (htotal _ hcardC)
    have hmem := hpin _ (by rw [card_insert_restImage keptLabel dropLabel keptIndex hkeptIndex
      hkeptMem hlongerCase, hcardC]) hlift
    rcases Finset.mem_insert.mp hmem with hislonger | hisrest
    · rcases hlongerCase with h | h
      · exact hxpair.1 (hislonger.trans h)
      · exact hxpair.2 (hislonger.trans h)
    · obtain ⟨index, hindexMem, hindexEq⟩ := Finset.mem_image.mp hisrest
      have hsame : index = xIndex :=
        Fin.succAbove_right_injective (hindexEq.trans hxIndex.symm)
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hindexMem)).1 hsame

/-- **NO `(5,3)` TIE IS AVOIDING**, by the kernel covering law and `GtzWeighted 5 3`. -/
theorem not_dominatorsAvoidAt_of_isTie_fiveThree (D : WeightedDesign 5 3) (htie : IsTie D)
    (x : Fin 5) : ¬ IsAvoidingAt D x := by
  intro havoid
  obtain ⟨B, hcard, hmem, hdom⟩ := exists_dominating_mem_of_gtzWeighted
    (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) D htie x
  exact havoid B hcard hdom hmem

/-! ## 4. A `(6,3)` tie with a parallel pair has neither shape -/

/-- **A `(6,3)` TIE WITH A PARALLEL PAIR IS NEVER PINNED.** -/
theorem not_dominatorsPinnedAt_of_isTie_sixThree_of_parallel (D : WeightedDesign 6 3)
    (htie : IsTie D) {keptLabel dropLabel : Fin 6} {ratio : ℝ} (hdistinct : keptLabel ≠ dropLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel) (x : Fin 6) :
    ¬ IsPinnedAt D x := by
  classical
  intro hpin
  have hsq := sq_eq_one_of_parallel_of_isTie_sixThree D htie hdistinct hparallel
  obtain ⟨keptIndex, hkeptIndex⟩ := Fin.exists_succAbove_eq hdistinct
  set merged := mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel
    with hmerged
  have htieMerged : IsTie merged := isTie_mergedParallelDesign D
    (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) htie hdistinct hparallel
    keptIndex hkeptIndex
  by_cases hxpair : x = keptLabel ∨ x = dropLabel
  · obtain ⟨C, hcardC, hdomC⟩ := htieMerged.1
    by_cases hkeptMem : keptIndex ∈ C
    · -- lift through the OTHER atom of the pair
      have hother : (if x = keptLabel then dropLabel else keptLabel) = keptLabel
          ∨ (if x = keptLabel then dropLabel else keptLabel) = dropLabel := by
        split_ifs <;> simp
      have hlift := dominates_insert_of_mergedParallel_of_sq_eq_one D keptLabel dropLabel ratio
        keptIndex hkeptIndex hparallel hsq hkeptMem hdomC hother
      have hmem := hpin _ (by rw [card_insert_restImage keptLabel dropLabel keptIndex hkeptIndex
        hkeptMem hother, hcardC]) hlift
      rcases Finset.mem_insert.mp hmem with hisother | hisrest
      · split_ifs at hisother with hk
        · exact hdistinct (hk.symm.trans hisother)
        · rcases hxpair with h | h
          · exact hk h
          · exact hdistinct (hisother.symm.trans h)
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
    have hxIndexNe : xIndex ≠ keptIndex := by
      intro hsame
      exact hxpair.1 (by rw [← hxIndex, hsame, hkeptIndex])
    apply not_dominatorsPinnedAt_of_isTie_fiveThree merged htieMerged xIndex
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

/-- **A `(6,3)` TIE WITH A PARALLEL PAIR IS NEVER AVOIDING.** -/
theorem not_dominatorsAvoidAt_of_isTie_sixThree_of_parallel (D : WeightedDesign 6 3)
    (htie : IsTie D) {keptLabel dropLabel : Fin 6} {ratio : ℝ} (hdistinct : keptLabel ≠ dropLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel) (x : Fin 6) :
    ¬ IsAvoidingAt D x := by
  classical
  intro havoid
  have hsq := sq_eq_one_of_parallel_of_isTie_sixThree D htie hdistinct hparallel
  obtain ⟨keptIndex, hkeptIndex⟩ := Fin.exists_succAbove_eq hdistinct
  set merged := mergedParallelDesign D keptLabel dropLabel ratio keptIndex hkeptIndex hparallel
    with hmerged
  have htieMerged : IsTie merged := isTie_mergedParallelDesign D
    (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) htie hdistinct hparallel
    keptIndex hkeptIndex
  have hcover := exists_dominating_mem_of_gtzWeighted
    (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) merged htieMerged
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

/-! ## 5. A failure of the conjecture gives a PINNED tie

Fix the chart of a design `E` with no dominating `k`-subset. Take a long atom `x` and the
polar cover of its orthogonal hyperplane (`Gtz.exists_polarCover_margin`, one rank down). Move
the weight of `x` onto one atom `y` outside `{x} ∪ cover`, at a fixed chart. Along the move
every atom other than `x` keeps or gains weight, so a subset that misses `x` never dominates.
Near the end of the move the pole is so long that `{x} ∪ cover` strictly dominates
(`Gtz.posDef_insert_of_polarCover`). The first covered point of the move is a tie, and each of
its dominating subsets holds `x`. -/

/-- The move of the weight of `pole` onto `sink`. -/
noncomputable def poleDrainDirection (D : WeightedDesign m k) (pole sink : Fin m) :
    Fin m → ℝ :=
  fun c => (if c = sink then D.weight pole else 0) - (if c = pole then D.weight pole else 0)

theorem sum_poleDrainDirection (D : WeightedDesign m k) (pole sink : Fin m) :
    ∑ c, poleDrainDirection D pole sink c = 0 := by
  classical
  simp [poleDrainDirection, Finset.sum_sub_distrib]

/-- **A FAILURE GIVES A PINNED TIE, AS A REWEIGHTING.** If a design of rank `k ≥ 2` has no
dominating `k`-subset and the conjecture holds one rank down, then a reweighting of it at the same
chart is a tie whose dominating `k`-subsets all contain one long atom. The conclusion names the
new weights, so every property of the chart passes from the failure to the tie. -/
theorem exists_reweight_isTie_isPinnedAt_of_not_hasDominatingSubset (hk : 2 ≤ k)
    (hlower : GtzWeightedAll (k - 1)) (E : WeightedDesign m k)
    (hno : ¬ HasDominatingSubset E) :
    ∃ (newWeight : Fin m → ℝ) (hpos : ∀ c, 0 < newWeight c) (hsum : ∑ c, newWeight c = 1),
      IsTie (reweight E newWeight hpos hsum)
        ∧ ∃ x : Fin m, IsPinnedAt (reweight E newWeight hpos hsum) x := by
  classical
  obtain ⟨pole, hlong⟩ := exists_overshooting_atom E hk
  obtain ⟨covering, margin, hmargin, hcard, hpoleNot, hcover⟩ :=
    exists_polarCover_margin hk hlower E hlong
  have hinsertCard : (insert pole covering).card = k := by
    rw [Finset.card_insert_of_notMem hpoleNot, hcard]
    omega
  obtain ⟨sink, hsink⟩ : ∃ sink, sink ∉ insert pole covering := by
    by_contra hall
    push Not at hall
    rw [Finset.eq_univ_of_forall hall] at hinsertCard
    exact hno ⟨Finset.univ, hinsertCard, dominates_univ E⟩
  have hsinkPole : sink ≠ pole := fun h => hsink (h ▸ Finset.mem_insert_self pole covering)
  have hsinkCov : sink ∉ covering := fun h => hsink (Finset.mem_insert_of_mem h)
  set direction := poleDrainDirection E pole sink with hdirection
  set path : ℝ → Fin m → ℝ := fun s c => E.weight c + s * direction c with hpath
  have hpoleWeight := E.weight_pos pole
  have hpathPole : ∀ s, path s pole = (1 - s) * E.weight pole := by
    intro s
    simp [hpath, hdirection, poleDrainDirection, Ne.symm hsinkPole]
    ring
  have hpathSink : ∀ s, path s sink = E.weight sink + s * E.weight pole := by
    intro s
    simp [hpath, hdirection, poleDrainDirection, hsinkPole]
  have hpathOther : ∀ s c, c ≠ pole → c ≠ sink → path s c = E.weight c := by
    intro s c hcPole hcSink
    simp [hpath, hdirection, poleDrainDirection, hcPole, hcSink]
  have hpathPos : ∀ s, 0 ≤ s → s < 1 → ∀ c, 0 < path s c := by
    intro s hs0 hs1 c
    by_cases hcPole : c = pole
    · rw [hcPole, hpathPole]
      exact mul_pos (by linarith) hpoleWeight
    by_cases hcSink : c = sink
    · rw [hcSink, hpathSink]
      nlinarith [E.weight_pos sink]
    · rw [hpathOther s c hcPole hcSink]
      exact E.weight_pos c
  have hpathSum : ∀ s, ∑ c, path s c = 1 :=
    sum_add_smul_eq_one E direction (sum_poleDrainDirection E pole sink)
  have hpathGe : ∀ s, 0 ≤ s → ∀ c, c ≠ pole → E.weight c ≤ path s c := by
    intro s hs0 c hcPole
    by_cases hcSink : c = sink
    · rw [hcSink, hpathSink]
      nlinarith
    · rw [hpathOther s c hcPole hcSink]
  have hpathCont : Continuous path := by
    refine continuous_pi fun c => ?_
    exact continuous_const.add (continuous_id.mul continuous_const)
  -- a subset that misses the pole never dominates along the move
  have hmiss : ∀ s, (hs0 : 0 ≤ s) → (hs1 : s < 1) → ∀ C : Finset (Fin m), C.card = k →
      pole ∉ C → ¬ (atomFamilySum (reweightAtoms E (path s)) C - 1).PosSemidef := by
    intro s hs0 hs1 C hCcard hpoleC hpsd
    have hdomPath : Dominates (reweight E (path s) (hpathPos s hs0 hs1) (hpathSum s)) C := hpsd
    have hdomSelf := dominates_reweight_of_le E C (path s) E.weight (hpathPos s hs0 hs1)
      (hpathSum s) E.weight_pos E.weight_sum_one
      (fun c hc => hpathGe s hs0 c (fun h => hpoleC (h ▸ hc))) hdomPath
    have hatoms : (reweight E E.weight E.weight_pos E.weight_sum_one).atom = E.atom :=
      reweightAtoms_self E
    unfold Dominates subsetSum at hdomSelf
    rw [hatoms] at hdomSelf
    exact hno ⟨C, hCcard, hdomSelf⟩
  -- the strict point near the end of the move
  set leverage : ℝ := E.atom pole ⬝ᵥ E.atom pole with hleverage
  set tilt : ℝ := ∑ c ∈ covering, (E.atom c ⬝ᵥ E.atom pole) ^ 2 with htilt
  have htiltNonneg : 0 ≤ tilt := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hleveragePos : 0 < leverage := by linarith
  set stretch : ℝ := 2 + tilt / (margin * leverage) with hstretch
  have hstretchGe : 2 ≤ stretch := by
    have : 0 ≤ tilt / (margin * leverage) := by positivity
    linarith
  have hstretchPos : 0 < stretch := by linarith
  set endTime : ℝ := 1 - 1 / stretch with hendTime
  have hendLt : endTime < 1 := by
    have : 0 < 1 / stretch := by positivity
    linarith
  have hendHalf : 1 / 2 ≤ endTime := by
    have : 1 / stretch ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hstretchPos (by norm_num)]
      linarith
    linarith
  have hend0 : 0 ≤ endTime := by linarith
  set Dend := reweight E (path endTime) (hpathPos endTime hend0 hendLt) (hpathSum endTime)
    with hDend
  have hendCovAtom : ∀ c ∈ covering, Dend.atom c = E.atom c := by
    intro c hc
    have hcPole : c ≠ pole := fun h => hpoleNot (h ▸ hc)
    have hcSink : c ≠ sink := fun h => hsinkCov (h ▸ hc)
    rw [hDend, reweight_atom, hpathOther endTime c hcPole hcSink,
      div_self (E.weight_pos c).ne', Real.sqrt_one, one_smul]
  have hendPoleAtom : Dend.atom pole = Real.sqrt stretch • E.atom pole := by
    rw [hDend, reweight_atom, hpathPole endTime]
    congr 2
    rw [hendTime]
    field_simp
    ring
  have hsqrtSq : Real.sqrt stretch * Real.sqrt stretch = stretch :=
    Real.mul_self_sqrt hstretchPos.le
  have hsqrtPos : 0 < Real.sqrt stretch := Real.sqrt_pos.mpr hstretchPos
  have hendLeverage : Dend.atom pole ⬝ᵥ Dend.atom pole = stretch * leverage := by
    rw [hendPoleAtom, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hsqrtSq]
  have hstretchLeverage : stretch * leverage = 2 * leverage + tilt / margin := by
    rw [hstretch]
    field_simp
  have hendLong : 1 < Dend.atom pole ⬝ᵥ Dend.atom pole := by
    rw [hendLeverage]
    nlinarith
  have hendCover : ∀ probe : Fin k → ℝ, probe ⬝ᵥ Dend.atom pole = 0 →
      (1 + margin) * (probe ⬝ᵥ probe) ≤ ∑ c ∈ covering, (Dend.atom c ⬝ᵥ probe) ^ 2 := by
    intro probe hprobe
    rw [hendPoleAtom, dotProduct_smul, smul_eq_mul] at hprobe
    have hflat : probe ⬝ᵥ E.atom pole = 0 :=
      (mul_eq_zero.mp hprobe).resolve_left hsqrtPos.ne'
    rw [Finset.sum_congr rfl fun c hc => by rw [hendCovAtom c hc]]
    exact hcover probe hflat
  have hendTilt : ∑ c ∈ covering, (Dend.atom c ⬝ᵥ Dend.atom pole) ^ 2
      < margin * (Dend.atom pole ⬝ᵥ Dend.atom pole) * (Dend.atom pole ⬝ᵥ Dend.atom pole - 1) := by
    have hsum : ∑ c ∈ covering, (Dend.atom c ⬝ᵥ Dend.atom pole) ^ 2 = stretch * tilt := by
      rw [htilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hendCovAtom c hc, hendPoleAtom, dotProduct_smul, smul_eq_mul, mul_pow,
        Real.sq_sqrt hstretchPos.le]
    rw [hsum, hendLeverage]
    have hkey : margin * (stretch * leverage) * (stretch * leverage - 1)
        = stretch * (margin * leverage * (2 * leverage - 1) + leverage * tilt) := by
      have hlev : stretch * leverage - 1 = 2 * leverage + tilt / margin - 1 := by
        rw [hstretchLeverage]
      rw [hlev]
      field_simp
      ring
    rw [hkey]
    refine mul_lt_mul_of_pos_left ?_ hstretchPos
    have h1 : 0 < margin * leverage * (2 * leverage - 1) := by
      have : 0 < 2 * leverage - 1 := by linarith
      positivity
    nlinarith
  have hendStrict := posDef_insert_of_polarCover Dend hpoleNot hendLong hmargin hendCover hendTilt
  -- the first covered point of the move
  set stopSet : Set ℝ := Set.Icc (0 : ℝ) endTime ∩
    (fun s => reweightAtoms E (path s)) ⁻¹' {atoms | AtomsWeak k atoms} with hstopSet
  have hstopClosed : IsClosed stopSet := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc (isClosed_atomsWeak m k)
    intro s hs
    exact ((continuousAt_reweightAtoms E (hpathPos s hs.1 (lt_of_le_of_lt hs.2 hendLt))).comp
      hpathCont.continuousAt).continuousWithinAt
  have hendMem : endTime ∈ stopSet :=
    ⟨⟨hend0, le_refl _⟩, ⟨insert pole covering, hinsertCard, hendStrict.posSemidef⟩⟩
  have hbdd : BddBelow stopSet := ⟨0, fun s hs => hs.1.1⟩
  set stopTime : ℝ := sInf stopSet with hstopTime
  have hstopMem : stopTime ∈ stopSet := hstopClosed.csInf_mem ⟨endTime, hendMem⟩ hbdd
  have hstop0 : 0 ≤ stopTime := hstopMem.1.1
  have hstop1 : stopTime < 1 := lt_of_le_of_lt hstopMem.1.2 hendLt
  have hzeroNot : (0 : ℝ) ∉ stopSet := by
    rintro ⟨_, hmem⟩
    have hweak : AtomsWeak k (reweightAtoms E (path 0)) := hmem
    have hpathZero : path 0 = E.weight := by
      funext c
      simp [hpath]
    rw [hpathZero, reweightAtoms_self] at hweak
    exact hno hweak
  have hstopPos : 0 < stopTime := by
    rcases lt_or_eq_of_le hstop0 with hlt | heq
    · exact hlt
    · exact absurd (heq ▸ hstopMem) hzeroNot
  set Dstar := reweight E (path stopTime) (hpathPos stopTime hstop0 hstop1) (hpathSum stopTime)
    with hDstar
  refine ⟨path stopTime, hpathPos stopTime hstop0 hstop1, hpathSum stopTime, ?_, pole,
    fun C hCcard hdom => ?_⟩
  · rw [isTie_iff_dominating_and_not_strict]
    refine ⟨hstopMem.2, fun hstrict => ?_⟩
    have hstrictAtoms : AtomsStrict k (reweightAtoms E (path stopTime)) := hstrict
    have hev : ∀ᶠ s in nhds stopTime, AtomsStrict k (reweightAtoms E (path s)) := by
      have hcomp : ContinuousAt (fun s => reweightAtoms E (path s)) stopTime :=
        (continuousAt_reweightAtoms E (hpathPos stopTime hstop0 hstop1)).comp
          hpathCont.continuousAt
      exact hcomp.eventually ((isOpen_atomsStrict m k).mem_nhds hstrictAtoms)
    obtain ⟨radius, hradiusPos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set step : ℝ := min (radius / 2) stopTime with hstep
    have hstepPos : 0 < step := lt_min (by linarith) hstopPos
    have hstepLe : step ≤ stopTime := min_le_right _ _
    have hstepDist : dist (stopTime - step) stopTime < radius := by
      rw [Real.dist_eq, show stopTime - step - stopTime = -step by ring, abs_neg,
        abs_of_pos hstepPos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hearlyMem : stopTime - step ∈ stopSet :=
      ⟨⟨by linarith, by linarith [hstopMem.1.2]⟩, atomsWeak_of_atomsStrict (hball hstepDist)⟩
    have := csInf_le hbdd hearlyMem
    rw [← hstopTime] at this
    linarith
  · by_contra hpoleC
    exact hmiss stopTime hstop0 hstop1 C hCcard hpoleC hdom

/-- **A FAILURE GIVES A PINNED TIE.** If a design of rank `k ≥ 2` has no dominating `k`-subset
and the conjecture holds one rank down, then a reweighting of it at the same chart is a tie
whose dominating `k`-subsets all contain one long atom. -/
theorem exists_isTie_dominatorsPinnedAt_of_not_hasDominatingSubset (hk : 2 ≤ k)
    (hlower : GtzWeightedAll (k - 1)) (E : WeightedDesign m k)
    (hno : ¬ HasDominatingSubset E) :
    ∃ D : WeightedDesign m k, IsTie D ∧ ∃ x : Fin m, IsPinnedAt D x := by
  obtain ⟨_, _, _, htie, x, hpin⟩ :=
    exists_reweight_isTie_isPinnedAt_of_not_hasDominatingSubset hk hlower E hno
  exact ⟨_, htie, x, hpin⟩

/-- **THE CONJECTURE FROM THE ABSENCE OF PINNED TIES.** At rank `k ≥ 2`, with the conjecture
one rank down, the weighted conjecture at size `m` holds when no tie of size `m` is pinned. The
avoiding shape of `Gtz.exists_isTie_pinned_or_avoiding_of_not_gtzWeighted` is not needed. -/
theorem gtzWeighted_of_forall_isTie_not_dominatorsPinnedAt (hk : 2 ≤ k)
    (hlower : GtzWeightedAll (k - 1))
    (hnoPin : ∀ D : WeightedDesign m k, IsTie D → ∀ x : Fin m, ¬ IsPinnedAt D x) :
    GtzWeighted m k := by
  intro E
  by_contra hno
  obtain ⟨D, htie, x, hpin⟩ :=
    exists_isTie_dominatorsPinnedAt_of_not_hasDominatingSubset hk hlower E hno
  exact hnoPin D htie x hpin

/-- **THE PRIMITIVE PIN-FREE TARGET.** No primitive `(6,3)` tie is pinned. -/
def NoPrimitivePinnedTieSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → ∀ x : Fin 6,
    ¬ IsPinnedAt D x

/-- **THE CONJECTURE AT `(6,3)` FROM PRIMITIVE PINNED TIES.** If no primitive `(6,3)` tie is
pinned, the weighted conjecture holds at `(6,3)`. A failure gives a pinned tie, and a pinned
tie with a parallel pair does not exist. -/
theorem gtzWeighted_six_three_of_noPrimitivePinnedTie (hprimitive : NoPrimitivePinnedTieSixThree) :
    GtzWeighted 6 3 := by
  refine gtzWeighted_of_forall_isTie_not_dominatorsPinnedAt (by norm_num) gtz_rank_two
    fun D htie x hpin => ?_
  by_cases hprim : IsPrimitiveDesign D
  · exact hprimitive D htie hprim x hpin
  · obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ :=
      exists_parallel_of_not_isPrimitiveDesign hprim
    exact not_dominatorsPinnedAt_of_isTie_sixThree_of_parallel D htie hdistinct hparallel x hpin

/-- **THE HINGE IMPLIES THE PRIMITIVE PIN-FREE TARGET**, because under the hinge there is no
primitive tie at all. So the new target is weaker than the hinge. -/
theorem noPrimitivePinnedTie_of_hinge (hhinge : HingeHoldsAtSize 6 3) :
    NoPrimitivePinnedTieSixThree := by
  intro D htie hprim x
  obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ := hhinge D htie
  exact absurd hparallel (hprim keptLabel dropLabel ratio hdistinct)

/-- **THE PRIMITIVE TIE-NORMAL FORM.** No primitive `(6,3)` tie has a proximal common normal of
its dominating caps. -/
def PrimitiveTieNormalFormSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D → ¬ HasProximalCommonNormal D

/-- **THE TIE-NORMAL FORM NEEDS ONLY PRIMITIVE TIES.** The weighted conjecture at `(6,3)` holds
if and only if no primitive tie has a proximal common normal. The tie that a failure produces
has a proximal normal of its covered set, so it is pinned or avoiding, so it is primitive. -/
theorem gtzWeighted_six_three_iff_primitiveTieNormalForm :
    GtzWeighted 6 3 ↔ PrimitiveTieNormalFormSixThree := by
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
        (fun C => C.card = 3 ∧ Dominates D C) (fun C hC => hC.1)
        (fun C hC c hc y hy => le_of_mem_of_not_mem_of_proximal D C hC.2 direction
          (fun newWeight hpos hsumOne hdom => hall newWeight hpos hsumOne ⟨C, hC.1, hdom⟩)
          c hc y hy)
      rcases hshape with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact not_dominatorsPinnedAt_of_isTie_sixThree_of_parallel D htie hdistinct hparallel x
          (fun C hcard hdom => hx C ⟨hcard, hdom⟩)
      · exact not_dominatorsAvoidAt_of_isTie_sixThree_of_parallel D htie hdistinct hparallel x
          (fun C hcard hdom => hx C ⟨hcard, hdom⟩)

end Gtz
