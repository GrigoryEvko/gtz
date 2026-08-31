/-
# Transporting the tie determinant sign to lifted triples

The tie sign law is indexed by three labels.  Corrected-merge transport is
indexed by a card-three finset.  This module closes that semantic mismatch and
adds the continuity statement needed to inherit a strict admissible pair from
the limiting `(5,3)` active triple.
-/
import Gtz.Wave.FiveThreeLiveSplitBalance

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset Filter Topology

/-- **FINSET FORM OF THE TIE SIGN LAW.**  Any card-three subset containing a
strictly admissible heavy pair has nonpositive gap determinant. -/
theorem gapDet_nonpos_of_card_three_of_mem_pair
    {size : ℕ} (design : WeightedDesign size 3)
    (hnoStrict : ∀ selected : Finset (Fin size), selected.card = 3 →
      ¬ (subsetSum design selected - 1).PosDef)
    (selected : Finset (Fin size)) (hcard : selected.card = 3)
    {first second : Fin size} (hfirst : first ∈ selected)
    (hsecond : second ∈ selected) (hdistinct : first ≠ second)
    (hpair : 0 < pairGapMinor (design.atom first) (design.atom second))
    (hheavyFirst : 1 < leverageOf (design.atom first))
    (hheavySecond : 1 < leverageOf (design.atom second)) :
    (subsetSum design selected - 1).det ≤ 0 := by
  have hcardErase : (selected.erase first).card = 2 := by
    rw [Finset.card_erase_of_mem hfirst, hcard]
  have hsecondErase : second ∈ selected.erase first :=
    Finset.mem_erase.mpr ⟨Ne.symm hdistinct, hsecond⟩
  obtain ⟨third, hthirdErase, hthirdSecond⟩ :=
    Finset.exists_mem_ne (s := selected.erase first) (by omega) second
  have hthirdFirst : first ≠ third :=
    Ne.symm (Finset.mem_erase.mp hthirdErase).1
  have hthird : third ∈ selected := (Finset.mem_erase.mp hthirdErase).2
  have htripleCard : ({first, second, third} : Finset (Fin size)).card = 3 :=
    card_triple_eq hdistinct hthirdFirst (Ne.symm hthirdSecond)
  have htripleSubset : ({first, second, third} : Finset (Fin size)) ⊆ selected := by
    intro label hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl
    · exact hfirst
    · exact hsecond
    · exact hthird
  have hselected : ({first, second, third} : Finset (Fin size)) = selected :=
    Finset.eq_of_subset_of_card_le htripleSubset (by rw [hcard, htripleCard])
  rw [← hselected]
  exact gapDet_nonpos_of_pairGapMinor_pos design hnoStrict
    hdistinct hthirdFirst (Ne.symm hthirdSecond)
      hpair hheavyFirst hheavySecond

/-- Pair gap minors preserve simultaneous vector limits. -/
theorem Tendsto.pairGapMinor_finThree
    {left right : ℕ → Fin 3 → ℝ} {leftLimit rightLimit : Fin 3 → ℝ}
    (hleft : Tendsto left atTop (nhds leftLimit))
    (hright : Tendsto right atTop (nhds rightLimit)) :
    Tendsto (fun n => pairGapMinor (left n) (right n)) atTop
      (nhds (pairGapMinor leftLimit rightLimit)) := by
  have hleftLev : Tendsto (fun n => leverageOf (left n)) atTop
      (nhds (leverageOf leftLimit)) := by
    simpa only [leverageOf_eq_dotProduct] using
      Gtz.Tendsto.dotProduct_finThree hleft hleft
  have hrightLev : Tendsto (fun n => leverageOf (right n)) atTop
      (nhds (leverageOf rightLimit)) := by
    simpa only [leverageOf_eq_dotProduct] using
      Gtz.Tendsto.dotProduct_finThree hright hright
  have hdot := Gtz.Tendsto.dotProduct_finThree hleft hright
  have hraw := (hleftLev.sub_const 1).mul (hrightLev.sub_const 1)
    |>.sub (hdot.pow 2)
  simpa only [pairGapMinor] using hraw

/-- A pair minor that is positive at the limit is eventually positive. -/
theorem eventually_pairGapMinor_pos_of_tendsto
    {left right : ℕ → Fin 3 → ℝ} {leftLimit rightLimit : Fin 3 → ℝ}
    (hleft : Tendsto left atTop (nhds leftLimit))
    (hright : Tendsto right atTop (nhds rightLimit))
    (hpair : 0 < pairGapMinor leftLimit rightLimit) :
    ∀ᶠ n in atTop, 0 < pairGapMinor (left n) (right n) :=
  (Gtz.Tendsto.pairGapMinor_finThree hleft hright).eventually_const_lt hpair

/-- **EVENTUAL TIE SIGN FROM A POSITIVE LIMIT PAIR.** -/
theorem eventually_gapDet_nonpos_of_primitiveTies_of_pairLimit_pos
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    {first second third : Fin 6}
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third)
    {firstLimit secondLimit : Fin 3 → ℝ}
    (hfirst : Tendsto (fun n => (design n).atom first)
      atTop (nhds firstLimit))
    (hsecond : Tendsto (fun n => (design n).atom second)
      atTop (nhds secondLimit))
    (hpair : 0 < pairGapMinor firstLimit secondLimit) :
    ∀ᶠ n in atTop,
      (subsetSum (design n) ({first, second, third} : Finset (Fin 6)) - 1).det ≤ 0 := by
  have heventual := eventually_pairGapMinor_pos_of_tendsto hfirst hsecond hpair
  filter_upwards [heventual] with n hpairN
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    (design n) (hprimitive n) (htie n)
  exact gapDet_nonpos_of_pairGapMinor_pos (design n) (htie n).2
    hfirstSecond hfirstThird hsecondThird hpairN
      (hheavy first) (hheavy second)

/-- The same eventual sign directly on a fixed card-three finset. -/
theorem eventually_gapDet_nonpos_of_primitiveTies_cardThree_pairLimit
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (selected : Finset (Fin 6)) (hcard : selected.card = 3)
    {first second : Fin 6} (hfirstMem : first ∈ selected)
    (hsecondMem : second ∈ selected) (hdistinct : first ≠ second)
    {firstLimit secondLimit : Fin 3 → ℝ}
    (hfirst : Tendsto (fun n => (design n).atom first)
      atTop (nhds firstLimit))
    (hsecond : Tendsto (fun n => (design n).atom second)
      atTop (nhds secondLimit))
    (hpair : 0 < pairGapMinor firstLimit secondLimit) :
    ∀ᶠ n in atTop, (subsetSum (design n) selected - 1).det ≤ 0 := by
  have heventual := eventually_pairGapMinor_pos_of_tendsto hfirst hsecond hpair
  filter_upwards [heventual] with n hpairN
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    (design n) (hprimitive n) (htie n)
  exact gapDet_nonpos_of_card_three_of_mem_pair
    (design n) (htie n).2 selected hcard hfirstMem hsecondMem hdistinct
      hpairN (hheavy first) (hheavy second)

/-- **BOTH ACTUAL COPY LIFTS OF A FIVE-THREE ACTIVE TRIPLE HAVE EVENTUALLY
NONPOSITIVE DETERMINANT.**  The pair used by the sign law is the pair of
surviving labels, so the statement is independent of which copy is restored. -/
theorem eventually_twoSided_mergeLift_gapDet_nonpos
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (base : WeightedDesign 5 3) (hbaseTie : IsTie base)
    (hbasePrimitive : IsPrimitiveDesign base)
    {keptLabel dropLabel : Fin 6} {keptIndex : Fin 5}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (selected : Finset (Fin 5)) (hcard : selected.card = 3)
    (hmem : keptIndex ∈ selected)
    (hsurvivor : ∀ index : Fin 5, index ≠ keptIndex →
      Tendsto (fun n => (design n).atom (dropLabel.succAbove index))
        atTop (nhds (base.atom index))) :
    ∀ᶠ n in atTop,
      (subsetSum (design n)
          (keptMergeLift keptLabel dropLabel keptIndex selected) - 1).det ≤ 0
        ∧ (subsetSum (design n)
          (droppedMergeLift dropLabel keptIndex selected) - 1).det ≤ 0 := by
  let rest := selected.erase keptIndex
  have hrestCard : rest.card = 2 := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem hmem, hcard]
  let firstIndex : Fin 5 := rest.orderEmbOfFin hrestCard 0
  let secondIndex : Fin 5 := rest.orderEmbOfFin hrestCard 1
  have hfirstRest : firstIndex ∈ rest := rest.orderEmbOfFin_mem hrestCard 0
  have hsecondRest : secondIndex ∈ rest := rest.orderEmbOfFin_mem hrestCard 1
  have hfirstTarget : firstIndex ≠ keptIndex :=
    (Finset.mem_erase.mp hfirstRest).1
  have hsecondTarget : secondIndex ≠ keptIndex :=
    (Finset.mem_erase.mp hsecondRest).1
  have hindexDistinct : firstIndex ≠ secondIndex :=
    (rest.orderEmbOfFin hrestCard).injective.ne (by decide)
  let firstLabel := dropLabel.succAbove firstIndex
  let secondLabel := dropLabel.succAbove secondIndex
  have hlabelDistinct : firstLabel ≠ secondLabel :=
    Fin.succAbove_right_injective.ne hindexDistinct
  have hfirstRestLift : firstLabel ∈ mergeRestLift dropLabel keptIndex selected := by
    rw [mergeRestLift, Finset.mem_image]
    exact ⟨firstIndex, hfirstRest, rfl⟩
  have hsecondRestLift : secondLabel ∈ mergeRestLift dropLabel keptIndex selected := by
    rw [mergeRestLift, Finset.mem_image]
    exact ⟨secondIndex, hsecondRest, rfl⟩
  have hfirstKept : firstLabel ∈ keptMergeLift keptLabel dropLabel keptIndex selected := by
    rw [keptMergeLift]
    exact Finset.mem_insert_of_mem hfirstRestLift
  have hsecondKept : secondLabel ∈ keptMergeLift keptLabel dropLabel keptIndex selected := by
    rw [keptMergeLift]
    exact Finset.mem_insert_of_mem hsecondRestLift
  have hfirstDropped : firstLabel ∈ droppedMergeLift dropLabel keptIndex selected := by
    rw [droppedMergeLift]
    exact Finset.mem_insert_of_mem hfirstRestLift
  have hsecondDropped : secondLabel ∈ droppedMergeLift dropLabel keptIndex selected := by
    rw [droppedMergeLift]
    exact Finset.mem_insert_of_mem hsecondRestLift
  have hfirstLimit := hsurvivor firstIndex hfirstTarget
  have hsecondLimit := hsurvivor secondIndex hsecondTarget
  have hpair : 0 < pairGapMinor (base.atom firstIndex) (base.atom secondIndex) :=
    pairGapMinor_pos_of_isTie_fiveThree
      base hbaseTie hbasePrimitive hindexDistinct
  have hkeptSign := eventually_gapDet_nonpos_of_primitiveTies_cardThree_pairLimit
    design htie hprimitive
      (keptMergeLift keptLabel dropLabel keptIndex selected)
      (by rw [keptMergeLift_card_eq hkeptIndex hmem, hcard])
      hfirstKept hsecondKept hlabelDistinct hfirstLimit hsecondLimit hpair
  have hdroppedSign := eventually_gapDet_nonpos_of_primitiveTies_cardThree_pairLimit
    design htie hprimitive
      (droppedMergeLift dropLabel keptIndex selected)
      (by rw [droppedMergeLift_card_eq hmem, hcard])
      hfirstDropped hsecondDropped hlabelDistinct hfirstLimit hsecondLimit hpair
  exact hkeptSign.and hdroppedSign

/-- Congruence preserves determinant nonpositivity, without invertibility. -/
theorem det_transpose_mul_mul_nonpos
    (frame gap : Matrix (Fin 3) (Fin 3) ℝ) (hgap : gap.det ≤ 0) :
    (frameᵀ * gap * frame).det ≤ 0 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  nlinarith [sq_nonneg frame.det]

/-- **THE TWO PACKAGED CORRECTED-MERGE DETERMINANTS ARE EVENTUALLY
NONPOSITIVE.**  This is the direct semantic input of the active determinant
slope theorems. -/
theorem eventually_twoSided_correctedMergePerturbation_det_nonpos
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (base : WeightedDesign 5 3) (hbaseTie : IsTie base)
    (hbasePrimitive : IsPrimitiveDesign base)
    {keptLabel dropLabel : Fin 6} {keptIndex : Fin 5}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (selected : Finset (Fin 5)) (hcard : selected.card = 3)
    (hmem : keptIndex ∈ selected)
    (hsurvivor : ∀ index : Fin 5, index ≠ keptIndex →
      Tendsto (fun n => (design n).atom (dropLabel.succAbove index))
        atTop (nhds (base.atom index)))
    (hunsat : ∀ n, arbitraryMergeReducedMass (design n) keptLabel dropLabel
        * leverageOf ((design n).atom keptLabel - (design n).atom dropLabel) < 1) :
    ∀ᶠ n in atTop,
      ((subsetSum (correctedArbitraryMergedDesign
          (design n) keptLabel dropLabel keptIndex hkeptIndex (hunsat n)) selected - 1)
        + keptMergePerturbation
            (arbitraryMergeWhitener (design n) keptLabel dropLabel)
            ((design n).weight keptLabel) ((design n).weight dropLabel)
            (mergedAtom ((design n).weight keptLabel) ((design n).weight dropLabel)
              ((design n).atom keptLabel) ((design n).atom dropLabel))
            ((design n).atom keptLabel - (design n).atom dropLabel)).det ≤ 0
      ∧ ((subsetSum (correctedArbitraryMergedDesign
          (design n) keptLabel dropLabel keptIndex hkeptIndex (hunsat n)) selected - 1)
        + droppedMergePerturbation
            (arbitraryMergeWhitener (design n) keptLabel dropLabel)
            ((design n).weight keptLabel) ((design n).weight dropLabel)
            (mergedAtom ((design n).weight keptLabel) ((design n).weight dropLabel)
              ((design n).atom keptLabel) ((design n).atom dropLabel))
            ((design n).atom keptLabel - (design n).atom dropLabel)).det ≤ 0 := by
  have hsign := eventually_twoSided_mergeLift_gapDet_nonpos
    design htie hprimitive base hbaseTie hbasePrimitive hkeptIndex
      selected hcard hmem hsurvivor
  filter_upwards [hsign] with n hsignN
  constructor
  · have hcongruent := det_transpose_mul_mul_nonpos
      (arbitraryMergeWhitener (design n) keptLabel dropLabel)
      (subsetSum (design n)
        (keptMergeLift keptLabel dropLabel keptIndex selected) - 1) hsignN.1
    rw [congruent_keptMergeLift_gap_eq_corrected_add_perturbation
      (design n) hkeptIndex (hunsat n) hmem] at hcongruent
    exact hcongruent
  · have hcongruent := det_transpose_mul_mul_nonpos
      (arbitraryMergeWhitener (design n) keptLabel dropLabel)
      (subsetSum (design n)
        (droppedMergeLift dropLabel keptIndex selected) - 1) hsignN.2
    rw [congruent_droppedMergeLift_gap_eq_corrected_add_perturbation
      (design n) hkeptIndex (hunsat n) hmem] at hcongruent
    exact hcongruent

/-- **AN ACTIVE TRIPLE AVOIDING THE MERGED INDEX ALSO HAS EVENTUALLY
NONPOSITIVE PACKAGED DETERMINANT.** -/
theorem eventually_unsplit_correctedMergeMetric_det_nonpos
    (design : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (design n))
    (hprimitive : ∀ n, IsPrimitiveDesign (design n))
    (base : WeightedDesign 5 3) (hbaseTie : IsTie base)
    (hbasePrimitive : IsPrimitiveDesign base)
    {keptLabel dropLabel : Fin 6} {keptIndex : Fin 5}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (selected : Finset (Fin 5)) (hcard : selected.card = 3)
    (hnotMem : keptIndex ∉ selected)
    (hsurvivor : ∀ index : Fin 5, index ≠ keptIndex →
      Tendsto (fun n => (design n).atom (dropLabel.succAbove index))
        atTop (nhds (base.atom index)))
    (hunsat : ∀ n, arbitraryMergeReducedMass (design n) keptLabel dropLabel
        * leverageOf ((design n).atom keptLabel - (design n).atom dropLabel) < 1) :
    ∀ᶠ n in atTop,
      ((subsetSum (correctedArbitraryMergedDesign
          (design n) keptLabel dropLabel keptIndex hkeptIndex (hunsat n)) selected - 1)
        + (1 - (arbitraryMergeWhitener (design n) keptLabel dropLabel)ᵀ
          * arbitraryMergeWhitener (design n) keptLabel dropLabel)).det ≤ 0 := by
  let firstIndex := selected.orderEmbOfFin hcard 0
  let secondIndex := selected.orderEmbOfFin hcard 1
  have hfirstMem : firstIndex ∈ selected := selected.orderEmbOfFin_mem hcard 0
  have hsecondMem : secondIndex ∈ selected := selected.orderEmbOfFin_mem hcard 1
  have hfirstTarget : firstIndex ≠ keptIndex :=
    fun heq => hnotMem (heq ▸ hfirstMem)
  have hsecondTarget : secondIndex ≠ keptIndex :=
    fun heq => hnotMem (heq ▸ hsecondMem)
  have hindexDistinct : firstIndex ≠ secondIndex :=
    (selected.orderEmbOfFin hcard).injective.ne (by decide)
  let firstLabel := dropLabel.succAbove firstIndex
  let secondLabel := dropLabel.succAbove secondIndex
  have hfirstLift : firstLabel ∈ selected.image dropLabel.succAbove := by
    rw [Finset.mem_image]
    exact ⟨firstIndex, hfirstMem, rfl⟩
  have hsecondLift : secondLabel ∈ selected.image dropLabel.succAbove := by
    rw [Finset.mem_image]
    exact ⟨secondIndex, hsecondMem, rfl⟩
  have hlabelDistinct : firstLabel ≠ secondLabel :=
    Fin.succAbove_right_injective.ne hindexDistinct
  have hsign := eventually_gapDet_nonpos_of_primitiveTies_cardThree_pairLimit
    design htie hprimitive (selected.image dropLabel.succAbove)
      (by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hcard])
      hfirstLift hsecondLift hlabelDistinct
      (hsurvivor firstIndex hfirstTarget)
      (hsurvivor secondIndex hsecondTarget)
      (pairGapMinor_pos_of_isTie_fiveThree
        base hbaseTie hbasePrimitive hindexDistinct)
  filter_upwards [hsign] with n hsignN
  have hcongruent := det_transpose_mul_mul_nonpos
    (arbitraryMergeWhitener (design n) keptLabel dropLabel)
    (subsetSum (design n) (selected.image dropLabel.succAbove) - 1) hsignN
  rw [congruent_succAboveLift_gap_expansion
    (design n) hkeptIndex (hunsat n) hnotMem] at hcongruent
  exact hcongruent

end Gtz
