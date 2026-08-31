/-
# Positivity of every primitive five-three active cofactor

The determinant slope of a chart-tight triple carries the factor
`secondInvariantOfThree (projectionBlockGap ...)`.  This module proves that
factor is strictly positive on every weak dominator of a primitive `(5,3)`
tie.  The proof reads one leading chart pair minor as the positive physical
pair minor times two positive weights; PSD makes the other principal pair
minors nonnegative.
-/
import Gtz.Wave.CorrectedMergeSignedLimit
import Gtz.Wave.FiveThreeBalancedSplitSlope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

/-- The leading principal pair of a rank-three projection block is the
physical pair minor multiplied by the two selected weights. -/
theorem det_projectionBlockGap_leadingPair_eq
    {size : ℕ} (design : WeightedDesign size 3)
    (selected : Finset (Fin size)) (hcard : selected.card = 3) :
    ((projectionBlockGap design selected hcard).submatrix
        (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc : Fin 2 → Fin 3)).det
      = design.weight (selected.orderEmbOfFin hcard 0)
          * design.weight (selected.orderEmbOfFin hcard 1)
          * pairGapMinor
              (design.atom (selected.orderEmbOfFin hcard 0))
              (design.atom (selected.orderEmbOfFin hcard 1)) := by
  let triplePick := selected.orderEmbOfFin hcard
  let pairPick : Fin 2 → Fin size := fun slot => triplePick slot.castSucc
  have hbridge := det_projectionBlock_sub_weightDiagonal design pairPick
  have hgram :
      (selectedAtomRows design pairPick * (selectedAtomRows design pairPick)ᵀ - 1).det
        = pairGapMinor (design.atom (triplePick 0)) (design.atom (triplePick 1)) := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, selectedAtomRows, Matrix.of_apply,
      pairPick, triplePick, Fin.sum_univ_two, pairGapMinor, leverageOf,
      dotProduct, Fin.sum_univ_three]
    norm_num
    ring
  have hleft :
      (projectionBlockGap design selected hcard).submatrix
          (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc : Fin 2 → Fin 3)
        = (projectionOfDesign design).submatrix pairPick pairPick
            - Matrix.diagonal (fun slot => design.weight (pairPick slot)) := by
    ext left right
    simp only [projectionBlockGap, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, pairPick, triplePick]
    by_cases heq : left = right
    · subst right
      simp
    · simp [heq, (Fin.castSucc_injective 2).ne heq]
  rw [hleft, hbridge, hgram, Fin.prod_univ_two]
  rfl

/-- A dominating rank-three selection with one strictly admissible ordered
pair has a strictly positive projection-block second invariant. -/
theorem secondInvariant_projectionBlockGap_pos_of_dominates_of_pair
    {size : ℕ} (design : WeightedDesign size 3)
    (selected : Finset (Fin size)) (hcard : selected.card = 3)
    (hdominates : Dominates design selected)
    (hpair : 0 < pairGapMinor
      (design.atom (selected.orderEmbOfFin hcard 0))
      (design.atom (selected.orderEmbOfFin hcard 1))) :
    0 < secondInvariantOfThree (projectionBlockGap design selected hcard) := by
  let block := projectionBlockGap design selected hcard
  have hpsd : block.PosSemidef := by
    exact (dominates_iff_posSemidef_projectionBlock_finset
      design selected hcard).mp hdominates
  have hleading : 0 <
      (block.submatrix (Fin.castSucc : Fin 2 → Fin 3)
        (Fin.castSucc : Fin 2 → Fin 3)).det := by
    rw [det_projectionBlockGap_leadingPair_eq design selected hcard]
    exact mul_pos (mul_pos (design.weight_pos _) (design.weight_pos _)) hpair
  have h01 : 0 < block 0 0 * block 1 1 - block 0 1 * block 1 0 := by
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply] at hleading
    have hcast0 : (Fin.castSucc (0 : Fin 2) : Fin 3) = 0 := rfl
    have hcast1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 := rfl
    rw [hcast0, hcast1] at hleading
    exact hleading
  have h02raw := posSemidef_offDiag_sq_le hpsd 0 2
  have h12raw := posSemidef_offDiag_sq_le hpsd 1 2
  have h02sym := symm_of_posSemidef hpsd 0 2
  have h12sym := symm_of_posSemidef hpsd 1 2
  change 0 < secondInvariantOfThree block
  rw [secondInvariantOfThree, h02sym, h12sym]
  nlinarith

/-- **EVERY CANONICAL ACTIVE TRIPLE OF A PRIMITIVE `(5,3)` TIE HAS POSITIVE
CHART COFACTOR.** -/
theorem secondInvariant_relabeledFiveThreeActiveTriple_pos
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (active : Fin 8) :
    0 < secondInvariantOfThree
      (projectionBlockGap design
        (relabeledFiveThreeActiveTriple relabel active)
        (relabeledFiveThreeActiveTriple_card_three relabel active)) := by
  let selected := relabeledFiveThreeActiveTriple relabel active
  let hcard := relabeledFiveThreeActiveTriple_card_three relabel active
  have hdominates : Dominates design selected :=
    dominates_relabeledFiveThreeActiveTriple
      design htie hprimitive relabel pattern active
  have hlabels : selected.orderEmbOfFin hcard 0
      ≠ selected.orderEmbOfFin hcard 1 :=
    (selected.orderEmbOfFin hcard).injective.ne (by decide)
  exact secondInvariant_projectionBlockGap_pos_of_dominates_of_pair
    design selected hcard hdominates
      (pairGapMinor_pos_of_isTie_fiveThree design htie hprimitive hlabels)

/-- The positive conversion from chart tangent slope to physical determinant
slope on one canonical active triple. -/
noncomputable def fiveThreeActiveDeterminantScale
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (active : Fin 8) : ℝ :=
  secondInvariantOfThree
      (projectionBlockGap design
        (relabeledFiveThreeActiveTriple relabel active)
        (relabeledFiveThreeActiveTriple_card_three relabel active))
    / (∏ label ∈ relabeledFiveThreeActiveTriple relabel active,
        design.weight label)

theorem fiveThreeActiveDeterminantScale_pos
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (active : Fin 8) :
    0 < fiveThreeActiveDeterminantScale design relabel active := by
  rw [fiveThreeActiveDeterminantScale]
  exact div_pos
    (secondInvariant_relabeledFiveThreeActiveTriple_pos
      design htie hprimitive relabel pattern active)
    (Finset.prod_pos fun label _ => design.weight_pos label)

/-- The physical line-pair determinant coefficient, expressed in chart-slope
units.  Blocks avoiding `target` have zero split profile. -/
noncomputable def fiveThreeFullSplitDetProfile
    (design : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5))
    (target : Fin 5) (velocity : Fin 3 → ℝ) (active : Fin 8) : ℝ :=
  if target ∈ relabeledFiveThreeActiveTriple relabel active then
    Matrix.trace
      ((subsetSum design (relabeledFiveThreeActiveTriple relabel active) - 1).adjugate
        * linePairForm (design.atom target) velocity)
      / fiveThreeActiveDeterminantScale design relabel active
  else 0

theorem trace_activeAdjugate_linePairForm_eq_scale_mul_profile
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (target : Fin 5) (velocity : Fin 3 → ℝ) (active : Fin 8)
    (hmem : target ∈ relabeledFiveThreeActiveTriple relabel active) :
    Matrix.trace
      ((subsetSum design (relabeledFiveThreeActiveTriple relabel active) - 1).adjugate
        * linePairForm (design.atom target) velocity)
      = fiveThreeActiveDeterminantScale design relabel active
          * fiveThreeFullSplitDetProfile design relabel target velocity active := by
  rw [fiveThreeFullSplitDetProfile, if_pos hmem]
  field_simp [(fiveThreeActiveDeterminantScale_pos
    design htie hprimitive relabel pattern active).ne']

/-- Positive per-block determinant scales preserve the strict two-sided
stationary escape. -/
theorem exists_positive_scaled_twoSidedSlope_of_strictBalance
    {index : Type*} [Fintype index]
    (multiplier commonSlope splitSlope determinantScale : index → ℝ)
    (hmultiplierPos : ∀ active, 0 < multiplier active)
    (hscalePos : ∀ active, 0 < determinantScale active)
    (hbalance : ∑ active, multiplier active * commonSlope active = 0)
    (hlive : ∃ active, splitSlope active ≠ 0)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor) :
    ∃ active,
      0 < determinantScale active
          * (commonSlope active + plusFactor * splitSlope active)
        ∨ 0 < determinantScale active
          * (commonSlope active - minusFactor * splitSlope active) := by
  obtain ⟨active, hplus | hminus⟩ :=
    exists_positive_twoSidedSlope_of_strictBalance
      multiplier commonSlope splitSlope hmultiplierPos hbalance hlive
        hplusFactor hminusFactor
  · exact ⟨active, Or.inl (mul_pos (hscalePos active) hplus)⟩
  · exact ⟨active, Or.inr (mul_pos (hscalePos active) hminus)⟩

end Gtz
