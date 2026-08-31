/-
# Same-weight tie recentering in the original five labels

The canonical tie section is built after one fixed relabel/sign gauge.  Apply
the inverse gauge to obtain an exact tie path in the original labels.  It has
the same weights as the given path, its projection residual tends to zero,
and the eight active gaps selected by the original oriented data vanish
exactly at every point.
-/
import Gtz.Wave.FiveThreeTieSectionActiveGaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset Filter Topology

/-- Applying the inverse signed relabeling recovers the original matrix. -/
theorem signedRelabelMatrix_inverse
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1)
    (matrix : Matrix (Fin size) (Fin size) ℝ) :
    signedRelabelMatrix relabel.symm (sign ∘ relabel.symm)
        (signedRelabelMatrix relabel sign matrix) = matrix := by
  ext row column
  rw [signedRelabelMatrix, signedRelabelMatrix]
  simp only [Function.comp_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  have hrow := hsign (relabel.symm row)
  have hcolumn := hsign (relabel.symm column)
  rw [pow_two] at hrow hcolumn
  calc
    sign (relabel.symm row) * sign (relabel.symm column)
          * (sign (relabel.symm row) * sign (relabel.symm column)
            * matrix row column)
        = (sign (relabel.symm row) * sign (relabel.symm row))
            * (sign (relabel.symm column) * sign (relabel.symm column))
            * matrix row column := by ring
    _ = matrix row column := by simp [hrow, hcolumn]

/-- Relabeling a mapped finset back by the inverse permutation recovers it. -/
theorem Finset.map_equiv_inverse
    {size : ℕ} (relabel : Equiv.Perm (Fin size))
    (selected : Finset (Fin size)) :
    (selected.map relabel.toEmbedding).map relabel.symm.toEmbedding
      = selected := by
  ext label
  simp

/-- **EXACT SAME-WEIGHT RECENTERING IN THE ORIGINAL GAUGE.** -/
theorem FiveThreeOrientedCheckerboardData.exists_original_sameWeightTie_recenter
    {base : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData base)
    (next : ℕ → WeightedDesign 5 3)
    (hweight : Tendsto (fun n => (next n).weight)
      atTop (nhds base.weight))
    (hprojection : Tendsto (fun n => projectionOfDesign (next n))
      atTop (nhds (projectionOfDesign base))) :
    ∃ tiePath : ℕ → WeightedDesign 5 3,
      (∀ n, IsTie (tiePath n))
        ∧ (∀ n, (tiePath n).weight = (next n).weight)
        ∧ Tendsto (fun n => projectionOfDesign (next n)
            - projectionOfDesign (tiePath n)) atTop (nhds 0)
        ∧ (∀ n active,
          (subsetSum (tiePath n)
            (relabeledFiveThreeActiveTriple data.relabel active)-1).det = 0) := by
  obtain ⟨sign, hsign, hbaseProjection⟩ := data.exists_primalSectionSign
  let canonicalWeight : ℕ → Fin 5 → ℝ := fun n slot =>
    (next n).weight (data.relabel slot)
  have hcanonicalPos : ∀ n slot, 0 < canonicalWeight n slot := by
    intro n slot
    exact (next n).weight_pos (data.relabel slot)
  have hcanonicalSum : ∀ n, ∑ slot, canonicalWeight n slot = 1 := by
    intro n
    dsimp only [canonicalWeight]
    rw [Equiv.sum_comp]
    exact (next n).weight_sum_one
  let canonicalTie : ℕ → WeightedDesign 5 3 := fun n =>
    fiveThreePrimalTieSection (canonicalWeight n)
      (hcanonicalPos n) (hcanonicalSum n)
  let inverseSign : Fin 5 → ℝ := sign ∘ data.relabel.symm
  have hinverseSignSq : ∀ label, inverseSign label ^ 2 = 1 := by
    intro label
    exact hsign (data.relabel.symm label)
  let tiePath : ℕ → WeightedDesign 5 3 := fun n =>
    signFlipDesign (relabelDesign (canonicalTie n) data.relabel.symm)
      inverseSign hinverseSignSq
  have hcanonicalWeight : Tendsto canonicalWeight atTop
      (nhds data.canonicalSharpWeight) := by
    apply tendsto_pi_nhds.mpr
    intro slot
    change Tendsto (fun n => (next n).weight (data.relabel slot)) atTop
      (nhds (base.weight (data.relabel slot)))
    exact hweight.apply_nhds (data.relabel slot)
  have hsectionProjection : Tendsto
      (fun n => projectionOfDesign (canonicalTie n)) atTop
      (nhds (projectionOfDesign
        (fiveThreePrimalTieSection data.canonicalSharpWeight
          data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum))) := by
    simpa only [canonicalTie] using
      tendsto_projectionOfDesign_fiveThreePrimalTieSection
        hcanonicalWeight hcanonicalPos hcanonicalSum
        data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum
  have hgaugedProjection : Tendsto
      (fun n => projectionOfDesign
        (signFlipDesign (relabelDesign (next n) data.relabel) sign hsign))
      atTop
      (nhds (projectionOfDesign
        (fiveThreePrimalTieSection data.canonicalSharpWeight
          data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum))) := by
    have hraw := Gtz.Tendsto.signedRelabelMatrix
      hprojection data.relabel sign
    rw [hbaseProjection] at hraw
    simpa only [projectionOfDesign_signFlip_relabelDesign] using hraw
  have hcanonicalResidual : Tendsto
      (fun n => projectionOfDesign
          (signFlipDesign (relabelDesign (next n) data.relabel) sign hsign)
        - projectionOfDesign (canonicalTie n)) atTop (nhds 0) := by
    simpa only [sub_self] using hgaugedProjection.sub hsectionProjection
  have hinverseResidual := Gtz.Tendsto.signedRelabelMatrix
    hcanonicalResidual data.relabel.symm inverseSign
  have hresidualEq (n : ℕ) :
      signedRelabelMatrix data.relabel.symm inverseSign
        (projectionOfDesign
            (signFlipDesign (relabelDesign (next n) data.relabel) sign hsign)
          - projectionOfDesign (canonicalTie n))
        = projectionOfDesign (next n)-projectionOfDesign (tiePath n) := by
    rw [signedRelabelMatrix_sub,
      projectionOfDesign_signFlip_relabelDesign,
      signedRelabelMatrix_inverse data.relabel sign hsign]
    change _ - signedRelabelMatrix data.relabel.symm inverseSign
        (projectionOfDesign (canonicalTie n)) = _
    rw [← projectionOfDesign_signFlip_relabelDesign]
  have hresidual : Tendsto
      (fun n => projectionOfDesign (next n)-projectionOfDesign (tiePath n))
      atTop (nhds 0) := by
    have hzero : signedRelabelMatrix data.relabel.symm inverseSign
        (0 : Matrix (Fin 5) (Fin 5) ℝ) = 0 := by
      ext row column
      simp [signedRelabelMatrix]
    rw [hzero] at hinverseResidual
    exact hinverseResidual.congr' (Filter.Eventually.of_forall fun n =>
      hresidualEq n)
  refine ⟨tiePath, ?_, ?_, hresidual, ?_⟩
  · intro n
    exact (isTie_signFlipDesign_iff
      (relabelDesign (canonicalTie n) data.relabel.symm)
      inverseSign hinverseSignSq).mpr
        ((isTie_relabelDesign_iff (canonicalTie n) data.relabel.symm).mpr
          (fiveThreePrimalTieSection_isTie
            (canonicalWeight n) (hcanonicalPos n) (hcanonicalSum n)))
  · intro n
    funext label
    change (canonicalTie n).weight (data.relabel.symm label)
      = (next n).weight label
    rw [fiveThreePrimalTieSection_weight]
    change (next n).weight (data.relabel (data.relabel.symm label))
      = (next n).weight label
    rw [Equiv.apply_symm_apply]
  · intro n active
    change (subsetSum
      (signFlipDesign (relabelDesign (canonicalTie n) data.relabel.symm)
        inverseSign hinverseSignSq)
      (relabeledFiveThreeActiveTriple data.relabel active)-1).det = 0
    rw [subsetSum_signFlipDesign, subsetSum_relabelDesign]
    have hmap :
        (relabeledFiveThreeActiveTriple data.relabel active).map
            data.relabel.symm.toEmbedding
          = fiveThreeActiveTriple active := by
      exact Finset.map_equiv_inverse data.relabel
        (fiveThreeActiveTriple active)
    rw [hmap]
    simpa only [canonicalTie] using
      fiveThreePrimalTieSection_active_gapDet_eq_zero
        (canonicalWeight n) (hcanonicalPos n) (hcanonicalSum n) active

end Gtz
