/-
# Exact same-weight recentering through a four-three tie

The explicit corank-one simplex tie exists over every positive four-weight
vector.  Same-weight rigidity identifies any base `(4,3)` tie with that
section up to fixed row signs.  Applying the same signs along a nearby weight
path gives an exact tie baseline in the original gauge.
-/
import Gtz.Wave.CorankOneTieSameWeightRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset Filter Topology

/-- Choice-free projection formula for the explicit corank-one simplex tie. -/
theorem projectionOfDesign_simplexTieDesign_apply
    {k : ℕ} (weight : Fin (k+1) → ℝ) (hk : 1 ≤ k)
    (hpos : ∀ c, 0 < weight c) (hsum : ∑ c, weight c = 1)
    (first second : Fin (k+1)) :
    projectionOfDesign (simplexTieDesign weight hk hpos hsum) first second
      = (if first = second then (1 : ℝ) else 0)
          - tieDefect weight first*tieDefect weight second := by
  rw [projectionOfDesign_apply]
  change Real.sqrt (weight first)*Real.sqrt (weight second)
      * (simplexTieAtom weight first ⬝ᵥ simplexTieAtom weight second) = _
  rw [dotProduct_simplexTieAtom weight hk hpos hsum]
  have hfirstRoot : Real.sqrt (weight first) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos first)).ne'
  have hsecondRoot : Real.sqrt (weight second) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos second)).ne'
  field_simp [hfirstRoot, hsecondRoot]

/-- Sign-flipping atoms conjugates the projection by the sign diagonal. -/
theorem projectionOfDesign_signFlipDesign
    {size rank : ℕ} (design : WeightedDesign size rank)
    (sign : Fin size → ℝ) (hsign : ∀ label, sign label ^ 2 = 1) :
    projectionOfDesign (signFlipDesign design sign hsign)
      = signedRelabelMatrix (Equiv.refl (Fin size)) sign
          (projectionOfDesign design) := by
  ext row column
  rw [signedRelabelMatrix, projectionOfDesign_apply,
    projectionOfDesign_apply]
  change Real.sqrt (design.weight row)*Real.sqrt (design.weight column)
        * ((sign row • design.atom row) ⬝ᵥ
          (sign column • design.atom column))
      = sign row*sign column*
          (Real.sqrt (design.weight row)*Real.sqrt (design.weight column)
            * (design.atom row ⬝ᵥ design.atom column))
  rw [smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-- **EVERY CONVERGENT FOUR-POINT PATH CAN BE RECENTERED BY EXACT
SAME-WEIGHT TOTAL TIES.** -/
theorem exists_original_sameWeightTie_recenter_fourThree
    (base : WeightedDesign 4 3) (hbaseTie : IsTie base)
    (next : ℕ → WeightedDesign 4 3)
    (hweight : Tendsto (fun n => (next n).weight)
      atTop (nhds base.weight))
    (hprojection : Tendsto (fun n => projectionOfDesign (next n))
      atTop (nhds (projectionOfDesign base))) :
    ∃ tiePath : ℕ → WeightedDesign 4 3,
      (∀ n, IsTie (tiePath n))
        ∧ (∀ n, (tiePath n).weight = (next n).weight)
        ∧ Tendsto (fun n => projectionOfDesign (next n)
            - projectionOfDesign (tiePath n)) atTop (nhds 0)
        ∧ (∀ n (selected : Finset (Fin 4)), selected.card = 3 →
          (subsetSum (tiePath n) selected-1).det = 0) := by
  let sectionBase := simplexTieDesign base.weight (by norm_num)
    base.weight_pos base.weight_sum_one
  have hsectionBaseTie : IsTie sectionBase :=
    simplexTieDesign_isTie base.weight (by norm_num)
      base.weight_pos base.weight_sum_one
  obtain ⟨sign, hsign, hbaseProjection⟩ :=
    exists_sign_projection_eq_of_isTie_fourThree_sameWeight
      base sectionBase hbaseTie hsectionBaseTie rfl
  let canonicalTie : ℕ → WeightedDesign 4 3 := fun n =>
    simplexTieDesign (next n).weight (by norm_num)
      (next n).weight_pos (next n).weight_sum_one
  let tiePath : ℕ → WeightedDesign 4 3 := fun n =>
    signFlipDesign (canonicalTie n) sign hsign
  have hsectionProjection : Tendsto
      (fun n => projectionOfDesign (canonicalTie n))
      atTop (nhds (projectionOfDesign sectionBase)) := by
    apply tendsto_pi_nhds.mpr
    intro row
    apply tendsto_pi_nhds.mpr
    intro column
    have hdefectRow := Gtz.Tendsto.tieDefect hweight row
    have hdefectColumn := Gtz.Tendsto.tieDefect hweight column
    have hentry : Tendsto
        (fun n => (if row = column then (1 : ℝ) else 0)
          - tieDefect (next n).weight row*tieDefect (next n).weight column)
        atTop (nhds ((if row = column then (1 : ℝ) else 0)
          - tieDefect base.weight row*tieDefect base.weight column)) :=
      tendsto_const_nhds.sub (hdefectRow.mul hdefectColumn)
    simpa only [canonicalTie, sectionBase,
      projectionOfDesign_simplexTieDesign_apply] using hentry
  have hgaugedProjection : Tendsto
      (fun n => projectionOfDesign
        (signFlipDesign (next n) sign hsign))
      atTop (nhds (projectionOfDesign sectionBase)) := by
    have hraw := Gtz.Tendsto.signedRelabelMatrix hprojection
      (Equiv.refl (Fin 4)) sign
    rw [hbaseProjection] at hraw
    simpa only [projectionOfDesign_signFlipDesign] using hraw
  have hcanonicalResidual : Tendsto
      (fun n => projectionOfDesign (signFlipDesign (next n) sign hsign)
        - projectionOfDesign (canonicalTie n)) atTop (nhds 0) := by
    simpa only [sub_self] using hgaugedProjection.sub hsectionProjection
  have hinverseResidual := Gtz.Tendsto.signedRelabelMatrix
    hcanonicalResidual (Equiv.refl (Fin 4)) sign
  have hresidualEq (n : ℕ) :
      signedRelabelMatrix (Equiv.refl (Fin 4)) sign
        (projectionOfDesign (signFlipDesign (next n) sign hsign)
          - projectionOfDesign (canonicalTie n))
        = projectionOfDesign (next n)-projectionOfDesign (tiePath n) := by
    rw [signedRelabelMatrix_sub]
    rw [projectionOfDesign_signFlipDesign]
    have hinverseNext := signedRelabelMatrix_inverse
      (Equiv.refl (Fin 4)) sign hsign (projectionOfDesign (next n))
    have hinverseNext' :
        signedRelabelMatrix (Equiv.refl (Fin 4)) sign
            (signedRelabelMatrix (Equiv.refl (Fin 4)) sign
              (projectionOfDesign (next n)))
          = projectionOfDesign (next n) := by
      simp only [Equiv.refl_symm] at hinverseNext
      have hcomp : sign ∘ (Equiv.refl (Fin 4)) = sign := by rfl
      rw [hcomp] at hinverseNext
      exact hinverseNext
    change signedRelabelMatrix (Equiv.refl (Fin 4)) sign
          (signedRelabelMatrix (Equiv.refl (Fin 4)) sign
            (projectionOfDesign (next n)))
        - signedRelabelMatrix (Equiv.refl (Fin 4)) sign
            (projectionOfDesign (canonicalTie n))
      = projectionOfDesign (next n)-projectionOfDesign (tiePath n)
    rw [show projectionOfDesign (tiePath n)
        = signedRelabelMatrix (Equiv.refl (Fin 4)) sign
            (projectionOfDesign (canonicalTie n)) by
      exact projectionOfDesign_signFlipDesign (canonicalTie n) sign hsign]
    simpa only [Function.comp_apply] using congrArg
      (fun matrix => matrix-signedRelabelMatrix (Equiv.refl (Fin 4)) sign
        (projectionOfDesign (canonicalTie n))) hinverseNext'
  have hresidual : Tendsto
      (fun n => projectionOfDesign (next n)-projectionOfDesign (tiePath n))
      atTop (nhds 0) := by
    have hzero : signedRelabelMatrix (Equiv.refl (Fin 4)) sign
        (0 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
      ext row column
      simp [signedRelabelMatrix]
    rw [hzero] at hinverseResidual
    exact hinverseResidual.congr' (Filter.Eventually.of_forall hresidualEq)
  refine ⟨tiePath, ?_, ?_, hresidual, ?_⟩
  · intro n
    exact (isTie_signFlipDesign_iff (canonicalTie n) sign hsign).mpr
      (simplexTieDesign_isTie (next n).weight (by norm_num)
        (next n).weight_pos (next n).weight_sum_one)
  · intro n
    simpa only [canonicalTie, simplexTieDesign_weight] using
      signFlipDesign_weight (canonicalTie n) sign hsign
  · intro n selected hcard
    change (subsetSum (signFlipDesign (canonicalTie n) sign hsign)
      selected-1).det = 0
    rw [subsetSum_signFlipDesign]
    exact gapDet_eq_zero_of_dominates_of_isTie
      (canonicalTie n)
      (simplexTieDesign_isTie (next n).weight (by norm_num)
        (next n).weight_pos (next n).weight_sum_one)
      hcard
      (tieAtFourThree_isTotal (canonicalTie n)
        (simplexTieDesign_isTie (next n).weight (by norm_num)
          (next n).weight_pos (next n).weight_sum_one) hcard).1

end Gtz
