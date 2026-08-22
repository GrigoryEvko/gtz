/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Design.DiamondLeverage
import Gtz.Quantitative.ExtremalBasisActivity
import Gtz.Quantitative.UniformWeightTie
import Gtz.Wave.TieConstraintIntersectionKFour
import Gtz.Wave.DualityScalarCeiling
import Gtz.Wave.GapDeterminantWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# Three debts the fixture corpus carried

Each item here is one step from a landed theorem, and each was owed.

The split diamond had no heaviness statement even though its seven-atom sibling
has one and its atoms are the diamond's own.  The `K4` design had no tie verdict
even though its star dominates strictly and its twin `Gtz.graphicKFourDesign`
carries the verdict.  And the uniform tie had none of the three uniform readings,
although its weights meet their hypothesis definitionally.

The third item is the one that matters.  The duality spine reduces the hinge to
`det G < 125`, to `sum of leverages < 18`, and to a duality scalar below one.
`Gtz.uniformTieDesign` is a landed tie, and it sits at `125`, at `18` and at `1`
EXACTLY.  So all three thresholds are ATTAINED and not cleared, and only the
parallel pair keeps that design out of the primitive stratum.  A successor
reading the spine should see that on the shelf.
-/

namespace Gtz

open Matrix Finset

/-! ## Part 1 — the split diamond is all-heavy -/

/-- Every atom of the split diamond is a diamond atom, read through the
splitting map. -/
theorem sixSplitDiamondDesign_atom_eq (atomIndex : Fin 6) :
    sixSplitDiamondDesign.atom atomIndex
      = diamondDesign.atom (sixIntoFiveDiamond atomIndex) := rfl

/-- **THE SPLIT DIAMOND IS ALL-HEAVY.**  Its six atoms are the diamond's five,
with the spine repeated, and the diamond is all-heavy. -/
theorem sixSplitDiamondDesign_allHeavy : AllHeavy sixSplitDiamondDesign := by
  intro atomIndex
  rw [sixSplitDiamondDesign_atom_eq]
  exact diamondDesign_allHeavy _

/-! ## Part 2 — the `K4` design is not a tie -/

/-- **THE `K4` DESIGN IS NOT A TIE.**  Its star dominates strictly, and a tie
admits no strict dominator.  The twin `Gtz.graphicKFourDesign` already carries
this verdict, and the two designs are proved equal. -/
theorem not_isTie_kFourDesign : ¬ IsTie kFourDesign := fun htie =>
  htie.2 ({0, 2, 4} : Finset (Fin 6)) (by decide) posDef_gap_kFourDesign_star

/-! ## Part 3 — the uniform tie sits on all three duality thresholds -/

/-- The uniform tie carries the uniform weight in the shape the duality laws
ask for. -/
theorem uniformTieDesign_weight_eq_inv (atomIndex : Fin 6) :
    uniformTieDesign.weight atomIndex = ((6 : ℕ) : ℝ)⁻¹ := by
  rw [uniformTieDesign_weight]
  norm_num

/-- **THE GAP DETERMINANT OF THE UNIFORM TIE IS EXACTLY `125`.**  The duality
spine closes the hinge from `det G < 125` at every primitive tie.  This landed
tie sits on the threshold. -/
theorem det_totalGap_uniformTieDesign : (totalGap uniformTieDesign).det = 125 := by
  rw [det_totalGap_of_uniform uniformTieDesign uniformTieDesign_weight_eq_inv]
  norm_num

/-- **THE LEVERAGE TOTAL OF THE UNIFORM TIE IS EXACTLY `18`.**  The window closes
the hinge from a leverage total below `18`.  This landed tie sits on the
threshold. -/
theorem sum_leverage_uniformTieDesign :
    (∑ label, leverageOf (uniformTieDesign.atom label)) = 18 := by
  rw [sum_leverage_of_uniform uniformTieDesign uniformTieDesign_weight_eq_inv]
  norm_num

/-- **THE DUALITY SCALAR OF THE UNIFORM TIE IS EXACTLY `1`.**  The reduction
closes the hinge from a scalar below one at every primitive tie.  This landed tie
sits on the threshold, so the reduction has no slack at the uniform locus. -/
theorem dualityScalar_uniformTieDesign : dualityScalar uniformTieDesign = 1 :=
  dualityScalar_of_uniform uniformTieDesign (by norm_num)
    uniformTieDesign_weight_eq_inv (by norm_num)

/-- **THE THREE THRESHOLDS ARE ATTAINED, NOT CLEARED.**  One landed tie carries
all three duality readings at their exact threshold values.  Only its parallel
pair keeps it out of the primitive stratum. -/
theorem uniformTieDesign_attains_all_three_thresholds :
    IsTie uniformTieDesign
      ∧ (totalGap uniformTieDesign).det = 125
      ∧ (∑ label, leverageOf (uniformTieDesign.atom label)) = 18
      ∧ dualityScalar uniformTieDesign = 1 :=
  ⟨uniformTieDesign_isTie, det_totalGap_uniformTieDesign, sum_leverage_uniformTieDesign,
    dualityScalar_uniformTieDesign⟩

end Gtz
