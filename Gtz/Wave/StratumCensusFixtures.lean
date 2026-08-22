/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.KOneRealPredicate
import Gtz.Wave.CorankStratumCollapse
import Gtz.Quantitative.ChartInstances

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The dominator type of a design, read off the pair minors alone

`Gtz.tripleStratum_trichotomy` splits a dominating triple by how many of its
three inside pair minors vanish.  The corner branch needs three vanishing
minors, and `Gtz.HasKOneDominator` needs one.  So a design whose pair minors
never vanish carries neither, and every one of its dominating triples is smooth,
whatever the dominating set turns out to be.

That removes the twenty-triple enumeration from the census.  The type of every
dominator follows from the fifteen pair minors, and those are one Gram away.

This module lands the shortcut and the first instance.  The split tetrahedron
of `Gtz.chartSplitSixDesign` carries every leverage at three and every pairing
at three or at minus one, so its pair minors are minus five or three and never
zero.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the shortcut -/

/-- **A DESIGN WITH NO VANISHING PAIR MINOR HAS NO `K1` DOMINATOR.**  The middle
clause of the predicate asks the live pair to vanish. -/
theorem not_hasKOneDominator_of_forall_pairGapMinor_ne_zero (D : WeightedDesign m 3)
    (hne : ∀ x y : Fin m, x ≠ y → pairGapMinor (D.atom x) (D.atom y) ≠ 0) :
    ¬ HasKOneDominator D := by
  rintro ⟨erased, liveLeft, liveRight, -, -, hlive, -, hzero, -, -⟩
  exact hne liveLeft liveRight hlive hzero

/-- **AND IT HAS NO CORNER DOMINATOR EITHER.**  The corner branch of the
trichotomy asks all three inside pair minors to vanish, so it is unreachable and
two of the three are strictly positive.

This is the trichotomy with its first branch deleted. -/
theorem two_pairGapMinor_pos_of_forall_ne_zero (D : WeightedDesign m 3)
    (hheavy : AllHeavy D)
    (hne : ∀ x y : Fin m, x ≠ y → pairGapMinor (D.atom x) (D.atom y) ≠ 0)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates D ({x, y, z} : Finset (Fin m))) :
    (0 < pairGapMinor (D.atom x) (D.atom y) ∧ 0 < pairGapMinor (D.atom x) (D.atom z))
      ∨ (0 < pairGapMinor (D.atom x) (D.atom y) ∧ 0 < pairGapMinor (D.atom y) (D.atom z))
      ∨ (0 < pairGapMinor (D.atom x) (D.atom z)
          ∧ 0 < pairGapMinor (D.atom y) (D.atom z)) := by
  rcases tripleStratum_trichotomy D hheavy hxy hxz hyz hdom with hcorner | hrest
  · exact absurd hcorner.1 (hne x y hxy)
  · exact hrest

/-! ## Part 2 — the split tetrahedron -/

/-- Every atom of the split tetrahedron carries leverage three. -/
theorem chartSplitSixDesign_leverage (label : Fin 6) :
    leverageOf (chartSplitSixDesign.atom label) = 3 := by
  rw [leverageOf_eq_dotProduct, chartSplitSixDesign_atom_dotProduct, chartSplitSixPairing]
  simp

/-- The split tetrahedron is all-heavy. -/
theorem chartSplitSixDesign_allHeavy : AllHeavy chartSplitSixDesign := by
  intro label
  rw [chartSplitSixDesign_leverage]
  norm_num

/-- **NO PAIR MINOR OF THE SPLIT TETRAHEDRON VANISHES.**  Every leverage is
three, so every pair minor is four less the squared pairing, and the pairing is
three or minus one.  The two values are minus five and three. -/
theorem chartSplitSixDesign_pairGapMinor_ne_zero (x y : Fin 6) :
    pairGapMinor (chartSplitSixDesign.atom x) (chartSplitSixDesign.atom y) ≠ 0 := by
  rw [pairGapMinor, chartSplitSixDesign_leverage, chartSplitSixDesign_leverage,
    chartSplitSixDesign_atom_dotProduct, chartSplitSixPairing]
  by_cases hsame : splitTetraDirIndex x = splitTetraDirIndex y
  · simp only [hsame, ↓reduceIte]; norm_num
  · simp only [hsame, ↓reduceIte]; norm_num

/-- **THE SPLIT TETRAHEDRON HAS NO `K1` DOMINATOR.**  This is the first
dominator-type verdict at a landed design. -/
theorem not_hasKOneDominator_chartSplitSixDesign :
    ¬ HasKOneDominator chartSplitSixDesign :=
  not_hasKOneDominator_of_forall_pairGapMinor_ne_zero chartSplitSixDesign
    fun x y _ => chartSplitSixDesign_pairGapMinor_ne_zero x y

/-- **AND NO CORNER DOMINATOR.**  At every dominating triple two of the three
inside pair minors are strictly positive, so every dominator is smooth. -/
theorem chartSplitSixDesign_two_pairGapMinor_pos {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : Dominates chartSplitSixDesign ({x, y, z} : Finset (Fin 6))) :
    (0 < pairGapMinor (chartSplitSixDesign.atom x) (chartSplitSixDesign.atom y)
        ∧ 0 < pairGapMinor (chartSplitSixDesign.atom x) (chartSplitSixDesign.atom z))
      ∨ (0 < pairGapMinor (chartSplitSixDesign.atom x) (chartSplitSixDesign.atom y)
        ∧ 0 < pairGapMinor (chartSplitSixDesign.atom y) (chartSplitSixDesign.atom z))
      ∨ (0 < pairGapMinor (chartSplitSixDesign.atom x) (chartSplitSixDesign.atom z)
        ∧ 0 < pairGapMinor (chartSplitSixDesign.atom y) (chartSplitSixDesign.atom z)) :=
  two_pairGapMinor_pos_of_forall_ne_zero chartSplitSixDesign chartSplitSixDesign_allHeavy
    (fun x y _ => chartSplitSixDesign_pairGapMinor_ne_zero x y) hxy hxz hyz hdom

end Gtz
