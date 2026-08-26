/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The corner axis calculus, entered from the design

`Gtz/Wave/CornerFormBridge.lean` produces `Gtz.CornerForm` from the design-level
corner equation.  A calculus of about thirty theorems rests on that form, and
until this module every one of them was stranded: each asked for the probe-level
form and for the unit axis in leverage vocabulary, and no caller holding a corner
could supply either.

This module spends the bridge.  Each theorem below takes the corner package that
the corner lane already writes everywhere,

  `hcard : C.card = 3`, `hlam : 0 ≤ lam`, `hunit : u ⬝ᵥ u = 1`,
  `hgap : subsetSum D C - 1 = lam • atomMatrix u`,
  three members `x y z` of `C`, distinct,

and returns the calculus conclusion on the three inside atoms.  Two lines
discharge the two standing hypotheses of every consumer:

* `Gtz.cornerForm_of_corner_mem` gives `Gtz.CornerForm`,
* `Gtz.leverageOf_eq_one_of_dotProduct_self_eq_one` gives `leverageOf u = 1`.

## The three inside pair minors arrive with the package

A whole group of consumers also asks that the inside pair minors vanish.  At a
corner they do, by `Gtz.pairGapMinor_eq_zero_of_rankOneGap`, so that group is
free as well.  Section 4 lands it.

## What this module does NOT land

Six consumers of the corner form need data that no corner package supplies.
`Gtz.cornerForm_exists_inadmissible_mixed` and
`Gtz.cornerForm_exists_admissible_mixed` need a sign on the outside atom's axis
mass.  `Gtz.cornerForm_isTie_sixSet_bound` and its invariant sibling need ten
determinant refusals on triples that are not two-inside, and a tie alone does not
give them.  `Gtz.corner_column_exists_tripleGapDet_pos_closed` and
`Gtz.corner_column_exists_posDef_closed` need a strict sign on an outside pair
column, and the second also needs the OUTSIDE pair to be admissible.  A corner
kills the three inside edges only.  Those six stay stranded, and the missing fact
in each case is named above.
-/
import Gtz.Wave.CornerStratumBridge
import Gtz.Wave.CornerSizeLaw
import Gtz.Wave.OppositeHornSelect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The two standing hypotheses, discharged once -/

/-- The corner form on three named members of a corner, in the shape the calculus
consumes.  This is `Gtz.cornerForm_of_corner_mem` under the name the corollaries
below use. -/
theorem cornerPackage_cornerForm (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    CornerForm (D.atom x) (D.atom y) (D.atom z) u lam :=
  cornerForm_of_corner_mem D hcard hgap hx hy hz hxy hxz hyz

/-! ## 2. The readings that need no unit axis -/

/-- **THE INSIDE TRIPLE READS EVERY PROBE.**  At a corner the three inside atoms
read any vector by its leverage plus the scale times the squared axis reading. -/
theorem corner_atom_reading (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (w : Fin 3 → ℝ) :
    (D.atom x ⬝ᵥ w) ^ 2 + (D.atom y ⬝ᵥ w) ^ 2 + (D.atom z ⬝ᵥ w) ^ 2
      = leverageOf w + lam * (u ⬝ᵥ w) ^ 2 :=
  cornerForm_atom_reading (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz) w

/-- **THE POLARIZED READING.**  The corner form at two probes. -/
theorem corner_polarized (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (v w : Fin 3 → ℝ) :
    (D.atom x ⬝ᵥ v) * (D.atom x ⬝ᵥ w) + (D.atom y ⬝ᵥ v) * (D.atom y ⬝ᵥ w)
        + (D.atom z ⬝ᵥ v) * (D.atom z ⬝ᵥ w)
      = v ⬝ᵥ w + lam * ((u ⬝ᵥ v) * (u ⬝ᵥ w)) :=
  cornerForm_polarized (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz) v w

/-- **THE BRACKET TOTAL.**  The three inside brackets against a fixed pair total
the pair wedge plus the scale times the axis bracket. -/
theorem corner_bracket_total (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a b : Fin 3 → ℝ) :
    tripleBracket a b (D.atom x) ^ 2 + tripleBracket a b (D.atom y) ^ 2
        + tripleBracket a b (D.atom z) ^ 2
      = pairWedge a b + lam * tripleBracket a b u ^ 2 :=
  cornerForm_bracket_total (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz) a b

/-- **THE AXIS BRACKET, ISOLATED.** -/
theorem corner_axisBracket_eq (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a b : Fin 3 → ℝ) :
    lam * tripleBracket a b u ^ 2
      = tripleBracket a b (D.atom x) ^ 2 + tripleBracket a b (D.atom y) ^ 2
        + tripleBracket a b (D.atom z) ^ 2 - pairWedge a b :=
  cornerForm_axisBracket_eq (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz) a b

/-! ## 3. The readings that need the unit axis -/

/-- **THE AXIS READING TOTAL.**  The three inside axis readings total `1 + lam`. -/
theorem corner_axis_reading (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (D.atom x ⬝ᵥ u) ^ 2 + (D.atom y ⬝ᵥ u) ^ 2 + (D.atom z ⬝ᵥ u) ^ 2 = 1 + lam :=
  cornerForm_axis_reading (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)

/-- **THE TRACE LAW.**  The three inside leverages total `3 + lam`. -/
theorem corner_leverage_total (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z) = 3 + lam :=
  cornerForm_leverage_total (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)

/-- **THE AXIS CROSS TOTAL.**  The three brackets of the axis with an outside atom
total that atom's leverage less its squared axis reading. -/
theorem corner_axisCross_total (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    tripleBracket u gd (D.atom x) ^ 2 + tripleBracket u gd (D.atom y) ^ 2
        + tripleBracket u gd (D.atom z) ^ 2
      = leverageOf gd - (u ⬝ᵥ gd) ^ 2 :=
  cornerForm_axisCross_total (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit) gd

/-- **THE MIXED WEDGE TOTAL.** -/
theorem corner_mixed_wedge_total (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    pairWedge (D.atom x) gd + pairWedge (D.atom y) gd + pairWedge (D.atom z) gd
      = (2 + lam) * leverageOf gd - lam * (u ⬝ᵥ gd) ^ 2 :=
  cornerForm_mixed_wedge_total (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit) gd

/-- **THE MIXED PAIR MINOR TOTAL.**  The three minors of an outside atom against
the inside triple total a linear form in that atom's leverage and axis mass. -/
theorem corner_mixed_pairMinor_total (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    pairGapMinor (D.atom x) gd + pairGapMinor (D.atom y) gd + pairGapMinor (D.atom z) gd
      = (lam - 1) * leverageOf gd - lam * (u ⬝ᵥ gd) ^ 2 - lam :=
  cornerForm_mixed_pairMinor_total
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit) gd

/-- **THE INSIDE PAIR BRACKET TOTAL.** -/
theorem corner_insidePair_bracket_total (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    tripleBracket (D.atom x) gd (D.atom y) ^ 2
        + tripleBracket (D.atom x) gd (D.atom z) ^ 2
        + tripleBracket (D.atom y) gd (D.atom z) ^ 2
      = (1 + lam) * leverageOf gd - lam * (u ⬝ᵥ gd) ^ 2 :=
  cornerForm_insidePair_bracket_total
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit) gd

/-- **THE TWO-INSIDE DETERMINANT.** -/
theorem corner_twoInside_gapDet (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    tripleGapDet (D.atom x) (D.atom y) gd
      = - lam * tripleBracket (D.atom z) gd u ^ 2 - pairGapMinor (D.atom x) (D.atom y) :=
  cornerForm_twoInside_gapDet (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit) gd

/-- **THE INSIDE DETERMINANT IS THE NEGATED INSIDE MINOR.** -/
theorem corner_gapDet_eq_neg_pairGapMinor (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom z) = - pairGapMinor (D.atom x) (D.atom y) :=
  cornerForm_corner_gapDet_eq_neg_pairGapMinor
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)

/-- **THE THREE INSIDE MINORS AGREE.** -/
theorem corner_insidePair_pairGapMinor_eq (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairGapMinor (D.atom x) (D.atom y) = pairGapMinor (D.atom x) (D.atom z)
      ∧ pairGapMinor (D.atom x) (D.atom y) = pairGapMinor (D.atom y) (D.atom z) :=
  cornerForm_insidePair_pairGapMinor_eq
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)

/-- **THE OUTSIDE ATOM AXIS MASS.** -/
theorem corner_outsideAtom_axisMass (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    lam * (u ⬝ᵥ gd) ^ 2
      = (lam - 1) * leverageOf gd - lam
        - (pairGapMinor (D.atom x) gd + pairGapMinor (D.atom y) gd
            + pairGapMinor (D.atom z) gd) :=
  cornerForm_outsideAtom_axisMass
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit) gd

/-- **THE COLUMN TOTAL AT AN OUTSIDE PAIR.** -/
theorem corner_tripleGapDet_column_total (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a b : Fin 3 → ℝ) :
    tripleGapDet a b (D.atom x) + tripleGapDet a b (D.atom y)
        + tripleGapDet a b (D.atom z)
      = (lam - 2) * pairGapMinor a b - (leverageOf a + leverageOf b - 2)
        + lam * pairAxisForm a b (u ⬝ᵥ a) (u ⬝ᵥ b) :=
  cornerForm_tripleGapDet_column_total
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit) a b

/-! ## 4. The group whose pair minors arrive with the corner -/

/-- **THE TWO-INSIDE DETERMINANT, PURE.**  At a corner the inside pair minor
vanishes, so the two-inside determinant is the axis bracket alone. -/
theorem corner_twoInside_gapDet_pure (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    tripleGapDet (D.atom x) (D.atom y) gd = - lam * tripleBracket (D.atom z) gd u ^ 2 :=
  cornerForm_twoInside_gapDet_pure
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hx hy hxy) gd

/-- **THE TWO-INSIDE DETERMINANT NEVER REPAYS.** -/
theorem corner_twoInside_gapDet_nonpos (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    tripleGapDet (D.atom x) (D.atom y) gd ≤ 0 :=
  cornerForm_twoInside_gapDet_nonpos
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hx hy hxy) hlam gd

/-- **THE ZERO TEST OF THE TWO-INSIDE DETERMINANT.** -/
theorem corner_twoInside_gapDet_eq_zero_iff (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    tripleGapDet (D.atom x) (D.atom y) gd = 0 ↔ tripleBracket (D.atom z) gd u = 0 :=
  cornerForm_twoInside_gapDet_eq_zero_iff
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam.le hunit hgap hx hy hxy) hlam gd

/-- **THE PAIR AXIS FORM AT AN INSIDE PAIR.** -/
theorem corner_pairAxisForm_eq_neg_axisBracket (D : WeightedDesign m 3)
    {C : Finset (Fin m)} (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    pairAxisForm (D.atom x) (D.atom y) (D.atom x ⬝ᵥ gd) (D.atom y ⬝ᵥ gd)
      = - lam * tripleBracket (D.atom z) gd u ^ 2 :=
  cornerForm_pairAxisForm_eq_neg_axisBracket
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hx hy hxy) gd

/-- **THE INSIDE ATOM AXIS MASS.**  The squared axis reading of an inside atom is
its leverage excess, scaled by `1 + lam`. -/
theorem corner_insideAtom_axisMass (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    lam * (u ⬝ᵥ D.atom x) ^ 2 = (1 + lam) * (leverageOf (D.atom x) - 1) :=
  cornerForm_insideAtom_axisMass
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hx hy hxy)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hx hz hxz)

/-- **THE WEDGE CEILING SLACK.** -/
theorem corner_wedgeCeiling_slack (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    tripleBracket (D.atom x) (D.atom y) (D.atom z) ^ 2 - pairWedge (D.atom x) (D.atom y)
        = lam * tripleBracket (D.atom x) (D.atom y) u ^ 2
      ∧ lam * tripleBracket (D.atom x) (D.atom y) u ^ 2 = leverageOf (D.atom z) - 1 :=
  cornerForm_wedgeCeiling_slack
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hx hy hxy)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hx hz hxz)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hy hz hyz)

/-- **THE THREE TWO-INSIDE DETERMINANTS AT ONE OUTSIDE ATOM.** -/
theorem corner_twoInside_gapDet_atom_total (D : WeightedDesign m 3) {C : Finset (Fin m)}
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) {x y z : Fin m}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (gd : Fin 3 → ℝ) :
    tripleGapDet (D.atom x) (D.atom y) gd + tripleGapDet (D.atom x) (D.atom z) gd
        + tripleGapDet (D.atom y) (D.atom z) gd
      = - lam * (leverageOf gd - (u ⬝ᵥ gd) ^ 2) :=
  cornerForm_twoInside_gapDet_atom_total
    (cornerPackage_cornerForm D hcard hgap hx hy hz hxy hxz hyz)
    (leverageOf_eq_one_of_dotProduct_self_eq_one hunit)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hx hy hxy)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hx hz hxz)
    (pairGapMinor_eq_zero_of_rankOneGap D C hcard hlam hunit hgap hy hz hyz) gd

/-! ## 5. The corner dominator, entered -/

/-- **EVERY CORNER DOMINATOR CARRIES THE WHOLE CALCULUS.**  A design with a corner
dominator has three inside atoms whose leverages total `3 + lam` and whose three
inside pair minors vanish.  This is the shape a corner emptiness argument reads,
and it is stated against `Gtz.HasCornerDominator` so that the entry
`Gtz.CornerStratumClosedSixThree` can consume it. -/
theorem exists_cornerPackage_of_hasCornerDominator (D : WeightedDesign m 3)
    (hcorner : HasCornerDominator D) :
    ∃ (x y z : Fin m) (lam : ℝ) (u : Fin 3 → ℝ),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ 0 < lam ∧ u ⬝ᵥ u = 1
        ∧ Dominates D ({x, y, z} : Finset (Fin m))
        ∧ leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z) = 3 + lam
        ∧ pairGapMinor (D.atom x) (D.atom y) = 0
        ∧ pairGapMinor (D.atom x) (D.atom z) = 0
        ∧ pairGapMinor (D.atom y) (D.atom z) = 0 := by
  classical
  obtain ⟨C, lam, u, hcard, hdom, hunit, hpos, hgap⟩ := hcorner
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hcard
  subst hset
  have hx : x ∈ ({x, y, z} : Finset (Fin m)) := by simp
  have hy : y ∈ ({x, y, z} : Finset (Fin m)) := by simp
  have hz : z ∈ ({x, y, z} : Finset (Fin m)) := by simp
  exact ⟨x, y, z, lam, u, hxy, hxz, hyz, hpos, hunit, hdom,
    corner_leverage_total D hcard hunit hgap hx hy hz hxy hxz hyz,
    pairGapMinor_eq_zero_of_rankOneGap D _ hcard hpos.le hunit hgap hx hy hxy,
    pairGapMinor_eq_zero_of_rankOneGap D _ hcard hpos.le hunit hgap hx hz hxz,
    pairGapMinor_eq_zero_of_rankOneGap D _ hcard hpos.le hunit hgap hy hz hyz⟩

end Gtz
