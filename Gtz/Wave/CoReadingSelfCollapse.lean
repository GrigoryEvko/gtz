/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Wave.CardinalityLadder
import Gtz.Wave.HChartSynthesis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The diagonal co-pairing, and the co-triple minor at equal readings

Two small facts the tree used inline rather than by name.

The first is the diagonal of the co-reading matrix.  `Gtz.coPairing` at a repeated
label and `Gtz.totalGapReading` unfold to the same term, so the equation holds by
reflexivity.  Two files carried it as a local `have`.

The second is the collapse of `Gtz.coTripleMinor` when every co-reading takes one
value.  Three of the six inputs become one number, and the minor reads as a cubic
in that number against the three co-pairings alone.  At `(6, 3)` the value is
pinned to `3 / 5` by `Gtz.totalGapReading_eq_three_div_five_of_forall_eq`, so the
minor there is `8 / 125` less the two symmetric functions of the co-pairings.

The collapse is stated in `Gtz.coPairing`, not in unit correlations.  This tree
carries no whitening and no unit direction object, and the unit form differs from
this one by the factor `5 / 3` on every co-pairing.
-/

namespace Gtz

variable {m k : ℕ}

/-- **THE DIAGONAL CO-PAIRING IS THE CO-READING.**  Both sides unfold to the atom
read against itself in the metric of the total gap. -/
@[simp] theorem coPairing_self (D : WeightedDesign m k) (label : Fin m) :
    coPairing D label label = totalGapReading D label := rfl

/-- **THE CO-TRIPLE MINOR AT EQUAL CO-READINGS.**  One value replaces the three
readings, and the minor becomes a cubic in that value against the three
co-pairings. -/
theorem coTripleMinor_of_forall_totalGapReading_eq (D : WeightedDesign m k) {value : ℝ}
    (hconst : ∀ label : Fin m, totalGapReading D label = value) (a b c : Fin m) :
    coTripleMinor D a b c
      = (1 - value) ^ 3
        - (1 - value) * (coPairing D a b ^ 2 + coPairing D a c ^ 2 + coPairing D b c ^ 2)
        - 2 * (coPairing D a b * coPairing D a c * coPairing D b c) := by
  rw [coTripleMinor, hconst a, hconst b, hconst c]
  ring

/-- **THE COLLAPSE AT `(6, 3)`.**  Equal co-readings pin the value to `3 / 5`, so
the minor is `8 / 125` less two fifths of the squared co-pairing total and twice
their product. -/
theorem coTripleMinor_of_forall_totalGapReading_eq_sixThree (D : WeightedDesign 6 3)
    {value : ℝ} (hconst : ∀ label : Fin 6, totalGapReading D label = value) (a b c : Fin 6) :
    coTripleMinor D a b c
      = 8 / 125
        - 2 / 5 * (coPairing D a b ^ 2 + coPairing D a c ^ 2 + coPairing D b c ^ 2)
        - 2 * (coPairing D a b * coPairing D a c * coPairing D b c) := by
  have hvalue : value = 3 / 5 := totalGapReading_eq_three_div_five_of_forall_eq D hconst
  rw [coTripleMinor_of_forall_totalGapReading_eq D hconst a b c, hvalue]
  norm_num

/-- **THE SIGN OF THE COLLAPSED MINOR.**  At `(6, 3)` with equal co-readings the
minor is nonpositive exactly when the two symmetric functions of the co-pairings
clear `8 / 125`.  This is the form a census over the switching classes reads. -/
theorem coTripleMinor_nonpos_iff_of_forall_totalGapReading_eq_sixThree
    (D : WeightedDesign 6 3) {value : ℝ}
    (hconst : ∀ label : Fin 6, totalGapReading D label = value) (a b c : Fin 6) :
    coTripleMinor D a b c ≤ 0
      ↔ 8 / 125
        ≤ 2 / 5 * (coPairing D a b ^ 2 + coPairing D a c ^ 2 + coPairing D b c ^ 2)
          + 2 * (coPairing D a b * coPairing D a c * coPairing D b c) := by
  rw [coTripleMinor_of_forall_totalGapReading_eq_sixThree D hconst a b c]
  constructor <;> intro hbound <;> linarith

end Gtz
