/-
# The finite support dichotomy on a `3 x 3` transportation grid

The local endpoint module eliminates supported alternating rectangles and
supported chordless six-cycles.  This module proves that those are the only
two cycle shapes that can obstruct a forest on three row and three column
vertices.  Concretely: any `3 x 3` Boolean support with at least six edges
contains one of the two shapes.

The theorem is a finite kernel computation over the `2^9` Boolean supports;
it uses ordinary `decide`, not `native_decide`.  The second half transports it
to the strict-positive support of an arbitrary real multiplier matrix.
-/
import Gtz.Wave.DisjointTransportationEndpoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Gtz

open Finset

/-- The supported edge set of a Boolean `3 x 3` grid. -/
def transportationSupportEdges (support : Fin 3 → Fin 3 → Bool) :
    Finset (Fin 3 × Fin 3) :=
  (Finset.univ.product Finset.univ).filter
    (fun edge => support edge.1 edge.2 = true)

/-- The number of supported edges. -/
def transportationSupportCount (support : Fin 3 → Fin 3 → Bool) : ℕ :=
  (transportationSupportEdges support).card

/-- A supported alternating rectangle. -/
def HasTransportationRectangle (support : Fin 3 → Fin 3 → Bool) : Prop :=
  ∃ rowFirst rowSecond colFirst colSecond : Fin 3,
    rowFirst ≠ rowSecond ∧ colFirst ≠ colSecond
      ∧ support rowFirst colFirst = true
      ∧ support rowFirst colSecond = true
      ∧ support rowSecond colFirst = true
      ∧ support rowSecond colSecond = true

/-- A supported chordless-shape six-cycle.  Extra chords are allowed; if they
exist the support also contains a rectangle. -/
def HasTransportationSixCycle (support : Fin 3 → Fin 3 → Bool) : Prop :=
  ∃ rowFirst rowSecond rowThird colFirst colSecond colThird : Fin 3,
    rowFirst ≠ rowSecond ∧ rowFirst ≠ rowThird ∧ rowSecond ≠ rowThird
      ∧ colFirst ≠ colSecond ∧ colFirst ≠ colThird ∧ colSecond ≠ colThird
      ∧ support rowFirst colFirst = true
      ∧ support rowFirst colSecond = true
      ∧ support rowSecond colSecond = true
      ∧ support rowSecond colThird = true
      ∧ support rowThird colThird = true
      ∧ support rowThird colFirst = true

instance instDecidableHasTransportationRectangle
    (support : Fin 3 → Fin 3 → Bool) :
    Decidable (HasTransportationRectangle support) := by
  unfold HasTransportationRectangle
  infer_instance

instance instDecidableHasTransportationSixCycle
    (support : Fin 3 → Fin 3 → Bool) :
    Decidable (HasTransportationSixCycle support) := by
  unfold HasTransportationSixCycle
  infer_instance

/-- **THE FINITE SUPPORT DICHOTOMY.**  Six supported edges on `3+3` vertices
force a supported rectangle or a supported six-cycle. -/
theorem hasRectangle_or_hasSixCycle_of_six_le_supportCount
    (support : Fin 3 → Fin 3 → Bool)
    (hcount : 6 ≤ transportationSupportCount support) :
    HasTransportationRectangle support ∨ HasTransportationSixCycle support := by
  revert support
  decide

/-- Equivalently, a support with neither cycle shape has at most five edges. -/
theorem transportationSupportCount_le_five_of_no_cycles
    (support : Fin 3 → Fin 3 → Bool)
    (hrectangle : ¬ HasTransportationRectangle support)
    (hsixCycle : ¬ HasTransportationSixCycle support) :
    transportationSupportCount support ≤ 5 := by
  by_contra hcount
  have hsix : 6 ≤ transportationSupportCount support := by omega
  rcases hasRectangle_or_hasSixCycle_of_six_le_supportCount support hsix with h | h
  · exact hrectangle h
  · exact hsixCycle h

/-! ## Real positive supports -/

/-- The Boolean support of the strictly positive entries of a real grid. -/
noncomputable def positiveTransportationSupport (mass : Fin 3 → Fin 3 → ℝ) :
    Fin 3 → Fin 3 → Bool :=
  fun row col => decide (0 < mass row col)

/-- The number of strictly positive masses. -/
noncomputable def positiveTransportationSupportCount
    (mass : Fin 3 → Fin 3 → ℝ) : ℕ :=
  transportationSupportCount (positiveTransportationSupport mass)

/-- A strictly positive rectangle in a real mass grid. -/
def HasPositiveTransportationRectangle (mass : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∃ rowFirst rowSecond colFirst colSecond : Fin 3,
    rowFirst ≠ rowSecond ∧ colFirst ≠ colSecond
      ∧ 0 < mass rowFirst colFirst
      ∧ 0 < mass rowFirst colSecond
      ∧ 0 < mass rowSecond colFirst
      ∧ 0 < mass rowSecond colSecond

/-- A strictly positive six-cycle in a real mass grid. -/
def HasPositiveTransportationSixCycle (mass : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∃ rowFirst rowSecond rowThird colFirst colSecond colThird : Fin 3,
    rowFirst ≠ rowSecond ∧ rowFirst ≠ rowThird ∧ rowSecond ≠ rowThird
      ∧ colFirst ≠ colSecond ∧ colFirst ≠ colThird ∧ colSecond ≠ colThird
      ∧ 0 < mass rowFirst colFirst
      ∧ 0 < mass rowFirst colSecond
      ∧ 0 < mass rowSecond colSecond
      ∧ 0 < mass rowSecond colThird
      ∧ 0 < mass rowThird colThird
      ∧ 0 < mass rowThird colFirst

theorem positiveTransportationSupport_eq_true_iff
    (mass : Fin 3 → Fin 3 → ℝ) (row col : Fin 3) :
    positiveTransportationSupport mass row col = true ↔ 0 < mass row col := by
  simp [positiveTransportationSupport]

theorem hasTransportationRectangle_positiveSupport_iff
    (mass : Fin 3 → Fin 3 → ℝ) :
    HasTransportationRectangle (positiveTransportationSupport mass)
      ↔ HasPositiveTransportationRectangle mass := by
  simp only [HasTransportationRectangle, HasPositiveTransportationRectangle,
    positiveTransportationSupport_eq_true_iff]

theorem hasTransportationSixCycle_positiveSupport_iff
    (mass : Fin 3 → Fin 3 → ℝ) :
    HasTransportationSixCycle (positiveTransportationSupport mass)
      ↔ HasPositiveTransportationSixCycle mass := by
  simp only [HasTransportationSixCycle, HasPositiveTransportationSixCycle,
    positiveTransportationSupport_eq_true_iff]

/-- **THE REAL SUPPORT DICHOTOMY.**  Six positive multiplier entries force one
of the two cycle moves already landed in the endpoint module. -/
theorem hasPositiveRectangle_or_hasPositiveSixCycle_of_six_le_supportCount
    (mass : Fin 3 → Fin 3 → ℝ)
    (hcount : 6 ≤ positiveTransportationSupportCount mass) :
    HasPositiveTransportationRectangle mass
      ∨ HasPositiveTransportationSixCycle mass := by
  have hfinite := hasRectangle_or_hasSixCycle_of_six_le_supportCount
    (positiveTransportationSupport mass) hcount
  rw [hasTransportationRectangle_positiveSupport_iff,
    hasTransportationSixCycle_positiveSupport_iff] at hfinite
  exact hfinite

/-- A real grid with no positive cycle has at most five positive entries. -/
theorem positiveTransportationSupportCount_le_five_of_no_cycles
    (mass : Fin 3 → Fin 3 → ℝ)
    (hrectangle : ¬ HasPositiveTransportationRectangle mass)
    (hsixCycle : ¬ HasPositiveTransportationSixCycle mass) :
    positiveTransportationSupportCount mass ≤ 5 := by
  apply transportationSupportCount_le_five_of_no_cycles
  · simpa [hasTransportationRectangle_positiveSupport_iff] using hrectangle
  · simpa [hasTransportationSixCycle_positiveSupport_iff] using hsixCycle

end Gtz
