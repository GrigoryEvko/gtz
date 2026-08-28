/-
# The bracket floors under the pair family

This module composes the wave.  Lane H proved that the weak pair family
alone makes every four-set of a primitive `(6,3)` tie dominate
(`Gtz.dominates_fourSet_of_pairMinorNonneg`).  Lane E proved the bracket
floors from four-set domination.  Lane F proved the repair readings from
four-set domination.  This module discharges the shared hypothesis and
lands the unconditional forms.

**The results.**  At every primitive `(6,3)` tie under
`Gtz.PairMinorNonnegSixThree`:

- the pairwise bracket floor: for every pair and every two other labels,
  the two squared brackets total at least the cross-norm,
- the singleton floor at dependence: a vanished bracket sends the whole
  floor to each other completion,
- the repair reading: every atom outside a triple pays the negative part
  of the triple gap form at every probe,
- the blind floor: a null probe of a dominator that misses the enemy atom
  reads the complement at least as strongly as the dominator atom.
-/
import Gtz.Wave.BracketLayer
import Gtz.Wave.FourSetPsdLayer
import Gtz.Wave.CoexistenceSharedPair

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- **The pairwise bracket floor under the pair family.**  At a primitive
`(6,3)` tie with the weak pair family, every pair and every two other
labels satisfy the floor: the two squared brackets total at least the
cross-norm of the pair. -/
theorem crossNormSq_le_completion_brackets_of_pairMinorNonneg
    (hfam : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {a b e f : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f)
    (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f) :
    crossNormSq (D.atom a) (D.atom b)
      ≤ tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2
        + tripleBracket (D.atom a) (D.atom b) (D.atom f) ^ 2 :=
  crossNormSq_le_completion_brackets_of_fourSetDominance D
    (dominates_fourSet_of_pairMinorNonneg hfam D htie hprim)
    hab hae haf hbe hbf hef

/-- **The singleton bracket floor at dependence.**  A vanished bracket on
the pair sends the full cross-norm floor to every other completion. -/
theorem crossNormSq_le_completion_bracket_of_pairMinorNonneg_of_dependent
    (hfam : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {a b k : Fin 6} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hdep : tripleBracket (D.atom a) (D.atom b) (D.atom k) = 0)
    {e : Fin 6} (hae : a ≠ e) (hbe : b ≠ e) (hek : e ≠ k) :
    crossNormSq (D.atom a) (D.atom b)
      ≤ tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2 :=
  crossNormSq_le_completion_bracket_of_fourSetDominance_of_dependent D
    (dominates_fourSet_of_pairMinorNonneg hfam D htie hprim)
    hab hak hbk hdep hae hbe hek

/-- **The repair reading under the pair family.**  Every atom outside a
triple of a primitive `(6,3)` tie pays the negative part of the triple gap
form at every probe. -/
theorem sq_reading_ge_neg_gapForm_of_pairMinorNonneg
    (hfam : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {T : Finset (Fin 6)} (hT : T.card = 3) {w : Fin 6} (hw : w ∉ T)
    (v : Fin 3 → ℝ) :
    -(v ⬝ᵥ ((subsetSum D T - 1) *ᵥ v)) ≤ (D.atom w ⬝ᵥ v) ^ 2 :=
  sq_reading_ge_neg_gapForm_of_dominates_insert D hw
    (dominates_fourSet_of_pairMinorNonneg hfam D htie hprim (insert w T)
      (by rw [Finset.card_insert_of_notMem hw, hT]))
    v

/-- **The blind floor under the pair family.**  Take a dominator on
`{a, b, w}` with null probe `u`, and an enemy triple `{a, b, e}` whose
atom `e` is blind to the probe.  Every label `f` outside the enemy triple
reads the probe at least as strongly as the dominator atom `w`. -/
theorem blind_floor_of_pairMinorNonneg (hfam : PairMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {a b e w f : Fin 6} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w)
    (hf : f ∉ ({a, b, e} : Finset (Fin 6)))
    {u : Fin 3 → ℝ}
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ u = 0)
    (hre : D.atom e ⬝ᵥ u = 0) :
    (D.atom w ⬝ᵥ u) ^ 2 ≤ (D.atom f ⬝ᵥ u) ^ 2 :=
  blind_enemy_forces_complement_floor D hab hae hbe haw hbw hf
    (dominates_fourSet_of_pairMinorNonneg hfam D htie hprim
      (insert f ({a, b, e} : Finset (Fin 6)))
      (by rw [Finset.card_insert_of_notMem hf, card_triple_eq hab hae hbe]))
    hnull hre

end Gtz
