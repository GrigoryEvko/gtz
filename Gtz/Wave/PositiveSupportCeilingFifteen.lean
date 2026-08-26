import Gtz.Wave.AssemblySupportCap
import Gtz.Wave.PositiveRowSpanRankFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The positive-support window `[4, 15]` — the first ceiling below twenty

The support cap of `Gtz.Wave.AssemblySupportCap` reads `2 |S| ≤ r (r + 1)` for
`S` the positive multiplier support and `r` the assembly rank.  Against the rank
survivor list it gives ten, fifteen and twenty-one at the three surviving ranks.
Twenty-one is worse than the trivial twenty, so the cap alone lands no ceiling.
This file puts the cap together with the rank spine.  The combination supplies
two directions.

The FIRST direction is the ceiling.  A crux datum whose assembly rank is not six
carries at most fifteen positive multipliers.  This is the first statement in the
tree that caps the positive support below twenty.

The SECOND direction is the rank selector, and it is the more useful one.  With
sixteen positive multipliers the assembly rank is six.  With eleven it is five or
six.  A rank rung therefore gives a ceiling on the support.  A measured support
selects the rung.

The file also closes one gap in the floor.  The tree proves `3 ≤ |S|` with no
hypothesis and `4 ≤ |S|` with a simplicity hypothesis on the block map.  The span
floor `Gtz.SixThreeCrux.four_le_positiveTightRowSpan_finrank` already gives four
with no hypothesis, through the dimension of a span against the cardinality of
its spanning set.  The corollary was never stated.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.SixThreeCrux.four_le_positiveActiveSet_card` — **THE UNCONDITIONAL
  FLOOR.**  Four positive multipliers at every crux datum, with no simplicity
  hypothesis and no `DecidableEq` hypothesis.  It is stronger than
  `Gtz.SixThreeCrux.three_le_positiveActiveSet_card`, and it removes the two
  hypotheses of `Gtz.SixThreeCrux.four_le_positiveActiveSet_card_of_simple`.
* `Gtz.SixThreeCrux.card_positiveActiveSet_le_fifteen_of_finrank_ne_six` —
  **THE CEILING.**
* `Gtz.SixThreeCrux.card_positiveActiveSet_le_ten_of_finrank_eq_four` — the
  sharper ceiling at the lowest rank.
* `Gtz.SixThreeCrux.finrank_range_multiplier_eq_six_of_sixteen_le_card` and
  `Gtz.SixThreeCrux.five_le_finrank_range_multiplier_of_eleven_le_card` — **THE
  RANK SELECTOR**, in its two steps.
* `Gtz.SixThreeCrux.card_positiveActiveSet_mem_window_of_finrank_ne_six` — the
  window `[4, 15]` as one statement.
* `Gtz.SixThreeCrux.exists_multiplier_card_positiveActiveSet_le_fifteen` — the
  crux packaging under the named rank-six rung.
* `Gtz.SixThreeCrux.exists_multiplier_card_positiveActiveSet_le_ten` — the same
  packaging under the rank-six rung and the rank-five rung together.

## What this is NOT

This is NOT a rung of the count ladder of
`Gtz.Quantitative.SixThreeIndexLadderSpine`.  That ladder counts
`(chartArgmaxFamily (chartPointOfDesign crux.design)).card`, the number of
triples that attain the objective.  The cap counts `|S|`, the number of labels
that carry a strictly positive multiplier.  The two agree only when no
multiplier is zero, and the tree shows that this can fail.  When the positive
constraint columns are dependent,
`Gtz.exists_slid_weight_of_dependent_positive_support` makes a stationary datum
with one more zero multiplier and the same assembly.  The independence
hypothesis that the cap consumes comes from those slides at a fixed point.  The
datum the cap applies to is the datum whose multiplier holds as many zeros as
the slides permit.  No bridge from `|S|` to the active count exists, and none is
claimed here.

## The rank-six hypothesis is not removable

The complex shared-axis trine carries six directions of `ℂ³`.  The directions are
`(sqrt 2, 0, omega^j)` and `(0, sqrt 2, omega^j)` for `j = 0, 1, 2`, with uniform
weight `1/6`.  `Gtz.Quantitative.PhaseFreeNoGo` gives them, and
`Gtz.trineSixData` is their phase-free record.  The trine satisfies EVERY clause
of the complexified first-order system, at value `(2 - sqrt 5) / 6`.  That value
is negative and it sits inside the crux value window `[-(4/27), 0)`.

The trine has these three coordinates.  Its argmax family holds eighteen of the
twenty triples, and the two triples outside it are one complementary pair.  Its
assembly rank is six and its captured rank is three.  Its eighteen constraint
columns span a space of dimension sixteen.

A proof of the ceiling without the rank-six hypothesis would give `|S| ≤ 15` at
every datum.  Every clause that the cap and the survivor list consume
complexifies word for word, and the trine is a complexified datum with a
positive support of eighteen.  The field-blind cap `2 |S| ≤ r (r + 1)` reads
`36 ≤ 42` at the trine and holds.  The rank-six hypothesis carries the whole
separation, and no field-blind argument removes it.

## Vacuity

Every statement is quantified over a `Gtz.SixThreeCrux` and is vacuous if
`Gtz.GtzWeighted 6 3` holds.  Read a discharged case as one case closed, never as
evidence about the conjecture.
-/
namespace Gtz

open Matrix

namespace SixThreeCrux

variable {activeIndex : Type*}

/-! ## The unconditional floor -/

/-- **FOUR POSITIVE MULTIPLIERS, WITH NO SIMPLICITY HYPOTHESIS.**  The positive
tight directions span a space of dimension at least four.  A span has dimension
at most the cardinality of its spanning set, and an image has cardinality at most
that of its source. -/
theorem four_le_positiveActiveSet_card
    (crux : SixThreeCrux)
    {activeSet : Finset activeIndex}
    {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ}
    {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3
      (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir) :
    4 ≤ (positiveActiveSet activeSet activeWeight).card := by
  have hspan := crux.four_le_positiveTightRowSpan_finrank hdata
  have hspanCard :
      Module.finrank ℝ (Submodule.span ℝ
          (↑((positiveActiveSet activeSet activeWeight).image tightDir)
            : Set (Fin 6 → ℝ)))
        ≤ ((positiveActiveSet activeSet activeWeight).image tightDir).card :=
    finrank_span_finset_le_card (R := ℝ) _
  have himage :
      ((positiveActiveSet activeSet activeWeight).image tightDir).card
        ≤ (positiveActiveSet activeSet activeWeight).card :=
    Finset.card_image_le
  omega

/-! ## The ceiling, against the rank -/

/-- **THE CEILING.**  A crux datum with independent positive constraint columns
and assembly rank other than six carries at most fifteen positive multipliers.
The cap reads `2 |S| ≤ r (r + 1)`, and the survivor list leaves `r = 4` or
`r = 5`, hence `2 |S| ≤ 20` or `2 |S| ≤ 30`. -/
theorem card_positiveActiveSet_le_fifteen_of_finrank_ne_six
    (crux : SixThreeCrux)
    {activeSet : Finset activeIndex}
    {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ}
    {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3
      (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (hindependent : LinearIndependent ℝ
      (fun index : {index // index ∈ positiveActiveSet activeSet activeWeight} =>
        atomMatrix (tightDir index.1)))
    (hne : Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (chartMultiplierAssembly activeSet activeWeight tightDir))) ≠ 6) :
    (positiveActiveSet activeSet activeWeight).card ≤ 15 := by
  have hcap := two_mul_card_positiveActiveSet_le_of_independent hdata hindependent
  rcases crux.finrank_range_multiplier_eq_four_or_five_or_six hdata with
    hrank | hrank | hrank
  · rw [hrank] at hcap
    omega
  · rw [hrank] at hcap
    omega
  · exact absurd hrank hne

/-- **THE SHARPER CEILING AT RANK FOUR.**  Ten positive multipliers, because the
cap reads `2 |S| ≤ 20`. -/
theorem card_positiveActiveSet_le_ten_of_finrank_eq_four
    (crux : SixThreeCrux)
    {activeSet : Finset activeIndex}
    {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ}
    {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3
      (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (hindependent : LinearIndependent ℝ
      (fun index : {index // index ∈ positiveActiveSet activeSet activeWeight} =>
        atomMatrix (tightDir index.1)))
    (hrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (chartMultiplierAssembly activeSet activeWeight tightDir))) = 4) :
    (positiveActiveSet activeSet activeWeight).card ≤ 10 := by
  have hcap := two_mul_card_positiveActiveSet_le_of_independent hdata hindependent
  rw [hrank] at hcap
  omega

/-- **THE WINDOW.**  Away from rank six the positive support sits in `[4, 15]`. -/
theorem card_positiveActiveSet_mem_window_of_finrank_ne_six
    (crux : SixThreeCrux)
    {activeSet : Finset activeIndex}
    {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ}
    {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3
      (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (hindependent : LinearIndependent ℝ
      (fun index : {index // index ∈ positiveActiveSet activeSet activeWeight} =>
        atomMatrix (tightDir index.1)))
    (hne : Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (chartMultiplierAssembly activeSet activeWeight tightDir))) ≠ 6) :
    4 ≤ (positiveActiveSet activeSet activeWeight).card
      ∧ (positiveActiveSet activeSet activeWeight).card ≤ 15 :=
  ⟨crux.four_le_positiveActiveSet_card hdata,
    crux.card_positiveActiveSet_le_fifteen_of_finrank_ne_six hdata hindependent hne⟩

/-! ## The rank selector -/

/-- **WITH SIXTEEN POSITIVE MULTIPLIERS THE ASSEMBLY RANK IS SIX.**  The
contrapositive of the ceiling.  The cap leaves no space for a support this large
at rank four or at rank five. -/
theorem finrank_range_multiplier_eq_six_of_sixteen_le_card
    (crux : SixThreeCrux)
    {activeSet : Finset activeIndex}
    {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ}
    {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3
      (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (hindependent : LinearIndependent ℝ
      (fun index : {index // index ∈ positiveActiveSet activeSet activeWeight} =>
        atomMatrix (tightDir index.1)))
    (hcard : 16 ≤ (positiveActiveSet activeSet activeWeight).card) :
    Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (chartMultiplierAssembly activeSet activeWeight tightDir))) = 6 := by
  by_contra hne
  have hceiling :=
    crux.card_positiveActiveSet_le_fifteen_of_finrank_ne_six hdata hindependent hne
  omega

/-- **WITH ELEVEN POSITIVE MULTIPLIERS THE ASSEMBLY RANK IS FIVE OR SIX.**  The
cap at rank four reads `2 |S| ≤ 20`. -/
theorem five_le_finrank_range_multiplier_of_eleven_le_card
    (crux : SixThreeCrux)
    {activeSet : Finset activeIndex}
    {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ}
    {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3
      (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight
      (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (hindependent : LinearIndependent ℝ
      (fun index : {index // index ∈ positiveActiveSet activeSet activeWeight} =>
        atomMatrix (tightDir index.1)))
    (hcard : 11 ≤ (positiveActiveSet activeSet activeWeight).card) :
    5 ≤ Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (chartMultiplierAssembly activeSet activeWeight tightDir))) := by
  have hcap := two_mul_card_positiveActiveSet_le_of_independent hdata hindependent
  rcases crux.finrank_range_multiplier_eq_four_or_five_or_six hdata with
    hrank | hrank | hrank <;> rw [hrank] at hcap ⊢ <;> omega

/-! ## The crux packaging under the rank-six rung -/

/-- **THE CEILING AT A COUNTEREXAMPLE.**  Under the named rank-six rung, a
`(6,3)` counterexample carries a stationary datum at its argmax family with at
most fifteen positive multipliers.  This is the first ceiling below twenty that
the tree carries, and it is conditional on exactly one rung. -/
theorem exists_multiplier_card_positiveActiveSet_le_fifteen
    (crux : SixThreeCrux) (hrungSix : IsSixThreeAssemblyRankExcluded 6) :
    ∃ (multiplier : Finset (Fin 6) → ℝ) (selection : Finset (Fin 6) → (Fin 6 → ℝ)),
      IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design))
        (chartArgmaxFamily (chartPointOfDesign crux.design))
        (id : Finset (Fin 6) → Finset (Fin 6)) multiplier selection
      ∧ 4 ≤ (positiveActiveSet (chartArgmaxFamily (chartPointOfDesign crux.design))
          multiplier).card
      ∧ (positiveActiveSet (chartArgmaxFamily (chartPointOfDesign crux.design))
          multiplier).card ≤ 15 := by
  obtain ⟨multiplier, selection, hdata, hindependent⟩ :=
    crux.exists_multiplier_isChartStationaryData_independent_positive_support
  refine ⟨multiplier, selection, hdata, crux.four_le_positiveActiveSet_card hdata, ?_⟩
  exact crux.card_positiveActiveSet_le_fifteen_of_finrank_ne_six hdata hindependent
    (hrungSix crux (Finset (Fin 6)) _ _ multiplier selection hdata)

/-- **THE CEILING OF TEN UNDER TWO RUNGS.**  With rank six and rank five both
excluded the survivor list leaves rank four, where the cap reads `2 |S| ≤ 20`. -/
theorem exists_multiplier_card_positiveActiveSet_le_ten
    (crux : SixThreeCrux) (hrungSix : IsSixThreeAssemblyRankExcluded 6)
    (hrungFive : IsSixThreeAssemblyRankExcluded 5) :
    ∃ (multiplier : Finset (Fin 6) → ℝ) (selection : Finset (Fin 6) → (Fin 6 → ℝ)),
      IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design))
        (chartArgmaxFamily (chartPointOfDesign crux.design))
        (id : Finset (Fin 6) → Finset (Fin 6)) multiplier selection
      ∧ 4 ≤ (positiveActiveSet (chartArgmaxFamily (chartPointOfDesign crux.design))
          multiplier).card
      ∧ (positiveActiveSet (chartArgmaxFamily (chartPointOfDesign crux.design))
          multiplier).card ≤ 10 := by
  obtain ⟨multiplier, selection, hdata, hindependent⟩ :=
    crux.exists_multiplier_isChartStationaryData_independent_positive_support
  have hnotSix := hrungSix crux (Finset (Fin 6)) _ _ multiplier selection hdata
  have hnotFive := hrungFive crux (Finset (Fin 6)) _ _ multiplier selection hdata
  have hfour : Module.finrank ℝ (LinearMap.range (Matrix.toLin'
      (chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design))
        multiplier selection))) = 4 := by
    rcases crux.finrank_range_multiplier_eq_four_or_five_or_six hdata with
      hrank | hrank | hrank
    · exact hrank
    · exact absurd hrank hnotFive
    · exact absurd hrank hnotSix
  exact ⟨multiplier, selection, hdata, crux.four_le_positiveActiveSet_card hdata,
    crux.card_positiveActiveSet_le_ten_of_finrank_eq_four hdata hindependent hfour⟩

end SixThreeCrux

end Gtz
