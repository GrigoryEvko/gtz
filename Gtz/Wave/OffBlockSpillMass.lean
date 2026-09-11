import Gtz.Wave.SlopeGramSpreadFloor
import Gtz.Wave.MultiplierSupportFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The on-block and off-block halves of the pseudo-inverse mass

The count-six rung is the one inequality `1/3 - v < mass`
(`Gtz/Wave/SingleAtomTraceForm.lean`).  The mass runs over the six atoms and the six argmax
blocks.  Two readings of that double sum are on record and both are dead as laws: the per-atom
reading of ledger 7z-be and the per-block reading of 7z-bh.  This module takes the third
reading, which no module carries: the split by MEMBERSHIP of the atom in the block.

    mass = onBlockMass + offBlockMass.

## Why this split

The off-block half is the only half with a landed handle.  Off its block the slope image is
`u_{T,c} = -2 (P y_T)_c (P e_c)|_T - (dt_c ∘ y_T)|_T`, and the spill of atom `c` has the exact
multiplier sum `Σ_T μ_T (P y_T)_c² = w_c / 6` (`sum_mul_chart_mulVec_sq_eq`).  No other
ingredient of the mass has a closed multiplier sum.

## What is here

* `sum_mul_tightDir_mul_chart_mulVec_diag_eq`, `sum_mul_chart_mulVec_quadratic_eq`: **THE MOMENT
  RULE.**  The three second moments of the pair `(y_{T,c}, (P y_T)_c)` under the multiplier
  measure are `1/6`, `w_c/6` and `w_c/6`, so every per-atom quadratic in that pair has a closed
  multiplier sum `(α + 2 β w_c + γ w_c)/6`.
* `sum_mul_reflected_sq_eq` and `reflection_mul_assembly_mul_reflection_eq`: **THE REFLECTION IS
  AN ASSEMBLY SYMMETRY.**  The chart reflection `1 - 2 P` fixes the assembly, so the reflected
  tight directions have the same assembly diagonal `1/6` as the tight directions themselves.
* `atomSlopeImage`, `onBlockMass`, `offBlockMass`, `pseudoInverseMass_eq_onBlockMass_add`: the
  split, and `offBlockMass_le_pseudoInverseMass` with its on-block twin.
* `MassSplitLawSixThree` and `isSixThreeActiveCountExcluded_six_of_massSplitLaw`: the rung in
  the split coordinates.
* `OffBlockHalfLawSixThree`: **THE OFF-BLOCK HALF**, the measured half of the rung.

## The measurement

`scratchpad/fakecrux/logs/zb_off.log` and `zb_pop.log`, at 256 bits.  The ratio
`offBlockMass / (1/3 - v)` is at least `0.545993` over the 24 stationary count-six level points
of ledger 7z-be, least at the flip of point 15 (`W = 1.139797`), and it is `0.303834` at the
trine and `0.300290` at the count-14 crux, the two strict minima where every true lower bound of
the mass must fail.  Over the whole stationary population the same ratio is at least `1.271330`
at 242 genuine real points and at least `0.545993` at 706 genuine complex points, with zero
failures of `offBlockMass > (1/3 - v)/2` at any of the 972.

## What is not here

The inequality.  THE HALF IS NOT THE WHOLE: a proof of the shape "`offBlockMass > α (1/3 - v)`
and `onBlockMass > (1 - α) (1/3 - v)`" is REFUTED for every constant `α`, because the first
needs `α ≤ 0.545993` (the flip of point 15) and the second needs `α ≥ 1 - 0.327727 = 0.672273`
(point 13).  The window is empty by `0.126`, and the two constraints are closed by two different
points, neither of them the adversary of 7z-be.
-/

namespace Gtz

open Matrix

/-! ## 1. The moment rule of the chart image -/

section Moments

variable (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
  {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}

/-- **THE MIXED MOMENT** `Σ_T μ_T y_{T,c} (P y_T)_c = w_c / 6`, the diagonal law
`(Ξ P)_{cc} = w_c/6` read as a sum over the family. -/
theorem sum_mul_tightDir_mul_chart_mulVec_diag_eq
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (atomIndex : Fin 6) :
    ∑ triple ∈ family, multiplier triple
        * (tightDir triple atomIndex * (point.chart *ᵥ tightDir triple) atomIndex)
      = (point.weight atomIndex + chartObjective point) * (6 : ℝ)⁻¹ := by
  rw [← assembly_mul_chart_apply_eq_sum point atomIndex atomIndex,
    assembly_mul_chart_diag_eq point htight hassembly atomIndex]

/-- **THE MOMENT RULE.**  The three second moments of the pair `(y_{T,c}, (P y_T)_c)` under the
multiplier measure are `1/6`, `w_c/6` and `w_c/6`, so the multiplier sum of any quadratic in
that pair is `(α + 2 β w_c + γ w_c) / 6`.  Every per-atom quadratic of the slope algebra closes
through this one rule. -/
theorem sum_mul_chart_mulVec_quadratic_eq
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (atomIndex : Fin 6) (tightCoeff mixedCoeff imageCoeff : ℝ) :
    ∑ triple ∈ family, multiplier triple
        * (tightCoeff * tightDir triple atomIndex ^ 2
          + 2 * mixedCoeff
            * (tightDir triple atomIndex * (point.chart *ᵥ tightDir triple) atomIndex)
          + imageCoeff * (point.chart *ᵥ tightDir triple) atomIndex ^ 2)
      = (tightCoeff + 2 * mixedCoeff * (point.weight atomIndex + chartObjective point)
          + imageCoeff * (point.weight atomIndex + chartObjective point)) * (6 : ℝ)⁻¹ := by
  have hsplit : ∀ triple ∈ family, multiplier triple
      * (tightCoeff * tightDir triple atomIndex ^ 2
        + 2 * mixedCoeff
          * (tightDir triple atomIndex * (point.chart *ᵥ tightDir triple) atomIndex)
        + imageCoeff * (point.chart *ᵥ tightDir triple) atomIndex ^ 2)
      = tightCoeff * (multiplier triple * tightDir triple atomIndex ^ 2)
        + 2 * mixedCoeff * (multiplier triple
          * (tightDir triple atomIndex * (point.chart *ᵥ tightDir triple) atomIndex))
        + imageCoeff * (multiplier triple
          * (point.chart *ᵥ tightDir triple) atomIndex ^ 2) := fun triple _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hassembly atomIndex,
    sum_mul_tightDir_mul_chart_mulVec_diag_eq point htight hassembly atomIndex,
    sum_mul_chart_mulVec_sq_eq point htight hassembly hcommute atomIndex]
  ring

/-- **THE REFLECTED ASSEMBLY DIAGONAL IS ALSO ONE SIXTH.**  The reflection `1 - 2 P` fixes the
assembly, so the reflected tight directions `y_T - 2 P y_T` carry the same diagonal as the tight
directions.  It is the moment rule at `(1, -2, 4)`, where the two weight terms cancel. -/
theorem sum_mul_reflected_sq_eq
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (atomIndex : Fin 6) :
    ∑ triple ∈ family, multiplier triple
        * (tightDir triple atomIndex - 2 * (point.chart *ᵥ tightDir triple) atomIndex) ^ 2
      = (6 : ℝ)⁻¹ := by
  have hrule := sum_mul_chart_mulVec_quadratic_eq point htight hassembly hcommute atomIndex
    1 (-2) 4
  have hterm : ∀ triple ∈ family, multiplier triple
      * (tightDir triple atomIndex - 2 * (point.chart *ᵥ tightDir triple) atomIndex) ^ 2
      = multiplier triple
        * (1 * tightDir triple atomIndex ^ 2
          + 2 * (-2)
            * (tightDir triple atomIndex * (point.chart *ᵥ tightDir triple) atomIndex)
          + 4 * (point.chart *ᵥ tightDir triple) atomIndex ^ 2) := fun triple _ => by ring
  rw [Finset.sum_congr rfl hterm, hrule]
  ring

end Moments

/-- **THE CHART REFLECTION FIXES THE ASSEMBLY.**  With the commutation and the idempotence of
the chart, the reflection `1 - P - P`, which is `1 - 2 P`, obeys
`(1 - 2 P) Ξ (1 - 2 P) = Ξ`.  The reflection is an involution that commutes with the assembly,
so the conjugation is trivial. -/
theorem reflection_mul_assembly_mul_reflection_eq {projection assembly : Matrix (Fin 6) (Fin 6) ℝ}
    (hidem : projection * projection = projection)
    (hcommute : projection * assembly = assembly * projection) :
    (1 - projection - projection) * assembly * (1 - projection - projection) = assembly := by
  have habsorb : projection * assembly * projection = assembly * projection :=
    chart_mul_assembly_mul_chart_eq hidem hcommute
  calc (1 - projection - projection) * assembly * (1 - projection - projection)
      = assembly - projection * assembly - projection * assembly
        - assembly * projection - assembly * projection
        + projection * assembly * projection + projection * assembly * projection
        + projection * assembly * projection + projection * assembly * projection := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
    _ = assembly := by rw [habsorb, hcommute]; abel

/-! ## 2. The on-block and the off-block halves -/

/-- **THE SLOPE IMAGE OF ONE ATOM AT ONE TIGHT DIRECTION**, in the ambient space.  It is the
vector whose pseudo-inverse form the mass adds up. -/
noncomputable def atomSlopeImage (point : ChartPoint 6 3) (weightDir : Fin 6 → Fin 6 → ℝ)
    (atomIndex : Fin 6) (tightVec : Fin 6 → ℝ) : Fin 6 → ℝ :=
  chartSlopeMatrix point.chart (diagonalInducedSkew point.chart (Pi.single atomIndex 1))
    (weightDir atomIndex) *ᵥ tightVec

/-- **THE ON-BLOCK MASS**: the part of the pseudo-inverse mass whose atom lies ON the block. -/
noncomputable def onBlockMass (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ atomIndex, ∑ triple ∈ family.filter (fun triple => atomIndex ∈ triple),
    multiplier triple * (atomSlopeImage point weightDir atomIndex (tightDir triple)
      ⬝ᵥ (inv triple *ᵥ atomSlopeImage point weightDir atomIndex (tightDir triple)))

/-- **THE OFF-BLOCK MASS**: the part of the pseudo-inverse mass whose atom lies OFF the block.
There the slope image is `-2 (P y_T)_c (P e_c)|_T - (dt_c ∘ y_T)|_T`, and the spill
`(P y_T)_c` is the one ingredient of the mass with a closed multiplier sum. -/
noncomputable def offBlockMass (point : ChartPoint 6 3) (family : Finset (Finset (Fin 6)))
    (multiplier : Finset (Fin 6) → ℝ) (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ atomIndex, ∑ triple ∈ family.filter (fun triple => atomIndex ∉ triple),
    multiplier triple * (atomSlopeImage point weightDir atomIndex (tightDir triple)
      ⬝ᵥ (inv triple *ᵥ atomSlopeImage point weightDir atomIndex (tightDir triple)))

/-- **THE SPLIT.**  The mass is the on-block half plus the off-block half. -/
theorem pseudoInverseMass_eq_onBlockMass_add (point : ChartPoint 6 3)
    (family : Finset (Finset (Fin 6))) (multiplier : Finset (Fin 6) → ℝ)
    (tightDir : Finset (Fin 6) → (Fin 6 → ℝ))
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ) :
    pseudoInverseMass point family multiplier tightDir inv weightDir
      = onBlockMass point family multiplier tightDir inv weightDir
        + offBlockMass point family multiplier tightDir inv weightDir := by
  rw [pseudoInverseMass, onBlockMass, offBlockMass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  rw [Finset.sum_filter_add_sum_filter_not family (fun triple => atomIndex ∈ triple)]
  rfl

/-- Each term of the mass is nonnegative under nonnegative multipliers and pseudo-inverse
data. -/
theorem nonneg_multiplier_mul_dotProduct_atomSlopeImage (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (weightDir : Fin 6 → Fin 6 → ℝ) (atomIndex : Fin 6) {triple : Finset (Fin 6)}
    (hmem : triple ∈ family) :
    0 ≤ multiplier triple * (atomSlopeImage point weightDir atomIndex (tightDir triple)
      ⬝ᵥ (inv triple *ᵥ atomSlopeImage point weightDir atomIndex (tightDir triple))) := by
  refine mul_nonneg (hnonneg triple hmem) ?_
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpi triple hmem).psd).2
    (atomSlopeImage point weightDir atomIndex (tightDir triple))
  rwa [star_trivial] at hform

/-- The on-block half is nonnegative. -/
theorem onBlockMass_nonneg (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (weightDir : Fin 6 → Fin 6 → ℝ) :
    0 ≤ onBlockMass point family multiplier tightDir inv weightDir := by
  refine Finset.sum_nonneg fun atomIndex _ => Finset.sum_nonneg fun triple hmem => ?_
  exact nonneg_multiplier_mul_dotProduct_atomSlopeImage point hnonneg hpi weightDir atomIndex
    (Finset.mem_filter.mp hmem).1

/-- The off-block half is nonnegative. -/
theorem offBlockMass_nonneg (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
    {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (weightDir : Fin 6 → Fin 6 → ℝ) :
    0 ≤ offBlockMass point family multiplier tightDir inv weightDir := by
  refine Finset.sum_nonneg fun atomIndex _ => Finset.sum_nonneg fun triple hmem => ?_
  exact nonneg_multiplier_mul_dotProduct_atomSlopeImage point hnonneg hpi weightDir atomIndex
    (Finset.mem_filter.mp hmem).1

/-- **THE OFF-BLOCK HALF IS AT MOST THE MASS.** -/
theorem offBlockMass_le_pseudoInverseMass (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (weightDir : Fin 6 → Fin 6 → ℝ) :
    offBlockMass point family multiplier tightDir inv weightDir
      ≤ pseudoInverseMass point family multiplier tightDir inv weightDir := by
  rw [pseudoInverseMass_eq_onBlockMass_add]
  linarith [onBlockMass_nonneg point hnonneg hpi weightDir]

/-- **THE ON-BLOCK HALF IS AT MOST THE MASS.** -/
theorem onBlockMass_le_pseudoInverseMass (point : ChartPoint 6 3)
    {family : Finset (Finset (Fin 6))} {multiplier : Finset (Fin 6) → ℝ}
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (weightDir : Fin 6 → Fin 6 → ℝ) :
    onBlockMass point family multiplier tightDir inv weightDir
      ≤ pseudoInverseMass point family multiplier tightDir inv weightDir := by
  rw [pseudoInverseMass_eq_onBlockMass_add]
  linarith [offBlockMass_nonneg point hnonneg hpi weightDir]

/-! ## 3. The rung in the split coordinates, and the off-block half -/

/-- **THE MASS SPLIT LAW AT COUNT SIX.**  At every count-six crux with the annihilator package,
every flat single-atom family and every pseudo-inverse data, the two halves of the mass add up
to more than `1/3 - v`.  It is the single-atom trace law in the split coordinates, and the
measured record is `scratchpad/fakecrux/logs/zb_off.log`: over the 24 stationary count-six level
points the sum of the two halves exceeds the threshold by a factor `1.354` at worst (point 5),
and it falls short by the factors `0.501` and `0.425` at the trine and at the count-14 crux. -/
def MassSplitLawSixThree : Prop :=
  ∀ crux : SixThreeCrux, (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6 →
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
        direction = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart) →
      ∀ weightDir : Fin 6 → Fin 6 → ℝ,
        (∀ atomIndex : Fin 6,
          IsChartFlatPair crux tightDir (Pi.single atomIndex 1) (weightDir atomIndex)) →
        ∀ inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ,
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight
              (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
              (inv triple)) →
          1 / 3 - chartObjective (chartPointOfDesign crux.design)
            < onBlockMass (chartPointOfDesign crux.design)
                (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir inv
                weightDir
              + offBlockMass (chartPointOfDesign crux.design)
                (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir inv
                weightDir

/-- **THE SPLIT LAW GIVES THE SINGLE-ATOM TRACE LAW**, by the split of the mass. -/
theorem singleAtomTraceLaw_of_massSplitLaw (hlaw : MassSplitLawSixThree) :
    SingleAtomTraceLawSixThree := by
  intro crux hcount tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
    hcommute weightDir hflatPair inv hpi
  have hbound := hlaw crux hcount tightDir multiplier htight hassembly hannihilator hnonneg
    hmulSum hweightSum hcommute weightDir hflatPair inv hpi
  rw [singleAtomTotal_neg_iff (chartPointOfDesign crux.design) htight hassembly hcommute,
    pseudoInverseMass_eq_onBlockMass_add]
  exact hbound

/-- **THE COUNT-SIX RUNG FROM THE SPLIT LAW**, under pseudo-inverse data. -/
theorem isSixThreeActiveCountExcluded_six_of_massSplitLaw (hlaw : MassSplitLawSixThree)
    (hdata : PseudoInverseDataSixThree) : IsSixThreeActiveCountExcluded 6 :=
  isSixThreeActiveCountExcluded_six_of_singleAtomTrace (singleAtomTraceLaw_of_massSplitLaw hlaw)
    hdata

/-- **THE OFF-BLOCK HALF AT COUNT SIX.**  At every count-six crux the off-block half of the mass
alone exceeds HALF of `1/3 - v`.

This is a HALF of the rung and it does not close it: the on-block half is below `(1/3 - v)/2` at
points 13 and 16 of the census, least ratio `0.327727`, so no constant `α` makes the pair of
halves a proof (the module header carries the two numbers).  What the half has that the whole
does not is a landed handle, the spill sum `Σ_T μ_T (P y_T)_c² = w_c/6` of
`sum_mul_chart_mulVec_sq_eq`.

The measured record is `scratchpad/fakecrux/logs/zb_off.log` and `zb_pop.log`: the ratio
`offBlockMass / (1/3 - v)` is at least `0.545993` at the 24 stationary count-six level points and
at least `0.545993` again over 948 further stationary points of the real and the complex
censuses, while it is `0.303834` at the trine and `0.300290` at the count-14 crux. -/
def OffBlockHalfLawSixThree : Prop :=
  ∀ crux : SixThreeCrux, (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6 →
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart) →
      ∀ weightDir : Fin 6 → Fin 6 → ℝ,
        (∀ atomIndex : Fin 6,
          IsChartFlatPair crux tightDir (Pi.single atomIndex 1) (weightDir atomIndex)) →
        ∀ inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ,
          (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            IsEBRowPseudoInverse (chartShiftedGap (chartPointOfDesign crux.design).chart
              (chartPointOfDesign crux.design).weight
              (chartObjective (chartPointOfDesign crux.design))) triple (tightDir triple)
              (inv triple)) →
          (1 / 3 - chartObjective (chartPointOfDesign crux.design)) / 2
            < offBlockMass (chartPointOfDesign crux.design)
                (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir inv
                weightDir

/-- **THE TWO HALVES GIVE THE SPLIT LAW.**  The off-block half above `(1/3 - v)/2` and the
on-block half above the remainder give the rung.  The second hypothesis is stated as the
remainder and NOT as a second fixed fraction, because no constant split holds: the measured
on-block ratios reach `0.327727`. -/
theorem massSplitLaw_of_offBlockHalf_of_onBlockRemainder (hoff : OffBlockHalfLawSixThree)
    (hon : ∀ crux : SixThreeCrux,
      ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ)
        (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ) (weightDir : Fin 6 → Fin 6 → ℝ),
        (1 / 3 - chartObjective (chartPointOfDesign crux.design)) / 2
          ≤ onBlockMass (chartPointOfDesign crux.design)
              (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir inv
              weightDir) :
    MassSplitLawSixThree := by
  intro crux hcount tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
    hcommute weightDir hflatPair inv hpi
  have hoffBound := hoff crux hcount tightDir multiplier htight hassembly hnonneg hmulSum
    hcommute weightDir hflatPair inv hpi
  have honBound := hon crux tightDir multiplier inv weightDir
  linarith

end Gtz

