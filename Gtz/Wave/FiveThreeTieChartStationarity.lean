/-
# Every `(5,3)` tie is a global chart minimizer

The weighted `(5,3)` cell is already known.  A tie has a dominating triple
but no strictly dominating triple, so its chart objective is exactly zero.
Since `ChartGtz 5 3` makes the objective nonnegative at every chart point,
the chart point of every `(5,3)` tie is a global minimizer.  The landed
attainment-to-stationarity theorem then supplies the full strong chart KKT
bundle without a new analytic argument.

For a primitive tie, the active chart triples are exactly the independent
triples: the support law makes every independent triple a weak dominator,
while domination forces a nonzero bracket.  Thus the remaining common-motion
problem is not stationarity or active-set extraction.  It is the strictly
smaller statement that the balanced multiplier cone contains a point positive
on all eight active triples.
-/
import Gtz.Reduction.ChartRealization
import Gtz.Reduction.ChartAttainmentWeld
import Gtz.Quantitative.ProjectionBasisCoordinates
import Gtz.Quantitative.HollowInvolution
import Gtz.Wave.FiveThreeSharpBracketPattern
import Gtz.Wave.DependencyAtomCap

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

variable {size rank : ℕ} [Nonempty (Fin rank)]

/-- A positive smallest Rayleigh value makes a symmetric matrix positive
definite.  The proof inserts half of the positive value as a strict identity
floor and leaves a positive-semidefinite remainder. -/
theorem posDef_of_lambdaMinMat_pos
    {matrix : Matrix (Fin rank) (Fin rank) ℝ}
    (hhermitian : matrix.IsHermitian) (hvalue : 0 < lambdaMinMat matrix) :
    matrix.PosDef := by
  let level : ℝ := lambdaMinMat matrix / 2
  have hlevelPos : 0 < level := by dsimp only [level]; linarith
  have hlevel : level ≤ lambdaMinMat matrix := by dsimp only [level]; linarith
  have hremainder : (matrix - level • 1).PosSemidef :=
    (le_lambdaMinMat_iff_posSemidef_sub_smul_one matrix hhermitian level).mp hlevel
  have hstrict : (level • (1 : Matrix (Fin rank) (Fin rank) ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hlevelPos
  have hadd := Matrix.PosDef.add_posSemidef hstrict hremainder
  have hshape : level • (1 : Matrix (Fin rank) (Fin rank) ℝ)
      + (matrix - level • 1) = matrix := by abel
  rwa [hshape] at hadd

omit [Nonempty (Fin rank)] in
/-- Strict positivity of a design's chart block is exactly strict domination
of the corresponding subset. -/
theorem posDef_chartPointGap_submatrix_iff_subsetSum
    (D : WeightedDesign size rank) (selected : Finset (Fin size))
    (hcard : selected.card = rank) :
    ((chartPointGap (chartPointOfDesign D)).submatrix
        (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)).PosDef
      ↔ (subsetSum D selected - 1).PosDef := by
  rw [chartPointGap_submatrix_chartPointOfDesign]
  have hbridge := posDef_subsetSum_iff_posDef_projectionBlock D
    (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard).injective
  rw [image_orderEmbOfFin hcard] at hbridge
  exact hbridge.symm

/-- Every rank block of a tie has nonpositive chart value. -/
theorem chartBlockValue_nonpos_of_isTie
    (D : WeightedDesign size rank) (htie : IsTie D)
    (selected : Finset (Fin size)) (hcard : selected.card = rank) :
    chartBlockValue rank
        (((chartPointOfDesign D).chart, (chartPointOfDesign D).weight) :
          (Fin size → Fin size → ℝ) × (Fin size → ℝ)) selected ≤ 0 := by
  rw [chartBlockValue_chartConfig (chartPointOfDesign D) hcard]
  by_contra hnot
  push Not at hnot
  have hblockPos : ((chartPointGap (chartPointOfDesign D)).submatrix
      (selected.orderEmbOfFin hcard) (selected.orderEmbOfFin hcard)).PosDef :=
    posDef_of_lambdaMinMat_pos
      (isHermitian_chartPointGap_submatrix (chartPointOfDesign D) selected hcard) hnot
  exact htie.2 selected hcard
    ((posDef_chartPointGap_submatrix_iff_subsetSum D selected hcard).mp hblockPos)

/-- A tie's chart objective cannot be positive. -/
theorem chartObjective_nonpos_of_isTie
    (D : WeightedDesign size rank) (htie : IsTie D) :
    chartObjective (chartPointOfDesign D) ≤ 0 := by
  rw [chartObjective, chartObjectiveRaw]
  refine Finset.sup'_le (chartCandidates_nonempty
    (rank_le_size_of_chartPoint (chartPointOfDesign D)))
      (fun selected => chartBlockValue rank
        (((chartPointOfDesign D).chart, (chartPointOfDesign D).weight) :
          (Fin size → Fin size → ℝ) × (Fin size → ℝ)) selected) ?_
  intro selected hmember
  exact chartBlockValue_nonpos_of_isTie D htie selected
    ((mem_chartCandidates_iff size rank selected).mp hmember)

/-- **EVERY TIE HAS CHART VALUE ZERO.**  This is valid at every size and
rank, independently of whether the corresponding GTZ cell is known. -/
theorem chartObjective_eq_zero_of_isTie
    (D : WeightedDesign size rank) (htie : IsTie D) :
    chartObjective (chartPointOfDesign D) = 0 := by
  apply le_antisymm (chartObjective_nonpos_of_isTie D htie)
  obtain ⟨selected, hcard, hdom⟩ := htie.1
  exact (zero_le_chartObjective_iff_exists_chartDominates
    (chartPointOfDesign D)).mpr
      ⟨selected, hcard, (dominates_iff_chartDominates D selected hcard).mp hdom⟩

/-- **A `(5,3)` TIE IS A GLOBAL CHART MINIMIZER.** -/
theorem chartPointOfDesign_isMin_of_isTie_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D) :
    ∀ point : ChartPoint 5 3,
      chartObjective (chartPointOfDesign D) ≤ chartObjective point := by
  intro point
  rw [chartObjective_eq_zero_of_isTie D htie]
  obtain ⟨selected, hcard, hdom⟩ := chartGtz_five_three point
  exact (zero_le_chartObjective_iff_exists_chartDominates point).mpr
    ⟨selected, hcard, hdom⟩

/-- **EVERY `(5,3)` TIE CARRIES THE STRONG CHART-STATIONARITY BUNDLE.** -/
theorem isChartStrongStationaryData_of_isTie_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D) :
    IsChartStrongStationaryData 3 (chartPointOfDesign D).chart
      (chartPointOfDesign D).weight
      (chartObjective (chartPointOfDesign D))
      (chartArgmaxFamily (chartPointOfDesign D))
      (id : Finset (Fin 5) → Finset (Fin 5)) :=
  isChartStrongStationaryData_of_isMin_of_weightPos
    (chartPointOfDesign D) D.weight_pos
      (chartPointOfDesign_isMin_of_isTie_fiveThree D htie)

/-- **THE ACTIVE TRIPLES OF A PRIMITIVE `(5,3)` TIE ARE EXACTLY THE
INDEPENDENT TRIPLES.** -/
theorem mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {x y z : Fin 5} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset (Fin 5)) ∈ chartArgmaxFamily (chartPointOfDesign D)
      ↔ tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 := by
  let selected : Finset (Fin 5) := {x, y, z}
  have hcard : selected.card = 3 := card_triple_eq hxy hxz hyz
  have hobjective : chartObjective (chartPointOfDesign D) = 0 :=
    chartObjective_eq_zero_of_isTie D htie
  constructor
  · intro hmember
    have hactive := (mem_chartArgmaxFamily_iff
      (chartPointOfDesign D) selected).mp hmember
    have hblockNonneg : 0 ≤ chartBlockValue 3
        (((chartPointOfDesign D).chart, (chartPointOfDesign D).weight) :
          (Fin 5 → Fin 5 → ℝ) × (Fin 5 → ℝ)) selected := by
      rw [← hobjective]
      exact hactive.2
    have hchartDom := (zero_le_chartBlockValue_iff_chartDominates
      (chartPointOfDesign D) hcard).mp hblockNonneg
    have hdom : Dominates D selected :=
      (dominates_iff_chartDominates D selected hcard).mpr hchartDom
    exact tripleBracket_ne_zero_of_dominates D hxy hxz hyz hdom
  · intro hbracket
    have hdom : Dominates D selected :=
      supportLawFiveThree_holds D htie hprimitive x y z hxy hxz hyz hbracket
    have hchartDom : ChartDominates (chartPointOfDesign D) selected :=
      (dominates_iff_chartDominates D selected hcard).mp hdom
    have hblockNonneg : 0 ≤ chartBlockValue 3
        (((chartPointOfDesign D).chart, (chartPointOfDesign D).weight) :
          (Fin 5 → Fin 5 → ℝ) × (Fin 5 → ℝ)) selected :=
      (zero_le_chartBlockValue_iff_chartDominates
        (chartPointOfDesign D) hcard).mpr hchartDom
    apply (mem_chartArgmaxFamily_iff (chartPointOfDesign D) selected).mpr
    exact ⟨hcard, by rwa [hobjective]⟩

end Gtz
