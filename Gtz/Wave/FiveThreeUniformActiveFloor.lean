/-
# One common transverse floor on the positive five-three active family

The positive stationary multiplier and the pointwise transverse-floor theorem
were landed separately.  This module joins them on the exact same `Fin 8`
active-triple indexing.

The only information erased by the first positive-multiplier capstone was the
canonical bracket pattern used internally to choose the relabeling.  We expose
that pattern in a sibling constructor, use it to prove that every indexed
triple is a genuine weak dominator, choose a unit simple null and a positive
floor for each triple, and finally take the minimum of the eight floors.
-/
import Gtz.Wave.FiveThreeNormalProjectionWedge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable section

/-- **THE POSITIVE STATIONARY CONSTRUCTOR, RETAINING ITS CANONICAL BRACKET
PATTERN.**

This is the same construction as
`exists_positive_finEight_stationary_fiveThree`; the extra returned field is
the pattern already built inside that proof and needed to identify the eight
indexed triples with the true active family. -/
theorem exists_positive_finEight_stationary_pattern_fiveThree
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ (relabel : Equiv.Perm (Fin 5))
      (_pattern : CanonicalFiveThreeBracketPattern design relabel)
      (multiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ),
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier tightRow
      ∧ ∀ active : Fin 8, 0 < multiplier active := by
  obtain ⟨dual⟩ : Nonempty (NaimarkDual design 2) :=
    exists_naimarkDual design (by norm_num)
  obtain ⟨frame⟩ := exists_sharpFrame dual (by norm_num)
  obtain ⟨relabel, halpha, hbeta1, hbeta2, hgamma3, _hgamma4⟩ :=
    exists_two_two_one_tieClassPermutation_naimarkSharp
      design htie hprimitive dual frame (by norm_num)
  let pattern := canonicalFiveThreeBracketPattern_of_sharpClasses
    design htie dual frame (by norm_num) relabel
      halpha hbeta1 hbeta2 hgamma3
  obtain ⟨data⟩ := exists_fiveThreeExplicitTightRowsData
    design htie dual frame relabel halpha hbeta1 hgamma3
  obtain ⟨stationary⟩ := exists_fiveThreeRawStationaryData
    design htie hprimitive dual frame relabel pattern data
  obtain ⟨multiplier, hstationary, hpositive⟩ :=
    exists_positive_fiveThreeStationary_of_rawStationary
      design htie hprimitive dual frame relabel pattern
      halpha hbeta1 hgamma3 data stationary
  exact ⟨relabel, pattern, multiplier, fiveThreeExplicitTightRow data,
    hstationary, hpositive⟩

/-- Every triple in the canonical `Fin 8` family is a genuine weak dominator
of the five-three tie. -/
theorem dominates_relabeledFiveThreeActiveTriple
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (active : Fin 8) :
    Dominates design (relabeledFiveThreeActiveTriple relabel active) := by
  let selected := relabeledFiveThreeActiveTriple relabel active
  have hfamily := chartArgmaxFamily_eq_relabeledFiveThreeActiveFamily
    design htie hprimitive relabel pattern
  have hrelabeled : selected ∈ relabeledFiveThreeActiveFamily relabel :=
    (mem_relabeledFiveThreeActiveFamily_iff relabel selected).mpr
      ⟨active, rfl⟩
  have hactive : selected ∈ chartArgmaxFamily (chartPointOfDesign design) := by
    rw [hfamily]
    exact hrelabeled
  have hactiveData :=
    (mem_chartArgmaxFamily_iff (chartPointOfDesign design) selected).mp hactive
  have hobjective : chartObjective (chartPointOfDesign design) = 0 :=
    chartObjective_eq_zero_of_isTie design htie
  have hblockNonneg : 0 ≤ chartBlockValue 3
      (((chartPointOfDesign design).chart, (chartPointOfDesign design).weight) :
        (Fin 5 → Fin 5 → ℝ) × (Fin 5 → ℝ)) selected := by
    rw [← hobjective]
    exact hactiveData.2
  have hchartDominates : ChartDominates (chartPointOfDesign design) selected :=
    (zero_le_chartBlockValue_iff_chartDominates
      (chartPointOfDesign design) hactiveData.1).mp hblockNonneg
  exact (dominates_iff_chartDominates design selected hactiveData.1).mpr
    hchartDominates

/-- **ONE COMMON POSITIVE TRANSVERSE FLOOR ON THE SAME POSITIVE `Fin 8`
STATIONARY FAMILY.**

The returned `nullProbe active` is a unit null of the actual three-dimensional
gap of the exact triple indexed by the stationary multiplier.  It spans that
gap's kernel.  One `commonFloor > 0` works for all eight gaps. -/
theorem exists_positive_finEight_stationary_commonTransverseFloor_fiveThree
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ (relabel : Equiv.Perm (Fin 5)) (multiplier : Fin 8 → ℝ)
      (tightRow : Fin 8 → Fin 5 → ℝ)
      (nullProbe : Fin 8 → Fin 3 → ℝ) (commonFloor : ℝ),
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier tightRow
      ∧ (∀ active : Fin 8, 0 < multiplier active)
      ∧ 0 < commonFloor
      ∧ ∀ active : Fin 8,
          nullProbe active ⬝ᵥ nullProbe active = 1
          ∧ (subsetSum design (relabeledFiveThreeActiveTriple relabel active) - 1)
              *ᵥ nullProbe active = 0
          ∧ KernelIsLine
              (subsetSum design (relabeledFiveThreeActiveTriple relabel active) - 1)
              (nullProbe active)
          ∧ ∀ probe : Fin 3 → ℝ,
              probe ⬝ᵥ nullProbe active = 0 →
                commonFloor * (probe ⬝ᵥ probe)
                  ≤ probe ⬝ᵥ
                    ((subsetSum design
                      (relabeledFiveThreeActiveTriple relabel active) - 1) *ᵥ probe) := by
  obtain ⟨relabel, pattern, multiplier, tightRow, hstationary, hpositive⟩ :=
    exists_positive_finEight_stationary_pattern_fiveThree
      design htie hprimitive
  have hdominates : ∀ active : Fin 8,
      Dominates design (relabeledFiveThreeActiveTriple relabel active) :=
    fun active => dominates_relabeledFiveThreeActiveTriple
      design htie hprimitive relabel pattern active
  have hcard : ∀ active : Fin 8,
      (relabeledFiveThreeActiveTriple relabel active).card = 3 :=
    fun active => hstationary.activeSubset_card active (Finset.mem_univ active)
  have hexists : ∀ active : Fin 8,
      ∃ nullProbe : Fin 3 → ℝ, ∃ floor : ℝ,
        nullProbe ⬝ᵥ nullProbe = 1
        ∧ (subsetSum design (relabeledFiveThreeActiveTriple relabel active) - 1)
            *ᵥ nullProbe = 0
        ∧ KernelIsLine
            (subsetSum design (relabeledFiveThreeActiveTriple relabel active) - 1)
            nullProbe
        ∧ 0 < floor
        ∧ ∀ probe : Fin 3 → ℝ, probe ⬝ᵥ nullProbe = 0 →
            floor * (probe ⬝ᵥ probe)
              ≤ probe ⬝ᵥ
                ((subsetSum design
                  (relabeledFiveThreeActiveTriple relabel active) - 1) *ᵥ probe) := by
    intro active
    exact exists_unitNull_transverseFloor_of_dominates_fiveThree
      design htie (relabeledFiveThreeActiveTriple relabel active)
      (hcard active) (hdominates active)
  choose nullProbe floor hunit hnull hkernelLine hfloorPos hfloor using hexists
  obtain ⟨commonFloor, hcommonFloorPos, hcommonFloor⟩ :=
    exists_pos_le_forall_mem (Finset.univ : Finset (Fin 8)) floor
      (fun active _ => hfloorPos active)
  refine ⟨relabel, multiplier, tightRow, nullProbe, commonFloor,
    hstationary, hpositive, hcommonFloorPos, fun active =>
      ⟨hunit active, hnull active, hkernelLine active, ?_⟩⟩
  intro probe horthogonal
  have hscaled : commonFloor * (probe ⬝ᵥ probe)
      ≤ floor active * (probe ⬝ᵥ probe) :=
    mul_le_mul_of_nonneg_right
      (hcommonFloor active (Finset.mem_univ active))
      (dotProduct_self_nonneg probe)
  exact hscaled.trans (hfloor active probe horthogonal)

end

end Gtz
