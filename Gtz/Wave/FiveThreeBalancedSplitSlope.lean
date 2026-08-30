/-
# No base tangent hides a live split at `(5,3)`

Every primitive `(5,3)` tie has eight canonical weak dominators carrying a
strictly positive stationary multiplier.  Stationarity annihilates the common
motion of the five-atom base.  The two-sided balance lemma then says that any
nonzero split-slope profile makes at least one of the two split copies point
strictly into a dominator.

This is the moving-base version of the exact split obstruction.  It is uniform
over every chart tangent and allows unequal positive split factors, as forced
by unequal weights of the two copies.
-/
import Gtz.Wave.BalancedSplitGermExclusion
import Gtz.Wave.FiveThreeUniformActiveFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- **EVERY LIVE SPLIT PROFILE ESCAPES EVERY FIVE-THREE BASE TANGENT.** -/
theorem exists_positiveStationary_twoSidedSplitSlope_fiveThree
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ (relabel : Equiv.Perm (Fin 5)) (multiplier : Fin 8 → ℝ)
      (tightRow : Fin 8 → Fin 5 → ℝ),
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier tightRow
      ∧ (∀ active : Fin 8, 0 < multiplier active)
      ∧ ∀ (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
          (directionWeight : Fin 5 → ℝ),
          IsChartTangent (projectionOfDesign design)
              directionMatrix directionWeight →
          ∀ splitSlope : Fin 8 → ℝ,
            (∃ active, splitSlope active ≠ 0) →
            ∀ plusFactor minusFactor : ℝ,
              0 < plusFactor → 0 < minusFactor →
              ∃ active,
                0 < chartTangentSlope (tightRow active)
                    directionMatrix directionWeight
                      + plusFactor * splitSlope active
                  ∨ 0 < chartTangentSlope (tightRow active)
                    directionMatrix directionWeight
                      - minusFactor * splitSlope active := by
  obtain ⟨relabel, _pattern, multiplier, tightRow, hstationary, hpositive⟩ :=
    exists_positive_finEight_stationary_pattern_fiveThree
      design htie hprimitive
  refine ⟨relabel, multiplier, tightRow, hstationary, hpositive, ?_⟩
  intro directionMatrix directionWeight htangent splitSlope hlive
    plusFactor minusFactor hplusFactor hminusFactor
  have hbalanced : IsChartBalancedMultiplier (projectionOfDesign design)
      (Finset.univ : Finset (Fin 8)) multiplier tightRow :=
    (isChartBalancedMultiplier_iff hstationary.isSymmetric
      hstationary.isIdempotent (size_pos_of_isChartStationaryData hstationary)
      hstationary.activeWeight_nonneg hstationary.activeWeight_sum_one
      hstationary.tightDir_unit).mpr
        ⟨hstationary.assembly_diagonal, hstationary.assembly_commutes⟩
  have hbalance : ∑ active : Fin 8,
      multiplier active
        * chartTangentSlope (tightRow active) directionMatrix directionWeight = 0 := by
    simpa using hbalanced.2.2 directionMatrix directionWeight htangent
  exact exists_positive_twoSidedSlope_of_strictBalance
    multiplier
    (fun active => chartTangentSlope (tightRow active)
      directionMatrix directionWeight)
    splitSlope hpositive hbalance hlive hplusFactor hminusFactor

end Gtz
