/-
# Stationary balance kills every live full-split determinant profile

The preceding modules put each actual kept/dropped determinant slope in the
form

```
  positiveScale_T * (commonSlope_T ± positiveFactor * splitProfile_T).
```

If all actual triples remain on the nonpositive side, strict stationarity of
the eight canonical active blocks forces every split profile entry to vanish.
-/
import Gtz.Wave.FiveThreeSignedActiveDetSlope

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset Filter Topology

/-- **TWO-SIDED NONPOSITIVE ACTIVE DETERMINANTS KILL THE FULL SPLIT
PROFILE.** -/
theorem fiveThreeFullSplitDetProfile_eq_zero_of_twoSided_nonpos
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (multiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (hstationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple relabel) multiplier tightRow)
    (hmultiplierPos : ∀ active, 0 < multiplier active)
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (directionWeight : Fin 5 → ℝ)
    (htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix directionWeight)
    (target : Fin 5) (velocity : Fin 3 → ℝ)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor)
    (hplusNonpos : ∀ active,
      fiveThreeActiveDeterminantScale design relabel active
        * (chartTangentSlope (tightRow active) directionMatrix directionWeight
          + plusFactor * fiveThreeFullSplitDetProfile
              design relabel target velocity active) ≤ 0)
    (hminusNonpos : ∀ active,
      fiveThreeActiveDeterminantScale design relabel active
        * (chartTangentSlope (tightRow active) directionMatrix directionWeight
          - minusFactor * fiveThreeFullSplitDetProfile
              design relabel target velocity active) ≤ 0) :
    ∀ active,
      fiveThreeFullSplitDetProfile design relabel target velocity active = 0 := by
  have hbalanced : IsChartBalancedMultiplier (projectionOfDesign design)
      (Finset.univ : Finset (Fin 8)) multiplier tightRow :=
    (isChartBalancedMultiplier_iff hstationary.isSymmetric
      hstationary.isIdempotent (size_pos_of_isChartStationaryData hstationary)
      hstationary.activeWeight_nonneg hstationary.activeWeight_sum_one
      hstationary.tightDir_unit).mpr
        ⟨hstationary.assembly_diagonal, hstationary.assembly_commutes⟩
  have hbalance : ∑ active : Fin 8,
      multiplier active
        * chartTangentSlope (tightRow active)
            directionMatrix directionWeight = 0 := by
    simpa using hbalanced.2.2 directionMatrix directionWeight htangent
  by_contra hnot
  push Not at hnot
  obtain ⟨active, hpositive | hpositive⟩ :=
    exists_positive_scaled_twoSidedSlope_of_strictBalance
      multiplier
      (fun active => chartTangentSlope (tightRow active)
        directionMatrix directionWeight)
      (fiveThreeFullSplitDetProfile design relabel target velocity)
      (fiveThreeActiveDeterminantScale design relabel)
      hmultiplierPos
      (fiveThreeActiveDeterminantScale_pos
        design htie hprimitive relabel pattern)
      hbalance hnot hplusFactor hminusFactor
  · exact (not_lt_of_ge (hplusNonpos active)) hpositive
  · exact (not_lt_of_ge (hminusNonpos active)) hpositive

/-- **EVERY NONZERO CENTERED VELOCITY HAS A LIVE CANONICAL DETERMINANT
PROFILE.**  Thus a profile-zero full split must have a nonzero radial reading
against the merged atom. -/
theorem exists_fiveThreeFullSplitDetProfile_ne_zero_of_centered
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (target : Fin 5) (velocity : Fin 3 → ℝ)
    (hvelocity : velocity ≠ 0)
    (hcenter : design.atom target ⬝ᵥ velocity = 0) :
    ∃ active : Fin 8,
      fiveThreeFullSplitDetProfile
        design relabel target velocity active ≠ 0 := by
  obtain ⟨a, other, nullProbe, hat, hao, hto, hdom, hunit, hnull,
      hline, htargetRead, hsplitRead⟩ :=
    exists_adjacentDominator_nonzero_splitSlope_fiveThree
      design htie hprimitive target velocity hvelocity hcenter
  have hbracket : tripleBracket
      (design.atom a) (design.atom target) (design.atom other) ≠ 0 :=
    tripleBracket_ne_zero_of_dominates design hat hao hto hdom
  have hmember : ({a, target, other} : Finset (Fin 5))
      ∈ chartArgmaxFamily (chartPointOfDesign design) :=
    (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
      design htie hprimitive hat hao hto).mpr hbracket
  have hfamily := chartArgmaxFamily_eq_relabeledFiveThreeActiveFamily
    design htie hprimitive relabel pattern
  rw [hfamily] at hmember
  obtain ⟨active, hactive⟩ :=
    (mem_relabeledFiveThreeActiveFamily_iff
      relabel ({a, target, other} : Finset (Fin 5))).mp hmember
  have htargetMem : target ∈ relabeledFiveThreeActiveTriple relabel active := by
    rw [hactive]
    simp
  have hvelocityRead : velocity ⬝ᵥ nullProbe ≠ 0 := by
    rw [quadForm_linePairForm] at hsplitRead
    have hproduct : (design.atom target ⬝ᵥ nullProbe)
        * (velocity ⬝ᵥ nullProbe) ≠ 0 := by
      exact fun hzero => hsplitRead (by rw [hzero, mul_zero])
    exact (mul_ne_zero_iff.mp hproduct).2
  have he2 : 0 < secondInvariantOfThree
      (subsetSum design ({a, target, other} : Finset (Fin 5)) - 1) := by
    rw [secondInvariantOfThree_gap_eq_pairMinorTotal design hat hao hto,
      pairMinorTotal]
    have hAT := pairGapMinor_pos_of_isTie_fiveThree
      design htie hprimitive hat
    have hAO := pairGapMinor_pos_of_isTie_fiveThree
      design htie hprimitive hao
    have hTO := pairGapMinor_pos_of_isTie_fiveThree
      design htie hprimitive hto
    linarith
  have htrace : Matrix.trace
      ((subsetSum design ({a, target, other} : Finset (Fin 5)) - 1).adjugate
        * linePairForm (design.atom target) velocity) ≠ 0 :=
    trace_adjugate_mul_linePairForm_ne_zero
      (subsetSum_sub_one_transpose design _) hnull hunit he2
        htargetRead hvelocityRead
  refine ⟨active, ?_⟩
  rw [fiveThreeFullSplitDetProfile, if_pos htargetMem]
  apply div_ne_zero
  · rw [hactive]
    exact htrace
  · exact (fiveThreeActiveDeterminantScale_pos
      design htie hprimitive relabel pattern active).ne'

/-- The exact residual left by the live-profile kill is radial: a nonzero
profile-silent velocity must read the merged atom nontrivially. -/
theorem atom_dot_velocity_ne_zero_of_fullSplitProfile_eq_zero
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (target : Fin 5) (velocity : Fin 3 → ℝ)
    (hvelocity : velocity ≠ 0)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile
        design relabel target velocity active = 0) :
    design.atom target ⬝ᵥ velocity ≠ 0 := by
  intro hcenter
  obtain ⟨active, hlive⟩ :=
    exists_fiveThreeFullSplitDetProfile_ne_zero_of_centered
      design htie hprimitive relabel pattern target velocity hvelocity hcenter
  exact hlive (hprofile active)

/-- **COMMON-SUBSEQUENCE CAPSTONE.**  If the two actual determinant quotients
converge to the signed stationary expressions and the finite determinants are
eventually nonpositive, then the full split profile vanishes. -/
theorem fiveThreeFullSplitDetProfile_eq_zero_of_tendsto_twoSidedDet
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (multiplier : Fin 8 → ℝ) (tightRow : Fin 8 → Fin 5 → ℝ)
    (hstationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple relabel) multiplier tightRow)
    (hmultiplierPos : ∀ active, 0 < multiplier active)
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (directionWeight : Fin 5 → ℝ)
    (htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix directionWeight)
    (target : Fin 5) (velocity : Fin 3 → ℝ)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (keptDet droppedDet : Fin 8 → ℕ → ℝ)
    (hkeptLimit : ∀ active, Tendsto
      (fun n => keptDet active n / scale n) atTop
      (nhds (fiveThreeActiveDeterminantScale design relabel active
        * (chartTangentSlope (tightRow active) directionMatrix directionWeight
          + plusFactor * fiveThreeFullSplitDetProfile
              design relabel target velocity active))))
    (hdroppedLimit : ∀ active, Tendsto
      (fun n => droppedDet active n / scale n) atTop
      (nhds (fiveThreeActiveDeterminantScale design relabel active
        * (chartTangentSlope (tightRow active) directionMatrix directionWeight
          - minusFactor * fiveThreeFullSplitDetProfile
              design relabel target velocity active))))
    (hkeptNonpos : ∀ active, ∀ᶠ n in atTop, keptDet active n ≤ 0)
    (hdroppedNonpos : ∀ active, ∀ᶠ n in atTop, droppedDet active n ≤ 0) :
    ∀ active,
      fiveThreeFullSplitDetProfile design relabel target velocity active = 0 := by
  have hplusNonpos : ∀ active,
      fiveThreeActiveDeterminantScale design relabel active
        * (chartTangentSlope (tightRow active) directionMatrix directionWeight
          + plusFactor * fiveThreeFullSplitDetProfile
              design relabel target velocity active) ≤ 0 := by
    intro active
    apply le_of_tendsto (hkeptLimit active)
    filter_upwards [hkeptNonpos active] with n hdet
    exact div_nonpos_of_nonpos_of_nonneg hdet (hscalePos n).le
  have hminusNonpos : ∀ active,
      fiveThreeActiveDeterminantScale design relabel active
        * (chartTangentSlope (tightRow active) directionMatrix directionWeight
          - minusFactor * fiveThreeFullSplitDetProfile
              design relabel target velocity active) ≤ 0 := by
    intro active
    apply le_of_tendsto (hdroppedLimit active)
    filter_upwards [hdroppedNonpos active] with n hdet
    exact div_nonpos_of_nonpos_of_nonneg hdet (hscalePos n).le
  exact fiveThreeFullSplitDetProfile_eq_zero_of_twoSided_nonpos
    design htie hprimitive relabel pattern multiplier tightRow hstationary
      hmultiplierPos directionMatrix directionWeight htangent target velocity
      hplusFactor hminusFactor hplusNonpos hminusNonpos

end Gtz
