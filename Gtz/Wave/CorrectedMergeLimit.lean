/-
# Limits of corrected arbitrary merges

The rank-one correction tends to the identity when the pair difference tends
to zero.  Here that fact is composed with the continuous weighted mean and the
finite reindexing maps.  Corrected five-point merges of primitive six-three
ties therefore converge coordinatewise to the ordinary equal-atom raw merge.
-/
import Gtz.Wave.RankOneMergeWhitening

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- Weighted means preserve sequential limits away from zero total weight. -/
theorem tendsto_mergedAtom
    {k : ℕ}
    {leftWeight rightWeight : ℕ → ℝ} {leftWeightLimit rightWeightLimit : ℝ}
    (hleftWeight : Tendsto leftWeight atTop (nhds leftWeightLimit))
    (hrightWeight : Tendsto rightWeight atTop (nhds rightWeightLimit))
    (hsum : leftWeightLimit + rightWeightLimit ≠ 0)
    {leftAtom rightAtom : ℕ → Fin k → ℝ}
    {leftAtomLimit rightAtomLimit : Fin k → ℝ}
    (hleftAtom : Tendsto leftAtom atTop (nhds leftAtomLimit))
    (hrightAtom : Tendsto rightAtom atTop (nhds rightAtomLimit)) :
    Tendsto (fun n => mergedAtom (leftWeight n) (rightWeight n)
      (leftAtom n) (rightAtom n)) atTop
      (nhds (mergedAtom leftWeightLimit rightWeightLimit
        leftAtomLimit rightAtomLimit)) := by
  have hweightSum := hleftWeight.add hrightWeight
  have hinverse := hweightSum.inv₀ hsum
  have hweightedAtoms :=
    (hleftWeight.smul hleftAtom).add (hrightWeight.smul hrightAtom)
  exact hinverse.smul hweightedAtoms

theorem tendsto_arbitraryMergedWeight
    {m : ℕ} {weight : ℕ → Fin (m+1) → ℝ} {weightLimit : Fin (m+1) → ℝ}
    (hweight : Tendsto weight atTop (nhds weightLimit))
    (keptLabel dropLabel : Fin (m+1)) (keptIndex index : Fin m) :
    Tendsto (fun n => arbitraryMergedWeight (weight n)
      keptLabel dropLabel keptIndex index) atTop
      (nhds (arbitraryMergedWeight weightLimit
        keptLabel dropLabel keptIndex index)) := by
  by_cases hindex : index = keptIndex
  · subst index
    simp only [arbitraryMergedWeight, Function.update_self]
    exact (hweight.apply_nhds keptLabel).add (hweight.apply_nhds dropLabel)
  · simp only [arbitraryMergedWeight, Function.update_of_ne hindex]
    exact hweight.apply_nhds (dropLabel.succAbove index)

theorem tendsto_arbitraryMergedAtom
    {m k : ℕ}
    {atom : ℕ → Fin (m+1) → Fin k → ℝ}
    {atomLimit : Fin (m+1) → Fin k → ℝ}
    (hatom : Tendsto atom atTop (nhds atomLimit))
    {weight : ℕ → Fin (m+1) → ℝ} {weightLimit : Fin (m+1) → ℝ}
    (hweight : Tendsto weight atTop (nhds weightLimit))
    (keptLabel dropLabel : Fin (m+1))
    (hsum : weightLimit keptLabel + weightLimit dropLabel ≠ 0)
    (keptIndex index : Fin m) :
    Tendsto (fun n => arbitraryMergedAtom (atom n) (weight n)
      keptLabel dropLabel keptIndex index) atTop
      (nhds (arbitraryMergedAtom atomLimit weightLimit
        keptLabel dropLabel keptIndex index)) := by
  by_cases hindex : index = keptIndex
  · subst index
    simp only [arbitraryMergedAtom, Function.update_self]
    exact tendsto_mergedAtom
      (hweight.apply_nhds keptLabel) (hweight.apply_nhds dropLabel) hsum
      (hatom.apply_nhds keptLabel) (hatom.apply_nhds dropLabel)
  · simp only [arbitraryMergedAtom, Function.update_of_ne hindex]
    exact hatom.apply_nhds (dropLabel.succAbove index)

/-- Reduced mass is continuous at positive limiting weights. -/
theorem tendsto_arbitraryMergeReducedMass
    {m k : ℕ} (D : ℕ → WeightedDesign (m+1) k)
    (keptLabel dropLabel : Fin (m+1))
    {weightLimit : Fin (m+1) → ℝ}
    (hweight : Tendsto (fun n => (D n).weight) atTop (nhds weightLimit))
    (hsum : weightLimit keptLabel + weightLimit dropLabel ≠ 0) :
    Tendsto (fun n => arbitraryMergeReducedMass (D n) keptLabel dropLabel)
      atTop (nhds (weightLimit keptLabel * weightLimit dropLabel /
        (weightLimit keptLabel + weightLimit dropLabel))) := by
  exact ((hweight.apply_nhds keptLabel).mul (hweight.apply_nhds dropLabel)).div
    ((hweight.apply_nhds keptLabel).add (hweight.apply_nhds dropLabel)) hsum

/-- **CORRECTED MERGED DESIGNS CONVERGE TO THE EQUAL-ATOM RAW MERGE.** -/
theorem primitiveTieCorrectedMergedDesign_tendsto
    (D : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5} (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    {atomLimit : Fin 6 → Fin 3 → ℝ}
    (hatom : Tendsto (fun n => (D n).atom) atTop (nhds atomLimit))
    {weightLimit : Fin 6 → ℝ}
    (hweight : Tendsto (fun n => (D n).weight) atTop (nhds weightLimit))
    (hweightKept : 0 < weightLimit keptLabel)
    (hweightDrop : 0 < weightLimit dropLabel)
    (hequal : atomLimit keptLabel = atomLimit dropLabel) :
    (∀ index : Fin 5, Tendsto
      (fun n => (primitiveTieCorrectedMergedDesign
        (D n) (htie n) (hprimitive n) hdistinct hkeptIndex).weight index)
      atTop (nhds (arbitraryMergedWeight weightLimit
        keptLabel dropLabel keptIndex index)))
    ∧ (∀ index : Fin 5, Tendsto
      (fun n => (primitiveTieCorrectedMergedDesign
        (D n) (htie n) (hprimitive n) hdistinct hkeptIndex).atom index)
      atTop (nhds (arbitraryMergedAtom atomLimit weightLimit
        keptLabel dropLabel keptIndex index))) := by
  have hsum : weightLimit keptLabel + weightLimit dropLabel ≠ 0 := by
    positivity
  have hmass := tendsto_arbitraryMergeReducedMass
    D keptLabel dropLabel hweight hsum
  have hdifference : Tendsto
      (fun n => (D n).atom keptLabel - (D n).atom dropLabel)
      atTop (nhds 0) := by
    have := (hatom.apply_nhds keptLabel).sub (hatom.apply_nhds dropLabel)
    simpa only [hequal, sub_self] using this
  have hunsatDot : ∀ n,
      arbitraryMergeReducedMass (D n) keptLabel dropLabel
        * (((D n).atom keptLabel - (D n).atom dropLabel) ⬝ᵥ
          ((D n).atom keptLabel - (D n).atom dropLabel)) < 1 := by
    intro n
    have hraw := arbitraryMerge_unsat_of_primitiveTie
      (D n) (htie n) (hprimitive n) hdistinct hkeptIndex
    rwa [leverageOf_eq_dotProduct] at hraw
  have hwhitener : Tendsto
      (fun n => arbitraryMergeWhitener (D n) keptLabel dropLabel)
      atTop (nhds 1) :=
    tendsto_arbitraryMergeWhitener_one D keptLabel dropLabel
      hmass hdifference hunsatDot
  constructor
  · intro index
    simpa only [primitiveTieCorrectedMergedDesign_weight] using
      tendsto_arbitraryMergedWeight hweight
        keptLabel dropLabel keptIndex index
  · intro index
    have hrawAtom := tendsto_arbitraryMergedAtom hatom hweight
      keptLabel dropLabel hsum keptIndex index
    have hcontinuous : Continuous
        (fun pair : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) =>
          pair.1 *ᵥ pair.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have htransformed :=
      (hcontinuous.tendsto
        ((1 : Matrix (Fin 3) (Fin 3) ℝ),
          arbitraryMergedAtom atomLimit weightLimit
            keptLabel dropLabel keptIndex index)).comp
        (hwhitener.prodMk_nhds hrawAtom)
    have htarget : (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        arbitraryMergedAtom atomLimit weightLimit
          keptLabel dropLabel keptIndex index
      = arbitraryMergedAtom atomLimit weightLimit
          keptLabel dropLabel keptIndex index := Matrix.one_mulVec _
    simpa only [Function.comp_def, primitiveTieCorrectedMergedDesign_atom,
      arbitraryMergeWhitener, shearMatrix_transpose, htarget] using htransformed

end Gtz
