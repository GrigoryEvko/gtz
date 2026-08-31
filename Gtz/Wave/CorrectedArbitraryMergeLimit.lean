/-
# Generic continuity of a corrected arbitrary merge

The shipped convergence theorem was specialized to the first merge of a
primitive six-three tie.  Its proof only uses coordinate convergence,
positive limiting weights, equality of the limiting atoms, and the explicit
unsaturation inequality.  This module exposes that generic statement for the
second merge in the two-split recursion face.
-/
import Gtz.Wave.SixThreeTwoPairSignGauge
import Gtz.Wave.CorrectedMergeLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- Equal limiting atoms force the arbitrary merge to be eventually
unsaturated. -/
theorem eventually_arbitraryMerge_unsat_of_tendsto_equalAtoms
    {m : ℕ} (design : ℕ → WeightedDesign (m+1) 3)
    {keptLabel dropLabel : Fin (m+1)}
    {atomLimit : Fin (m+1) → Fin 3 → ℝ}
    (hatom : Tendsto (fun n => (design n).atom) atTop (nhds atomLimit))
    {weightLimit : Fin (m+1) → ℝ}
    (hweight : Tendsto (fun n => (design n).weight) atTop (nhds weightLimit))
    (hweightKept : 0 < weightLimit keptLabel)
    (hweightDrop : 0 < weightLimit dropLabel)
    (hequal : atomLimit keptLabel = atomLimit dropLabel) :
    ∀ᶠ n in atTop,
      arbitraryMergeReducedMass (design n) keptLabel dropLabel
        * leverageOf ((design n).atom keptLabel-(design n).atom dropLabel) < 1 := by
  have hsum : weightLimit keptLabel+weightLimit dropLabel ≠ 0 := by
    positivity
  have hmass := tendsto_arbitraryMergeReducedMass
    design keptLabel dropLabel hweight hsum
  have hdifference : Tendsto
      (fun n => (design n).atom keptLabel-(design n).atom dropLabel)
      atTop (nhds 0) := by
    have hraw := (hatom.apply_nhds keptLabel).sub
      (hatom.apply_nhds dropLabel)
    simpa only [hequal, sub_self] using hraw
  have henergy : Tendsto (fun n =>
      ((design n).atom keptLabel-(design n).atom dropLabel) ⬝ᵥ
        ((design n).atom keptLabel-(design n).atom dropLabel))
      atTop (nhds 0) := by
    simpa only [dotProduct_zero] using
      Gtz.Tendsto.dotProduct_finThree hdifference hdifference
  have hproduct : Tendsto (fun n =>
      arbitraryMergeReducedMass (design n) keptLabel dropLabel
        * leverageOf ((design n).atom keptLabel-(design n).atom dropLabel))
      atTop (nhds 0) := by
    simpa only [leverageOf_eq_dotProduct, mul_zero] using hmass.mul henergy
  exact (tendsto_order.1 hproduct).2 1 zero_lt_one

/-- **GENERIC CORRECTED MERGES CONVERGE TO THE EQUAL-ATOM RAW MERGE.** -/
theorem correctedArbitraryMergedDesign_tendsto
    {m : ℕ} (design : ℕ → WeightedDesign (m+1) 3)
    {keptLabel dropLabel : Fin (m+1)}
    {keptIndex : Fin m}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hunsat : ∀ n, arbitraryMergeReducedMass (design n) keptLabel dropLabel
      * leverageOf ((design n).atom keptLabel-(design n).atom dropLabel) < 1)
    {atomLimit : Fin (m+1) → Fin 3 → ℝ}
    (hatom : Tendsto (fun n => (design n).atom) atTop (nhds atomLimit))
    {weightLimit : Fin (m+1) → ℝ}
    (hweight : Tendsto (fun n => (design n).weight) atTop (nhds weightLimit))
    (hweightKept : 0 < weightLimit keptLabel)
    (hweightDrop : 0 < weightLimit dropLabel)
    (hequal : atomLimit keptLabel = atomLimit dropLabel) :
    (∀ index : Fin m, Tendsto (fun n =>
      (correctedArbitraryMergedDesign (design n) keptLabel dropLabel
        keptIndex hkeptIndex (hunsat n)).weight index)
      atTop (nhds (arbitraryMergedWeight weightLimit
        keptLabel dropLabel keptIndex index)))
      ∧ (∀ index : Fin m, Tendsto (fun n =>
        (correctedArbitraryMergedDesign (design n) keptLabel dropLabel
          keptIndex hkeptIndex (hunsat n)).atom index)
        atTop (nhds (arbitraryMergedAtom atomLimit weightLimit
          keptLabel dropLabel keptIndex index))) := by
  have hsum : weightLimit keptLabel+weightLimit dropLabel ≠ 0 := by
    positivity
  have hmass := tendsto_arbitraryMergeReducedMass
    design keptLabel dropLabel hweight hsum
  have hdifference : Tendsto
      (fun n => (design n).atom keptLabel-(design n).atom dropLabel)
      atTop (nhds 0) := by
    have hraw := (hatom.apply_nhds keptLabel).sub
      (hatom.apply_nhds dropLabel)
    simpa only [hequal, sub_self] using hraw
  have hunsatDot : ∀ n,
      arbitraryMergeReducedMass (design n) keptLabel dropLabel
        * (((design n).atom keptLabel-(design n).atom dropLabel) ⬝ᵥ
          ((design n).atom keptLabel-(design n).atom dropLabel)) < 1 := by
    intro n
    simpa only [leverageOf_eq_dotProduct] using hunsat n
  have hwhitener : Tendsto
      (fun n => arbitraryMergeWhitener (design n) keptLabel dropLabel)
      atTop (nhds 1) :=
    tendsto_arbitraryMergeWhitener_one design keptLabel dropLabel
      hmass hdifference hunsatDot
  constructor
  · intro index
    simpa only [correctedArbitraryMergedDesign_weight] using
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
    simpa only [Function.comp_def, correctedArbitraryMergedDesign_atom,
      arbitraryMergeWhitener, shearMatrix_transpose, htarget] using htransformed

end Gtz
