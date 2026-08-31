/-
# The corrected merge converges to a genuine five-three tie

At an equal-atom boundary the arbitrary weighted mean is the common atom, the
parallel merge scale at ratio one is one, and the rank-one correction is the
identity.  Therefore the coordinatewise limit of corrected primitive-tie
merges is exactly `mergedParallelDesign`, whose tie property is already
kernel-checked.
-/
import Gtz.Wave.CorrectedMergeLimit
import Gtz.Wave.BandTieTower

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

theorem mergedAtom_self
    {k : ℕ} {leftWeight rightWeight : ℝ}
    (hsum : leftWeight + rightWeight ≠ 0) (atom : Fin k → ℝ) :
    mergedAtom leftWeight rightWeight atom atom = atom := by
  funext coordinate
  simp only [mergedAtom, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [hsum]

theorem mergeScaleSq_one
    {leftWeight rightWeight : ℝ} (hsum : leftWeight + rightWeight ≠ 0) :
    mergeScaleSq leftWeight rightWeight 1 = 1 := by
  rw [mergeScaleSq]
  field_simp [hsum]

/-- Raw equal-atom merging agrees atomwise with the existing exact parallel
merge at ratio one. -/
theorem arbitraryMergedAtom_eq_mergedParallelDesign_atom_of_atoms_eq
    (D : WeightedDesign 6 3)
    {keptLabel dropLabel : Fin 6} (_hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5} (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hequal : D.atom keptLabel = D.atom dropLabel)
    (index : Fin 5) :
    arbitraryMergedAtom D.atom D.weight keptLabel dropLabel keptIndex index
      = (mergedParallelDesign D keptLabel dropLabel 1 keptIndex hkeptIndex
          (by rw [one_smul, ← hequal])).atom index := by
  have hsum : D.weight keptLabel + D.weight dropLabel ≠ 0 := by
    exact (add_pos (D.weight_pos keptLabel) (D.weight_pos dropLabel)).ne'
  by_cases hindex : index = keptIndex
  · subst index
    rw [arbitraryMergedAtom, Function.update_self,
      mergedParallelDesign_atom_kept]
    rw [hequal, mergedAtom_self hsum,
      mergeScaleSq_one hsum, Real.sqrt_one, one_smul]
  · rw [arbitraryMergedAtom, Function.update_of_ne hindex,
      mergedParallelDesign_atom_of_ne D keptLabel dropLabel 1
        hkeptIndex (by rw [one_smul, ← hequal]) hindex]

/-- The two merge constructions have literally the same weights. -/
theorem arbitraryMergedWeight_eq_mergedParallelDesign_weight
    (D : WeightedDesign 6 3)
    {keptLabel dropLabel : Fin 6}
    {keptIndex : Fin 5} (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hparallel : D.atom dropLabel = (1 : ℝ) • D.atom keptLabel)
    (index : Fin 5) :
    arbitraryMergedWeight D.weight keptLabel dropLabel keptIndex index
      = (mergedParallelDesign D keptLabel dropLabel 1 keptIndex
          hkeptIndex hparallel).weight index := rfl

/-- Every parallel pair created downstairs comes from a parallel pair between
two labels that survived upstairs.  Thus merging cannot create a new line
collision. -/
theorem exists_survivingParallelPair_of_mergedParallelDesign
    {size rank : ℕ} (D : WeightedDesign (size+1) rank)
    {keptLabel dropLabel : Fin (size+1)} {ratio : ℝ}
    (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel)
    (hmerged : HasParallelPair
      (mergedParallelDesign D keptLabel dropLabel ratio
        keptIndex hkeptIndex hparallel)) :
    ∃ leftLabel rightLabel : Fin (size+1), ∃ liftedRatio : ℝ,
      leftLabel ≠ rightLabel
        ∧ leftLabel ≠ dropLabel ∧ rightLabel ≠ dropLabel
        ∧ D.atom rightLabel = liftedRatio • D.atom leftLabel := by
  obtain ⟨leftIndex, rightIndex, mergedRatio, hindexDistinct, hpair⟩ := hmerged
  let leftLabel := dropLabel.succAbove leftIndex
  let rightLabel := dropLabel.succAbove rightIndex
  obtain ⟨leftScale, hleftScale, hleft⟩ :=
    mergedParallelDesign_atom_eq_posSmul D keptLabel dropLabel ratio
      keptIndex hkeptIndex hparallel leftIndex
  obtain ⟨rightScale, hrightScale, hright⟩ :=
    mergedParallelDesign_atom_eq_posSmul D keptLabel dropLabel ratio
      keptIndex hkeptIndex hparallel rightIndex
  have hlabelDistinct : leftLabel ≠ rightLabel :=
    Fin.succAbove_right_injective.ne hindexDistinct
  have hlift : D.atom rightLabel
      = (mergedRatio * leftScale / rightScale) • D.atom leftLabel := by
    rw [hleft, hright] at hpair
    funext coordinate
    have hcoordinate := congrFun hpair coordinate
    simp only [Pi.smul_apply, smul_eq_mul] at hcoordinate ⊢
    field_simp [hleftScale.ne', hrightScale.ne']
    nlinarith
  exact ⟨leftLabel, rightLabel, mergedRatio * leftScale / rightScale,
    hlabelDistinct, Fin.succAbove_ne dropLabel leftIndex,
    Fin.succAbove_ne dropLabel rightIndex, hlift⟩

/-- **NO SECOND SURVIVING COLLISION MAKES THE MERGED DESIGN PRIMITIVE.** -/
theorem isPrimitiveDesign_mergedParallelDesign_of_noSurvivingParallel
    {size rank : ℕ} (D : WeightedDesign (size+1) rank)
    {keptLabel dropLabel : Fin (size+1)} {ratio : ℝ}
    (keptIndex : Fin size)
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hparallel : D.atom dropLabel = ratio • D.atom keptLabel)
    (hnoSurviving : ∀ leftLabel rightLabel : Fin (size+1), ∀ liftedRatio : ℝ,
      leftLabel ≠ rightLabel → leftLabel ≠ dropLabel → rightLabel ≠ dropLabel →
        D.atom rightLabel ≠ liftedRatio • D.atom leftLabel) :
    IsPrimitiveDesign
      (mergedParallelDesign D keptLabel dropLabel ratio
        keptIndex hkeptIndex hparallel) := by
  rw [isPrimitiveDesign_iff_not_hasParallelPair]
  intro hmerged
  obtain ⟨leftLabel, rightLabel, liftedRatio, hdistinct,
      hleft, hright, hpair⟩ :=
    exists_survivingParallelPair_of_mergedParallelDesign
      D keptIndex hkeptIndex hparallel hmerged
  exact hnoSurviving leftLabel rightLabel liftedRatio
    hdistinct hleft hright hpair

/-- **CORRECTED PRIMITIVE-TIE MERGES CONVERGE TO A GENUINE FIVE-THREE TIE.** -/
theorem exists_boundaryTie_of_correctedMergedDesign_tendsto
    (D : ℕ → WeightedDesign 6 3)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (boundary : WeightedDesign 6 3) (hboundaryTie : IsTie boundary)
    {keptLabel dropLabel : Fin 6} (hdistinct : keptLabel ≠ dropLabel)
    {keptIndex : Fin 5} (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hatom : Tendsto (fun n => (D n).atom) atTop (nhds boundary.atom))
    (hweight : Tendsto (fun n => (D n).weight) atTop (nhds boundary.weight))
    (hequal : boundary.atom keptLabel = boundary.atom dropLabel) :
    ∃ limitDesign : WeightedDesign 5 3,
      IsTie limitDesign
        ∧ (∀ index : Fin 5, Tendsto
          (fun n => (primitiveTieCorrectedMergedDesign
            (D n) (htie n) (hprimitive n) hdistinct hkeptIndex).weight index)
          atTop (nhds (limitDesign.weight index)))
        ∧ (∀ index : Fin 5, Tendsto
          (fun n => (primitiveTieCorrectedMergedDesign
            (D n) (htie n) (hprimitive n) hdistinct hkeptIndex).atom index)
          atTop (nhds (limitDesign.atom index))) := by
  have hparallel : boundary.atom dropLabel = (1 : ℝ) • boundary.atom keptLabel := by
    rw [one_smul, ← hequal]
  let limitDesign := mergedParallelDesign boundary keptLabel dropLabel 1
    keptIndex hkeptIndex hparallel
  have hlimitTie : IsTie limitDesign :=
    isTie_mergedParallelDesign boundary
      (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num))
      hboundaryTie hdistinct hparallel keptIndex hkeptIndex
  have hlimits := primitiveTieCorrectedMergedDesign_tendsto
    D htie hprimitive hdistinct hkeptIndex hatom hweight
      (boundary.weight_pos keptLabel) (boundary.weight_pos dropLabel) hequal
  refine ⟨limitDesign, hlimitTie, ?_, ?_⟩
  · intro index
    have hraw := hlimits.1 index
    rw [arbitraryMergedWeight_eq_mergedParallelDesign_weight
      boundary hkeptIndex hparallel index] at hraw
    exact hraw
  · intro index
    have hraw := hlimits.2 index
    rw [arbitraryMergedAtom_eq_mergedParallelDesign_atom_of_atoms_eq
      boundary hdistinct hkeptIndex hequal index] at hraw
    exact hraw

end Gtz
