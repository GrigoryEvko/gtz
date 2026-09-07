import Gtz.Wave.PositiveTightSpan

/-!
# The count-six rung in its census form: a singular share matrix or a leak kernel

Every count-six stationary datum of the census (37 classes at 256 bits, a million seeds) has a
singular share matrix `R`, `R_{T,c} = (P y_T)_c² / w_c`, or a nonconstant kernel of the leak matrix
`L' = Y' W (1 - W) - S'`.  The kernel kills the two clauses at a crux, for its own tight selection:
`Gtz.SixThreeCrux.shareFlat_eq_zero_of_card_eq_six` (a right kernel vector of `R` is zero) and
`Gtz.SixThreeCrux.diagDir_const_of_flat_of_card_eq_six` (a flat diagonal direction is constant).

`ShareOrLeakSixThree` states the census law at every count-six crux.  It is strictly weaker than
`Gtz.LeakKernelSixThree`, because the leak clause is one of its two clauses, and it excludes
count six through the two kills.  The parent follows from the child through the exclusion, so
this is the earned form of the count-six rung: the proof of the rung must produce, at every
count-six crux, a share-flat direction or a nonconstant leak kernel, and nothing else.

The honest reading stays: a crux has neither, so the child holds only when no count-six crux
exists.  What the child fixes is the SHAPE of the object that a proof must produce, and the census
says that shape is right at every known stationary datum.
-/

namespace Gtz

open Matrix

/-- **THE CENSUS LAW AT COUNT SIX.**  At every count-six crux, for every tight selection with a
commuting nonnegative multiplier of sum one and a spanning annihilator, either the share matrix
has a nonzero right kernel vector (a share-flat weight direction `dt`), or the leak matrix has a
nonconstant kernel (a nonconstant diagonal direction whose skew is flat at every active triple).
-/
def ShareOrLeakSixThree : Prop :=
  ∀ crux : SixThreeCrux,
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
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6 →
      (∃ dt : Fin 6 → ℝ, dt ≠ 0 ∧
          ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            ∑ atomIndex, dt atomIndex
              * ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected) atomIndex ^ 2
              / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
              = 0)
        ∨ (∃ diagDir : Fin 6 → ℝ,
            (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart
                (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) 0
                (tightDir triple) = 0)
            ∧ ∃ c d : Fin 6, diagDir c ≠ diagDir d)

/-- The leak-kernel law is the second clause, so it gives the census law. -/
theorem shareOrLeakSixThree_of_leakKernel (hleak : LeakKernelSixThree) : ShareOrLeakSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
    hcommute hsix
  exact Or.inr (hleak crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute hsix)

/-- **NEITHER CLAUSE HOLDS AT A COUNT-SIX CRUX.**  For the kernel's own selection, the share
matrix has no nonzero right kernel vector and every flat diagonal direction is constant. -/
theorem SixThreeCrux.not_shareOrLeak_of_card_eq_six (crux : SixThreeCrux)
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    ¬ ((∃ dt : Fin 6 → ℝ, dt ≠ 0 ∧
          ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            ∑ atomIndex, dt atomIndex
              * ((chartPointOfDesign crux.design).chart *ᵥ tightDir selected) atomIndex ^ 2
              / (crux.design.weight atomIndex + chartObjective (chartPointOfDesign crux.design))
              = 0)
        ∨ (∃ diagDir : Fin 6 → ℝ,
            (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              chartFlatFunctional (chartPointOfDesign crux.design).chart
                (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) 0
                (tightDir triple) = 0)
            ∧ ∃ c d : Fin 6, diagDir c ≠ diagDir d)) := by
  rintro (⟨dt, hdt, hshare⟩ | ⟨diagDir, hflat, c, d, hcd⟩)
  · exact hdt (crux.shareFlat_eq_zero_of_card_eq_six hsix htight hassembly hannihilator hnonneg
      hmulSum dt hshare)
  · exact hcd (crux.diagDir_const_of_flat_of_card_eq_six hsix htight hassembly hannihilator
      hnonneg hmulSum hweightSum hcommute hflat c d)

/-- **THE COUNT-SIX RUNG FROM THE CENSUS LAW.**  The kernel's own selection satisfies every
hypothesis of the law, the law produces one of the two objects, and the kill follows. -/
theorem isSixThreeActiveCountExcluded_six_of_shareOrLeak (hlaw : ShareOrLeakSixThree) :
    IsSixThreeActiveCountExcluded 6 := by
  intro crux hcount
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  exact crux.not_shareOrLeak_of_card_eq_six hcount htight hassembly hannihilator hnonneg hmulSum
    hweightSum hcommute
    (hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute hcount)

/-- **THE PARENT FROM THE CHILD.**  The census law excludes count six, so no crux has six
active triples, and the leak-kernel law holds with nothing to show. -/
theorem leakKernelSixThree_of_shareOrLeak (hlaw : ShareOrLeakSixThree) : LeakKernelSixThree := by
  intro crux tightDir multiplier _ _ _ _ _ _ _ hsix
  exact ((isSixThreeActiveCountExcluded_six_of_shareOrLeak hlaw) crux hsix).elim

/-- The census law and the leak-kernel law are equivalent, and each is the count-six rung. -/
theorem shareOrLeakSixThree_iff_leakKernelSixThree :
    ShareOrLeakSixThree ↔ LeakKernelSixThree :=
  ⟨leakKernelSixThree_of_shareOrLeak, shareOrLeakSixThree_of_leakKernel⟩

end Gtz
