/-
# The shadow of the raw defect merge

The raw full-atom merge commutes with projection onto the defect plane.  Hence
the shadow of the four-atom raw defect object is exactly the ordinary
`mergedParallelDesign` of the five-atom tie shadow.  The existing tie descent
then makes the four-atom shadow a tie.
-/
import Gtz.Wave.SelectionDefectRawMerge
import Gtz.Wave.SelectionDefectShadowDesign
import Gtz.Wave.BandTieTower
import Gtz.Reduction.RatCertificateInstance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- Plane coordinates of a raw atom family of arbitrary finite size. -/
noncomputable def rawPlaneShadow {size : ℕ}
    (atom : Fin size → (Fin 3 → ℝ)) (frame : AxisFrame)
    (label : Fin size) : Fin 2 → ℝ :=
  ![atom label ⬝ᵥ frame.pOne, atom label ⬝ᵥ frame.pTwo]

/-- A raw rank-one defect equation gives Parseval for its generic plane
shadow, at any finite size. -/
theorem defectParseval_rawPlaneShadow
    {size : ℕ} (atom : Fin size → (Fin 3 → ℝ)) (weight : Fin size → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis) :
    ∑ label, weight label • atomMatrix (rawPlaneShadow atom frame label) = 1 := by
  have haxisOne : frame.axis ⬝ᵥ frame.pOne = 0 := by
    rw [dotProduct_comm]
    exact frame.oneAxis
  have haxisTwo : frame.axis ⬝ᵥ frame.pTwo = 0 := by
    rw [dotProduct_comm]
    exact frame.twoAxis
  have h11 := defectParseval_perpPair atom weight haxisOne sigma hparseval
    (right := frame.pOne)
  have h12 := defectParseval_perpPair atom weight haxisOne sigma hparseval
    (right := frame.pTwo)
  have h21 := defectParseval_perpPair atom weight haxisTwo sigma hparseval
    (right := frame.pOne)
  have h22 := defectParseval_perpPair atom weight haxisTwo sigma hparseval
    (right := frame.pTwo)
  rw [frame.oneOne] at h11
  rw [frame.oneTwo] at h12
  have htwoOne : frame.pTwo ⬝ᵥ frame.pOne = 0 := by
    rw [dotProduct_comm]
    exact frame.oneTwo
  rw [htwoOne] at h21
  rw [frame.twoTwo] at h22
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, rawPlaneShadow, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      not_false_eq_true]
  · simpa [mul_assoc] using h11
  · simpa [mul_assoc] using h12
  · simpa [mul_assoc] using h21
  · simpa [mul_assoc] using h22

/-- The generic plane shadow as a rank-two weighted design. -/
noncomputable def rawDefectShadowDesign {size : ℕ}
    (atom : Fin size → (Fin 3 → ℝ)) (weight : Fin size → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis) : WeightedDesign size 2 where
  atom := rawPlaneShadow atom frame
  weight := weight
  weight_pos := hweightPos
  weight_sum_one := hweightSum
  isParseval := defectParseval_rawPlaneShadow atom weight frame sigma hparseval

/-- Plane shadow commutes with scalar multiplication of a raw atom. -/
theorem selectionRawShadow_smul
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    {keptLabel dropLabel : Fin 5} {ratio : ℝ}
    (hparallel : atom dropLabel = ratio • atom keptLabel) :
    selectionRawShadow atom frame dropLabel
      = ratio • selectionRawShadow atom frame keptLabel := by
  funext coordinate
  fin_cases coordinate <;>
    simp [selectionRawShadow, hparallel, smul_dotProduct]

/-- The shadow of each merged raw atom is the corresponding atom of the
ordinary merged shadow design. -/
theorem selectionRawShadow_mergedRawAtom_eq
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    {keptLabel dropLabel : Fin 5} {ratio : ℝ} {keptIndex : Fin 4}
    (hkeptIndex : dropLabel.succAbove keptIndex = keptLabel)
    (hparallel : atom dropLabel = ratio • atom keptLabel) (index : Fin 4) :
    rawPlaneShadow
        (mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex) frame index
      = (mergedParallelDesign
          (selectionDefectShadowDesign atom weight frame sigma
            hweightPos hweightSum hparseval)
          keptLabel dropLabel ratio keptIndex hkeptIndex
          (by simpa using selectionRawShadow_smul atom frame hparallel)).atom index := by
  let shadow := selectionDefectShadowDesign atom weight frame sigma
    hweightPos hweightSum hparseval
  have hshadowParallel : shadow.atom dropLabel = ratio • shadow.atom keptLabel := by
    simpa [shadow] using selectionRawShadow_smul atom frame hparallel
  by_cases hindex : index = keptIndex
  · subst index
    rw [mergedParallelDesign_atom_kept]
    simp only [mergedRawAtom, Function.update_self]
    funext coordinate
    fin_cases coordinate <;>
      simp [rawPlaneShadow, selectionRawShadow, shadow, smul_dotProduct]
  · rw [mergedParallelDesign_atom_of_ne _ keptLabel dropLabel ratio hkeptIndex
      hshadowParallel hindex]
    simp [rawPlaneShadow, mergedRawAtom, Function.update_of_ne hindex, shadow,
      selectionRawShadow]

/-- **A PARALLEL RAW DEFECT PAIR DESCENDS TO A FOUR-ATOM RAW DEFECT WITH A
TIE SHADOW.** -/
theorem exists_mergedRawDefect_shadow_isTie
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (hshadowTie : IsTie (selectionDefectShadowDesign atom weight frame sigma
      hweightPos hweightSum hparseval))
    {keptLabel dropLabel : Fin 5} {ratio : ℝ} (hdistinct : keptLabel ≠ dropLabel)
    (hparallel : atom dropLabel = ratio • atom keptLabel) :
    ∃ keptIndex : Fin 4, ∃ hkeptIndex : dropLabel.succAbove keptIndex = keptLabel,
      let mergedWeight := mergedRawWeight weight keptLabel dropLabel keptIndex
      let mergedAtom := mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex
      ∃ (hpos : ∀ index, 0 < mergedWeight index)
        (hsum : ∑ index, mergedWeight index = 1)
        (hmoment : ∑ index, mergedWeight index • atomMatrix (mergedAtom index)
          = 1 - sigma • atomMatrix frame.axis),
        IsTie (rawDefectShadowDesign mergedAtom mergedWeight frame sigma
          hpos hsum hmoment) := by
  obtain ⟨keptIndex, hkeptIndex⟩ := Fin.exists_succAbove_eq hdistinct
  let mergedWeight := mergedRawWeight weight keptLabel dropLabel keptIndex
  let mergedAtom := mergedRawAtom atom weight keptLabel dropLabel ratio keptIndex
  have hpos : ∀ index, 0 < mergedWeight index :=
    mergedRawWeight_pos weight hweightPos keptLabel dropLabel keptIndex
  have hsum : ∑ index, mergedWeight index = 1 :=
    sum_mergedRawWeight weight hweightSum hkeptIndex
  have hmoment : ∑ index, mergedWeight index • atomMatrix (mergedAtom index)
      = 1 - sigma • atomMatrix frame.axis :=
    sum_mergedRawMoment atom weight hweightPos hparseval hkeptIndex hparallel
  let shadow := selectionDefectShadowDesign atom weight frame sigma
    hweightPos hweightSum hparseval
  have hshadowParallel : shadow.atom dropLabel = ratio • shadow.atom keptLabel := by
    simpa [shadow] using selectionRawShadow_smul atom frame hparallel
  have hmergedTie : IsTie
      (mergedParallelDesign shadow keptLabel dropLabel ratio keptIndex
        hkeptIndex hshadowParallel) :=
    isTie_mergedParallelDesign shadow (gtz_rank_two 4) hshadowTie hdistinct
      hshadowParallel keptIndex hkeptIndex
  have heq : rawDefectShadowDesign mergedAtom mergedWeight frame sigma
      hpos hsum hmoment
      = mergedParallelDesign shadow keptLabel dropLabel ratio keptIndex
        hkeptIndex hshadowParallel := by
    apply WeightedDesign.ext
    · funext index
      exact selectionRawShadow_mergedRawAtom_eq atom weight frame sigma
        hweightPos hweightSum hparseval hkeptIndex hparallel index
    · funext index
      rfl
  refine ⟨keptIndex, hkeptIndex, hpos, hsum, hmoment, ?_⟩
  rw [heq]
  exact hmergedTie

end Gtz
