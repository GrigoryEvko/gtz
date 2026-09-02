import Gtz.Quantitative.ChartStationary
import Gtz.Quantitative.ChartStrongStationary
import Gtz.Quantitative.SixThreeCrux
import Gtz.Wave.CriticalQuadricDetermination
import Gtz.LinAlg.ProjectionForm

/-!
# The atom quadric of a chart stationary datum, and its determination at a crux

`Gtz.Quantitative.ChartStationary` derives, from the chart stationarity bundle
`IsChartStationaryData`, the forced diagonal `(P Xi)_cc = (value + t_c)/size`
and the positivity of the sandwich `P Xi P`.  Those are `size x size` statements
on the index space.  This file pulls them down to the atom space.

## The atom quadric

Write `X` for the scaled atom rows of a design (`Gtz.scaledAtomRows`, rows
`sqrt t_c * g_c`), so that the chart is `P = X Xᵀ`.  The atom quadric of an
assembly `Xi` is `Q = Xᵀ Xi X`, a symmetric `rank x rank` form
(`chartAtomQuadric`).  It is positive semidefinite when `Xi` is
(`posSemidef_chartAtomQuadric`), and its value at the scaled atom `sqrt t_c g_c`
is the diagonal entry `(P Xi P)_cc` (`scaledAtom_reading_chartAtomQuadric`).
At a stationary datum of value `v` on the chart of the design this gives the
READING LAW

    `g_c^T Q g_c = (v + t_c) / (size * t_c)` at every atom

(`atom_reading_chartAtomQuadric_of_isChartStationaryData`).  At `v = 0` the form
`size • Q` is a unit-reading quadric, so this file agrees with
`Gtz.Wave.CriticalQuadricDetermination` at ties.

## Determination at size six

A symmetric form with the readings `(v + t_c)/(6 t_c)` is a deformed reading
quadric of value `v` (`IsDeformedReadingQuadric`).  Off every conic it is unique
(`isDeformedReadingQuadric_unique`), so any such form equals the atom quadric
and is positive semidefinite
(`posSemidef_of_isDeformedReadingQuadric_of_isChartStationaryData`).  A design
off every conic whose deformed reading quadric of value `v` is not positive
semidefinite admits no chart stationary datum of value `v`
(`not_isChartStationaryData_of_not_posSemidef_deformedReading`).

## The crux

Every `(6,3)` crux carries a positive semidefinite deformed reading quadric at
its own chart value (`SixThreeCrux.exists_posSemidef_deformedReadingQuadric`).
This is the first atom-space realness statement PRODUCED at the crux rather than
assumed: the strong stationarity of the crux is kernel, and the chart-to-atom
step is algebra.
-/

namespace Gtz

open Matrix

variable {m k : ℕ} {activeIndex : Type*}

/-! ## The atom quadric -/

/-- The atom quadric of an assembly: `Q = Xᵀ Xi X` with `X` the scaled atom rows. -/
noncomputable def chartAtomQuadric (design : WeightedDesign m k)
    (assembly : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (scaledAtomRows design)ᵀ * assembly * scaledAtomRows design

theorem chartAtomQuadric_transpose (design : WeightedDesign m k)
    {assembly : Matrix (Fin m) (Fin m) ℝ} (hsymmetric : assemblyᵀ = assembly) :
    (chartAtomQuadric design assembly)ᵀ = chartAtomQuadric design assembly := by
  rw [chartAtomQuadric, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hsymmetric, Matrix.mul_assoc]

/-- The atom quadric of a positive semidefinite assembly is positive semidefinite. -/
theorem posSemidef_chartAtomQuadric (design : WeightedDesign m k)
    {assembly : Matrix (Fin m) (Fin m) ℝ} (hpsd : assembly.PosSemidef) :
    (chartAtomQuadric design assembly).PosSemidef := by
  have hcongruence := hpsd.conjTranspose_mul_mul_same (scaledAtomRows design)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hcongruence

/-- The sandwich `P Xi P` is the atom quadric conjugated back to the index space. -/
theorem projection_mul_assembly_mul_projection_eq (design : WeightedDesign m k)
    (assembly : Matrix (Fin m) (Fin m) ℝ) :
    projectionOfDesign design * assembly * projectionOfDesign design
      = scaledAtomRows design * chartAtomQuadric design assembly * (scaledAtomRows design)ᵀ := by
  simp only [projectionOfDesign, chartAtomQuadric, Matrix.mul_assoc]

/-- **The scaled atom reads the sandwich diagonal**: `v_cᵀ Q v_c = (P Xi P)_cc`. -/
theorem scaledAtom_reading_chartAtomQuadric (design : WeightedDesign m k)
    (assembly : Matrix (Fin m) (Fin m) ℝ) (atomIndex : Fin m) :
    scaledAtomRows design atomIndex
        ⬝ᵥ (chartAtomQuadric design assembly *ᵥ scaledAtomRows design atomIndex)
      = (projectionOfDesign design * assembly * projectionOfDesign design) atomIndex atomIndex := by
  rw [projection_mul_assembly_mul_projection_eq, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun coordFirst _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun coordSecond _ => ?_
  ring

/-! ## The reading law at a stationary datum -/

variable {value : ℝ} {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin m)}
  {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → (Fin m → ℝ)}

/-- **THE READING LAW**: at a chart stationary datum of value `v` on the chart of a
design, the atom quadric of the assembly reads `(v + t_c)/(size * t_c)` at every
atom.  The scaled atom reads the sandwich diagonal, the sandwich equals `P Xi` by
commutation, and the forced diagonal is `(v + t_c)/size`. -/
theorem atom_reading_chartAtomQuadric_of_isChartStationaryData {design : WeightedDesign m k}
    (hdata : IsChartStationaryData k (projectionOfDesign design) design.weight value activeSet
      activeSubset activeWeight tightDir) (atomIndex : Fin m) :
    design.atom atomIndex
        ⬝ᵥ (chartAtomQuadric design (chartMultiplierAssembly activeSet activeWeight tightDir)
          *ᵥ design.atom atomIndex)
      = (value + design.weight atomIndex) / ((m : ℝ) * design.weight atomIndex) := by
  have hweightPos := design.weight_pos atomIndex
  have hsandwich := scaledAtom_reading_chartAtomQuadric design
    (chartMultiplierAssembly activeSet activeWeight tightDir) atomIndex
  rw [← projection_mul_multiplier_eq_sandwich_of_isChartStationaryData hdata,
    diagonal_projection_mul_multiplier_of_isChartStationaryData hdata atomIndex,
    scaledAtomRows_row, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hweightPos.le] at hsandwich
  have hsizeNe : (m : ℝ) ≠ 0 := by
    have hsizePos := size_pos_of_isChartStationaryData hdata
    exact_mod_cast hsizePos.ne'
  set reading := design.atom atomIndex
    ⬝ᵥ (chartAtomQuadric design (chartMultiplierAssembly activeSet activeWeight tightDir)
      *ᵥ design.atom atomIndex) with hreading
  rw [eq_div_iff (mul_ne_zero hsizeNe hweightPos.ne')]
  calc reading * ((m : ℝ) * design.weight atomIndex)
      = (design.weight atomIndex * reading) * (m : ℝ) := by ring
    _ = (value + design.weight atomIndex) * ((m : ℝ))⁻¹ * (m : ℝ) := by rw [hsandwich]
    _ = value + design.weight atomIndex := by
        rw [mul_assoc, inv_mul_cancel₀ hsizeNe, mul_one]

/-! ## Determination at size six -/

/-- A symmetric form with the deformed readings `(v + t_c)/(6 t_c)` at the six
atoms of a design. -/
def IsDeformedReadingQuadric (design : WeightedDesign 6 3) (value : ℝ)
    (form : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  formᵀ = form ∧ ∀ atomIndex, design.atom atomIndex ⬝ᵥ (form *ᵥ design.atom atomIndex)
    = (value + design.weight atomIndex) / (6 * design.weight atomIndex)

/-- At value zero, six times a deformed reading quadric is a unit-reading quadric. -/
theorem isUnitReadingQuadric_of_isDeformedReadingQuadric_zero {design : WeightedDesign 6 3}
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hform : IsDeformedReadingQuadric design 0 form) :
    IsUnitReadingQuadric design.atom ((6 : ℝ) • form) := by
  refine ⟨by rw [Matrix.transpose_smul, hform.1], fun atomIndex => ?_⟩
  have hweightNe := (design.weight_pos atomIndex).ne'
  rw [Matrix.smul_mulVec, dotProduct_smul, hform.2 atomIndex, smul_eq_mul]
  field_simp
  ring

/-- **Off every conic the deformed reading quadric is unique.** -/
theorem isDeformedReadingQuadric_unique {design : WeightedDesign 6 3}
    (hnc : HasNoCommonQuadric design.atom) {value : ℝ} {left right : Matrix (Fin 3) (Fin 3) ℝ}
    (hleft : IsDeformedReadingQuadric design value left)
    (hright : IsDeformedReadingQuadric design value right) : left = right :=
  eq_of_hasNoCommonQuadric_of_forall_form_eq hnc hleft.1 hright.1
    fun atomIndex => by rw [hleft.2 atomIndex, hright.2 atomIndex]

variable {activeSubsetSix : activeIndex → Finset (Fin 6)} {tightDirSix : activeIndex → (Fin 6 → ℝ)}

/-- The atom quadric of the assembly is a deformed reading quadric of the value. -/
theorem isDeformedReadingQuadric_chartAtomQuadric_of_isChartStationaryData
    {design : WeightedDesign 6 3}
    (hdata : IsChartStationaryData 3 (projectionOfDesign design) design.weight value activeSet
      activeSubsetSix activeWeight tightDirSix) :
    IsDeformedReadingQuadric design value
      (chartAtomQuadric design (chartMultiplierAssembly activeSet activeWeight tightDirSix)) := by
  refine ⟨chartAtomQuadric_transpose design
    (transpose_chartMultiplierAssembly_of_isChartStationaryData hdata), fun atomIndex => ?_⟩
  rw [atom_reading_chartAtomQuadric_of_isChartStationaryData hdata atomIndex]
  norm_num

/-- **Every deformed reading quadric is positive semidefinite at a chart stationary
datum of its value, off every conic.**  It equals the atom quadric of the assembly. -/
theorem posSemidef_of_isDeformedReadingQuadric_of_isChartStationaryData
    {design : WeightedDesign 6 3}
    (hdata : IsChartStationaryData 3 (projectionOfDesign design) design.weight value activeSet
      activeSubsetSix activeWeight tightDirSix)
    (hnc : HasNoCommonQuadric design.atom) {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hform : IsDeformedReadingQuadric design value form) : form.PosSemidef := by
  rw [isDeformedReadingQuadric_unique hnc hform
    (isDeformedReadingQuadric_chartAtomQuadric_of_isChartStationaryData hdata)]
  exact posSemidef_chartAtomQuadric design
    (posSemidef_chartMultiplierAssembly_of_isChartStationaryData hdata)

/-- **The exclusion**: a design off every conic whose deformed reading quadric of
value `v` is not positive semidefinite admits no chart stationary datum of value
`v` on its chart. -/
theorem not_isChartStationaryData_of_not_posSemidef_deformedReading {design : WeightedDesign 6 3}
    (hnc : HasNoCommonQuadric design.atom) {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hform : IsDeformedReadingQuadric design value form) (hnot : ¬ form.PosSemidef) :
    ¬ IsChartStationaryData 3 (projectionOfDesign design) design.weight value activeSet
      activeSubsetSix activeWeight tightDirSix :=
  fun hdata =>
    hnot (posSemidef_of_isDeformedReadingQuadric_of_isChartStationaryData hdata hnc hform)

/-! ## The crux -/

/-- **Every `(6,3)` crux carries a positive semidefinite deformed reading quadric at
its chart value.**  The crux's strong stationarity is kernel; choose one tight
direction on each active block, refine to a weak bundle with multipliers, and take
the atom quadric of that assembly. -/
theorem SixThreeCrux.exists_posSemidef_deformedReadingQuadric (crux : SixThreeCrux) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℝ,
      IsDeformedReadingQuadric crux.design (chartObjective (chartPointOfDesign crux.design)) form
        ∧ form.PosSemidef := by
  have hstrong := crux.isChartStrongStationaryData
  set point := chartPointOfDesign crux.design with hpoint
  let selection : Finset (Fin 6) → (Fin 6 → ℝ) := fun activeLabel =>
    if hmem : activeLabel ∈ chartArgmaxFamily point
      then Classical.choose (hstrong.exists_tightDir activeLabel hmem) else 0
  have hselection : ∀ activeLabel ∈ chartArgmaxFamily point,
      IsChartTightDirection point.chart point.weight (chartObjective point)
        (id activeLabel) (selection activeLabel) := by
    intro activeLabel hmem
    simp only [selection, hmem, ↓reduceDIte]
    exact Classical.choose_spec (hstrong.exists_tightDir activeLabel hmem)
  obtain ⟨multiplier, hdata⟩ :=
    exists_multiplier_isChartStationaryData_of_isChartStrongStationaryData hstrong selection
      hselection
  have hdata' : IsChartStationaryData 3 (projectionOfDesign crux.design) crux.design.weight
      (chartObjective point) (chartArgmaxFamily point) id multiplier selection := hdata
  exact ⟨chartAtomQuadric crux.design
      (chartMultiplierAssembly (chartArgmaxFamily point) multiplier selection),
    isDeformedReadingQuadric_chartAtomQuadric_of_isChartStationaryData hdata',
    posSemidef_chartAtomQuadric crux.design
      (posSemidef_chartMultiplierAssembly_of_isChartStationaryData hdata')⟩

end Gtz
