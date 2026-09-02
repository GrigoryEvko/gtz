import Gtz.Quantitative.CriticalQuadric
import Gtz.Design.LineFreeConicBridge

/-!
# The critical quadric at size six is the unit-reading quadric

`Gtz.Quantitative.CriticalQuadric` proves that an atom-chart stationary datum of
value `v` puts every atom on the central quadric `g_c^T Lambda g_c = v`, with
`Lambda` positive semidefinite of trace `v`.  Its header records that at the
tetrahedron (`m = 4`) the six affine conditions of the quadric law
underdetermine a symmetric `3x3` form.  This file records the size-six fact:
six atoms off every conic (`Gtz.HasNoCommonQuadric`) DETERMINE the form.

## The unit-reading quadric

A symmetric form `U` with `g_c^T U g_c = 1` at every atom is a unit-reading
quadric of the design.  Off every conic it is unique
(`isUnitReadingQuadric_unique`), so it is an invariant of the design.  Its
trace is one at every design, by Parseval alone
(`trace_eq_one_of_isUnitReadingQuadric`).

## The determination

At a stationary datum of value `v ≠ 0` off every conic, the multiplier is
`v` times the unit-reading quadric
(`multiplierMatrix_eq_value_smul_of_isQuadricStationaryData`).  So the
unit-reading quadric is positive semidefinite there
(`posSemidef_of_isQuadricStationaryData_of_isUnitReadingQuadric`): the six
atoms lie on an ellipsoid.  A design with this property is ELLIPTIC
(`IsEllipticDesign`).  Every stationary datum with nonzero value sits at an
elliptic design (`isEllipticDesign_of_isQuadricStationaryData`), and a design
that is not elliptic admits no such datum
(`not_isQuadricStationaryData_of_not_isEllipticDesign`).

## Where this bites, measured

At 256 bits (`unit_reading_census.jl`, session scratchpad) the unique
unit-reading quadric is positive semidefinite at 5.6 percent of flat random
designs, 5.9 percent at weight skew six, 57 percent of Klein-symmetric members,
and 9.75 percent of Klein members near the K_4 corner.  The trace is one in every
sample.  So the exclusion removes about 94 percent of random designs from the
atom-chart critical set.

## Firewall

`Gtz.IsQuadricStationaryData` is a hypothesis, never a theorem, as its file says.
The crux of `Gtz.Quantitative.SixThreeCrux` lives in the projection chart, whose
stationarity fixes only the diagonal of a `6x6` assembly.  Nothing here produces
a datum.  Over the complex field six rank-one forms do not span the Hermitian
forms, so no analogue of the determination exists there.
-/

namespace Gtz

open Matrix

/-- A symmetric form that reads one at every atom of a six-atom rank-three
family. -/
def IsUnitReadingQuadric (atoms : Fin 6 → (Fin 3 → ℝ)) (form : Matrix (Fin 3) (Fin 3) ℝ) :
    Prop :=
  formᵀ = form ∧ ∀ atomIndex, atoms atomIndex ⬝ᵥ (form *ᵥ atoms atomIndex) = 1

/-- A design is elliptic when some unit-reading quadric is positive semidefinite:
its six atoms lie on an ellipsoid. -/
def IsEllipticDesign (design : WeightedDesign 6 3) : Prop :=
  ∃ form : Matrix (Fin 3) (Fin 3) ℝ, IsUnitReadingQuadric design.atom form ∧ form.PosSemidef

/-! ## Determination by the six atom values -/

/-- **Off every conic, a symmetric form is determined by its six atom values.**
Two symmetric forms with the same value at every atom differ by a form that
annihilates every atom, which `Gtz.HasNoCommonQuadric` forces to be zero. -/
theorem eq_of_hasNoCommonQuadric_of_forall_form_eq {atoms : Fin 6 → (Fin 3 → ℝ)}
    (hnc : HasNoCommonQuadric atoms) {left right : Matrix (Fin 3) (Fin 3) ℝ}
    (hleft : leftᵀ = left) (hright : rightᵀ = right)
    (hagree : ∀ atomIndex, atoms atomIndex ⬝ᵥ (left *ᵥ atoms atomIndex)
      = atoms atomIndex ⬝ᵥ (right *ᵥ atoms atomIndex)) :
    left = right := by
  have hzero : left - right = 0 := by
    refine hnc (left - right) ?_ ?_
    · rw [Matrix.transpose_sub, hleft, hright]
    · intro atomIndex
      rw [Matrix.sub_mulVec, dotProduct_sub, hagree atomIndex, sub_self]
  exact sub_eq_zero.mp hzero

/-- **The unit-reading quadric is unique off every conic.** -/
theorem isUnitReadingQuadric_unique {atoms : Fin 6 → (Fin 3 → ℝ)}
    (hnc : HasNoCommonQuadric atoms) {left right : Matrix (Fin 3) (Fin 3) ℝ}
    (hleft : IsUnitReadingQuadric atoms left) (hright : IsUnitReadingQuadric atoms right) :
    left = right :=
  eq_of_hasNoCommonQuadric_of_forall_form_eq hnc hleft.1 hright.1
    fun atomIndex => by rw [hleft.2 atomIndex, hright.2 atomIndex]

/-! ## The trace is one, by Parseval -/

/-- **The trace of a unit-reading quadric is one.**  Pair the form against the
Parseval identity: the trace against each atom matrix is the reading, which is
one, and the weights sum to one.  No stationarity is involved. -/
theorem trace_eq_one_of_isUnitReadingQuadric (design : WeightedDesign 6 3)
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hform : IsUnitReadingQuadric design.atom form) :
    Matrix.trace form = 1 := by
  have hparseval := design.isParseval
  calc Matrix.trace form
      = Matrix.trace (form * 1) := by rw [Matrix.mul_one]
    _ = Matrix.trace (form * ∑ c, design.weight c • atomMatrix (design.atom c)) := by
        rw [hparseval]
    _ = ∑ c, design.weight c * (design.atom c ⬝ᵥ (form *ᵥ design.atom c)) := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, atomMatrix, Matrix.mul_vecMulVec,
          Matrix.trace_vecMulVec, dotProduct_comm]
    _ = ∑ c, design.weight c := Finset.sum_congr rfl fun c _ => by rw [hform.2 c, mul_one]
    _ = 1 := design.weight_sum_one

/-! ## The multiplier is the unit-reading quadric -/

variable {activeIndex : Type*} {design : WeightedDesign 6 3} {value : ℝ}
  {multiplierMatrix : Matrix (Fin 3) (Fin 3) ℝ} {activeSet : Finset activeIndex}
  {activeSubset : activeIndex → Finset (Fin 6)} {activeWeight : activeIndex → ℝ}
  {tightDir : activeIndex → (Fin 3 → ℝ)}

/-- **The multiplier is `value` times any unit-reading quadric, off every conic.**
The quadric law reads `value` at every atom, `value • form` reads `value • 1`,
and both sides are symmetric. -/
theorem multiplierMatrix_eq_value_smul_of_isQuadricStationaryData
    (hdata : IsQuadricStationaryData design value multiplierMatrix activeSet activeSubset
      activeWeight tightDir)
    (hnc : HasNoCommonQuadric design.atom) {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hform : IsUnitReadingQuadric design.atom form) :
    multiplierMatrix = value • form := by
  refine eq_of_hasNoCommonQuadric_of_forall_form_eq hnc ?_ ?_ ?_
  · exact transpose_eq_of_isHermitian
      (posSemidef_multiplierMatrix_of_isQuadricStationaryData hdata).1
  · rw [Matrix.transpose_smul, hform.1]
  · intro atomIndex
    rw [quadricLaw_of_isQuadricStationaryData hdata atomIndex, Matrix.smul_mulVec,
      dotProduct_smul, hform.2 atomIndex, smul_eq_mul, mul_one]

/-- **The unit-reading quadric is positive semidefinite at a stationary datum of
nonzero value, off every conic.**  It is the multiplier divided by the value, and
the value is positive. -/
theorem posSemidef_of_isQuadricStationaryData_of_isUnitReadingQuadric
    (hdata : IsQuadricStationaryData design value multiplierMatrix activeSet activeSubset
      activeWeight tightDir)
    (hvalueNe : value ≠ 0) (hnc : HasNoCommonQuadric design.atom)
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hform : IsUnitReadingQuadric design.atom form) :
    form.PosSemidef := by
  have hvaluePos : 0 < value :=
    lt_of_le_of_ne (value_nonneg_of_isQuadricStationaryData hdata) (Ne.symm hvalueNe)
  have hmultiplier := posSemidef_multiplierMatrix_of_isQuadricStationaryData hdata
  rw [multiplierMatrix_eq_value_smul_of_isQuadricStationaryData hdata hnc hform] at hmultiplier
  exact (posSemidef_smul_iff hvaluePos).mp hmultiplier

/-! ## Elliptic designs -/

/-- **Every stationary datum of nonzero value sits at an elliptic design.**  The
multiplier divided by the value is a symmetric, positive semidefinite,
unit-reading quadric.  No conic hypothesis is necessary here. -/
theorem isEllipticDesign_of_isQuadricStationaryData
    (hdata : IsQuadricStationaryData design value multiplierMatrix activeSet activeSubset
      activeWeight tightDir) (hvalueNe : value ≠ 0) :
    IsEllipticDesign design := by
  have hvaluePos : 0 < value :=
    lt_of_le_of_ne (value_nonneg_of_isQuadricStationaryData hdata) (Ne.symm hvalueNe)
  have hmultiplier := posSemidef_multiplierMatrix_of_isQuadricStationaryData hdata
  refine ⟨value⁻¹ • multiplierMatrix, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.transpose_smul, transpose_eq_of_isHermitian hmultiplier.1]
  · intro atomIndex
    rw [Matrix.smul_mulVec, dotProduct_smul, quadricLaw_of_isQuadricStationaryData hdata atomIndex,
      smul_eq_mul, inv_mul_cancel₀ hvalueNe]
  · exact (posSemidef_smul_iff (inv_pos.mpr hvaluePos)).mpr hmultiplier

/-- **A design that is not elliptic admits no stationary datum of nonzero
value.**  The exclusion form of the previous theorem. -/
theorem not_isQuadricStationaryData_of_not_isEllipticDesign
    (hnot : ¬ IsEllipticDesign design) (hvalueNe : value ≠ 0) :
    ¬ IsQuadricStationaryData design value multiplierMatrix activeSet activeSubset
      activeWeight tightDir :=
  fun hdata => hnot (isEllipticDesign_of_isQuadricStationaryData hdata hvalueNe)

/-- **Off every conic, a design is elliptic exactly when its unit-reading quadric
is positive semidefinite.**  The reading map is a bijection there, so the
existential in `IsEllipticDesign` has at most one witness. -/
theorem isEllipticDesign_iff_of_hasNoCommonQuadric (hnc : HasNoCommonQuadric design.atom)
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hform : IsUnitReadingQuadric design.atom form) :
    IsEllipticDesign design ↔ form.PosSemidef := by
  constructor
  · rintro ⟨other, hother, hpsd⟩
    rw [isUnitReadingQuadric_unique hnc hform hother]
    exact hpsd
  · exact fun hpsd => ⟨form, hform, hpsd⟩

/-! ## Existence off every conic -/

/-- The symmetric conic with the specified six coordinates, the inverse of
`Gtz.conicCoords`. -/
noncomputable def conicOfCoords (coords : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![coords 0, coords 3 / 2, coords 4 / 2],
    ![coords 3 / 2, coords 1, coords 5 / 2],
    ![coords 4 / 2, coords 5 / 2, coords 2]]

theorem conicOfCoords_transpose (coords : Fin 6 → ℝ) :
    (conicOfCoords coords)ᵀ = conicOfCoords coords := by
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;> simp [conicOfCoords]

theorem conicCoords_conicOfCoords (coords : Fin 6 → ℝ) :
    conicCoords (conicOfCoords coords) = coords := by
  funext coordIndex
  fin_cases coordIndex <;> simp [conicCoords, conicOfCoords] <;> ring

/-- A coordinate of a right multiplication by the Veronese grid is the Veronese
pairing of one atom. -/
theorem veroneseGrid_mulVec_apply (atoms : Fin 6 → Fin 3 → ℝ) (coords : Fin 6 → ℝ)
    (atomIndex : Fin 6) :
    (veroneseGrid atoms *ᵥ coords) atomIndex = veroneseCoords (atoms atomIndex) ⬝ᵥ coords := by
  simp [Matrix.mulVec, veroneseGrid, dotProduct]

/-- **Off every conic a unit-reading quadric exists.**  The inverse Veronese grid
sends the all-ones reading vector to the conic coordinates. -/
theorem exists_isUnitReadingQuadric_of_hasNoCommonQuadric {atoms : Fin 6 → (Fin 3 → ℝ)}
    (hnc : HasNoCommonQuadric atoms) :
    ∃ form : Matrix (Fin 3) (Fin 3) ℝ, IsUnitReadingQuadric atoms form := by
  have hdet : (veroneseGrid atoms).det ≠ 0 :=
    (hasNoCommonQuadric_iff_veroneseGrid_det_ne_zero atoms).mp hnc
  set coords : Fin 6 → ℝ := (veroneseGrid atoms)⁻¹ *ᵥ (fun _ => 1) with hcoords
  refine ⟨conicOfCoords coords, conicOfCoords_transpose coords, fun atomIndex => ?_⟩
  rw [conic_form_eq_veronese_dotProduct (conicOfCoords_transpose coords),
    conicCoords_conicOfCoords, ← veroneseGrid_mulVec_apply, hcoords, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- **The exclusion, off every conic**: a design whose unit-reading quadric is
not positive semidefinite admits no stationary datum of nonzero value. -/
theorem not_isQuadricStationaryData_of_not_posSemidef_of_hasNoCommonQuadric
    (hnc : HasNoCommonQuadric design.atom) {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hform : IsUnitReadingQuadric design.atom form) (hnot : ¬ form.PosSemidef)
    (hvalueNe : value ≠ 0) :
    ¬ IsQuadricStationaryData design value multiplierMatrix activeSet activeSubset
      activeWeight tightDir :=
  fun hdata =>
    hnot (posSemidef_of_isQuadricStationaryData_of_isUnitReadingQuadric hdata hvalueNe hnc hform)

end Gtz
