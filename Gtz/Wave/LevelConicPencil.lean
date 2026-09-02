/-
# The level conic of a crux and the pencil value bound

## The statement

A stress-free `(6,3)` design carries one symmetric matrix for every prescription of
six readings, one at each atom, because the six atom matrices are a basis of the
symmetric `3 × 3` matrices. Three prescriptions matter here.

* The SUMMED CONIC `N` reads one at every atom (`Gtz.IsSummedConic`).
* The INVERSE-WEIGHT CONIC `Λ` reads `1 / t_c` at the atom `c`.
* The LEVEL CONIC `N_v` at a value `v` reads `1 + v / t_c` at the atom `c`.

Uniqueness gives the identity `N_v = N + v Λ`. The theorem of this module: at a crux
the level conic at the crux value is positive semidefinite. Its corollary is the PENCIL
BOUND: for every probe `x`,

    `(-v) · xᵀ Λ x ≤ xᵀ N x`.

At the atom `x = g_c` the pencil bound reads `(-v) / t_c ≤ 1`, the weight floor. At a
uniform weight `Λ = 6 N` and the pencil bound is the floor. Measured, not proved: at a
nonuniform weight the pencil bound is stronger than the floor
(`scratchpad/fakecrux/qaudit_pencil.jl`). No theorem of this module states that.

## The proof

The crux datum gives the assembly `Ξ = ∑ μ_T y_T y_Tᵀ`, a positive semidefinite matrix that
commutes with the chart `P`. Its range block in the design coordinates is
`Ω = Vᵀ Ξ V` with `V` the scaled frame, `P = V Vᵀ` and `Vᵀ V = 1`. Then `Ω` is positive
semidefinite and `P Ξ P = V Ω Vᵀ`. The commutation gives `P Ξ = P Ξ P`, and the diagonal of
`P Ξ` is `(v + t_c) / 6`, from the tightness of every active direction. The diagonal of
`V Ω Vᵀ` is `t_c · g_cᵀ Ω g_c`. Then `6 Ω` reads `1 + v / t_c` at every atom, and `6 Ω` is the
level conic by uniqueness.

## Dependence

Existence and uniqueness of a prescribed conic take `IsStressFreeDesign`, which a crux
supplies through `SixThreeCrux.isStressFreeDesign`. The positivity takes the crux datum
`SixThreeCrux.exists_multiplier_isChartStationaryData`.
-/

import Gtz.Wave.ConicLeverageFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ### Prescribed conics -/

/-- **A prescribed conic.** A symmetric matrix with the given reading at every atom. -/
def IsPrescribedConic (design : WeightedDesign 6 3) (reading : Fin 6 → ℝ)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  conicᵀ = conic
    ∧ ∀ atomIndex : Fin 6,
        design.atom atomIndex ⬝ᵥ (conic *ᵥ design.atom atomIndex) = reading atomIndex

/-- **The level conic.** It reads `1 + value / t_c` at the atom `c`. -/
def IsLevelConic (design : WeightedDesign 6 3) (value : ℝ)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsPrescribedConic design (fun atomIndex => 1 + value / design.weight atomIndex) conic

/-- **The inverse-weight conic.** It reads `1 / t_c` at the atom `c`. -/
def IsInverseWeightConic (design : WeightedDesign 6 3) (conic : Matrix (Fin 3) (Fin 3) ℝ) :
    Prop :=
  IsPrescribedConic design (fun atomIndex => (design.weight atomIndex)⁻¹) conic

/-- The summed conic is the prescribed conic with reading one. No consumer at this time:
the crux theorems read the summed conic directly. -/
theorem isSummedConic_iff_isPrescribedConic (design : WeightedDesign 6 3)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSummedConic design conic ↔ IsPrescribedConic design (fun _ => 1) conic :=
  Iff.rfl

/-- **Existence.** A stress-free design carries a conic with every prescription of
readings: the combination of its six dual conics with the readings as coefficients. -/
theorem exists_prescribedConic_of_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (reading : Fin 6 → ℝ) :
    ∃ conic : Matrix (Fin 3) (Fin 3) ℝ, IsPrescribedConic design reading conic := by
  have hdual : ∀ chosen : Fin 6, ∃ conic : Matrix (Fin 3) (Fin 3) ℝ, conicᵀ = conic
      ∧ ∀ atomIndex : Fin 6, design.atom atomIndex ⬝ᵥ (conic *ᵥ design.atom atomIndex)
          = if atomIndex = chosen then 1 else 0 :=
    fun chosen => exists_dualConic_of_stressFree design hstressFree chosen
  choose dual hdualSymm hdualRead using hdual
  refine ⟨∑ chosen, reading chosen • dual chosen, ?_, ?_⟩
  · rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun chosen _ => by rw [Matrix.transpose_smul, hdualSymm chosen]
  · intro atomIndex
    simp [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, hdualRead]

/-- **The trace of a prescribed conic.** Parseval reads the conic against the weights. -/
theorem trace_prescribedConic (design : WeightedDesign 6 3) {reading : Fin 6 → ℝ}
    {conic : Matrix (Fin 3) (Fin 3) ℝ} (hconic : IsPrescribedConic design reading conic) :
    Matrix.trace conic = ∑ atomIndex, design.weight atomIndex * reading atomIndex := by
  calc Matrix.trace conic
      = Matrix.trace (conic * ∑ atomIndex, design.weight atomIndex
          • atomMatrix (design.atom atomIndex)) := by
        rw [design.isParseval, Matrix.mul_one]
    _ = ∑ atomIndex, design.weight atomIndex
          * (design.atom atomIndex ⬝ᵥ (conic *ᵥ design.atom atomIndex)) := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun atomIndex _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_atomMatrix]
    _ = ∑ atomIndex, design.weight atomIndex * reading atomIndex := by
        exact Finset.sum_congr rfl fun atomIndex _ => by rw [hconic.2 atomIndex]

/-- **The trace of the level conic** is the weight total shifted by six times the value. -/
theorem trace_levelConic (design : WeightedDesign 6 3) {value : ℝ}
    {conic : Matrix (Fin 3) (Fin 3) ℝ} (hconic : IsLevelConic design value conic) :
    Matrix.trace conic = 1 + 6 * value := by
  rw [trace_prescribedConic design hconic]
  have hterm : ∀ atomIndex : Fin 6,
      design.weight atomIndex * (1 + value / design.weight atomIndex)
        = design.weight atomIndex + value := by
    intro atomIndex
    have hne : design.weight atomIndex ≠ 0 := (design.weight_pos atomIndex).ne'
    field_simp
  simp only [hterm, Finset.sum_add_distrib, design.weight_sum_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### Uniqueness -/

/-- **A symmetric form that reads zero at every atom of a stress-free design is zero.**
The form is a combination of the atom matrices. Its trace pairing with itself is a
combination of its readings, and that trace pairing is the sum of its squared entries. -/
theorem eq_zero_of_readings_eq_zero_of_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hsymm : formᵀ = form)
    (hzero : ∀ atomIndex : Fin 6, design.atom atomIndex ⬝ᵥ (form *ᵥ design.atom atomIndex) = 0) :
    form = 0 := by
  obtain ⟨coeff, hcoeff⟩ := exists_expansion_of_stressFree design hstressFree form hsymm
  have htrace : Matrix.trace (form * form) = 0 := by
    calc Matrix.trace (form * form)
        = Matrix.trace (form * ∑ atomIndex, coeff atomIndex
            • atomMatrix (design.atom atomIndex)) := by rw [hcoeff]
      _ = ∑ atomIndex, coeff atomIndex
            * (design.atom atomIndex ⬝ᵥ (form *ᵥ design.atom atomIndex)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun atomIndex _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_atomMatrix]
      _ = 0 := by simp [hzero]
  have hsquares : Matrix.trace (form * form)
      = ∑ rowIndex, ∑ colIndex, form rowIndex colIndex ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun rowIndex _ => Finset.sum_congr rfl fun colIndex _ => ?_
    have hentry : form colIndex rowIndex = form rowIndex colIndex := by
      have hread := congrFun (congrFun hsymm rowIndex) colIndex
      simpa [Matrix.transpose_apply] using hread
    rw [hentry, sq]
  rw [hsquares] at htrace
  ext rowIndex colIndex
  have hrow : ∑ colIndex, form rowIndex colIndex ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
      htrace rowIndex (Finset.mem_univ _)
  have hentry : form rowIndex colIndex ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrow colIndex
      (Finset.mem_univ _)
  rw [Matrix.zero_apply]
  exact pow_eq_zero_iff (by norm_num) |>.mp hentry

/-- **Uniqueness.** Two prescribed conics with the same readings are equal. -/
theorem prescribedConic_unique_of_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) {reading : Fin 6 → ℝ}
    {left right : Matrix (Fin 3) (Fin 3) ℝ} (hleft : IsPrescribedConic design reading left)
    (hright : IsPrescribedConic design reading right) : left = right := by
  have hdiff := eq_zero_of_readings_eq_zero_of_stressFree design hstressFree (left - right)
    (by rw [Matrix.transpose_sub, hleft.1, hright.1])
    (fun atomIndex => by
      rw [Matrix.sub_mulVec, dotProduct_sub, hleft.2 atomIndex, hright.2 atomIndex, sub_self])
  exact sub_eq_zero.mp hdiff

/-! ### The pencil identity -/

/-- **The pencil.** The summed conic plus the value times the inverse-weight conic is a
level conic at that value. -/
theorem isLevelConic_add_smul (design : WeightedDesign 6 3) (value : ℝ)
    {summed inverse : Matrix (Fin 3) (Fin 3) ℝ} (hsummed : IsSummedConic design summed)
    (hinverse : IsInverseWeightConic design inverse) :
    IsLevelConic design value (summed + value • inverse) := by
  refine ⟨by rw [Matrix.transpose_add, Matrix.transpose_smul, hsummed.1, hinverse.1],
    fun atomIndex => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, hsummed.2 atomIndex,
    hinverse.2 atomIndex]
  simp only [smul_eq_mul, div_eq_mul_inv]

/-- **The pencil identity.** At a stress-free design the level conic is the summed conic
plus the value times the inverse-weight conic. -/
theorem levelConic_eq_add_smul_of_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) {value : ℝ}
    {level summed inverse : Matrix (Fin 3) (Fin 3) ℝ} (hlevel : IsLevelConic design value level)
    (hsummed : IsSummedConic design summed) (hinverse : IsInverseWeightConic design inverse) :
    level = summed + value • inverse :=
  prescribedConic_unique_of_stressFree design hstressFree hlevel
    (isLevelConic_add_smul design value hsummed hinverse)

/-- **The uniform reading.** At a uniform weight the inverse-weight conic is six times the
summed conic. -/
theorem inverseWeightConic_eq_six_smul_summedConic_of_uniform (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design)
    (huniform : ∀ atomIndex : Fin 6, design.weight atomIndex = 1 / 6)
    {summed inverse : Matrix (Fin 3) (Fin 3) ℝ} (hsummed : IsSummedConic design summed)
    (hinverse : IsInverseWeightConic design inverse) :
    inverse = (6 : ℝ) • summed := by
  refine prescribedConic_unique_of_stressFree design hstressFree hinverse
    ⟨by rw [Matrix.transpose_smul, hsummed.1], fun atomIndex => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, hsummed.2 atomIndex, smul_eq_mul, mul_one]
  show (6 : ℝ) = (design.weight atomIndex)⁻¹
  rw [huniform atomIndex]
  norm_num

/-! ### The range block of the assembly -/

/-- **The range block of the assembly** in the design coordinates, `Ω = Vᵀ Ξ V`. -/
noncomputable def assemblyRangeBlock (design : WeightedDesign 6 3) {activeIndex : Type*}
    (activeSet : Finset activeIndex) (activeWeight : activeIndex → ℝ)
    (tightDir : activeIndex → (Fin 6 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (scaledAtomRows design)ᵀ * chartMultiplierAssembly activeSet activeWeight tightDir
    * scaledAtomRows design

/-- The diagonal entry of a sandwich `A Ω Aᵀ` is the reading of `Ω` at the row of `A`. -/
theorem mul_mul_transpose_apply_diag {rows cols : ℕ} (frame : Matrix (Fin rows) (Fin cols) ℝ)
    (form : Matrix (Fin cols) (Fin cols) ℝ) (rowIndex : Fin rows) :
    (frame * form * frameᵀ) rowIndex rowIndex = frame rowIndex ⬝ᵥ (form *ᵥ frame rowIndex) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun first _ => Finset.sum_congr rfl fun second _ => ?_
  ring

variable {activeIndex : Type*} {activeSet : Finset activeIndex}
  {activeSubset : activeIndex → Finset (Fin 6)} {activeWeight : activeIndex → ℝ}
  {tightDir : activeIndex → (Fin 6 → ℝ)}

/-- The range block is positive semidefinite, as a sandwich of the assembly. -/
theorem assemblyRangeBlock_posSemidef (design : WeightedDesign 6 3)
    {projection : Matrix (Fin 6) (Fin 6) ℝ} {weight : Fin 6 → ℝ} {value : ℝ}
    (hdata : IsChartStationaryData 3 projection weight value activeSet activeSubset
      activeWeight tightDir) :
    (assemblyRangeBlock design activeSet activeWeight tightDir).PosSemidef := by
  have hsandwich := Matrix.PosSemidef.conjTranspose_mul_mul_same
    (posSemidef_chartMultiplierAssembly_of_isChartStationaryData hdata) (scaledAtomRows design)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsandwich
  exact hsandwich

/-- The range block is symmetric. -/
theorem assemblyRangeBlock_transpose (design : WeightedDesign 6 3)
    {projection : Matrix (Fin 6) (Fin 6) ℝ} {weight : Fin 6 → ℝ} {value : ℝ}
    (hdata : IsChartStationaryData 3 projection weight value activeSet activeSubset
      activeWeight tightDir) :
    (assemblyRangeBlock design activeSet activeWeight tightDir)ᵀ
      = assemblyRangeBlock design activeSet activeWeight tightDir := by
  rw [assemblyRangeBlock, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_chartMultiplierAssembly_of_isChartStationaryData hdata, Matrix.mul_assoc]

/-- **The sandwich.** The chart, the assembly and the chart again make the scaled frame,
the range block and the frame again. -/
theorem projection_mul_assembly_mul_projection (design : WeightedDesign 6 3) :
    projectionOfDesign design * chartMultiplierAssembly activeSet activeWeight tightDir
        * projectionOfDesign design
      = scaledAtomRows design * assemblyRangeBlock design activeSet activeWeight tightDir
        * (scaledAtomRows design)ᵀ := by
  simp only [projectionOfDesign, assemblyRangeBlock, Matrix.mul_assoc]

/-- **The reading of the range block.** At a datum of the chart point of a design, the
range block reads `(value + t_c) / (6 t_c)` at the atom `c`. The diagonal of `P Ξ` is
`(value + t_c) / 6`, the commutation makes it the diagonal of `P Ξ P`, and the sandwich
turns that diagonal into `t_c` times the reading. -/
theorem dotProduct_assemblyRangeBlock_mulVec (design : WeightedDesign 6 3) {value : ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign design).chart
      (chartPointOfDesign design).weight value activeSet activeSubset activeWeight tightDir)
    (atomIndex : Fin 6) :
    design.atom atomIndex
        ⬝ᵥ (assemblyRangeBlock design activeSet activeWeight tightDir *ᵥ design.atom atomIndex)
      = (value + design.weight atomIndex) / (6 * design.weight atomIndex) := by
  have hdiag := diagonal_projection_mul_multiplier_of_isChartStationaryData hdata atomIndex
  rw [projection_mul_multiplier_eq_sandwich_of_isChartStationaryData hdata] at hdiag
  have hchart : (chartPointOfDesign design).chart = projectionOfDesign design := rfl
  have hweight : (chartPointOfDesign design).weight atomIndex = design.weight atomIndex := rfl
  rw [hchart, projection_mul_assembly_mul_projection design, mul_mul_transpose_apply_diag,
    scaledAtomRows_row, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt (design.weight_pos atomIndex).le, hweight]
    at hdiag
  have hne : design.weight atomIndex ≠ 0 := (design.weight_pos atomIndex).ne'
  simp only [Nat.cast_ofNat] at hdiag
  rw [eq_div_iff (by positivity)]
  linarith

/-- **Six times the range block is the level conic**, at any datum of the chart point. -/
theorem isLevelConic_six_smul_assemblyRangeBlock (design : WeightedDesign 6 3) {value : ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign design).chart
      (chartPointOfDesign design).weight value activeSet activeSubset activeWeight tightDir) :
    IsLevelConic design value
      ((6 : ℝ) • assemblyRangeBlock design activeSet activeWeight tightDir) := by
  refine ⟨by rw [Matrix.transpose_smul, assemblyRangeBlock_transpose design hdata],
    fun atomIndex => ?_⟩
  show design.atom atomIndex ⬝ᵥ (((6 : ℝ) • assemblyRangeBlock design activeSet activeWeight
    tightDir) *ᵥ design.atom atomIndex) = 1 + value / design.weight atomIndex
  rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_assemblyRangeBlock_mulVec design hdata,
    smul_eq_mul]
  have hne : design.weight atomIndex ≠ 0 := (design.weight_pos atomIndex).ne'
  field_simp
  ring

/-! ### The level conic at a crux -/

/-- **THE LEVEL CONIC OF A CRUX IS POSITIVE SEMIDEFINITE.** The level conic at the crux
value is six times the range block of the crux assembly, which is a sandwich of a positive
semidefinite matrix. -/
theorem SixThreeCrux.levelConic_posSemidef (crux : SixThreeCrux)
    (conic : Matrix (Fin 3) (Fin 3) ℝ)
    (hconic : IsLevelConic crux.design (chartObjective (chartPointOfDesign crux.design)) conic) :
    conic.PosSemidef := by
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  rw [prescribedConic_unique_of_stressFree crux.design crux.isStressFreeDesign hconic
    (isLevelConic_six_smul_assemblyRangeBlock crux.design hdata)]
  exact (assemblyRangeBlock_posSemidef crux.design hdata).smul (by norm_num)

/-- **A crux carries a positive semidefinite level conic**, with trace `1 + 6 v`. -/
theorem SixThreeCrux.exists_posSemidef_levelConic (crux : SixThreeCrux) :
    ∃ conic : Matrix (Fin 3) (Fin 3) ℝ,
      IsLevelConic crux.design (chartObjective (chartPointOfDesign crux.design)) conic
        ∧ conic.PosSemidef
        ∧ Matrix.trace conic = 1 + 6 * chartObjective (chartPointOfDesign crux.design) := by
  obtain ⟨conic, hconic⟩ := exists_prescribedConic_of_stressFree crux.design
    crux.isStressFreeDesign (fun atomIndex =>
      1 + chartObjective (chartPointOfDesign crux.design) / crux.design.weight atomIndex)
  exact ⟨conic, hconic, crux.levelConic_posSemidef conic hconic, trace_levelConic crux.design hconic⟩

/-- A crux carries an inverse-weight conic. -/
theorem SixThreeCrux.exists_inverseWeightConic (crux : SixThreeCrux) :
    ∃ conic : Matrix (Fin 3) (Fin 3) ℝ, IsInverseWeightConic crux.design conic :=
  exists_prescribedConic_of_stressFree crux.design crux.isStressFreeDesign _

/-! ### The pencil value bound -/

/-- **THE PENCIL VALUE BOUND.** At a crux with value `v`, every probe `x` satisfies
`(-v) · xᵀ Λ x ≤ xᵀ N x`, with `N` the summed conic and `Λ` the inverse-weight conic. The
pencil `N + v Λ` is the level conic, which is positive semidefinite. -/
theorem SixThreeCrux.neg_value_mul_quadForm_le (crux : SixThreeCrux)
    {summed inverse : Matrix (Fin 3) (Fin 3) ℝ} (hsummed : IsSummedConic crux.design summed)
    (hinverse : IsInverseWeightConic crux.design inverse) (probe : Fin 3 → ℝ) :
    -(chartObjective (chartPointOfDesign crux.design)) * (probe ⬝ᵥ (inverse *ᵥ probe))
      ≤ probe ⬝ᵥ (summed *ᵥ probe) := by
  have hpsd := crux.levelConic_posSemidef _
    (isLevelConic_add_smul crux.design (chartObjective (chartPointOfDesign crux.design))
      hsummed hinverse)
  have hnonneg := quadForm_nonneg_of_posSemidef hpsd probe
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    at hnonneg
  linarith

/-- **THE PENCIL BOUND, PACKAGED.** A crux carries a summed conic and an inverse-weight
conic that satisfy the pencil bound at every probe. -/
theorem SixThreeCrux.exists_pencil_bound (crux : SixThreeCrux) :
    ∃ summed inverse : Matrix (Fin 3) (Fin 3) ℝ,
      IsSummedConic crux.design summed ∧ IsInverseWeightConic crux.design inverse
        ∧ ∀ probe : Fin 3 → ℝ,
            -(chartObjective (chartPointOfDesign crux.design)) * (probe ⬝ᵥ (inverse *ᵥ probe))
              ≤ probe ⬝ᵥ (summed *ᵥ probe) := by
  obtain ⟨summed, hsummed⟩ := exists_summedConic_of_stressFree crux.design
    crux.isStressFreeDesign
  obtain ⟨inverse, hinverse⟩ := crux.exists_inverseWeightConic
  exact ⟨summed, inverse, hsummed, hinverse, crux.neg_value_mul_quadForm_le hsummed hinverse⟩

/-- **THE FLOOR IS THE PENCIL BOUND AT AN ATOM.** At the atom `g_c` the pencil bound reads
`(-v) / t_c ≤ 1`, which is `-v ≤ t_c`. -/
theorem SixThreeCrux.neg_value_le_weight_of_pencil (crux : SixThreeCrux)
    {summed inverse : Matrix (Fin 3) (Fin 3) ℝ} (hsummed : IsSummedConic crux.design summed)
    (hinverse : IsInverseWeightConic crux.design inverse) (atomIndex : Fin 6) :
    -(chartObjective (chartPointOfDesign crux.design)) ≤ crux.design.weight atomIndex := by
  have hbound := crux.neg_value_mul_quadForm_le hsummed hinverse (crux.design.atom atomIndex)
  rw [hsummed.2 atomIndex, hinverse.2 atomIndex] at hbound
  have hpos := crux.design.weight_pos atomIndex
  calc -(chartObjective (chartPointOfDesign crux.design))
      = -(chartObjective (chartPointOfDesign crux.design))
          * (crux.design.weight atomIndex)⁻¹ * crux.design.weight atomIndex := by
        field_simp
    _ ≤ 1 * crux.design.weight atomIndex := mul_le_mul_of_nonneg_right hbound hpos.le
    _ = crux.design.weight atomIndex := one_mul _

end Gtz
