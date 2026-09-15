import Gtz.Wave.SummedConicPositive
import Gtz.Reduction.RayleighCertificate
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The frame multiplier of a stationary point, in closed form

A stationary point of the value carries a symmetric multiplier `Lambda` of the frame
constraint `sum_c t_c a_c a_c^T = 1`.  The first-order system has two halves.  The ATOM
half moves each atom and reads, at every atom `c`,

    sum_{C ni c} lambda_C (a_c . z_C) z_C = t_c Lambda a_c,

where `C` runs over the tight subsets, `z_C` is the unit kernel of the gap `S_C - (1 + v)`,
and `lambda_C >= 0` are the multipliers of the active values.  The WEIGHT half moves the
weights along the simplex and reads `a_c^T Lambda a_c = nu` with one constant `nu`.

This file proves what those two halves force, with no other hypothesis.

* `IsTieMultiplierData` packages the system.
* `multiplier_eq_kernel_average`: `Lambda = (1 + v) sum_C lambda_C z_C z_C^T`.  The proof
  multiplies the atom half on the right by `a_c^T`, sums over `c`, reads the inner sum as
  the eigen-equation `S_C z_C = (1 + v) z_C`, and reads the outer sum as Parseval.
* `trace_multiplier_eq`: `tr Lambda = 1 + v`, from the unit kernels and the unit multiplier
  total.
* `constant_eq_one_add_value`: the weight half fixes `nu = 1 + v`.
* `posSemidef_multiplier`: `Lambda` is positive semidefinite, a nonnegative combination of
  kernel dyads.
* `isSummedConic_multiplier`: the normalised multiplier reads one at every atom, so it IS
  the summed conic of `Gtz.IsSummedConic`.  The abstract conic of
  `Gtz.SixThreeCrux.exists_posDef_summedConic` gains a formula.
* `energy_law_mem` and `energy_law_not_mem`: the kernel energy of an atom splits as
  `(1 + v) t_c` over the tight subsets through it and `1 - (1 + v) t_c` over the others.

The system is stated at a general size and rank, because no step uses six or three.
-/

namespace Gtz

open Matrix

variable {m k : ℕ} {activeIndex : Type*} [DecidableEq activeIndex] [Fintype activeIndex]

/-! ## The first-order system -/

/-- **The multiplier system of a stationary point.**  The tight family is a finite set of
labels, each carrying a subset, a unit kernel direction and a nonnegative multiplier.  The
two stationarity halves are the last two fields. -/
structure IsTieMultiplierData (design : WeightedDesign m k) (value : ℝ)
    (activeSet : Finset activeIndex) (activeSubset : activeIndex → Finset (Fin m))
    (activeWeight : activeIndex → ℝ) (kernel : activeIndex → (Fin k → ℝ))
    (multiplier : Matrix (Fin k) (Fin k) ℝ) (constant : ℝ) : Prop where
  /-- The multipliers are nonnegative. -/
  activeWeight_nonneg : ∀ label ∈ activeSet, 0 ≤ activeWeight label
  /-- The multipliers sum to one. -/
  activeWeight_sum_one : ∑ label ∈ activeSet, activeWeight label = 1
  /-- Every kernel direction is a unit vector. -/
  kernel_unit : ∀ label ∈ activeSet, kernel label ⬝ᵥ kernel label = 1
  /-- Every kernel direction is an eigenvector of its own subset sum at the level
  `1 + value`.  This is tightness of the subset at the value. -/
  kernel_eigen : ∀ label ∈ activeSet,
    subsetSum design (activeSubset label) *ᵥ kernel label = (1 + value) • kernel label
  /-- The frame multiplier is symmetric. -/
  multiplier_symm : multiplierᵀ = multiplier
  /-- **The atom half.**  Moving the atom `a_c` costs the kernel pull of every tight subset
  through `c` against the frame multiplier. -/
  atom_stationary : ∀ atomIndex : Fin m,
    ∑ label ∈ activeSet.filter (fun label => atomIndex ∈ activeSubset label),
        (activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label)) • kernel label
      = design.weight atomIndex • (multiplier *ᵥ design.atom atomIndex)
  /-- **The weight half.**  Moving the weights along the simplex reads one constant. -/
  weight_stationary : ∀ atomIndex : Fin m,
    design.atom atomIndex ⬝ᵥ (multiplier *ᵥ design.atom atomIndex) = constant

variable {design : WeightedDesign m k} {value : ℝ} {activeSet : Finset activeIndex}
  {activeSubset : activeIndex → Finset (Fin m)} {activeWeight : activeIndex → ℝ}
  {kernel : activeIndex → (Fin k → ℝ)} {multiplier : Matrix (Fin k) (Fin k) ℝ}
  {constant : ℝ}

/-! ## The kernel average -/

/-- **The kernel average.**  The multiplier-weighted sum of the kernel dyads. -/
noncomputable def kernelAverage (activeSet : Finset activeIndex) (activeWeight : activeIndex → ℝ)
    (kernel : activeIndex → (Fin k → ℝ)) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ label ∈ activeSet, activeWeight label • atomMatrix (kernel label)

@[simp] theorem kernelAverage_transpose (activeSet : Finset activeIndex)
    (activeWeight : activeIndex → ℝ) (kernel : activeIndex → (Fin k → ℝ)) :
    (kernelAverage activeSet activeWeight kernel)ᵀ
      = kernelAverage activeSet activeWeight kernel := by
  rw [kernelAverage, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun label _ => by
    rw [Matrix.transpose_smul, atomMatrix_transpose_eq]

/-- **The kernel average is positive semidefinite**: a nonnegative combination of rank-one
dyads. -/
theorem posSemidef_kernelAverage (hnonneg : ∀ label ∈ activeSet, 0 ≤ activeWeight label) :
    (kernelAverage activeSet activeWeight kernel).PosSemidef := by
  rw [kernelAverage]
  exact Matrix.posSemidef_sum activeSet fun label hlabel =>
    (posSemidef_atomMatrix (kernel label)).smul (hnonneg label hlabel)

/-- **The trace of the kernel average is the multiplier total**, because every kernel is a
unit vector. -/
theorem trace_kernelAverage (hunit : ∀ label ∈ activeSet, kernel label ⬝ᵥ kernel label = 1)
    (hsum : ∑ label ∈ activeSet, activeWeight label = 1) :
    Matrix.trace (kernelAverage activeSet activeWeight kernel) = 1 := by
  rw [kernelAverage, Matrix.trace_sum, ← hsum]
  refine Finset.sum_congr rfl fun label hlabel => ?_
  have hlev : leverageOf (kernel label) = 1 := by
    rw [← hunit label hlabel, leverageOf, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => pow_two _
  rw [Matrix.trace_smul, trace_atomMatrix, hlev, smul_eq_mul, mul_one]

/-- **The quadratic form of the kernel average** is the multiplier average of the squared
readings. -/
theorem quadForm_kernelAverage (probe : Fin k → ℝ) :
    probe ⬝ᵥ (kernelAverage activeSet activeWeight kernel *ᵥ probe)
      = ∑ label ∈ activeSet, activeWeight label * (kernel label ⬝ᵥ probe) ^ 2 := by
  rw [kernelAverage, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun label _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, atom_form_eq_sq]

/-- **A scaled sum of dyads, entry by entry.**  The workhorse that turns a matrix identity
between sums of rank-one dyads into a scalar identity. -/
theorem sum_smul_atomMatrix_finset_apply {index : Type*} (labels : Finset index)
    (coeff : index → ℝ) (vec : index → (Fin k → ℝ)) (rowIndex colIndex : Fin k) :
    (∑ label ∈ labels, coeff label • atomMatrix (vec label)) rowIndex colIndex
      = ∑ label ∈ labels, coeff label * (vec label rowIndex * vec label colIndex) := by
  simp [Matrix.sum_apply, atomMatrix, Matrix.vecMulVec_apply]

/-- **The Parseval frame, entry by entry.** -/
theorem parseval_entry (design : WeightedDesign m k) (rowIndex colIndex : Fin k) :
    (∑ atomIndex : Fin m, design.weight atomIndex
        * (design.atom atomIndex rowIndex * design.atom atomIndex colIndex))
      = if rowIndex = colIndex then 1 else 0 := by
  have hentry := congrFun (congrFun design.isParseval rowIndex) colIndex
  rw [sum_smul_atomMatrix_finset_apply] at hentry
  rw [hentry, Matrix.one_apply]

/-! ## The closed form -/

/-- **THE CLOSED FORM OF THE FRAME MULTIPLIER.**

    `Lambda = (1 + value) * sum_C lambda_C z_C z_C^T`.

The proof multiplies the atom half by `a_c^T` on the right and sums over every atom.  On
the left the order of summation swaps to a sum over the tight labels, whose inner sum is
`sum_{c in C} (a_c . z_C) a_c = S_C z_C = (1 + value) z_C` by the eigen-equation.  On the
right the sum is `Lambda` against the Parseval frame. -/
theorem multiplier_eq_kernel_average
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) :
    multiplier = (1 + value) • kernelAverage activeSet activeWeight kernel := by
  classical
  -- Both sides arise as the sum over atoms of a rank-one product.  Work entrywise.
  have hkey : ∀ rowIndex colIndex : Fin k,
      (∑ atomIndex : Fin m, ∑ label ∈ activeSet.filter
          (fun label => atomIndex ∈ activeSubset label),
          (activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label))
            * (kernel label rowIndex * design.atom atomIndex colIndex))
        = ∑ atomIndex : Fin m, design.weight atomIndex
            * ((multiplier *ᵥ design.atom atomIndex) rowIndex * design.atom atomIndex colIndex) := by
    intro rowIndex colIndex
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    have hrow := congrFun (hdata.atom_stationary atomIndex) rowIndex
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
    calc (∑ label ∈ activeSet.filter (fun label => atomIndex ∈ activeSubset label),
            (activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label))
              * (kernel label rowIndex * design.atom atomIndex colIndex))
        = (∑ label ∈ activeSet.filter (fun label => atomIndex ∈ activeSubset label),
            (activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label))
              * kernel label rowIndex) * design.atom atomIndex colIndex := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (design.weight atomIndex * (multiplier *ᵥ design.atom atomIndex) rowIndex)
            * design.atom atomIndex colIndex := by rw [hrow]
      _ = design.weight atomIndex
            * ((multiplier *ᵥ design.atom atomIndex) rowIndex
              * design.atom atomIndex colIndex) := by ring
  ext rowIndex colIndex
  -- The right side of `hkey` is the `(row, col)` entry of `Lambda` against Parseval.
  have hright : (∑ atomIndex : Fin m, design.weight atomIndex
        * ((multiplier *ᵥ design.atom atomIndex) rowIndex * design.atom atomIndex colIndex))
      = multiplier rowIndex colIndex := by
    have hparseval := congrFun (congrFun design.isParseval rowIndex) colIndex
    have hexpand : ∀ atomIndex : Fin m, design.weight atomIndex
          * ((multiplier *ᵥ design.atom atomIndex) rowIndex * design.atom atomIndex colIndex)
        = ∑ innerIndex : Fin k, multiplier rowIndex innerIndex
            * (design.weight atomIndex
              * (design.atom atomIndex innerIndex * design.atom atomIndex colIndex)) := by
      intro atomIndex
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun atomIndex _ => hexpand atomIndex, Finset.sum_comm]
    have hinner : ∀ innerIndex : Fin k,
        (∑ atomIndex : Fin m, multiplier rowIndex innerIndex
            * (design.weight atomIndex
              * (design.atom atomIndex innerIndex * design.atom atomIndex colIndex)))
          = multiplier rowIndex innerIndex * (1 : Matrix (Fin k) (Fin k) ℝ) innerIndex colIndex := by
      intro innerIndex
      rw [← Finset.mul_sum]
      rw [parseval_entry design innerIndex colIndex]
      simp [Matrix.one_apply]
    rw [Finset.sum_congr rfl fun innerIndex _ => hinner innerIndex]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  -- The left side of `hkey` swaps the two sums and collapses by the eigen-equation.
  have hleft : (∑ atomIndex : Fin m, ∑ label ∈ activeSet.filter
        (fun label => atomIndex ∈ activeSubset label),
        (activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label))
          * (kernel label rowIndex * design.atom atomIndex colIndex))
      = ((1 + value) • kernelAverage activeSet activeWeight kernel) rowIndex colIndex := by
    -- Drop the filter into an indicator, swap the two sums, and restore the filter.
    have hswap : (∑ atomIndex : Fin m, ∑ label ∈ activeSet.filter
          (fun label => atomIndex ∈ activeSubset label),
          (activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label))
            * (kernel label rowIndex * design.atom atomIndex colIndex))
        = ∑ label ∈ activeSet, ∑ atomIndex ∈ activeSubset label,
            (activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label))
              * (kernel label rowIndex * design.atom atomIndex colIndex) := by
      rw [Finset.sum_congr rfl fun atomIndex _ => Finset.sum_filter _ _, Finset.sum_comm]
      refine Finset.sum_congr rfl fun label _ => ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext atomIndex; simp) fun _ _ => rfl
    rw [hswap]
    -- Each inner sum is the eigen-equation of its own subset, read at `colIndex`.
    have hinner : ∀ label ∈ activeSet,
        (∑ atomIndex ∈ activeSubset label,
            (activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label))
              * (kernel label rowIndex * design.atom atomIndex colIndex))
          = (1 + value) * (activeWeight label
              * (kernel label rowIndex * kernel label colIndex)) := by
      intro label hlabel
      have heigen := congrFun (hdata.kernel_eigen label hlabel) colIndex
      have hexpand : (subsetSum design (activeSubset label) *ᵥ kernel label) colIndex
          = ∑ atomIndex ∈ activeSubset label,
              (design.atom atomIndex ⬝ᵥ kernel label) * design.atom atomIndex colIndex := by
        rw [subsetSum, Matrix.sum_mulVec]
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun atomIndex _ => ?_
        rw [atomMatrix_mulVec_eq_dot_smul, Pi.smul_apply, smul_eq_mul]
      rw [hexpand] at heigen
      simp only [Pi.smul_apply, smul_eq_mul] at heigen
      calc (∑ atomIndex ∈ activeSubset label,
              (activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label))
                * (kernel label rowIndex * design.atom atomIndex colIndex))
          = (activeWeight label * kernel label rowIndex)
              * ∑ atomIndex ∈ activeSubset label,
                  (design.atom atomIndex ⬝ᵥ kernel label) * design.atom atomIndex colIndex := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (activeWeight label * kernel label rowIndex)
              * ((1 + value) * kernel label colIndex) := by rw [heigen]
        _ = (1 + value) * (activeWeight label
              * (kernel label rowIndex * kernel label colIndex)) := by ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul,
      kernelAverage, sum_smul_atomMatrix_finset_apply]
  rw [← hright, ← hkey rowIndex colIndex, hleft]

/-! ## The trace, the constant and positivity -/

/-- **The trace of the frame multiplier is `1 + value`.**  Every kernel is a unit vector
and the multipliers sum to one. -/
theorem trace_multiplier_eq
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) :
    Matrix.trace multiplier = 1 + value := by
  rw [multiplier_eq_kernel_average hdata, Matrix.trace_smul,
    trace_kernelAverage hdata.kernel_unit hdata.activeWeight_sum_one, smul_eq_mul, mul_one]

/-- **The frame multiplier is positive semidefinite**, a nonnegative combination of kernel
dyads, as soon as the level `1 + value` is nonnegative. -/
theorem posSemidef_multiplier
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) (hlevel : 0 ≤ 1 + value) :
    multiplier.PosSemidef := by
  rw [multiplier_eq_kernel_average hdata]
  exact (posSemidef_kernelAverage hdata.activeWeight_nonneg).smul hlevel

/-- **The reading of the frame multiplier at an atom** is the level times the multiplier
average of the squared kernel readings. -/
theorem atom_reading_multiplier
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) (atomIndex : Fin m) :
    design.atom atomIndex ⬝ᵥ (multiplier *ᵥ design.atom atomIndex)
      = (1 + value) * ∑ label ∈ activeSet,
          activeWeight label * (kernel label ⬝ᵥ design.atom atomIndex) ^ 2 := by
  rw [multiplier_eq_kernel_average hdata, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    quadForm_kernelAverage]

/-- **THE WEIGHT HALF FIXES THE CONSTANT**: `nu = 1 + value`.  Weighting the constant by
the design weights and summing reads the trace against Parseval. -/
theorem constant_eq_one_add_value
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) :
    constant = 1 + value := by
  have htrace : Matrix.trace multiplier = constant := by
    calc Matrix.trace multiplier
        = Matrix.trace (multiplier
            * ∑ atomIndex, design.weight atomIndex • atomMatrix (design.atom atomIndex)) := by
          rw [design.isParseval, Matrix.mul_one]
      _ = ∑ atomIndex : Fin m, design.weight atomIndex
            * (design.atom atomIndex ⬝ᵥ (multiplier *ᵥ design.atom atomIndex)) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun atomIndex _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_atomMatrix]
      _ = constant := by
          rw [Finset.sum_congr rfl fun atomIndex _ =>
            congrArg (fun scalar : ℝ => design.weight atomIndex * scalar)
              (hdata.weight_stationary atomIndex), ← Finset.sum_mul,
            design.weight_sum_one, one_mul]
  rw [← htrace, trace_multiplier_eq hdata]

/-- **THE NORMALISED MULTIPLIER IS THE SUMMED CONIC.**  With a strictly positive level the
matrix `(1 + value)⁻¹ Lambda` is symmetric and reads one at every atom, which is exactly
`Gtz.IsSummedConic`.  The abstract conic of `Gtz.SixThreeCrux.exists_posDef_summedConic`
gains a formula: it is the multiplier average of the tight kernel dyads. -/
theorem isSummedConic_multiplier {design : WeightedDesign 6 3} {value : ℝ}
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {kernel : activeIndex → (Fin 3 → ℝ)}
    {multiplier : Matrix (Fin 3) (Fin 3) ℝ} {constant : ℝ}
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) (hlevel : 0 < 1 + value) :
    IsSummedConic design ((1 + value)⁻¹ • multiplier) := by
  refine ⟨by rw [Matrix.transpose_smul, hdata.multiplier_symm], fun atomIndex => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hdata.weight_stationary atomIndex, constant_eq_one_add_value hdata,
    inv_mul_cancel₀ (ne_of_gt hlevel)]

/-- **The kernel average IS the summed conic**, in the same setting. -/
theorem kernelAverage_eq_summedConic {design : WeightedDesign 6 3} {value : ℝ}
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {kernel : activeIndex → (Fin 3 → ℝ)}
    {multiplier : Matrix (Fin 3) (Fin 3) ℝ} {constant : ℝ}
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) (hlevel : 0 < 1 + value) :
    IsSummedConic design (kernelAverage activeSet activeWeight kernel) := by
  have hrw : kernelAverage activeSet activeWeight kernel = (1 + value)⁻¹ • multiplier := by
    rw [multiplier_eq_kernel_average hdata, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hlevel), one_smul]
  rw [hrw]
  exact isSummedConic_multiplier hdata hlevel

/-! ## The energy law -/

/-- **THE TOTAL KERNEL ENERGY OF AN ATOM IS ONE.**  Summed over EVERY tight subset, the
multiplier-weighted squared readings of an atom against the kernels total one. -/
theorem total_energy_eq_one
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) (hlevel : 0 < 1 + value) (atomIndex : Fin m) :
    (∑ label ∈ activeSet,
        activeWeight label * (kernel label ⬝ᵥ design.atom atomIndex) ^ 2) = 1 := by
  have hread := atom_reading_multiplier hdata atomIndex
  rw [hdata.weight_stationary atomIndex, constant_eq_one_add_value hdata] at hread
  field_simp at hread
  linarith [hread]

/-- **THE ENERGY LAW.**  The kernel energy an atom receives from the tight subsets THROUGH
it is exactly `(1 + value) t_c`.  Dotting the atom half with the atom itself reads the
weight half on the right. -/
theorem energy_law_mem
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) (atomIndex : Fin m) :
    (∑ label ∈ activeSet.filter (fun label => atomIndex ∈ activeSubset label),
        activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label) ^ 2)
      = (1 + value) * design.weight atomIndex := by
  classical
  have hdot := congrArg (fun vec : Fin k → ℝ => design.atom atomIndex ⬝ᵥ vec)
    (hdata.atom_stationary atomIndex)
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at hdot
  rw [hdata.weight_stationary atomIndex, constant_eq_one_add_value hdata] at hdot
  rw [mul_comm (1 + value) (design.weight atomIndex), ← hdot]
  refine Finset.sum_congr rfl fun label _ => ?_
  rw [dotProduct_comm (design.atom atomIndex) (kernel label)]
  ring

/-- **THE COMPLEMENT ENERGY LAW.**  The kernel energy an atom receives from the tight
subsets that MISS it is `1 - (1 + value) t_c`. -/
theorem energy_law_not_mem
    (hdata : IsTieMultiplierData design value activeSet activeSubset activeWeight kernel
      multiplier constant) (hlevel : 0 < 1 + value) (atomIndex : Fin m) :
    (∑ label ∈ activeSet.filter (fun label => atomIndex ∉ activeSubset label),
        activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label) ^ 2)
      = 1 - (1 + value) * design.weight atomIndex := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not activeSet
    (fun label => atomIndex ∈ activeSubset label)
    (fun label => activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label) ^ 2)
  have htotal : (∑ label ∈ activeSet,
      activeWeight label * (design.atom atomIndex ⬝ᵥ kernel label) ^ 2) = 1 := by
    rw [← total_energy_eq_one hdata hlevel atomIndex]
    exact Finset.sum_congr rfl fun label _ => by
      rw [dotProduct_comm (design.atom atomIndex) (kernel label)]
  rw [htotal] at hsplit
  have hmem := energy_law_mem hdata atomIndex
  linarith [hsplit, hmem]

end Gtz
