/-
# The positivity of the diagonal form at a nonconstant leak kernel

The leak-kernel kill of a count-six crux, `Gtz.SixThreeCrux.false_of_leakKernel_of_card_eq_six`,
takes an exact leak kernel `h` WITH a positive diagonal form `hᵀ Q h > 0`, `Q = (P Ξ P) ∘ (1 - P)`.
This module removes the positivity from the hypothesis when the multiplier support spans.

The form is the sum `Σ_T μ_T |(1 - P)(h ⊙ P y_T)|²` (`Gtz.diagonalInducedForm_eq_sum`). If it
vanishes, then `h ⊙ P y_T` lies in the range of `P` at every block with a positive multiplier.
If the tight vectors `a_T = Vᵀ y_T` of those blocks span `ℝ³`, the frame `V` (rows `√t_c g_c`)
satisfies `D_h V = V C` with the symmetric `C = Vᵀ D_h V`, so every atom is an eigenvector of
`C` with eigenvalue `h_c`: `C g_c = h_c g_c`. Then the two quadratic forms
`x ↦ (x ⨯ C x)_0` and `x ↦ (x ⨯ C x)_1` vanish at every atom. A crux is stress-free
(`Gtz.SixThreeCrux.isStressFreeDesign`), so its atoms lie on no common conic
(`Gtz.hasNoCommonQuadric_of_stressFree`), so both forms are zero. Their entries are the
off-diagonal entries of `C` and the differences of its diagonal entries, so `C` is a scalar
`λ`, and `h_c = λ` at every atom: `h` is constant.

Consequences at a count-six crux, for the kernel's own tight selection:
* a nonconstant exact leak kernel kills the crux when the tight vectors of the blocks with a
  positive multiplier span (`Gtz.SixThreeCrux.false_of_leakKernel_of_span_of_card_eq_six`),
  in particular when every multiplier is positive, by the landed spanning law
  `Gtz.SixThreeCrux.normal_eq_zero_of_card_eq_six`
  (`Gtz.SixThreeCrux.false_of_leakKernel_of_multiplier_pos_of_card_eq_six`);
* `Gtz.LeakKernelSixThree` (a nonconstant leak kernel exists) with `Gtz.PositiveSpanSixThree`
  (the positive-multiplier tight vectors span) gives `Gtz.IsSixThreeActiveCountExcluded 6`.

`LeakKernelSixThree` is strictly weaker than the positive-form hypothesis of the landed kill,
because `Q 1 = 0`. `PositiveSpanSixThree` is a necessary condition that follows from the
positivity of every multiplier of the selection.

Measured (`scratchpad/fakecrux/qcoord_flipaffine.jl`, `logs/qcoord_flipaffine.log`, 256 bits,
88 stationary data of counts five to nine): `Ra = Σ μ_T a_T a_Tᵀ` is positive definite at 87
of 88 (at all 17 count-six data), the second eigenvalue of `Q` is positive at 88 of 88 (least
`9.9e-5`), and `hᵀ Q h > 0` at all 64 leak kernels.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Gtz.Design.LineFreeConicBridge
import Gtz.Wave.CommonNormalDescent

namespace Gtz

open Matrix

/-! ## Eigen-atoms of a matrix off a common conic -/

/-- The symmetric matrix of the quadratic form `x ↦ 2 (x ⨯ C x)_0`. -/
def crossFormZero (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, C 2 0, -C 1 0], ![C 2 0, 2 * C 2 1, C 2 2 - C 1 1],
    ![-C 1 0, C 2 2 - C 1 1, -2 * C 1 2]]

/-- The symmetric matrix of the quadratic form `x ↦ 2 (x ⨯ C x)_1`. -/
def crossFormOne (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-2 * C 2 0, -C 2 1, C 0 0 - C 2 2], ![-C 2 1, 0, C 0 1],
    ![C 0 0 - C 2 2, C 0 1, 2 * C 0 2]]

theorem crossFormZero_transpose (C : Matrix (Fin 3) (Fin 3) ℝ) :
    (crossFormZero C)ᵀ = crossFormZero C := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossFormZero, Matrix.transpose_apply]

theorem crossFormOne_transpose (C : Matrix (Fin 3) (Fin 3) ℝ) :
    (crossFormOne C)ᵀ = crossFormOne C := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossFormOne, Matrix.transpose_apply]

/-- `xᵀ F₀ x = 2 (x ⨯ C x)_0`. -/
theorem dotProduct_crossFormZero_mulVec (C : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (crossFormZero C *ᵥ x) = 2 * (crossProduct x (C *ᵥ x)) 0 := by
  simp [crossFormZero, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- `xᵀ F₁ x = 2 (x ⨯ C x)_1`. -/
theorem dotProduct_crossFormOne_mulVec (C : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (crossFormOne C *ᵥ x) = 2 * (crossProduct x (C *ᵥ x)) 1 := by
  simp [crossFormOne, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Every atom of a stress-free design is nonzero: a zero atom is a stress of its own. -/
theorem atom_ne_zero_of_stressFree (design : WeightedDesign 6 3)
    (hfree : IsStressFreeDesign design) (atomIndex : Fin 6) : design.atom atomIndex ≠ 0 := by
  intro hzero
  have hsum : (∑ c, (Pi.single atomIndex (1 : ℝ) : Fin 6 → ℝ) c • atomMatrix (design.atom c))
      = 0 := by
    rw [Finset.sum_eq_single atomIndex]
    · simp [hzero, atomMatrix]
    · intro c _ hc
      simp [Pi.single_eq_of_ne hc]
    · intro habs
      exact absurd (Finset.mem_univ atomIndex) habs
  have hstress := hfree _ hsum
  have hentry := congrFun hstress atomIndex
  simp at hentry

/-- **EIGEN-ATOMS OFF A COMMON CONIC HAVE ONE EIGENVALUE.**  If every atom is an eigenvector
of `C`, the two cross forms vanish at every atom, so they vanish; their entries are the
off-diagonal entries of `C` and the differences of its diagonal, so `C` is the scalar `C 0 0`. -/
theorem eigenvalue_const_of_hasNoCommonQuadric {atoms : Fin 6 → (Fin 3 → ℝ)}
    (hquadric : HasNoCommonQuadric atoms) (hne : ∀ c, atoms c ≠ 0)
    (C : Matrix (Fin 3) (Fin 3) ℝ) (h : Fin 6 → ℝ)
    (heigen : ∀ c, C *ᵥ atoms c = h c • atoms c) : ∀ c, h c = C 0 0 := by
  have hcross : ∀ c, crossProduct (atoms c) (C *ᵥ atoms c) = 0 := by
    intro c
    rw [heigen c, LinearMap.map_smul, cross_self, smul_zero]
  have hzero : crossFormZero C = 0 :=
    hquadric _ (crossFormZero_transpose C) fun c => by
      rw [dotProduct_crossFormZero_mulVec, hcross c]
      simp
  have hone : crossFormOne C = 0 :=
    hquadric _ (crossFormOne_transpose C) fun c => by
      rw [dotProduct_crossFormOne_mulVec, hcross c]
      simp
  have hC20 : C 2 0 = 0 := by
    have := congrFun (congrFun hzero 0) 1
    simpa [crossFormZero] using this
  have hC10 : C 1 0 = 0 := by
    have := congrFun (congrFun hzero 0) 2
    simpa [crossFormZero] using this
  have hC21 : C 2 1 = 0 := by
    have := congrFun (congrFun hzero 1) 1
    simpa [crossFormZero] using this
  have hC22 : C 2 2 = C 1 1 := by
    have := congrFun (congrFun hzero 1) 2
    simpa [crossFormZero, sub_eq_zero] using this
  have hC12 : C 1 2 = 0 := by
    have := congrFun (congrFun hzero 2) 2
    simpa [crossFormZero] using this
  have hC00 : C 0 0 = C 2 2 := by
    have := congrFun (congrFun hone 0) 2
    simpa [crossFormOne, sub_eq_zero] using this
  have hC01 : C 0 1 = 0 := by
    have := congrFun (congrFun hone 1) 2
    simpa [crossFormOne] using this
  have hC02 : C 0 2 = 0 := by
    have := congrFun (congrFun hone 2) 2
    simpa [crossFormOne] using this
  have hC11 : C 1 1 = C 0 0 := by rw [hC00, hC22]
  have hC22' : C 2 2 = C 0 0 := by rw [hC22, hC11]
  have hscalar : ∀ x : Fin 3 → ℝ, C *ᵥ x = C 0 0 • x := by
    intro x
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hC10, hC20, hC21, hC12,
      hC01, hC02, hC11, hC22']
  intro c
  have hc := heigen c
  rw [hscalar] at hc
  have hsub : (h c - C 0 0) • atoms c = 0 := by rw [sub_smul, hc, sub_self]
  rcases smul_eq_zero.mp hsub with hcoef | hatom
  · linarith
  · exact absurd hatom (hne c)

/-! ## The vanishing of the diagonal form at a crux -/

/-- A vanishing `1 - P` energy is a vanishing `1 - P` image: `1 - P` is a symmetric
idempotent. -/
theorem one_sub_chart_mulVec_eq_zero_of_dotProduct (point : ChartPoint 6 3) (probe : Fin 6 → ℝ)
    (hdot : probe ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe) = 0) :
    ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe = 0 := by
  have hidem : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)
      * ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)
      = (1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, point.isIdempotent,
      sub_self, sub_zero]
  have hsymm : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)ᵀ
      = (1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, point.isSymmetric]
  have hself : (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe)
        ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe)
      = probe ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe) := by
    have h1 : (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe)
          ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe)
        = (probe ᵥ* ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)ᵀ)
          ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe) := by
      rw [Matrix.vecMul_transpose]
    have h2 : (probe ᵥ* ((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)ᵀ)
          ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe)
        = probe ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart)ᵀ
          *ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - point.chart) *ᵥ probe)) :=
      (Matrix.dotProduct_mulVec probe _ _).symm
    rw [h1, h2, hsymm, Matrix.mulVec_mulVec, hidem]
  rw [← hself] at hdot
  exact dotProduct_self_eq_zero.mp hdot

/-- **A VANISHING DIAGONAL FORM WITH A SPANNING MULTIPLIER SUPPORT FORCES A CONSTANT
DIRECTION.**  At a crux, if `hᵀ Q h = 0` and the tight vectors of the blocks with a positive
multiplier span `ℝ³`, then `h` is constant. -/
theorem SixThreeCrux.diagDir_const_of_diagonalInducedForm_eq_zero (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hspan : ∀ normal : Fin 3 → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) → normal = 0)
    {diagDir : Fin 6 → ℝ}
    (hzero : diagonalInducedForm (chartPointOfDesign crux.design)
      (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir diagDir = 0) :
    ∀ c d : Fin 6, diagDir c = diagDir d := by
  have hchart : (chartPointOfDesign crux.design).chart
      = scaledAtomRows crux.design * (scaledAtomRows crux.design)ᵀ := rfl
  have hterms := diagonalInducedForm_eq_sum (chartPointOfDesign crux.design) htight hassembly
    hcommute diagDir
  rw [hzero] at hterms
  -- every block with a positive multiplier has `(1 - P)(h ⊙ P y_T) = 0`
  have hkill : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple →
      ((1 : Matrix (Fin 6) (Fin 6) ℝ) - (chartPointOfDesign crux.design).chart)
        *ᵥ (fun atomIndex => diagDir atomIndex
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex) = 0 := by
    intro triple hmem hpos
    have hall : multiplier triple
        * ((fun atomIndex => diagDir atomIndex
            * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex)
          ⬝ᵥ (((1 : Matrix (Fin 6) (Fin 6) ℝ) - (chartPointOfDesign crux.design).chart)
            *ᵥ fun atomIndex => diagDir atomIndex
              * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex)) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hterms.symm triple hmem
      intro triple hmem
      exact mul_nonneg (hnonneg triple hmem)
        (dotProduct_one_sub_chart_mulVec_nonneg (chartPointOfDesign crux.design) _)
    rcases mul_eq_zero.mp hall with hmul | hdot
    · exact absurd hmul hpos.ne'
    · exact one_sub_chart_mulVec_eq_zero_of_dotProduct (chartPointOfDesign crux.design) _ hdot
  -- the matrix `L = (1 - P) D_h V` kills every positive tight vector `a_T = Vᵀ y_T`
  have hLvec : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple →
      (((1 : Matrix (Fin 6) (Fin 6) ℝ) - (chartPointOfDesign crux.design).chart)
        * (Matrix.diagonal diagDir * scaledAtomRows crux.design))
        *ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0 := by
    intro triple hmem hpos
    have hdiag : Matrix.diagonal diagDir *ᵥ ((chartPointOfDesign crux.design).chart
        *ᵥ tightDir triple)
        = fun atomIndex => diagDir atomIndex
          * ((chartPointOfDesign crux.design).chart *ᵥ tightDir triple) atomIndex := by
      funext atomIndex
      exact Matrix.mulVec_diagonal diagDir ((chartPointOfDesign crux.design).chart
        *ᵥ tightDir triple) atomIndex
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec (tightDir triple) (scaledAtomRows crux.design)
        (scaledAtomRows crux.design)ᵀ, ← hchart, hdiag]
    exact hkill triple hmem hpos
  have hL : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - (chartPointOfDesign crux.design).chart)
      * (Matrix.diagonal diagDir * scaledAtomRows crux.design) = 0 := by
    ext r j
    have hrow := hspan (fun j => (((1 : Matrix (Fin 6) (Fin 6) ℝ)
        - (chartPointOfDesign crux.design).chart)
        * (Matrix.diagonal diagDir * scaledAtomRows crux.design)) r j)
      (fun triple hmem hpos => congrFun (hLvec triple hmem hpos) r)
    exact congrFun hrow j
  -- so `D_h V = V C` with the symmetric `C = Vᵀ D_h V`
  have hDV : Matrix.diagonal diagDir * scaledAtomRows crux.design
      = scaledAtomRows crux.design
        * ((scaledAtomRows crux.design)ᵀ
          * (Matrix.diagonal diagDir * scaledAtomRows crux.design)) := by
    have h1 := hL
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, hchart, Matrix.mul_assoc] at h1
    exact h1
  have hCsymm : ∀ k j : Fin 3,
      ((scaledAtomRows crux.design)ᵀ * (Matrix.diagonal diagDir * scaledAtomRows crux.design)) k j
      = ((scaledAtomRows crux.design)ᵀ
        * (Matrix.diagonal diagDir * scaledAtomRows crux.design)) j k := by
    intro k j
    have htrans : ((scaledAtomRows crux.design)ᵀ
        * (Matrix.diagonal diagDir * scaledAtomRows crux.design))ᵀ
        = (scaledAtomRows crux.design)ᵀ
          * (Matrix.diagonal diagDir * scaledAtomRows crux.design) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hentry := congrFun (congrFun htrans j) k
    rw [Matrix.transpose_apply] at hentry
    exact hentry
  -- each frame row is an eigenvector of `C` with eigenvalue `h_c`, hence each atom
  have hrowEq : ∀ atomIndex : Fin 6,
      ((scaledAtomRows crux.design)ᵀ * (Matrix.diagonal diagDir * scaledAtomRows crux.design))
        *ᵥ scaledAtomRows crux.design atomIndex
      = diagDir atomIndex • scaledAtomRows crux.design atomIndex := by
    intro atomIndex
    funext j
    have hentry := congrFun (congrFun hDV atomIndex) j
    rw [Matrix.diagonal_mul, Matrix.mul_apply] at hentry
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [hentry]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hCsymm k j]
    ring
  have heigen : ∀ atomIndex : Fin 6,
      ((scaledAtomRows crux.design)ᵀ * (Matrix.diagonal diagDir * scaledAtomRows crux.design))
        *ᵥ crux.design.atom atomIndex = diagDir atomIndex • crux.design.atom atomIndex := by
    intro atomIndex
    have hrow := hrowEq atomIndex
    rw [scaledAtomRows_row, Matrix.mulVec_smul, smul_comm] at hrow
    exact smul_right_injective (Fin 3 → ℝ)
      (Real.sqrt_pos.mpr (crux.design.weight_pos atomIndex)).ne' hrow
  have hconst := eigenvalue_const_of_hasNoCommonQuadric
    (hasNoCommonQuadric_of_stressFree crux.design crux.isStressFreeDesign)
    (atom_ne_zero_of_stressFree crux.design crux.isStressFreeDesign) _ diagDir heigen
  intro c d
  rw [hconst c, hconst d]

/-! ## The kill from a nonconstant leak kernel -/

/-- **A NONCONSTANT LEAK KERNEL WITH A SPANNING MULTIPLIER SUPPORT KILLS A COUNT-SIX CRUX.**
The diagonal form is nonnegative; if positive, `Gtz.SixThreeCrux.false_of_leakKernel_of_card_eq_six`
kills; if zero, the direction is constant. -/
theorem SixThreeCrux.false_of_leakKernel_of_span_of_card_eq_six (crux : SixThreeCrux)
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
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hspan : ∀ normal : Fin 3 → ℝ,
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple →
        normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) → normal = 0)
    {diagDir : Fin 6 → ℝ}
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart
        (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) 0
        (tightDir triple) = 0)
    (hnonconst : ∃ c d : Fin 6, diagDir c ≠ diagDir d) : False := by
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
        * (chartPointOfDesign crux.design).chart := hcommute
  have hnonnegForm := diagonalInducedForm_nonneg (chartPointOfDesign crux.design) htight hassembly
    hnonneg hcommuteBlock diagDir
  rcases lt_or_eq_of_le hnonnegForm with hpos | hzero
  · exact crux.false_of_leakKernel_of_card_eq_six hsix htight hassembly hannihilator hmulSum
      hcommute hflat hpos
  · obtain ⟨c, d, hcd⟩ := hnonconst
    exact hcd (crux.diagDir_const_of_diagonalInducedForm_eq_zero htight hassembly hnonneg
      hcommuteBlock hspan hzero.symm c d)

/-- **WITH EVERY MULTIPLIER POSITIVE, A NONCONSTANT LEAK KERNEL KILLS A COUNT-SIX CRUX.**
The spanning hypothesis is the landed spanning law of the tight vectors. -/
theorem SixThreeCrux.false_of_leakKernel_of_multiplier_pos_of_card_eq_six (crux : SixThreeCrux)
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
    (hpos : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {diagDir : Fin 6 → ℝ}
    (hflat : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      chartFlatFunctional (chartPointOfDesign crux.design).chart
        (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) 0
        (tightDir triple) = 0)
    (hnonconst : ∃ c d : Fin 6, diagDir c ≠ diagDir d) : False := by
  have hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple := fun triple hmem => (hpos triple hmem).le
  refine crux.false_of_leakKernel_of_span_of_card_eq_six hsix htight hassembly hannihilator hnonneg
    hmulSum hcommute ?_ hflat hnonconst
  intro normal hperp
  exact crux.normal_eq_zero_of_card_eq_six hsix htight hassembly hannihilator hnonneg hmulSum
    normal fun triple hmem => hperp triple hmem (hpos triple hmem)

/-! ## The two Props and the count-six rung -/

/-- **THE LEAK-KERNEL LAW AT COUNT SIX.**  At every crux with six active triples, the
kernel's own tight selection with its multiplier admits a NONCONSTANT `h` whose
diagonal-induced skew is first-order flat at weight direction zero on every active block.  It
is strictly weaker than the positive-form hypothesis of
`Gtz.SixThreeCrux.false_of_leakKernel_of_card_eq_six`, because the form kills the constants. -/
def LeakKernelSixThree : Prop :=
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
      ∃ diagDir : Fin 6 → ℝ,
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          chartFlatFunctional (chartPointOfDesign crux.design).chart
            (diagonalInducedSkew (chartPointOfDesign crux.design).chart diagDir) 0
            (tightDir triple) = 0)
        ∧ ∃ c d : Fin 6, diagDir c ≠ diagDir d

/-- **THE POSITIVE-SPANNING LAW AT COUNT SIX.**  At every crux with six active triples, the
tight vectors `Vᵀ y_T` of the blocks with a positive multiplier of the kernel's own selection
span `ℝ³`.  It follows from the positivity of every multiplier through
`Gtz.SixThreeCrux.normal_eq_zero_of_card_eq_six`. -/
def PositiveSpanSixThree : Prop :=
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
      ∀ normal : Fin 3 → ℝ,
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple →
          normal ⬝ᵥ ((scaledAtomRows crux.design)ᵀ *ᵥ tightDir triple) = 0) → normal = 0

/-- **THE COUNT-SIX RUNG FROM THE TWO LAWS.**  The kernel's own selection carries a
nonconstant leak kernel and a spanning multiplier support, and the kill follows. -/
theorem isSixThreeActiveCountExcluded_six_of_leakKernel_of_positiveSpan
    (hleak : LeakKernelSixThree) (hspan : PositiveSpanSixThree) :
    IsSixThreeActiveCountExcluded 6 := by
  intro crux hcount
  obtain ⟨tightDir, multiplier, htight, hassembly, hannihilator, hnonneg, hmulSum, hweightSum,
    hcommute⟩ := crux.exists_tightSelection_assembly_annihilator
  obtain ⟨diagDir, hflat, hnonconst⟩ := hleak crux tightDir multiplier htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute hcount
  exact crux.false_of_leakKernel_of_span_of_card_eq_six hcount htight hassembly hannihilator
    hnonneg hmulSum hcommute
    (hspan crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute hcount)
    hflat hnonconst

end Gtz
