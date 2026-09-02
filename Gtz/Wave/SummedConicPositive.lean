/-
# The summed conic is positive semidefinite at a tie

## The statement

A stress-free `(6,3)` design carries one SUMMED CONIC: the symmetric matrix `N₀` that
reads one at every atom, `g_cᵀ N₀ g_c = 1`. It is the sum of the six dual conics of
`exists_dualConic_of_stressFree`, and Parseval gives `tr N₀ = 1`.

The theorem of this module: at a tie (chart objective at most zero), `N₀` is positive
semidefinite. The same law holds at a `SixThreeCrux`, because a crux has a negative
chart value.

## The proof

Write `X_c = t_c g_c g_cᵀ - t_c 1` for the ATOM EXCESS. Parseval gives `∑ X_c = 0`, and
the reading of `N₀` gives `tr(N₀ X_c) = 0` for every atom. The six atom matrices span
the symmetric matrices (the Veronese grid is invertible), so every symmetric `Y` with
`tr(N₀ Y) = 0` is a combination `Y = ∑ a_c X_c`. This is the spanning lemma
`exists_coefficients_of_orthogonal_summedConic`.

If `N₀` is not positive semidefinite, some direction `x` has `xᵀ N₀ x = -δ < 0`. The
matrix `Y = x xᵀ + δ 1` is positive definite and satisfies `tr(N₀ Y) = 0`. Shift the
coefficients `a` by their minimum, at the atom `d`, and add `ε` off `d`. The new
coefficients `ν` vanish at `d`, are positive elsewhere, and their frame is
`Y - ε X_d = x xᵀ + (δ + ε t_d) 1 - ε t_d g_d g_dᵀ`, positive definite for
`ε = δ / (t_d (|g_d|² + 1))` by Cauchy-Schwarz. The five-atom frame law
`lt_chartObjective_of_fiveFrame` then puts the chart objective above zero, against the
tie.

## Dependence

Every statement takes `IsStressFreeDesign design` explicitly. The stress-free hypothesis
gives the summed conic and the spanning lemma. It is not necessary for the frame law.
-/

import Gtz.Wave.FiveAtomFrameLaw
import Gtz.Design.TwoFamilyTightFrame
import Gtz.Design.LineFreeConicBridge
import Gtz.Wave.FiveThreeTieChartStationarity

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ### The summed conic and the atom excess -/

/-- **The summed conic.** A symmetric matrix that reads one at every atom of the design. -/
def IsSummedConic (design : WeightedDesign 6 3) (conic : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  conicᵀ = conic
    ∧ ∀ atomIndex : Fin 6, design.atom atomIndex ⬝ᵥ (conic *ᵥ design.atom atomIndex) = 1

/-- **The atom excess.** The weighted atom matrix minus the weight times the identity. -/
def atomExcess (design : WeightedDesign 6 3) (atomIndex : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  design.weight atomIndex • atomMatrix (design.atom atomIndex)
    - design.weight atomIndex • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Parseval: the six atom excesses sum to zero. -/
theorem sum_atomExcess_eq_zero (design : WeightedDesign 6 3) :
    ∑ atomIndex, atomExcess design atomIndex = 0 := by
  simp only [atomExcess]
  rw [Finset.sum_sub_distrib, design.isParseval, ← Finset.sum_smul, design.weight_sum_one,
    one_smul, sub_self]

/-- The five-atom frame at level zero is the combination of the atom excesses. -/
theorem fiveFrame_sub_level_eq_sum_excess (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ) :
    fiveFrame design nu - fiveFrameLevel design nu 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = ∑ atomIndex, nu atomIndex • atomExcess design atomIndex := by
  simp only [fiveFrame, fiveFrameLevel, atomExcess, add_zero, smul_sub, smul_smul,
    Finset.sum_sub_distrib, Finset.sum_smul]

/-- The quadratic form of an atom matrix at a probe is the square of the pairing. -/
theorem dotProduct_atomMatrix_mulVec_probe {rank : ℕ} (vector probe : Fin rank → ℝ) :
    probe ⬝ᵥ (atomMatrix vector *ᵥ probe) = (vector ⬝ᵥ probe) ^ 2 := by
  rw [atomMatrix, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm probe,
    sq]

/-- The transpose of an atom matrix is the atom matrix. -/
theorem atomMatrix_transpose_eq {rank : ℕ} (vector : Fin rank → ℝ) :
    (atomMatrix vector)ᵀ = atomMatrix vector := by
  ext rowIndex colIndex
  simp [atomMatrix, Matrix.vecMulVec_apply, mul_comm]

/-! ### Existence and trace of the summed conic -/

/-- **Existence.** A stress-free design carries a summed conic: the sum of its six dual
conics. -/
theorem exists_summedConic_of_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) :
    ∃ conic : Matrix (Fin 3) (Fin 3) ℝ, IsSummedConic design conic := by
  have hdual : ∀ chosen : Fin 6, ∃ conic : Matrix (Fin 3) (Fin 3) ℝ, conicᵀ = conic
      ∧ ∀ atomIndex : Fin 6, design.atom atomIndex ⬝ᵥ (conic *ᵥ design.atom atomIndex)
          = if atomIndex = chosen then 1 else 0 :=
    fun chosen => exists_dualConic_of_stressFree design hstressFree chosen
  choose dual hdualSymm hdualRead using hdual
  refine ⟨∑ chosen, dual chosen, ?_, ?_⟩
  · rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun chosen _ => hdualSymm chosen
  · intro atomIndex
    simp [Matrix.sum_mulVec, dotProduct_sum, hdualRead]

/-- **The trace.** Parseval reads the summed conic against the weights: `tr N₀ = 1`. -/
theorem trace_summedConic (design : WeightedDesign 6 3) (conic : Matrix (Fin 3) (Fin 3) ℝ)
    (hconic : IsSummedConic design conic) : Matrix.trace conic = 1 := by
  calc Matrix.trace conic
      = Matrix.trace (conic * ∑ atomIndex, design.weight atomIndex
          • atomMatrix (design.atom atomIndex)) := by
        rw [design.isParseval, Matrix.mul_one]
    _ = ∑ atomIndex, design.weight atomIndex
          * (design.atom atomIndex ⬝ᵥ (conic *ᵥ design.atom atomIndex)) := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun atomIndex _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_atomMatrix]
    _ = 1 := by
        simp only [hconic.2, mul_one]
        exact design.weight_sum_one

/-! ### The spanning lemma -/

/-- **Expansion.** The six atom matrices of a stress-free design span the symmetric
matrices: every symmetric `form` is a combination of them. -/
theorem exists_expansion_of_stressFree (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hsymm : formᵀ = form) :
    ∃ coeff : Fin 6 → ℝ,
      ∑ atomIndex, coeff atomIndex • atomMatrix (design.atom atomIndex) = form := by
  have hdet : (veroneseGrid design.atom).det ≠ 0 :=
    (stressFree_iff_veroneseGrid_det_ne_zero design.atom).1 hstressFree
  obtain ⟨hten, htwenty, htwentyone⟩ := conic_transposed_entries hsymm
  refine ⟨![form 0 0, form 1 1, form 2 2, form 0 1, form 0 2, form 1 2]
    ᵥ* (veroneseGrid design.atom)⁻¹, ?_⟩
  have hsolve : (![form 0 0, form 1 1, form 2 2, form 0 1, form 0 2, form 1 2]
      ᵥ* (veroneseGrid design.atom)⁻¹) ᵥ* veroneseGrid design.atom
      = ![form 0 0, form 1 1, form 2 2, form 0 1, form 0 2, form 1 2] := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one]
  have hcoord : ∀ coordIndex : Fin 6,
      ∑ atomIndex, (![form 0 0, form 1 1, form 2 2, form 0 1, form 0 2, form 1 2]
          ᵥ* (veroneseGrid design.atom)⁻¹) atomIndex
        * veroneseCoords (design.atom atomIndex) coordIndex
      = ![form 0 0, form 1 1, form 2 2, form 0 1, form 0 2, form 1 2] coordIndex := by
    intro coordIndex
    rw [← vecMul_veroneseGrid_apply, hsolve]
  have hswap : ∀ (coeff : Fin 6 → ℝ) (rowIndex colIndex : Fin 3),
      ∑ atomIndex, coeff atomIndex
          * (design.atom atomIndex rowIndex * design.atom atomIndex colIndex)
        = ∑ atomIndex, coeff atomIndex
          * (design.atom atomIndex colIndex * design.atom atomIndex rowIndex) :=
    fun _ _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext rowIndex colIndex
  rw [sum_smul_atomMatrix_apply]
  fin_cases rowIndex <;> fin_cases colIndex
  · simpa [veroneseCoords] using hcoord 0
  · simpa [veroneseCoords] using hcoord 3
  · simpa [veroneseCoords] using hcoord 4
  · rw [hswap]; simpa [veroneseCoords, hten] using hcoord 3
  · simpa [veroneseCoords] using hcoord 1
  · simpa [veroneseCoords] using hcoord 5
  · rw [hswap]; simpa [veroneseCoords, htwenty] using hcoord 4
  · rw [hswap]; simpa [veroneseCoords, htwentyone] using hcoord 5
  · simpa [veroneseCoords] using hcoord 2

/-- **The spanning lemma.** A symmetric matrix orthogonal to the summed conic is a
combination of the atom excesses. The coefficients are the expansion coefficients divided
by the weights, and their sum is the trace pairing, which vanishes. -/
theorem exists_coefficients_of_orthogonal_summedConic (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (conic : Matrix (Fin 3) (Fin 3) ℝ)
    (hconic : IsSummedConic design conic) (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hsymm : formᵀ = form) (htrace : Matrix.trace (conic * form) = 0) :
    ∃ coeff : Fin 6 → ℝ, ∑ atomIndex, coeff atomIndex • atomExcess design atomIndex = form := by
  obtain ⟨expansion, hexpansion⟩ := exists_expansion_of_stressFree design hstressFree form hsymm
  have hsum : ∑ atomIndex, expansion atomIndex = 0 := by
    rw [← htrace, ← hexpansion, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun atomIndex _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_atomMatrix, hconic.2, mul_one]
  refine ⟨fun atomIndex => expansion atomIndex / design.weight atomIndex, ?_⟩
  have hcancel : ∀ atomIndex : Fin 6,
      expansion atomIndex / design.weight atomIndex * design.weight atomIndex
        = expansion atomIndex :=
    fun atomIndex => div_mul_cancel₀ _ (design.weight_pos atomIndex).ne'
  simp only [atomExcess, smul_sub, smul_smul, hcancel, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, hsum, zero_smul, sub_zero]
  exact hexpansion

/-! ### The positivity law -/

/-- **The positivity law, contrapositive form.** If the summed conic of a stress-free
design is not positive semidefinite, the chart objective is positive. -/
theorem chartObjective_pos_of_not_posSemidef_summedConic (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (conic : Matrix (Fin 3) (Fin 3) ℝ)
    (hconic : IsSummedConic design conic) (hnot : ¬ conic.PosSemidef) :
    0 < chartObjective (chartPointOfDesign design) := by
  have hherm : conic.IsHermitian := isHermitian_of_transpose_eq hconic.1
  obtain ⟨probe, hprobe⟩ : ∃ probe : Fin 3 → ℝ, probe ⬝ᵥ (conic *ᵥ probe) < 0 := by
    by_contra hall
    push Not at hall
    exact hnot (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hherm, fun probe => by rw [star_trivial]; exact hall probe⟩)
  set deficit : ℝ := -(probe ⬝ᵥ (conic *ᵥ probe)) with hdeficit
  have hdeficitPos : 0 < deficit := by rw [hdeficit]; linarith
  set form : Matrix (Fin 3) (Fin 3) ℝ := atomMatrix probe + deficit • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    with hform
  have hformSymm : formᵀ = form := by
    rw [hform, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      atomMatrix_transpose_eq]
  have hformTrace : Matrix.trace (conic * form) = 0 := by
    rw [hform, Matrix.mul_add, Matrix.trace_add, trace_mul_atomMatrix, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, trace_summedConic design conic hconic, smul_eq_mul,
      mul_one, hdeficit]
    ring
  obtain ⟨coeff, hcoeff⟩ := exists_coefficients_of_orthogonal_summedConic design hstressFree
    conic hconic form hformSymm hformTrace
  obtain ⟨dropIndex, -, hmin⟩ := Finset.exists_min_image Finset.univ coeff Finset.univ_nonempty
  set gram : ℝ := design.atom dropIndex ⬝ᵥ design.atom dropIndex with hgram
  have hgramNonneg : 0 ≤ gram := dotProduct_self_nonneg _
  have htdPos : 0 < design.weight dropIndex := design.weight_pos dropIndex
  have hdenPos : 0 < design.weight dropIndex * (gram + 1) := mul_pos htdPos (by linarith)
  set scale : ℝ := deficit / (design.weight dropIndex * (gram + 1)) with hscale
  have hscalePos : 0 < scale := div_pos hdeficitPos hdenPos
  have hscaleEq : scale * (design.weight dropIndex * (gram + 1)) = deficit :=
    div_mul_cancel₀ _ hdenPos.ne'
  set nu : Fin 6 → ℝ := fun atomIndex =>
    coeff atomIndex - coeff dropIndex + scale - (if atomIndex = dropIndex then scale else 0)
    with hnu
  have hdrop : nu dropIndex = 0 := by simp [hnu]
  have hnuPos : ∀ survivor : Fin 5, 0 < nu (dropIndex.succAbove survivor) := by
    intro survivor
    have hne : dropIndex.succAbove survivor ≠ dropIndex := Fin.succAbove_ne dropIndex survivor
    have hle := hmin (dropIndex.succAbove survivor) (Finset.mem_univ _)
    simp only [hnu, hne, ↓reduceIte]
    linarith
  have hframe : fiveFrame design nu - fiveFrameLevel design nu 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = atomMatrix probe
        + (deficit + scale * design.weight dropIndex) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - (scale * design.weight dropIndex) • atomMatrix (design.atom dropIndex) := by
    rw [fiveFrame_sub_level_eq_sum_excess]
    simp only [hnu, sub_smul, add_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.smul_sum, ← Finset.smul_sum, sum_atomExcess_eq_zero, smul_zero, smul_zero,
      hcoeff, hform, atomExcess, smul_sub, smul_smul, smul_smul]
    abel
  have hpd : (fiveFrame design nu
      - fiveFrameLevel design nu 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · apply isHermitian_of_transpose_eq
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, fiveFrame_transpose]
    · intro direction hdirection
      rw [star_trivial, hframe, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
        dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_atomMatrix_mulVec_probe, dotProduct_atomMatrix_mulVec_probe]
      have hcs := dotProduct_sq_le_mul (design.atom dropIndex) direction
      have hself := dotProduct_self_pos hdirection
      have hsq := sq_nonneg (probe ⬝ᵥ direction)
      have hst : 0 < scale * design.weight dropIndex := mul_pos hscalePos htdPos
      have hbound := mul_le_mul_of_nonneg_left hcs hst.le
      have hgain := mul_pos hst hself
      rw [← hscaleEq]
      nlinarith [hbound, hgain, hsq]
  have hlevel : 0 < fiveFrameLevel design nu 0 := by
    rw [fiveFrameLevel_eq_sum_succAbove design nu 0 dropIndex hdrop]
    refine Finset.sum_pos (fun survivor _ => ?_) Finset.univ_nonempty
    exact mul_pos (hnuPos survivor) (by rw [add_zero]; exact design.weight_pos _)
  have hshift : ∀ survivor : Fin 5, 0 < design.weight (dropIndex.succAbove survivor) + 0 :=
    fun survivor => by rw [add_zero]; exact design.weight_pos _
  exact lt_chartObjective_of_fiveFrame design nu 0 dropIndex hdrop hnuPos hshift hlevel hpd

/-- **The positivity law at a nonpositive chart value.** The summed conic of a stress-free
design with chart objective at most zero is positive semidefinite. -/
theorem summedConic_posSemidef_of_chartObjective_nonpos (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (conic : Matrix (Fin 3) (Fin 3) ℝ)
    (hconic : IsSummedConic design conic)
    (hvalue : chartObjective (chartPointOfDesign design) ≤ 0) : conic.PosSemidef := by
  by_contra hnot
  exact absurd hvalue (not_le.mpr
    (chartObjective_pos_of_not_posSemidef_summedConic design hstressFree conic hconic hnot))

/-- **The positivity law at a tie.** At a tie of a stress-free `(6,3)` design, the summed
conic is positive semidefinite. -/
theorem summedConic_posSemidef_of_tie (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (htie : IsTie design)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic design conic) :
    conic.PosSemidef :=
  summedConic_posSemidef_of_chartObjective_nonpos design hstressFree conic hconic
    (chartObjective_nonpos_of_isTie design htie)

/-- **The packaged law at a tie.** A stress-free tie carries a summed conic, and that conic
is positive semidefinite with trace one. -/
theorem exists_posSemidef_summedConic_of_tie (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (htie : IsTie design) :
    ∃ conic : Matrix (Fin 3) (Fin 3) ℝ,
      IsSummedConic design conic ∧ conic.PosSemidef ∧ Matrix.trace conic = 1 := by
  obtain ⟨conic, hconic⟩ := exists_summedConic_of_stressFree design hstressFree
  exact ⟨conic, hconic, summedConic_posSemidef_of_tie design hstressFree htie conic hconic,
    trace_summedConic design conic hconic⟩

/-- **The positivity law at a crux.** A crux has a negative chart value, so its summed
conic is positive semidefinite when the crux design is stress-free. -/
theorem SixThreeCrux.summedConic_posSemidef (crux : SixThreeCrux)
    (hstressFree : IsStressFreeDesign crux.design) (conic : Matrix (Fin 3) (Fin 3) ℝ)
    (hconic : IsSummedConic crux.design conic) : conic.PosSemidef :=
  summedConic_posSemidef_of_chartObjective_nonpos crux.design hstressFree conic hconic
    crux.hasNegativeChartValue.le

end Gtz
