/-
# The unit-norm normal form of a crux

## What this module does

A crux carries a SUMMED CONIC `N`: the symmetric matrix that reads one at every atom,
`g_cᵀ N g_c = 1`, with `tr N = 1` from Parseval.  `Gtz.SixThreeCrux.summedConic_posSemidef_of_crux`
puts it in the positive semidefinite cone.  This module sharpens that to POSITIVE DEFINITE
and reads off the consequence: the `(6,3)` question at a crux is a question about six UNIT
vectors in three dimensions.

## The strict positivity

Suppose the conic is positive semidefinite and singular, with `N x = 0` at a unit `x`.
The rank-one form `x xᵀ` is symmetric and pairs to zero with the conic, so the spanning
lemma `Gtz.exists_coefficients_of_orthogonal_summedConic` writes it as a combination
`∑ a_c X_c` of the atom excesses `X_c = t_c g_c g_cᵀ - t_c 1`.  Shift the coefficients by
their minimum, at the atom `d`, and add `ε` off `d`.  The five-atom frame at the CRUX
VALUE `v` is then

    `x xᵀ + ε t_d 1 - ε t_d g_d g_dᵀ + (-v)(S + 5 ε) 1`,

with `S = ∑_c (a_c - a_d) > 0`, because a constant `a` would force `x xᵀ = 0`.  The crux
value is strictly negative, so the last term is a strictly positive multiple of the
identity, and Cauchy-Schwarz makes the whole matrix positive definite at
`ε = (-v) S / (2 t_d (|g_d|² + 1))`.  The five-atom frame law
`Gtz.lt_chartObjective_of_fiveFrame` then puts the chart objective strictly above the crux
value, which is the chart objective itself.

This is the step the positive semidefinite law cannot take on its own.  No positive
definite form is orthogonal to a positive semidefinite conic of trace one, so the frame
law never fires at level zero.  The strictly negative level supplies the missing slack.

## The normal form

Write `conic = rootᵀ root` with `root` invertible.  The congruated atoms
`k_c = root g_c` satisfy `k_c ⬝ k_c = g_cᵀ conic g_c = 1`, so they are UNIT vectors, and
Parseval transports to `∑ t_c k_c k_cᵀ = root rootᵀ`, a positive definite matrix of trace
one.  Domination transports by the same congruence, so a crux is exactly six unit vectors
with positive weights of total one, a frame operator of trace one, and no triple whose
unweighted sum dominates that frame operator.  `Gtz.UnitNormalFormSixThree` is that
reduced statement, and `Gtz.gtzWeighted_six_three_of_unitNormalForm` closes the target
from it.
-/
import Gtz.Wave.PlanarChartBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ### The five-atom frame at a general value -/

/-- The five-atom frame minus its level, at any value, is the combination of the atom
excesses shifted by the value times the total weight of `ν`. -/
theorem fiveFrame_sub_level_eq_sum_excess_of_value (design : WeightedDesign 6 3)
    (nu : Fin 6 → ℝ) (value : ℝ) :
    fiveFrame design nu - fiveFrameLevel design nu value • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = (∑ atomIndex, nu atomIndex • atomExcess design atomIndex)
        - (value * ∑ atomIndex, nu atomIndex) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hlevel : fiveFrameLevel design nu value
      = (∑ atomIndex, nu atomIndex * design.weight atomIndex)
        + value * ∑ atomIndex, nu atomIndex := by
    rw [fiveFrameLevel, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hexcess : (∑ atomIndex, nu atomIndex • atomExcess design atomIndex)
      = fiveFrame design nu
        - (∑ atomIndex, nu atomIndex * design.weight atomIndex)
          • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    simp only [atomExcess, fiveFrame, smul_sub, smul_smul, Finset.sum_sub_distrib,
      ← Finset.sum_smul]
  rw [hexcess, hlevel, add_smul]
  abel

/-! ### The strict positivity of the summed conic at a crux -/

/-- **THE SUMMED CONIC OF A CRUX IS POSITIVE DEFINITE.**  The positive semidefinite law
plus the strictly negative chart value force a nonsingular conic. -/
theorem SixThreeCrux.summedConic_posDef (crux : SixThreeCrux)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic crux.design conic) :
    conic.PosDef := by
  classical
  have hpsd := crux.summedConic_posSemidef_of_crux conic hconic
  have hherm : conic.IsHermitian := isHermitian_of_transpose_eq hconic.1
  by_contra hnot
  obtain ⟨probe, hprobeNe, hprobeZero⟩ :
      ∃ probe : Fin 3 → ℝ, probe ≠ 0 ∧ probe ⬝ᵥ (conic *ᵥ probe) = 0 := by
    by_contra hall
    push Not at hall
    refine hnot (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun direction hne => ?_⟩)
    rw [star_trivial]
    have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 direction
    rw [star_trivial] at hge
    exact lt_of_le_of_ne hge (Ne.symm (hall direction hne))
  set form : Matrix (Fin 3) (Fin 3) ℝ := atomMatrix probe with hform
  have hformSymm : formᵀ = form := by rw [hform, atomMatrix_transpose_eq]
  have hformTrace : Matrix.trace (conic * form) = 0 := by
    rw [hform, trace_mul_atomMatrix, hprobeZero]
  have hformNe : form ≠ 0 := by
    intro hzero
    apply hprobeNe
    funext idx
    have hentry := congrFun (congrFun hzero idx) idx
    simp only [hform, atomMatrix, Matrix.vecMulVec_apply, Matrix.zero_apply] at hentry
    exact mul_self_eq_zero.mp hentry
  obtain ⟨coeff, hcoeff⟩ := exists_coefficients_of_orthogonal_summedConic crux.design
    crux.isStressFreeDesign conic hconic form hformSymm hformTrace
  obtain ⟨dropIndex, -, hmin⟩ := Finset.exists_min_image Finset.univ coeff Finset.univ_nonempty
  have hgapNonneg : ∀ atomIndex : Fin 6, 0 ≤ coeff atomIndex - coeff dropIndex :=
    fun atomIndex => sub_nonneg.mpr (hmin atomIndex (Finset.mem_univ _))
  set gapSum : ℝ := ∑ atomIndex : Fin 6, (coeff atomIndex - coeff dropIndex) with hgapSum
  have hgapSumPos : 0 < gapSum := by
    rw [hgapSum]
    refine Finset.sum_pos' (fun atomIndex _ => hgapNonneg atomIndex) ?_
    by_contra hall
    push Not at hall
    apply hformNe
    have hconst : ∀ atomIndex : Fin 6, coeff atomIndex = coeff dropIndex := by
      intro atomIndex
      have hle := hall atomIndex (Finset.mem_univ _)
      have hge := hgapNonneg atomIndex
      linarith
    rw [← hcoeff, Finset.sum_congr rfl fun atomIndex _ =>
      congrArg (fun scalar : ℝ => scalar • atomExcess crux.design atomIndex) (hconst atomIndex),
      ← Finset.smul_sum, sum_atomExcess_eq_zero, smul_zero]
  set gram : ℝ := crux.design.atom dropIndex ⬝ᵥ crux.design.atom dropIndex with hgram
  have hgramNonneg : 0 ≤ gram := dotProduct_self_nonneg _
  have htdPos : 0 < crux.design.weight dropIndex := crux.design.weight_pos dropIndex
  set neg : ℝ := -chartObjective (chartPointOfDesign crux.design) with hneg
  have hnegPos : 0 < neg := by rw [hneg]; linarith [crux.hasNegativeChartValue]
  have hdenPos : 0 < 2 * (crux.design.weight dropIndex * (gram + 1)) := by
    have : 0 < gram + 1 := by linarith
    positivity
  set eps : ℝ := neg * gapSum / (2 * (crux.design.weight dropIndex * (gram + 1))) with heps
  have hepsPos : 0 < eps := div_pos (mul_pos hnegPos hgapSumPos) hdenPos
  have hepsKey : eps * (crux.design.weight dropIndex * (gram + 1)) = neg * gapSum / 2 := by
    rw [heps]
    field_simp
  set nu : Fin 6 → ℝ := fun atomIndex =>
    coeff atomIndex - coeff dropIndex + eps - (if atomIndex = dropIndex then eps else 0)
    with hnu
  have hdrop : nu dropIndex = 0 := by simp [hnu]
  have hnuPos : ∀ survivor : Fin 5, 0 < nu (dropIndex.succAbove survivor) := by
    intro survivor
    have hne : dropIndex.succAbove survivor ≠ dropIndex := Fin.succAbove_ne dropIndex survivor
    have hge := hgapNonneg (dropIndex.succAbove survivor)
    simp only [hnu, hne, ↓reduceIte]
    linarith
  obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
  have hshift : ∀ survivor : Fin 5,
      0 < crux.design.weight (dropIndex.succAbove survivor)
        + chartObjective (chartPointOfDesign crux.design) :=
    fun survivor => crux.weight_add_value_pos hdata _
  have hite : (∑ atomIndex : Fin 6, if atomIndex = dropIndex then eps else 0) = eps := by simp
  have hconstSum : (∑ _atomIndex : Fin 6, eps) = 6 * eps := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hnuSum : ∑ atomIndex, nu atomIndex = gapSum + 5 * eps := by
    have hpoint : ∀ atomIndex : Fin 6, nu atomIndex
        = (coeff atomIndex - coeff dropIndex) + eps
          - (if atomIndex = dropIndex then eps else 0) := fun _ => rfl
    rw [Finset.sum_congr rfl fun atomIndex _ => hpoint atomIndex, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hite, hconstSum, ← hgapSum]
    ring
  have hlevelPos : 0 < fiveFrameLevel crux.design nu
      (chartObjective (chartPointOfDesign crux.design)) := by
    rw [fiveFrameLevel_eq_sum_succAbove crux.design nu _ dropIndex hdrop]
    exact Finset.sum_pos (fun survivor _ => mul_pos (hnuPos survivor) (hshift survivor))
      Finset.univ_nonempty
  have hframe : fiveFrame crux.design nu
      - fiveFrameLevel crux.design nu (chartObjective (chartPointOfDesign crux.design))
        • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = atomMatrix probe
        + (eps * crux.design.weight dropIndex + neg * (gapSum + 5 * eps))
          • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - (eps * crux.design.weight dropIndex) • atomMatrix (crux.design.atom dropIndex) := by
    rw [fiveFrame_sub_level_eq_sum_excess_of_value, hnuSum]
    simp only [hnu, sub_smul, add_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.smul_sum, ← Finset.smul_sum, sum_atomExcess_eq_zero, smul_zero, smul_zero,
      hcoeff, hform, atomExcess, smul_sub, smul_smul, smul_smul]
    rw [show chartObjective (chartPointOfDesign crux.design) = -neg by rw [hneg]; ring]
    rw [neg_mul, neg_smul, sub_neg_eq_add]
    abel
  have hpd : (fiveFrame crux.design nu
      - fiveFrameLevel crux.design nu (chartObjective (chartPointOfDesign crux.design))
        • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · apply isHermitian_of_transpose_eq
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, fiveFrame_transpose]
    · intro direction hdirection
      rw [star_trivial, hframe, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
        dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_atomMatrix_mulVec_probe, dotProduct_atomMatrix_mulVec_probe]
      have hcs := dotProduct_sq_le_mul (crux.design.atom dropIndex) direction
      have hself := dotProduct_self_pos hdirection
      have hsq := sq_nonneg (probe ⬝ᵥ direction)
      have hprod : 0 < eps * crux.design.weight dropIndex := mul_pos hepsPos htdPos
      have hbound := mul_le_mul_of_nonneg_left hcs hprod.le
      nlinarith [hbound, hsq, hself, hepsKey, mul_pos hnegPos hgapSumPos,
        mul_pos (mul_pos hnegPos hepsPos) hself, mul_pos hprod hself]
  exact lt_irrefl _ (lt_chartObjective_of_fiveFrame crux.design nu _ dropIndex hdrop hnuPos
    hshift hlevelPos hpd)

/-- **The packaged strict law.**  A crux carries a positive definite summed conic of
trace one. -/
theorem SixThreeCrux.exists_posDef_summedConic (crux : SixThreeCrux) :
    ∃ conic : Matrix (Fin 3) (Fin 3) ℝ,
      IsSummedConic crux.design conic ∧ conic.PosDef ∧ Matrix.trace conic = 1 := by
  obtain ⟨conic, hconic⟩ := exists_summedConic_of_stressFree crux.design crux.isStressFreeDesign
  exact ⟨conic, hconic, crux.summedConic_posDef conic hconic,
    trace_summedConic crux.design conic hconic⟩

/-! ### The congruence root -/

/-- A positive definite matrix is `rootᵀ root` for an invertible `root`. -/
theorem exists_root_of_posDef {conic : Matrix (Fin 3) (Fin 3) ℝ} (hpd : conic.PosDef) :
    ∃ root : Matrix (Fin 3) (Fin 3) ℝ, IsUnit root.det ∧ rootᵀ * root = conic := by
  obtain ⟨congruence, hunit, hcong⟩ := exists_congruence_to_one hpd
  have hinvRight : congruence * congruence⁻¹ = 1 := Matrix.mul_nonsing_inv congruence hunit
  have hinvLeft : congruence⁻¹ * congruence = 1 := Matrix.nonsing_inv_mul congruence hunit
  refine ⟨congruence⁻¹, ?_, ?_⟩
  · have hdet := congrArg Matrix.det hinvRight
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    refine isUnit_iff_ne_zero.mpr fun hzero => ?_
    rw [hzero, mul_zero] at hdet
    exact one_ne_zero hdet.symm
  · have hstep : (congruence⁻¹)ᵀ * (congruenceᵀ * conic * congruence) * congruence⁻¹
        = (congruence⁻¹)ᵀ * congruence⁻¹ := by rw [hcong, Matrix.mul_one]
    rw [show (congruence⁻¹)ᵀ * (congruenceᵀ * conic * congruence) * congruence⁻¹
        = ((congruence * congruence⁻¹)ᵀ * conic) * (congruence * congruence⁻¹) by
      rw [Matrix.transpose_mul]; noncomm_ring] at hstep
    rw [hinvRight, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hstep
    exact hstep.symm

/-! ### The congruated design -/

/-- The congruated atom `root g_c`. -/
def normalizedAtom (design : WeightedDesign 6 3) (root : Matrix (Fin 3) (Fin 3) ℝ)
    (atomIndex : Fin 6) : Fin 3 → ℝ :=
  root *ᵥ design.atom atomIndex

/-- The frame operator `root rootᵀ` of the congruated atoms. -/
def normalizedFrame (root : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  root * rootᵀ

/-- The congruence reads the conic as the squared length of the congruated atom. -/
theorem dotProduct_normalizedAtom_self (design : WeightedDesign 6 3)
    {root conic : Matrix (Fin 3) (Fin 3) ℝ} (hroot : rootᵀ * root = conic)
    (atomIndex : Fin 6) :
    normalizedAtom design root atomIndex ⬝ᵥ normalizedAtom design root atomIndex
      = design.atom atomIndex ⬝ᵥ (conic *ᵥ design.atom atomIndex) := by
  have hswap := dotProduct_mulVec_transpose rootᵀ (design.atom atomIndex)
    (root *ᵥ design.atom atomIndex)
  rw [Matrix.transpose_transpose] at hswap
  rw [normalizedAtom, hswap, Matrix.mulVec_mulVec, hroot]

/-- **THE ATOMS ARE UNIT VECTORS.**  A summed conic reads one at every atom, so the
congruated atoms have squared length one. -/
theorem normalizedAtom_unit (design : WeightedDesign 6 3)
    {root conic : Matrix (Fin 3) (Fin 3) ℝ} (hroot : rootᵀ * root = conic)
    (hconic : IsSummedConic design conic) (atomIndex : Fin 6) :
    normalizedAtom design root atomIndex ⬝ᵥ normalizedAtom design root atomIndex = 1 := by
  rw [dotProduct_normalizedAtom_self design hroot atomIndex]
  exact hconic.2 atomIndex

/-- The subset sum of the congruated atoms is the congruated subset sum. -/
theorem subsetSum_normalizedAtom (design : WeightedDesign 6 3)
    (root : Matrix (Fin 3) (Fin 3) ℝ) (selected : Finset (Fin 6)) :
    (∑ atomIndex ∈ selected, atomMatrix (normalizedAtom design root atomIndex))
      = root * subsetSum design selected * rootᵀ := by
  rw [subsetSum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun atomIndex _ => by rw [normalizedAtom, atomMatrix_conj]

/-- **PARSEVAL TRANSPORTS.**  The weighted sum of the congruated atom matrices is the
frame operator. -/
theorem sum_weight_smul_atomMatrix_normalizedAtom (design : WeightedDesign 6 3)
    (root : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ atomIndex, design.weight atomIndex • atomMatrix (normalizedAtom design root atomIndex))
      = normalizedFrame root := by
  have hstep : (∑ atomIndex, design.weight atomIndex
      • atomMatrix (normalizedAtom design root atomIndex))
      = root * (∑ atomIndex, design.weight atomIndex • atomMatrix (design.atom atomIndex))
        * rootᵀ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun atomIndex _ => by
      rw [normalizedAtom, atomMatrix_conj, Matrix.mul_smul, Matrix.smul_mul]
  rw [hstep, design.isParseval, Matrix.mul_one, normalizedFrame]

/-- **THE FRAME OPERATOR HAS TRACE ONE.**  The trace pairing is symmetric, and the summed
conic has trace one. -/
theorem trace_normalizedFrame (design : WeightedDesign 6 3)
    {root conic : Matrix (Fin 3) (Fin 3) ℝ} (hroot : rootᵀ * root = conic)
    (hconic : IsSummedConic design conic) :
    Matrix.trace (normalizedFrame root) = 1 := by
  rw [normalizedFrame, Matrix.trace_mul_comm, hroot]
  exact trace_summedConic design conic hconic

/-- **THE FRAME OPERATOR IS POSITIVE DEFINITE.** -/
theorem posDef_normalizedFrame {root : Matrix (Fin 3) (Fin 3) ℝ} (hunit : IsUnit root.det) :
    (normalizedFrame root).PosDef := by
  have htranspose : IsUnit (rootᵀ).det := by rw [Matrix.det_transpose]; exact hunit
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := Matrix.transpose_one
  have hcongr := (posDef_congr_right hone htranspose).mp Matrix.PosDef.one
  rw [Matrix.transpose_transpose, Matrix.mul_one] at hcongr
  exact hcongr

/-- **DOMINATION TRANSPORTS.**  A triple dominates the design exactly when the congruated
triple dominates the frame operator. -/
theorem dominates_iff_normalized (design : WeightedDesign 6 3)
    {root : Matrix (Fin 3) (Fin 3) ℝ} (hunit : IsUnit root.det) (selected : Finset (Fin 6)) :
    Dominates design selected
      ↔ ((∑ atomIndex ∈ selected, atomMatrix (normalizedAtom design root atomIndex))
          - normalizedFrame root).PosSemidef := by
  have hsymm : (subsetSum design selected - 1)ᵀ = subsetSum design selected - 1 := by
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  have htranspose : IsUnit (rootᵀ).det := by rw [Matrix.det_transpose]; exact hunit
  have hcongr := posSemidef_congr_right hsymm htranspose
  rw [Matrix.transpose_transpose] at hcongr
  rw [Dominates, hcongr, subsetSum_normalizedAtom, normalizedFrame, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one]

/-! ### The reduced statement -/

/-- **THE UNIT-NORM NORMAL FORM.**  Six unit vectors in three dimensions, positive weights
of total one, and a frame operator: some triple of the unweighted atom matrices dominates
the frame operator.

This is `Gtz.GtzWeighted 6 3` with the Parseval normalization replaced by unit atom
lengths.  The trace of the frame operator is one, because the weights sum to one and every
atom has squared length one. -/
def UnitNormalFormSixThree : Prop :=
  ∀ (unitAtomFamily : Fin 6 → Fin 3 → ℝ) (weight : Fin 6 → ℝ)
    (frame : Matrix (Fin 3) (Fin 3) ℝ),
    (∀ atomIndex, unitAtomFamily atomIndex ⬝ᵥ unitAtomFamily atomIndex = 1) →
    (∀ atomIndex, 0 < weight atomIndex) →
    (∑ atomIndex, weight atomIndex) = 1 →
    (∑ atomIndex, weight atomIndex • atomMatrix (unitAtomFamily atomIndex)) = frame →
    frame.PosDef →
    ∃ selected : Finset (Fin 6), selected.card = 3
      ∧ ((∑ atomIndex ∈ selected, atomMatrix (unitAtomFamily atomIndex)) - frame).PosSemidef

/-- **THE NORMAL FORM AT A CRUX.**  A crux gives six unit vectors, its own weights, and a
positive definite frame operator of trace one, with no dominating triple. -/
theorem SixThreeCrux.exists_unitNormalForm (crux : SixThreeCrux) :
    ∃ (unitAtomFamily : Fin 6 → Fin 3 → ℝ) (frame : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ atomIndex, unitAtomFamily atomIndex ⬝ᵥ unitAtomFamily atomIndex = 1)
      ∧ (∀ atomIndex, 0 < crux.design.weight atomIndex)
      ∧ (∑ atomIndex, crux.design.weight atomIndex) = 1
      ∧ (∑ atomIndex, crux.design.weight atomIndex
          • atomMatrix (unitAtomFamily atomIndex)) = frame
      ∧ frame.PosDef
      ∧ Matrix.trace frame = 1
      ∧ ∀ selected : Finset (Fin 6), selected.card = 3 →
          ¬ ((∑ atomIndex ∈ selected, atomMatrix (unitAtomFamily atomIndex))
              - frame).PosSemidef := by
  obtain ⟨conic, hconic, hpd, -⟩ := crux.exists_posDef_summedConic
  obtain ⟨root, hunit, hroot⟩ := exists_root_of_posDef hpd
  refine ⟨normalizedAtom crux.design root, normalizedFrame root,
    fun atomIndex => normalizedAtom_unit crux.design hroot hconic atomIndex,
    crux.design.weight_pos, crux.design.weight_sum_one,
    sum_weight_smul_atomMatrix_normalizedAtom crux.design root,
    posDef_normalizedFrame hunit, trace_normalizedFrame crux.design hroot hconic, ?_⟩
  intro selected hcard hdominates
  exact crux.hasNoDominatingTriple selected hcard
    ((dominates_iff_normalized crux.design hunit selected).mpr hdominates)

/-- **THE REDUCTION.**  The unit-norm normal form implies the target. -/
theorem gtzWeighted_six_three_of_unitNormalForm (hform : UnitNormalFormSixThree) :
    GtzWeighted 6 3 := by
  refine gtzWeighted_six_three_of_isEmpty_sixThreeCrux ⟨fun crux => ?_⟩
  obtain ⟨unitAtomFamily, frame, hunitLength, hweightPos, hweightSum, hparseval, hframePd, -,
    hnone⟩ := crux.exists_unitNormalForm
  obtain ⟨selected, hcard, hdominates⟩ :=
    hform unitAtomFamily crux.design.weight frame hunitLength hweightPos hweightSum hparseval
      hframePd
  exact hnone selected hcard hdominates

end Gtz
