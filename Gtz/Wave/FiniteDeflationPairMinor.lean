/-
# The strict pair family in finite deflation coordinates

The finite Branch-A scan must retain the global strict pair family.  In the
deflated frame let `t` be the erased weight, `v` the transformed erased atom,
and `g` a surviving deflated atom.  The original Gram metric is

```
  A = (1-t) I + t v v^T.
```

This module transports pair minors through that inverse metric and clears the
denominator.  Writing `r2 = |v|^2`, `ell = |g|^2`, and `s = v.g`,

```
  ((1-t) + t r2) * m_original(v,g)
    = (r2-1) * (ell-(1-t)) - s^2.
```

Equivalently, if `v = r d` with `|d|=1`, the last term is
`r2 * (d.g)^2`, exactly the radius floor used by the finite scan.
-/
import Gtz.Wave.FiniteDeflationCriterion
import Gtz.Certificates.PureTripleSelectionRefuted
import Gtz.Corner.CornerFiber
import Gtz.Design.ComplementFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## Congruence transport of cross inverse readings -/

theorem dotProduct_inv_conjugate_cross_eq {rank : ℕ}
    {whitener gramMat : Matrix (Fin rank) (Fin rank) ℝ}
    (hwUnit : IsUnit whitener.det) (source target : Fin rank → ℝ) :
    (whitenerᵀ *ᵥ source) ⬝ᵥ ((whitenerᵀ * gramMat * whitener)⁻¹
        *ᵥ (whitenerᵀ *ᵥ target))
      = source ⬝ᵥ (gramMat⁻¹ *ᵥ target) := by
  have hwtUnit : IsUnit (whitenerᵀ).det := by
    rw [Matrix.det_transpose]
    exact hwUnit
  have hinv : (whitenerᵀ * gramMat * whitener)⁻¹
      = whitener⁻¹ * (gramMat⁻¹ * (whitenerᵀ)⁻¹) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec target ((whitenerᵀ)⁻¹) whitenerᵀ,
    Matrix.nonsing_inv_mul _ hwtUnit, Matrix.one_mulVec,
    Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hwUnit, Matrix.vecMul_one]

/-! ## The finite metric -/

noncomputable def finiteDeflationMetric {rank : ℕ}
    (insertWeight : ℝ) (inserted : Fin rank → ℝ) : Matrix (Fin rank) (Fin rank) ℝ :=
  (1 - insertWeight) • 1 + insertWeight • atomMatrix inserted

noncomputable def finiteDeflationMetricDenom {rank : ℕ}
    (insertWeight : ℝ) (inserted : Fin rank → ℝ) : ℝ :=
  (1 - insertWeight) + insertWeight * leverageOf inserted

theorem finiteDeflationMetricDenom_pos {rank : ℕ} {insertWeight : ℝ}
    (hweightNonneg : 0 ≤ insertWeight) (hweightLt : insertWeight < 1)
    (inserted : Fin rank → ℝ) :
    0 < finiteDeflationMetricDenom insertWeight inserted := by
  have hsurviving : 0 < 1 - insertWeight := by linarith
  have hleverage : 0 ≤ leverageOf inserted := by
    rw [leverageOf_eq_dotProduct]
    exact dotProduct_self_nonneg inserted
  rw [finiteDeflationMetricDenom]
  positivity

theorem finiteDeflationMetric_inv_eq {rank : ℕ} {insertWeight : ℝ}
    (hweightNonneg : 0 ≤ insertWeight) (hweightLt : insertWeight < 1)
    (inserted : Fin rank → ℝ) :
    (finiteDeflationMetric insertWeight inserted)⁻¹
      = (1 - insertWeight)⁻¹ •
          (1 - (insertWeight / finiteDeflationMetricDenom insertWeight inserted)
            • atomMatrix inserted) := by
  have hsurviving : 1 - insertWeight ≠ 0 := by linarith
  have hdenom : finiteDeflationMetricDenom insertWeight inserted ≠ 0 :=
    (finiteDeflationMetricDenom_pos hweightNonneg hweightLt inserted).ne'
  have hatomSquare : atomMatrix inserted * atomMatrix inserted
      = leverageOf inserted • atomMatrix inserted := by
    rw [atomMatrix_mul_atomMatrix, leverageOf_eq_dotProduct]
    rfl
  have hcoeff : insertWeight
      - (insertWeight / finiteDeflationMetricDenom insertWeight inserted)
          * ((1 - insertWeight) + insertWeight * leverageOf inserted) = 0 := by
    rw [finiteDeflationMetricDenom] at hdenom ⊢
    field_simp [hdenom]
    ring
  have hrank : insertWeight • atomMatrix inserted
      - (insertWeight / finiteDeflationMetricDenom insertWeight inserted) •
          ((1 - insertWeight) • atomMatrix inserted
            + (insertWeight * leverageOf inserted) • atomMatrix inserted) = 0 := by
    calc
      insertWeight • atomMatrix inserted
          - (insertWeight / finiteDeflationMetricDenom insertWeight inserted) •
              ((1 - insertWeight) • atomMatrix inserted
                + (insertWeight * leverageOf inserted) • atomMatrix inserted)
        = (insertWeight
            - (insertWeight / finiteDeflationMetricDenom insertWeight inserted)
                * ((1 - insertWeight) + insertWeight * leverageOf inserted)) •
            atomMatrix inserted := by module
      _ = 0 := by rw [hcoeff, zero_smul]
  refine Matrix.inv_eq_right_inv ?_
  calc
    finiteDeflationMetric insertWeight inserted *
          ((1 - insertWeight)⁻¹ •
            (1 - (insertWeight / finiteDeflationMetricDenom insertWeight inserted) •
              atomMatrix inserted))
        = (1 - insertWeight)⁻¹ •
            ((1 - insertWeight) • 1
              + (insertWeight • atomMatrix inserted
                - (insertWeight / finiteDeflationMetricDenom insertWeight inserted) •
                    ((1 - insertWeight) • atomMatrix inserted
                      + (insertWeight * leverageOf inserted) • atomMatrix inserted))) := by
            simp only [finiteDeflationMetric, Matrix.add_mul, Matrix.mul_smul,
              Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
              hatomSquare, smul_smul]
            module
    _ = (1 - insertWeight)⁻¹ • ((1 - insertWeight) • 1) := by rw [hrank, add_zero]
    _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hsurviving, one_smul]

theorem finiteDeflationMetric_reading_inserted {rank : ℕ} {insertWeight : ℝ}
    (hweightNonneg : 0 ≤ insertWeight) (hweightLt : insertWeight < 1)
    (inserted : Fin rank → ℝ) :
    inserted ⬝ᵥ ((finiteDeflationMetric insertWeight inserted)⁻¹ *ᵥ inserted)
      = leverageOf inserted / finiteDeflationMetricDenom insertWeight inserted := by
  simp only [finiteDeflationMetric_inv_eq hweightNonneg hweightLt,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, atomMatrix_mulVec, dotProduct_smul, dotProduct_sub,
    smul_eq_mul]
  rw [← leverageOf_eq_dotProduct]
  have hsurviving : 1 - insertWeight ≠ 0 := by linarith
  have hdenom : finiteDeflationMetricDenom insertWeight inserted ≠ 0 :=
    (finiteDeflationMetricDenom_pos hweightNonneg hweightLt inserted).ne'
  rw [finiteDeflationMetricDenom] at hdenom ⊢
  field_simp [hsurviving, hdenom]
  ring

theorem finiteDeflationMetric_reading_survivor {rank : ℕ} {insertWeight : ℝ}
    (hweightNonneg : 0 ≤ insertWeight) (hweightLt : insertWeight < 1)
    (inserted survivor : Fin rank → ℝ) :
    survivor ⬝ᵥ ((finiteDeflationMetric insertWeight inserted)⁻¹ *ᵥ survivor)
      = (leverageOf survivor
          - (insertWeight / finiteDeflationMetricDenom insertWeight inserted)
              * (inserted ⬝ᵥ survivor) ^ 2) / (1 - insertWeight) := by
  simp only [finiteDeflationMetric_inv_eq hweightNonneg hweightLt,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, atomMatrix_mulVec, dotProduct_smul, dotProduct_sub,
    smul_eq_mul, dotProduct_comm survivor inserted]
  rw [← leverageOf_eq_dotProduct survivor]
  field_simp

theorem finiteDeflationMetric_cross_reading {rank : ℕ} {insertWeight : ℝ}
    (hweightNonneg : 0 ≤ insertWeight) (hweightLt : insertWeight < 1)
    (inserted survivor : Fin rank → ℝ) :
    inserted ⬝ᵥ ((finiteDeflationMetric insertWeight inserted)⁻¹ *ᵥ survivor)
      = (inserted ⬝ᵥ survivor) /
          finiteDeflationMetricDenom insertWeight inserted := by
  simp only [finiteDeflationMetric_inv_eq hweightNonneg hweightLt,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, atomMatrix_mulVec, dotProduct_smul, dotProduct_sub,
    smul_eq_mul]
  have hsurviving : 1 - insertWeight ≠ 0 := by linarith
  have hdenom : finiteDeflationMetricDenom insertWeight inserted ≠ 0 :=
    (finiteDeflationMetricDenom_pos hweightNonneg hweightLt inserted).ne'
  rw [← leverageOf_eq_dotProduct inserted]
  rw [finiteDeflationMetricDenom] at hdenom ⊢
  field_simp [hsurviving, hdenom]
  ring

/-! ## The cleared pair minor -/

noncomputable def finiteDeflationMetricPairMinor {rank : ℕ}
    (insertWeight : ℝ) (inserted survivor : Fin rank → ℝ) : ℝ :=
  (inserted ⬝ᵥ ((finiteDeflationMetric insertWeight inserted)⁻¹ *ᵥ inserted) - 1)
    * (survivor ⬝ᵥ ((finiteDeflationMetric insertWeight inserted)⁻¹ *ᵥ survivor) - 1)
    - (inserted ⬝ᵥ
        ((finiteDeflationMetric insertWeight inserted)⁻¹ *ᵥ survivor)) ^ 2

theorem finiteDeflationMetricPairMinor_cleared {rank : ℕ} {insertWeight : ℝ}
    (hweightNonneg : 0 ≤ insertWeight) (hweightLt : insertWeight < 1)
    (inserted survivor : Fin rank → ℝ) :
    finiteDeflationMetricDenom insertWeight inserted
        * finiteDeflationMetricPairMinor insertWeight inserted survivor
      = (leverageOf inserted - 1)
          * (leverageOf survivor - (1 - insertWeight))
        - (inserted ⬝ᵥ survivor) ^ 2 := by
  rw [finiteDeflationMetricPairMinor,
    finiteDeflationMetric_reading_inserted hweightNonneg hweightLt,
    finiteDeflationMetric_reading_survivor hweightNonneg hweightLt,
    finiteDeflationMetric_cross_reading hweightNonneg hweightLt]
  have hsurviving : 1 - insertWeight ≠ 0 := by linarith
  have hdenom : finiteDeflationMetricDenom insertWeight inserted ≠ 0 :=
    (finiteDeflationMetricDenom_pos hweightNonneg hweightLt inserted).ne'
  rw [finiteDeflationMetricDenom] at hdenom ⊢
  field_simp [hsurviving, hdenom]
  ring

theorem finiteDeflationMetricPairMinor_pos_iff {rank : ℕ} {insertWeight : ℝ}
    (hweightNonneg : 0 ≤ insertWeight) (hweightLt : insertWeight < 1)
    (inserted survivor : Fin rank → ℝ) :
    0 < finiteDeflationMetricPairMinor insertWeight inserted survivor
      ↔ 0 < (leverageOf inserted - 1)
          * (leverageOf survivor - (1 - insertWeight))
        - (inserted ⬝ᵥ survivor) ^ 2 := by
  have hdenom := finiteDeflationMetricDenom_pos hweightNonneg hweightLt inserted
  have hcleared := finiteDeflationMetricPairMinor_cleared
    hweightNonneg hweightLt inserted survivor
  constructor <;> intro hpos
  · rw [← hcleared]
    exact mul_pos hdenom hpos
  · rw [← hcleared] at hpos
    rcases mul_pos_iff.mp hpos with hpositive | hnegative
    · exact hpositive.2
    · exact absurd hnegative.1 (not_lt.mpr hdenom.le)

/-! ## Transport back to the original design -/

noncomputable def deflatedFrameVector {atoms rank : ℕ}
    (design : WeightedDesign (atoms + 1) rank) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin rank) (Fin rank) ℝ) (source : Fin rank → ℝ) :
    Fin rank → ℝ :=
  Real.sqrt (1 - design.weight dropped) • (congruenceᵀ *ᵥ source)

theorem deflatedFrameVector_invMetric_pairing {atoms rank : ℕ}
    (design : WeightedDesign (atoms + 1) rank) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin rank) (Fin rank) ℝ) (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (source target : Fin rank → ℝ) :
    deflatedFrameVector design dropped congruence source ⬝ᵥ
        ((finiteDeflationMetric (design.weight dropped)
          (deflatedDroppedAtom design dropped congruence))⁻¹ *ᵥ
            deflatedFrameVector design dropped congruence target)
      = source ⬝ᵥ target := by
  have hmetric :
      congruenceᵀ * ((1 - design.weight dropped) •
          (1 : Matrix (Fin rank) (Fin rank) ℝ)) * congruence
        = finiteDeflationMetric (design.weight dropped)
            (deflatedDroppedAtom design dropped congruence) := by
    calc
      congruenceᵀ * ((1 - design.weight dropped) •
            (1 : Matrix (Fin rank) (Fin rank) ℝ)) * congruence
          = (1 - design.weight dropped) • (congruenceᵀ * congruence) := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = finiteDeflationMetric (design.weight dropped)
          (deflatedDroppedAtom design dropped congruence) := by
            rw [finiteDeflationMetric]
            exact smul_transpose_mul_congruence_eq_deflatedMetric
              design dropped congruence hslack hcongruence
  have hcross := dotProduct_inv_conjugate_cross_eq
    (gramMat := (1 - design.weight dropped) •
      (1 : Matrix (Fin rank) (Fin rank) ℝ)) hunit source target
  rw [hmetric] at hcross
  have hinv : (((1 - design.weight dropped) •
      (1 : Matrix (Fin rank) (Fin rank) ℝ))⁻¹)
      = (1 - design.weight dropped)⁻¹ • 1 :=
    inv_smul_one_of_ne_zero _ hslack.ne'
  rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul] at hcross
  calc
    deflatedFrameVector design dropped congruence source ⬝ᵥ
          ((finiteDeflationMetric (design.weight dropped)
              (deflatedDroppedAtom design dropped congruence))⁻¹ *ᵥ
            deflatedFrameVector design dropped congruence target)
        = (Real.sqrt (1 - design.weight dropped)
            * Real.sqrt (1 - design.weight dropped))
          * ((congruenceᵀ *ᵥ source) ⬝ᵥ
              ((finiteDeflationMetric (design.weight dropped)
                (deflatedDroppedAtom design dropped congruence))⁻¹ *ᵥ
                (congruenceᵀ *ᵥ target))) := by
            simp only [deflatedFrameVector, Matrix.mulVec_smul,
              smul_dotProduct, dotProduct_smul, smul_eq_mul]
            ring
    _ = (1 - design.weight dropped)
          * ((congruenceᵀ *ᵥ source) ⬝ᵥ
              ((finiteDeflationMetric (design.weight dropped)
                (deflatedDroppedAtom design dropped congruence))⁻¹ *ᵥ
                (congruenceᵀ *ᵥ target))) := by
            rw [Real.mul_self_sqrt hslack.le]
    _ = (1 - design.weight dropped)
          * ((1 - design.weight dropped)⁻¹ * (source ⬝ᵥ target)) := by
            rw [hcross]
    _ = source ⬝ᵥ target := by
            field_simp

theorem finiteDeflationMetricPairMinor_eq_original {atoms : ℕ}
    (design : WeightedDesign (atoms + 1) 3) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (survivor : Fin atoms) :
    finiteDeflationMetricPairMinor (design.weight dropped)
        (deflatedDroppedAtom design dropped congruence)
        ((deflatedDesign design dropped congruence hslack hcongruence).atom survivor)
      = pairGapMinor (design.atom dropped) (design.atom (dropped.succAbove survivor)) := by
  have hdropDrop := deflatedFrameVector_invMetric_pairing
    design dropped congruence hunit hslack hcongruence
      (design.atom dropped) (design.atom dropped)
  have hsurvSurv := deflatedFrameVector_invMetric_pairing
    design dropped congruence hunit hslack hcongruence
      (design.atom (dropped.succAbove survivor)) (design.atom (dropped.succAbove survivor))
  have hdropSurv := deflatedFrameVector_invMetric_pairing
    design dropped congruence hunit hslack hcongruence
      (design.atom dropped) (design.atom (dropped.succAbove survivor))
  have hdropFrame :
      deflatedFrameVector design dropped congruence (design.atom dropped)
        = deflatedDroppedAtom design dropped congruence := rfl
  have hsurvivorFrame :
      (deflatedDesign design dropped congruence hslack hcongruence).atom survivor
        = deflatedFrameVector design dropped congruence
            (design.atom (dropped.succAbove survivor)) := rfl
  have hdropDrop' := hdropDrop
  have hsurvSurv' := hsurvSurv
  have hdropSurv' := hdropSurv
  simp only [hdropFrame] at hdropDrop' hsurvSurv' hdropSurv'
  rw [finiteDeflationMetricPairMinor, hsurvivorFrame,
    hdropDrop', hsurvSurv', hdropSurv', pairGapMinor,
    leverageOf_eq_dotProduct, leverageOf_eq_dotProduct]

/-- **THE ORIGINAL STRICT PAIR MINOR, CLEARED IN THE DEFLATED FRAME.** -/
theorem finiteDeflation_pairGapMinor_cleared {atoms : ℕ}
    (design : WeightedDesign (atoms + 1) 3) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (survivor : Fin atoms) :
    finiteDeflationMetricDenom (design.weight dropped)
        (deflatedDroppedAtom design dropped congruence)
      * pairGapMinor (design.atom dropped) (design.atom (dropped.succAbove survivor))
      = (leverageOf (deflatedDroppedAtom design dropped congruence) - 1)
          * (leverageOf ((deflatedDesign design dropped congruence hslack hcongruence).atom survivor)
              - (1 - design.weight dropped))
        - (deflatedDroppedAtom design dropped congruence ⬝ᵥ
            (deflatedDesign design dropped congruence hslack hcongruence).atom survivor) ^ 2 := by
  rw [← finiteDeflationMetricPairMinor_eq_original
    design dropped congruence hunit hslack hcongruence survivor]
  exact finiteDeflationMetricPairMinor_cleared (design.weight_pos dropped).le
    (weight_lt_one design (by have := survivor.isLt; omega) dropped)
    (deflatedDroppedAtom design dropped congruence)
    ((deflatedDesign design dropped congruence hslack hcongruence).atom survivor)

theorem finiteDeflation_pairGapMinor_pos_iff {atoms : ℕ}
    (design : WeightedDesign (atoms + 1) 3) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (survivor : Fin atoms) :
    0 < pairGapMinor (design.atom dropped) (design.atom (dropped.succAbove survivor))
      ↔ 0 < (leverageOf (deflatedDroppedAtom design dropped congruence) - 1)
          * (leverageOf ((deflatedDesign design dropped congruence hslack hcongruence).atom survivor)
              - (1 - design.weight dropped))
        - (deflatedDroppedAtom design dropped congruence ⬝ᵥ
            (deflatedDesign design dropped congruence hslack hcongruence).atom survivor) ^ 2 := by
  rw [← finiteDeflationMetricPairMinor_eq_original
    design dropped congruence hunit hslack hcongruence survivor]
  exact finiteDeflationMetricPairMinor_pos_iff (design.weight_pos dropped).le
    (weight_lt_one design (by have := survivor.isLt; omega) dropped)
    (deflatedDroppedAtom design dropped congruence)
    ((deflatedDesign design dropped congruence hslack hcongruence).atom survivor)

end Gtz
