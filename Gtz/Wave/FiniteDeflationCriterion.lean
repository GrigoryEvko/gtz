/-
# The finite heavy-atom deflation criterion

The first-order compensated-slope condition at a zero-weight fence is false at
a fixed positive inserted weight.  The correct object is finite and exact.

Erase label `d`, whiten the surviving mass by `R`, and put

```
  v = sqrt (1 - t_d) * R^T g_d.
```

For a surviving triple whose gap in the deflated design is `Gamma`, the
original triple gap is congruent, up to the positive scalar `1-t_d`, to

```
  Gamma + t_d * (I - v v^T).
```

When `Gamma` is positive semidefinite, the scaled rank-one Schur criterion
therefore decides strict domination by the finite resolvent price

```
  t_d * v^T (Gamma + t_d I)^-1 v < 1.
```
-/
import Gtz.Wave.HeavyAtomDeflation
import Gtz.Design.KFourDescentLadder
import Gtz.Wave.GaleInvolution
import Gtz.Design.ComplementFormLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_one
  Matrix.cons_val_two Matrix.head_cons Matrix.tail_cons

/-! ## The abstract finite resolvent criterion -/

noncomputable def finiteDeflationRho {rank : ℕ}
    (gap : Matrix (Fin rank) (Fin rank) ℝ) (insertWeight : ℝ)
    (inserted : Fin rank → ℝ) : ℝ :=
  insertWeight * (inserted ⬝ᵥ ((gap + insertWeight • 1)⁻¹ *ᵥ inserted))

/-- **FINITE SCHUR CRITERION.** -/
theorem posDef_add_weight_smul_one_sub_atomMatrix_iff {rank : ℕ}
    {gap : Matrix (Fin rank) (Fin rank) ℝ} (hgap : gap.PosSemidef)
    {insertWeight : ℝ} (hweight : 0 < insertWeight) (inserted : Fin rank → ℝ) :
    (gap + insertWeight • (1 - atomMatrix inserted)).PosDef
      ↔ finiteDeflationRho gap insertWeight inserted < 1 := by
  have hbase : (gap + insertWeight • (1 : Matrix (Fin rank) (Fin rank) ℝ)).PosDef := by
    rw [add_comm]
    exact Matrix.PosDef.add_posSemidef
      (Matrix.PosDef.smul Matrix.PosDef.one hweight) hgap
  have hrewrite :
      gap + insertWeight • (1 - atomMatrix inserted)
        = (gap + insertWeight • 1) - insertWeight • atomMatrix inserted := by
    module
  rw [hrewrite]
  change ((gap + insertWeight • 1)
      - insertWeight • Matrix.vecMulVec inserted inserted).PosDef
      ↔ finiteDeflationRho gap insertWeight inserted < 1
  rw [posDef_sub_smul_vecMulVec_iff hbase hweight]
  rfl

theorem one_le_finiteDeflationRho_of_not_posDef {rank : ℕ}
    {gap : Matrix (Fin rank) (Fin rank) ℝ} (hgap : gap.PosSemidef)
    {insertWeight : ℝ} (hweight : 0 < insertWeight) (inserted : Fin rank → ℝ)
    (hnot : ¬ (gap + insertWeight • (1 - atomMatrix inserted)).PosDef) :
    1 ≤ finiteDeflationRho gap insertWeight inserted := by
  by_contra hlt
  push Not at hlt
  exact hnot ((posDef_add_weight_smul_one_sub_atomMatrix_iff hgap hweight inserted).mpr hlt)

/-- The finite price dominates the squared reading on every unit null vector.
This proves exactly why the finite tie criterion is weaker than the limiting
ray-overshoot condition. -/
theorem sq_nullReading_le_finiteDeflationRho
    {gap : Matrix (Fin 3) (Fin 3) ℝ} (hgap : gap.PosSemidef)
    {unitNull : Fin 3 → ℝ} (hunit : unitNull ⬝ᵥ unitNull = 1)
    (hnull : gap *ᵥ unitNull = 0) {insertWeight : ℝ}
    (hweight : 0 < insertWeight) (inserted : Fin 3 → ℝ) :
    (inserted ⬝ᵥ unitNull) ^ 2
      ≤ finiteDeflationRho gap insertWeight inserted := by
  let base := gap + insertWeight • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hbase : base.PosDef := by
    dsimp only [base]
    rw [add_comm]
    exact Matrix.PosDef.add_posSemidef
      (Matrix.PosDef.smul Matrix.PosDef.one hweight) hgap
  have haction : base *ᵥ unitNull = insertWeight • unitNull := by
    dsimp only [base]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hnull,
      zero_add]
  let probe := ((inserted ⬝ᵥ unitNull) / insertWeight) • unitNull
  have hbound := inverseForm_ge_probe hbase inserted probe
  have hprobeValue :
      2 * (inserted ⬝ᵥ probe) - probe ⬝ᵥ (base *ᵥ probe)
        = (inserted ⬝ᵥ unitNull) ^ 2 / insertWeight := by
    dsimp only [probe]
    rw [Matrix.mulVec_smul, haction, smul_smul, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hunit]
    field_simp
    ring
  rw [hprobeValue] at hbound
  rw [div_le_iff₀ hweight] at hbound
  simpa only [finiteDeflationRho, base, mul_comm] using hbound

/-! ### The finite criterion is strictly weaker than null-line overshoot -/

def finiteRhoCounterGap : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 1, 0; 0, 0, 1]

def finiteRhoCounterNull : Fin 3 → ℝ := ![1, 0, 0]

def finiteRhoCounterInserted : Fin 3 → ℝ := ![0, 2, 0]

theorem finiteRhoCounterGap_posSemidef : finiteRhoCounterGap.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext row column
    fin_cases row <;> fin_cases column <;> simp [finiteRhoCounterGap]
  · intro vec
    simp [finiteRhoCounterGap, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (vec 1), sq_nonneg (vec 2)]

theorem finiteRhoCounterNull_unit :
    finiteRhoCounterNull ⬝ᵥ finiteRhoCounterNull = 1 := by
  norm_num [finiteRhoCounterNull, dotProduct, Fin.sum_univ_three]

theorem finiteRhoCounterGap_mulVec_null :
    finiteRhoCounterGap *ᵥ finiteRhoCounterNull = 0 := by
  funext coordinate
  fin_cases coordinate <;>
    norm_num [finiteRhoCounterGap, finiteRhoCounterNull, Matrix.mulVec,
      Fin.sum_univ_three]

theorem finiteRhoCounter_reading_sq :
    (finiteRhoCounterInserted ⬝ᵥ finiteRhoCounterNull) ^ 2 = 0 := by
  norm_num [finiteRhoCounterInserted, finiteRhoCounterNull, dotProduct,
    Fin.sum_univ_three]

theorem finiteRhoCounter_value :
    finiteDeflationRho finiteRhoCounterGap (1 / 2) finiteRhoCounterInserted = 4 / 3 := by
  have hinverse :
      (finiteRhoCounterGap + (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹
        = !![2, 0, 0; 0, (2/3 : ℝ), 0; 0, 0, (2/3 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext row column
    fin_cases row <;> fin_cases column <;>
      simp [finiteRhoCounterGap, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.one_apply] <;> norm_num
  rw [finiteDeflationRho]
  change (1 / 2) *
    (finiteRhoCounterInserted ⬝ᵥ
      ((finiteRhoCounterGap + (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ
        finiteRhoCounterInserted)) = 4 / 3
  rw [hinverse]
  norm_num [finiteRhoCounterInserted, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ## The exact deflation coordinates -/

noncomputable def deflatedDroppedAtom {atoms rank : ℕ}
    (design : WeightedDesign (atoms + 1) rank) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin rank) (Fin rank) ℝ) : Fin rank → ℝ :=
  Real.sqrt (1 - design.weight dropped) •
    (congruenceᵀ *ᵥ design.atom dropped)

theorem atomMatrix_deflatedDroppedAtom {atoms rank : ℕ}
    (design : WeightedDesign (atoms + 1) rank) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin rank) (Fin rank) ℝ)
    (hslack : (0 : ℝ) < 1 - design.weight dropped) :
    atomMatrix (deflatedDroppedAtom design dropped congruence)
      = (1 - design.weight dropped) •
          (congruenceᵀ * atomMatrix (design.atom dropped) * congruence) := by
  rw [deflatedDroppedAtom, atomMatrix_smul, Real.sq_sqrt hslack.le,
    transpose_mul_atomMatrix_mul]

/-- The whitening metric in the deflated frame. -/
theorem smul_transpose_mul_congruence_eq_deflatedMetric {atoms rank : ℕ}
    (design : WeightedDesign (atoms + 1) rank) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin rank) (Fin rank) ℝ)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) :
    (1 - design.weight dropped) • (congruenceᵀ * congruence)
      = (1 - design.weight dropped) • 1
          + design.weight dropped •
              atomMatrix (deflatedDroppedAtom design dropped congruence) := by
  have hexpand :
      congruenceᵀ * congruence
          - design.weight dropped •
              (congruenceᵀ * atomMatrix (design.atom dropped) * congruence) = 1 := by
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul] using hcongruence
  have hsolve : congruenceᵀ * congruence
      = 1 + design.weight dropped •
          (congruenceᵀ * atomMatrix (design.atom dropped) * congruence) :=
    eq_add_of_sub_eq hexpand
  rw [hsolve, atomMatrix_deflatedDroppedAtom design dropped congruence hslack]
  module

theorem subsetSum_deflatedDesign_eq_congr {atoms rank : ℕ}
    (design : WeightedDesign (atoms + 1) rank) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin rank) (Fin rank) ℝ)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (chosen : Finset (Fin atoms)) :
    subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen
      = congruenceᵀ *
          ((1 - design.weight dropped) •
            subsetSum design (chosen.image dropped.succAbove)) * congruence := by
  have hgap := deflatedGap_congruence design dropped congruence hslack hcongruence chosen
  rw [Matrix.mul_sub, Matrix.sub_mul, hcongruence] at hgap
  linear_combination (norm := module) -hgap

/-- **THE FINITE DEFLATION GAP IDENTITY.**  The original surviving triple,
conjugated into the deflated frame and multiplied by the surviving weight, is
the deflated gap plus `t(I-vv^T)`. -/
theorem smul_congr_originalGap_eq_deflatedGap_add_rankOneDefect
    {atoms rank : ℕ} (design : WeightedDesign (atoms + 1) rank)
    (dropped : Fin (atoms + 1)) (congruence : Matrix (Fin rank) (Fin rank) ℝ)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (chosen : Finset (Fin atoms)) :
    (1 - design.weight dropped) •
        (congruenceᵀ
          * (subsetSum design (chosen.image dropped.succAbove) - 1)
          * congruence)
      = (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen - 1)
          + design.weight dropped •
              (1 - atomMatrix (deflatedDroppedAtom design dropped congruence)) := by
  have hdeflatedSum :
      subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen
        = congruenceᵀ *
            ((1 - design.weight dropped) •
              subsetSum design (chosen.image dropped.succAbove)) * congruence := by
    exact subsetSum_deflatedDesign_eq_congr
      design dropped congruence hslack hcongruence chosen
  have hmetric := smul_transpose_mul_congruence_eq_deflatedMetric
    design dropped congruence hslack hcongruence
  calc
    (1 - design.weight dropped) •
          (congruenceᵀ
            * (subsetSum design (chosen.image dropped.succAbove) - 1)
            * congruence)
        = congruenceᵀ *
              ((1 - design.weight dropped) •
                subsetSum design (chosen.image dropped.succAbove)) * congruence
            - (1 - design.weight dropped) • (congruenceᵀ * congruence) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
                smul_sub, Matrix.smul_mul, Matrix.mul_smul]
    _ = subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen
          - (1 - design.weight dropped) • (congruenceᵀ * congruence) := by
            rw [← hdeflatedSum]
    _ = subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen
          - ((1 - design.weight dropped) • 1
              + design.weight dropped •
                  atomMatrix (deflatedDroppedAtom design dropped congruence)) := by
            rw [hmetric]
    _ = (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen - 1)
          + design.weight dropped •
              (1 - atomMatrix (deflatedDroppedAtom design dropped congruence)) := by
            module

/-- **STRICT DOMINATION IN THE DEFLATED FRAME.** -/
theorem posDef_liftedSubset_iff_finiteDeflationRho_lt_one
    {atoms rank : ℕ} (design : WeightedDesign (atoms + 1) rank)
    (dropped : Fin (atoms + 1)) (congruence : Matrix (Fin rank) (Fin rank) ℝ)
    (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (chosen : Finset (Fin atoms))
    (hdeflated :
      (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen
        - 1).PosSemidef) :
    (subsetSum design (chosen.image dropped.succAbove) - 1).PosDef
      ↔ finiteDeflationRho
          (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen - 1)
          (design.weight dropped) (deflatedDroppedAtom design dropped congruence) < 1 := by
  let originalGap := subsetSum design (chosen.image dropped.succAbove) - 1
  let deflatedGap :=
    subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen - 1
  let inserted := deflatedDroppedAtom design dropped congruence
  have horiginalSymmetric : originalGapᵀ = originalGap := by
    dsimp only [originalGap]
    rw [Matrix.transpose_sub, Matrix.transpose_one, subsetSum_transpose]
  have hframe :
      (1 - design.weight dropped) • (congruenceᵀ * originalGap * congruence)
        = deflatedGap + design.weight dropped • (1 - atomMatrix inserted) := by
    exact smul_congr_originalGap_eq_deflatedGap_add_rankOneDefect
      design dropped congruence hslack hcongruence chosen
  calc
    originalGap.PosDef
        ↔ (congruenceᵀ * originalGap * congruence).PosDef :=
          posDef_congr_right horiginalSymmetric hunit
    _ ↔ ((1 - design.weight dropped) •
          (congruenceᵀ * originalGap * congruence)).PosDef :=
        (posDef_smul_iff hslack).symm
    _ ↔ (deflatedGap + design.weight dropped • (1 - atomMatrix inserted)).PosDef := by
        rw [hframe]
    _ ↔ finiteDeflationRho deflatedGap (design.weight dropped) inserted < 1 :=
      posDef_add_weight_smul_one_sub_atomMatrix_iff hdeflated
        (design.weight_pos dropped) inserted

/-- At a `(6,3)` tie, every weakly dominating triple of the deflated design
has finite resolvent price at least one. -/
theorem one_le_finiteDeflationRho_of_isTie
    (design : WeightedDesign 6 3) (htie : IsTie design) (dropped : Fin 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (chosen : Finset (Fin 5)) (hcard : chosen.card = 3)
    (hdeflated :
      (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen
        - 1).PosSemidef) :
    1 ≤ finiteDeflationRho
      (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen - 1)
      (design.weight dropped) (deflatedDroppedAtom design dropped congruence) := by
  have hembed : Function.Injective dropped.succAbove := Fin.succAbove_right_injective
  have hcardLift : (chosen.image dropped.succAbove).card = 3 := by
    rw [Finset.card_image_of_injective _ hembed, hcard]
  have hnot : ¬ (subsetSum design (chosen.image dropped.succAbove) - 1).PosDef :=
    htie.2 _ hcardLift
  have hiff := posDef_liftedSubset_iff_finiteDeflationRho_lt_one
    design dropped congruence hunit hslack hcongruence chosen hdeflated
  by_contra hlt
  push Not at hlt
  exact hnot (hiff.mpr hlt)

/-! ## Triples containing the erased atom -/

noncomputable def finiteDeflationMixedGap {rank : ℕ}
    (deflatedPairSum : Matrix (Fin rank) (Fin rank) ℝ) (insertWeight : ℝ)
    (inserted : Fin rank → ℝ) : Matrix (Fin rank) (Fin rank) ℝ :=
  deflatedPairSum + (1 - insertWeight) • (atomMatrix inserted - 1)

/-- The scaled congruence identity for a subset together with the erased atom. -/
theorem smul_congr_mixedGap_eq_finiteDeflationMixedGap
    {atoms rank : ℕ} (design : WeightedDesign (atoms + 1) rank)
    (dropped : Fin (atoms + 1)) (congruence : Matrix (Fin rank) (Fin rank) ℝ)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (chosen : Finset (Fin atoms)) :
    (1 - design.weight dropped) •
        (congruenceᵀ
          * (subsetSum design (chosen.image dropped.succAbove)
              + atomMatrix (design.atom dropped) - 1)
          * congruence)
      = finiteDeflationMixedGap
          (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen)
          (design.weight dropped) (deflatedDroppedAtom design dropped congruence) := by
  have hsum := subsetSum_deflatedDesign_eq_congr
    design dropped congruence hslack hcongruence chosen
  have hatom := atomMatrix_deflatedDroppedAtom design dropped congruence hslack
  have hmetric := smul_transpose_mul_congruence_eq_deflatedMetric
    design dropped congruence hslack hcongruence
  calc
    (1 - design.weight dropped) •
          (congruenceᵀ
            * (subsetSum design (chosen.image dropped.succAbove)
                + atomMatrix (design.atom dropped) - 1)
            * congruence)
        = congruenceᵀ *
              ((1 - design.weight dropped) •
                subsetSum design (chosen.image dropped.succAbove)) * congruence
            + atomMatrix (deflatedDroppedAtom design dropped congruence)
            - (1 - design.weight dropped) • (congruenceᵀ * congruence) := by
              rw [hatom]
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
                Matrix.add_mul, Matrix.mul_one, smul_sub, smul_add,
                Matrix.smul_mul, Matrix.mul_smul]
    _ = subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen
          + atomMatrix (deflatedDroppedAtom design dropped congruence)
          - (1 - design.weight dropped) • (congruenceᵀ * congruence) := by
            rw [← hsum]
    _ = subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen
          + atomMatrix (deflatedDroppedAtom design dropped congruence)
          - ((1 - design.weight dropped) • 1
              + design.weight dropped •
                  atomMatrix (deflatedDroppedAtom design dropped congruence)) := by
            rw [hmetric]
    _ = finiteDeflationMixedGap
          (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen)
          (design.weight dropped) (deflatedDroppedAtom design dropped congruence) := by
            rw [finiteDeflationMixedGap]
            module

/-- **THE FINITE CRITERION FOR A TRIPLE CONTAINING THE ERASED ATOM.** -/
theorem posDef_mixedSubset_iff_finiteDeflationMixedGap
    {atoms rank : ℕ} (design : WeightedDesign (atoms + 1) rank)
    (dropped : Fin (atoms + 1)) (congruence : Matrix (Fin rank) (Fin rank) ℝ)
    (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (chosen : Finset (Fin atoms)) :
    (subsetSum design (chosen.image dropped.succAbove)
        + atomMatrix (design.atom dropped) - 1).PosDef
      ↔ (finiteDeflationMixedGap
          (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen)
          (design.weight dropped) (deflatedDroppedAtom design dropped congruence)).PosDef := by
  let originalGap := subsetSum design (chosen.image dropped.succAbove)
    + atomMatrix (design.atom dropped) - 1
  have horiginalSymmetric : originalGapᵀ = originalGap := by
    dsimp only [originalGap]
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
      subsetSum_transpose,
      transpose_eq_of_isHermitian (posSemidef_atomMatrix (design.atom dropped)).1]
  have hframe := smul_congr_mixedGap_eq_finiteDeflationMixedGap
    design dropped congruence hslack hcongruence chosen
  calc
    originalGap.PosDef
        ↔ (congruenceᵀ * originalGap * congruence).PosDef :=
          posDef_congr_right horiginalSymmetric hunit
    _ ↔ ((1 - design.weight dropped) •
          (congruenceᵀ * originalGap * congruence)).PosDef :=
        (posDef_smul_iff hslack).symm
    _ ↔ (finiteDeflationMixedGap
          (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen)
          (design.weight dropped) (deflatedDroppedAtom design dropped congruence)).PosDef := by
        rw [hframe]

/-- At a `(6,3)` tie, every pair of the deflated design fails the exact mixed
strict-domination criterion. -/
theorem not_posDef_finiteDeflationMixedGap_of_isTie
    (design : WeightedDesign 6 3) (htie : IsTie design) (dropped : Fin 6)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (chosen : Finset (Fin 5)) (hcard : chosen.card = 2) :
    ¬ (finiteDeflationMixedGap
      (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) chosen)
      (design.weight dropped) (deflatedDroppedAtom design dropped congruence)).PosDef := by
  intro hstrict
  have hembed : Function.Injective dropped.succAbove := Fin.succAbove_right_injective
  have hdroppedNot : dropped ∉ chosen.image dropped.succAbove := by
    intro hmem
    obtain ⟨label, -, heq⟩ := Finset.mem_image.mp hmem
    exact Fin.succAbove_ne dropped label heq
  have hcardLift : (insert dropped (chosen.image dropped.succAbove)).card = 3 := by
    rw [Finset.card_insert_of_notMem hdroppedNot,
      Finset.card_image_of_injective _ hembed, hcard]
  apply htie.2 (insert dropped (chosen.image dropped.succAbove)) hcardLift
  have hcriterion := (posDef_mixedSubset_iff_finiteDeflationMixedGap
    design dropped congruence hunit hslack hcongruence chosen).mpr hstrict
  have hsum : subsetSum design (insert dropped (chosen.image dropped.succAbove))
      = subsetSum design (chosen.image dropped.succAbove)
          + atomMatrix (design.atom dropped) := by
    rw [subsetSum, Finset.sum_insert hdroppedNot, ← subsetSum]
    abel
  rw [hsum]
  exact hcriterion

end Gtz
