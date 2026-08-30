/-
# Orienting a positive total four-block

Let four unit vectors `u_i` in `R^3` have positive total gap

```
  R = sum_i u_i u_i^T - I > 0.
```

The trace of `R` is one.  The rank-three trace complement theorem therefore
gives `I - R > 0`.  Cauchy--Schwarz in the `R` metric then puts every unit
vector strictly outside the inverse unit shell:

```
  u_i^T R^{-1} u_i > 1.
```

The determinant downdate follows: removing any one atom from `R` has negative
determinant.  Since the remaining three atoms are unit, that determinant is
twice the product of their three pairings.  Thus all four triangle products
in the signed complete graph are negative.

Switching relative to label zero can now be done without a sign function:
leave `u_0` fixed and replace `u_i` by `-<u_0,u_i> u_i` for `i = 1,2,3`.
Every one of the six new pairings is strictly negative.  This is the missing
orientation producer for the heavy-outside selector.
-/
import Gtz.Wave.PositiveKernelZMatrixFour
import Gtz.Wave.GtzEFourRowSpan
import Gtz.Wave.CornerAxisPairAdjugateLaw
import Gtz.Design.BalancedStratum
import Gtz.LinAlg.GordanAlternative
import Gtz.LinAlg.SignForcing
import Gtz.Wave.ThreeLinesHeavyLeverageFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-! ## 1. A trace-one positive form contracts every unit vector -/

/-- In rank three, a positive-definite trace-one form lies strictly below the
identity. -/
theorem posDef_one_sub_of_posDef_trace_one_fin_three
    {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hform : form.PosDef) (htrace : Matrix.trace form = 1) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - form).PosDef := by
  have hcomplement := posDef_trace_smul_one_sub_of_three hform
  rw [htrace, one_smul] at hcomplement
  exact hcomplement

/-- A unit vector lies strictly outside the inverse unit shell of a
positive-definite trace-one rank-three form. -/
theorem one_lt_inverseForm_of_posDef_trace_one_of_unit
    {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hform : form.PosDef) (htrace : Matrix.trace form = 1)
    (vector : Fin 3 → ℝ) (hunit : vector ⬝ᵥ vector = 1) :
    1 < vector ⬝ᵥ (form⁻¹ *ᵥ vector) := by
  have hvectorNe : vector ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hunit
    norm_num at hunit
  have hformValue : 0 < vector ⬝ᵥ (form *ᵥ vector) := by
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hform).2 hvectorNe
  have hcomplement := posDef_one_sub_of_posDef_trace_one_fin_three hform htrace
  have hcomplementValue :
      0 < vector ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℝ) - form) *ᵥ vector) := by
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hcomplement).2 hvectorNe
  have hformLt : vector ⬝ᵥ (form *ᵥ vector) < 1 := by
    have hsplit : vector ⬝ᵥ (((1 : Matrix (Fin 3) (Fin 3) ℝ) - form) *ᵥ vector)
        = vector ⬝ᵥ vector - vector ⬝ᵥ (form *ᵥ vector) := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    rw [hsplit, hunit] at hcomplementValue
    exact sub_pos.mp hcomplementValue
  have hcauchy := dotProduct_sq_le_inverseForm_mul_form hform vector vector
  rw [hunit] at hcauchy
  norm_num at hcauchy
  nlinarith

/-- Removing a unit atom from a positive-definite trace-one form has negative
determinant. -/
theorem det_sub_atomMatrix_neg_of_posDef_trace_one_of_unit
    {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hform : form.PosDef) (htrace : Matrix.trace form = 1)
    (vector : Fin 3 → ℝ) (hunit : vector ⬝ᵥ vector = 1) :
    (form - atomMatrix vector).det < 0 := by
  have hreading := one_lt_inverseForm_of_posDef_trace_one_of_unit
    hform htrace vector hunit
  have hdetPos := hform.det_pos
  have hdetUnit : IsUnit form.det := isUnit_iff_ne_zero.mpr (ne_of_gt hdetPos)
  rw [det_sub_atomMatrix hdetUnit vector]
  nlinarith

/-! ## 2. Every triangle product is negative -/

/-- The total gap of four unit vectors has trace one. -/
theorem trace_fourUnit_totalGap_eq_one
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1) :
    Matrix.trace ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
  rw [Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_one]
  simp only [trace_atomMatrix, leverageOf_eq_dotProduct, hunit,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- For four unit vectors with positive total gap, the pairing product on
each erase-one triangle is strictly negative. -/
theorem fourUnit_triangle_pairing_products_neg
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef) :
    (atom 0 ⬝ᵥ atom 1) * (atom 0 ⬝ᵥ atom 2) * (atom 1 ⬝ᵥ atom 2) < 0
      ∧ (atom 0 ⬝ᵥ atom 1) * (atom 0 ⬝ᵥ atom 3) * (atom 1 ⬝ᵥ atom 3) < 0
      ∧ (atom 0 ⬝ᵥ atom 2) * (atom 0 ⬝ᵥ atom 3) * (atom 2 ⬝ᵥ atom 3) < 0
      ∧ (atom 1 ⬝ᵥ atom 2) * (atom 1 ⬝ᵥ atom 3) * (atom 2 ⬝ᵥ atom 3) < 0 := by
  let form : Matrix (Fin 3) (Fin 3) ℝ :=
    (∑ index, atomMatrix (atom index)) - 1
  have htrace : Matrix.trace form = 1 :=
    trace_fourUnit_totalGap_eq_one atom hunit
  have hremove : ∀ omitted : Fin 4,
      (form - atomMatrix (atom omitted)).det < 0 := fun omitted =>
    det_sub_atomMatrix_neg_of_posDef_trace_one_of_unit
      hgap htrace (atom omitted) (hunit omitted)
  have h012 := hremove 3
  have h013 := hremove 2
  have h023 := hremove 1
  have h123 := hremove 0
  have hform012 : form - atomMatrix (atom 3)
      = atomMatrix (atom 0) + atomMatrix (atom 1) + atomMatrix (atom 2) - 1 := by
    simp only [form, Fin.sum_univ_four]
    abel
  have hform013 : form - atomMatrix (atom 2)
      = atomMatrix (atom 0) + atomMatrix (atom 1) + atomMatrix (atom 3) - 1 := by
    simp only [form, Fin.sum_univ_four]
    abel
  have hform023 : form - atomMatrix (atom 1)
      = atomMatrix (atom 0) + atomMatrix (atom 2) + atomMatrix (atom 3) - 1 := by
    simp only [form, Fin.sum_univ_four]
    abel
  have hform123 : form - atomMatrix (atom 0)
      = atomMatrix (atom 1) + atomMatrix (atom 2) + atomMatrix (atom 3) - 1 := by
    simp only [form, Fin.sum_univ_four]
    abel
  rw [hform012, det_tripleAtomGap, tripleGapDet,
    leverageOf_eq_dotProduct, leverageOf_eq_dotProduct, leverageOf_eq_dotProduct,
    hunit 0, hunit 1, hunit 2] at h012
  rw [hform013, det_tripleAtomGap, tripleGapDet,
    leverageOf_eq_dotProduct, leverageOf_eq_dotProduct, leverageOf_eq_dotProduct,
    hunit 0, hunit 1, hunit 3] at h013
  rw [hform023, det_tripleAtomGap, tripleGapDet,
    leverageOf_eq_dotProduct, leverageOf_eq_dotProduct, leverageOf_eq_dotProduct,
    hunit 0, hunit 2, hunit 3] at h023
  rw [hform123, det_tripleAtomGap, tripleGapDet,
    leverageOf_eq_dotProduct, leverageOf_eq_dotProduct, leverageOf_eq_dotProduct,
    hunit 1, hunit 2, hunit 3] at h123
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

/-! ## 3. The explicit antibalanced switch -/

/-- Switch a four-vector family relative to label zero, using the nonzero
pairings themselves as scales. -/
def orientedFour (atom : Fin 4 → (Fin 3 → ℝ)) : Fin 4 → (Fin 3 → ℝ) :=
  ![atom 0,
    (-(atom 0 ⬝ᵥ atom 1)) • atom 1,
    (-(atom 0 ⬝ᵥ atom 2)) • atom 2,
    (-(atom 0 ⬝ᵥ atom 3)) • atom 3]

/-- The scalar used by the explicit switch at each label. -/
def orientedFourScale (atom : Fin 4 → (Fin 3 → ℝ)) : Fin 4 → ℝ :=
  ![1,
    -(atom 0 ⬝ᵥ atom 1),
    -(atom 0 ⬝ᵥ atom 2),
    -(atom 0 ⬝ᵥ atom 3)]

theorem orientedFour_eq_scale_smul
    (atom : Fin 4 → (Fin 3 → ℝ)) (index : Fin 4) :
    orientedFour atom index = orientedFourScale atom index • atom index := by
  fin_cases index <;> simp [orientedFour, orientedFourScale]

/-- The explicit switch turns the four negative triangle products into six
strictly negative pairings. -/
theorem orientedFour_pairing_neg
    (atom : Fin 4 → (Fin 3 → ℝ))
    (htriangle :
      (atom 0 ⬝ᵥ atom 1) * (atom 0 ⬝ᵥ atom 2) * (atom 1 ⬝ᵥ atom 2) < 0
      ∧ (atom 0 ⬝ᵥ atom 1) * (atom 0 ⬝ᵥ atom 3) * (atom 1 ⬝ᵥ atom 3) < 0
      ∧ (atom 0 ⬝ᵥ atom 2) * (atom 0 ⬝ᵥ atom 3) * (atom 2 ⬝ᵥ atom 3) < 0
      ∧ (atom 1 ⬝ᵥ atom 2) * (atom 1 ⬝ᵥ atom 3) * (atom 2 ⬝ᵥ atom 3) < 0) :
    ∀ first second : Fin 4, first ≠ second →
      orientedFour atom first ⬝ᵥ orientedFour atom second < 0 := by
  have h01 : atom 0 ⬝ᵥ atom 1 ≠ 0 := by
    intro hzero
    rw [hzero] at htriangle
    norm_num at htriangle
  have h02 : atom 0 ⬝ᵥ atom 2 ≠ 0 := by
    intro hzero
    rw [hzero] at htriangle
    norm_num at htriangle
  have h03 : atom 0 ⬝ᵥ atom 3 ≠ 0 := by
    intro hzero
    rw [hzero] at htriangle
    norm_num at htriangle
  have hs01 : 0 < (atom 0 ⬝ᵥ atom 1) ^ 2 := sq_pos_of_ne_zero h01
  have hs02 : 0 < (atom 0 ⬝ᵥ atom 2) ^ 2 := sq_pos_of_ne_zero h02
  have hs03 : 0 < (atom 0 ⬝ᵥ atom 3) ^ 2 := sq_pos_of_ne_zero h03
  have hcomm01 : atom 1 ⬝ᵥ atom 0 = atom 0 ⬝ᵥ atom 1 :=
    dotProduct_comm _ _
  have hcomm02 : atom 2 ⬝ᵥ atom 0 = atom 0 ⬝ᵥ atom 2 :=
    dotProduct_comm _ _
  have hcomm03 : atom 3 ⬝ᵥ atom 0 = atom 0 ⬝ᵥ atom 3 :=
    dotProduct_comm _ _
  have hcomm12 : atom 2 ⬝ᵥ atom 1 = atom 1 ⬝ᵥ atom 2 :=
    dotProduct_comm _ _
  have hcomm13 : atom 3 ⬝ᵥ atom 1 = atom 1 ⬝ᵥ atom 3 :=
    dotProduct_comm _ _
  have hcomm23 : atom 3 ⬝ᵥ atom 2 = atom 2 ⬝ᵥ atom 3 :=
    dotProduct_comm _ _
  intro first second hne
  fin_cases first <;> fin_cases second <;>
    simp_all [orientedFour, smul_dotProduct, dotProduct_smul] <;>
      nlinarith [hs01, hs02, hs03]

/-- A positive total gap canonically supplies an all-negative orientation. -/
theorem orientedFour_pairing_neg_of_unit_totalGap_posDef
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef) :
    ∀ first second : Fin 4, first ≠ second →
      orientedFour atom first ⬝ᵥ orientedFour atom second < 0 :=
  orientedFour_pairing_neg atom
    (fourUnit_triangle_pairing_products_neg atom hunit hgap)

/-- Every switching scale is nonzero once the four triangle products are
negative. -/
theorem orientedFourScale_ne_zero
    (atom : Fin 4 → (Fin 3 → ℝ))
    (htriangle :
      (atom 0 ⬝ᵥ atom 1) * (atom 0 ⬝ᵥ atom 2) * (atom 1 ⬝ᵥ atom 2) < 0
      ∧ (atom 0 ⬝ᵥ atom 1) * (atom 0 ⬝ᵥ atom 3) * (atom 1 ⬝ᵥ atom 3) < 0
      ∧ (atom 0 ⬝ᵥ atom 2) * (atom 0 ⬝ᵥ atom 3) * (atom 2 ⬝ᵥ atom 3) < 0
      ∧ (atom 1 ⬝ᵥ atom 2) * (atom 1 ⬝ᵥ atom 3) * (atom 2 ⬝ᵥ atom 3) < 0) :
    ∀ index, orientedFourScale atom index ≠ 0 := by
  have h01 : atom 0 ⬝ᵥ atom 1 ≠ 0 := by
    intro hzero
    rw [hzero] at htriangle
    norm_num at htriangle
  have h02 : atom 0 ⬝ᵥ atom 2 ≠ 0 := by
    intro hzero
    rw [hzero] at htriangle
    norm_num at htriangle
  have h03 : atom 0 ⬝ᵥ atom 3 ≠ 0 := by
    intro hzero
    rw [hzero] at htriangle
    norm_num at htriangle
  intro index
  fin_cases index <;> simp [orientedFourScale, h01, h02, h03]

/-- The switched exchange scalar is the original exchange scalar times the
square of the two nonzero switching scales. -/
theorem orientedFour_exchangeScalar_eq
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (first second : Fin 4) :
    (orientedFour atom first ⬝ᵥ orientedFour atom second)
        * (2 * (orientedFour atom first ⬝ᵥ outside)
              * (orientedFour atom second ⬝ᵥ outside)
            - orientedFour atom first ⬝ᵥ orientedFour atom second)
      = (orientedFourScale atom first * orientedFourScale atom second) ^ 2
          * ((atom first ⬝ᵥ atom second)
            * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
              - atom first ⬝ᵥ atom second)) := by
  rw [orientedFour_eq_scale_smul, orientedFour_eq_scale_smul]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-! ## 4. A four-vector obtuse family has a positive dependency -/

/-- Four pairwise-obtuse vectors in rank three carry a strictly positive
vanishing combination.  Gordan supplies a nonnegative balance unless a common
strictly-negative probe exists; the latter would make four vectors linearly
independent in dimension three.  Strict negativity of every coefficient then
follows by testing the balance against a hypothetical zero-coefficient atom. -/
theorem exists_pos_dependency_of_isPairwiseObtuse_fin_four
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hobtuse : IsPairwiseObtuse atom) :
    ∃ dependency : Fin 4 → ℝ, (∀ index, 0 < dependency index)
      ∧ atomBlend atom dependency = 0 := by
  rcases gordan_alternative_dotProduct atom with
    ⟨dependency, hnonneg, hmass, hrelation⟩ | ⟨probe, hprobe⟩
  · have hstrict : ∀ index, 0 < dependency index := by
      intro index
      by_contra hnotPos
      have hzero : dependency index = 0 :=
        le_antisymm (not_lt.mp hnotPos) (hnonneg index)
      have hmassNe : ∑ other, dependency other ≠ 0 := by
        rw [hmass]
        norm_num
      obtain ⟨witness, _hwitnessMem, hwitnessNe⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero hmassNe
      have hwitnessPos : 0 < dependency witness :=
        lt_of_le_of_ne (hnonneg witness) (Ne.symm hwitnessNe)
      have hwitnessDistinct : witness ≠ index := by
        intro heq
        rw [heq, hzero] at hwitnessNe
        exact hwitnessNe rfl
      have hdot := congrArg (fun vector => vector ⬝ᵥ atom index) hrelation
      rw [sum_dotProduct, zero_dotProduct] at hdot
      simp only [smul_dotProduct, smul_eq_mul] at hdot
      have htermNonpos : ∀ other : Fin 4,
          dependency other * (atom other ⬝ᵥ atom index) ≤ 0 := by
        intro other
        rcases eq_or_ne other index with rfl | hne
        · rw [hzero, zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos
            (hnonneg other) (hobtuse other index hne).le
      have hwitnessTermNeg :
          dependency witness * (atom witness ⬝ᵥ atom index) < 0 :=
        mul_neg_of_pos_of_neg hwitnessPos
          (hobtuse witness index hwitnessDistinct)
      have hsumNeg :
          (∑ other, dependency other * (atom other ⬝ᵥ atom index)) < 0 := by
        have hsum :
            (∑ other, dependency other * (atom other ⬝ᵥ atom index))
              < ∑ _other : Fin 4, (0 : ℝ) := by
          refine Finset.sum_lt_sum (fun other _ => htermNonpos other) ?_
          exact ⟨witness, Finset.mem_univ witness, hwitnessTermNeg⟩
        simpa using hsum
      linarith
    refine ⟨dependency, hstrict, ?_⟩
    funext coord
    have hcoord := congrFun hrelation coord
    simpa only [atomBlend_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] using hcoord
  · have hcard := card_le_of_isPairwiseObtuse_of_testVector hobtuse hprobe
    norm_num at hcard

/-- The explicit orientation of a positive total four-block carries a strictly
positive dependency. -/
theorem exists_orientedFour_pos_dependency_of_unit_totalGap_posDef
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef) :
    ∃ dependency : Fin 4 → ℝ, (∀ index, 0 < dependency index)
      ∧ atomBlend (orientedFour atom) dependency = 0 := by
  exact exists_pos_dependency_of_isPairwiseObtuse_fin_four
    (orientedFour atom)
    (orientedFour_pairing_neg_of_unit_totalGap_posDef atom hunit hgap)

/-! ## 5. Spanning and the un-oriented selector -/

/-- Four pairwise-obtuse vectors in rank three span every ambient vector. -/
theorem exists_atomBlend_eq_of_isPairwiseObtuse_fin_four
    (atom : Fin 4 → (Fin 3 → ℝ)) (hobtuse : IsPairwiseObtuse atom)
    (outside : Fin 3 → ℝ) :
    ∃ coefficient : Fin 4 → ℝ, atomBlend atom coefficient = outside := by
  let base : Fin 3 → (Fin 3 → ℝ) := ![atom 0, atom 1, atom 2]
  have hbaseObtuse : IsPairwiseObtuse base := by
    intro first second hne
    fin_cases first <;> fin_cases second <;> simp_all [base] <;>
      first | exact hobtuse 0 1 (by decide)
            | exact hobtuse 0 2 (by decide)
            | exact hobtuse 1 0 (by decide)
            | exact hobtuse 1 2 (by decide)
            | exact hobtuse 2 0 (by decide)
            | exact hobtuse 2 1 (by decide)
  have hbaseTest : ∀ index, base index ⬝ᵥ atom 3 < 0 := by
    intro index
    fin_cases index
    · exact hobtuse 0 3 (by decide)
    · exact hobtuse 1 3 (by decide)
    · exact hobtuse 2 3 (by decide)
  have hbaseIndependent : LinearIndependent ℝ base :=
    linearIndependent_of_isPairwiseObtuse_of_testVector hbaseObtuse hbaseTest
  have hspanTop : Submodule.span ℝ (Set.range base) = ⊤ :=
    hbaseIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have houtsideMem : outside ∈ Submodule.span ℝ (Set.range base) := by
    rw [hspanTop]
    exact Submodule.mem_top
  obtain ⟨baseCoefficient, hbaseCoefficient⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp houtsideMem
  let coefficient : Fin 4 → ℝ :=
    ![baseCoefficient 0, baseCoefficient 1, baseCoefficient 2, 0]
  refine ⟨coefficient, ?_⟩
  funext coord
  have hcoord := congrFun hbaseCoefficient coord
  simp only [Fin.sum_univ_three, base, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
  simpa only [atomBlend_apply, Fin.sum_univ_four, coefficient,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, zero_mul, add_zero] using hcoord

/-- **THE UNORIENTED HEAVY-OUTSIDE SELECTOR.**  Four unit vectors whose total
gap is positive force one positive scalar exchange against every outside
direction of energy greater than one half. -/
theorem exists_heavyOutside_scalar_pos_of_unit_totalGap_posDef
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    {outside : Fin 3 → ℝ} (houtside : 1 / 2 < outside ⬝ᵥ outside) :
    ∃ first second : Fin 4, first ≠ second
      ∧ 0 < (atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
            - atom first ⬝ᵥ atom second) := by
  have htriangle := fourUnit_triangle_pairing_products_neg atom hunit hgap
  have hpairNeg := orientedFour_pairing_neg atom htriangle
  obtain ⟨dependency, hdependencyPos, hdependency⟩ :=
    exists_pos_dependency_of_isPairwiseObtuse_fin_four
      (orientedFour atom) hpairNeg
  have hspan := exists_atomBlend_eq_of_isPairwiseObtuse_fin_four
    (orientedFour atom) hpairNeg outside
  obtain ⟨first, second, hdistinct, hpositive⟩ :=
    exists_heavyOutside_scalar_pos_of_oriented_four
      (orientedFour atom) dependency hdependencyPos hdependency hpairNeg
      hspan houtside
  have hscaleNe : orientedFourScale atom first * orientedFourScale atom second ≠ 0 :=
    mul_ne_zero (orientedFourScale_ne_zero atom htriangle first)
      (orientedFourScale_ne_zero atom htriangle second)
  have hscaleSqPos :
      0 < (orientedFourScale atom first * orientedFourScale atom second) ^ 2 :=
    sq_pos_of_ne_zero hscaleNe
  have hidentity := orientedFour_exchangeScalar_eq atom outside first second
  refine ⟨first, second, hdistinct, ?_⟩
  nlinarith

/-- **THE FULL HEAVY-OUTSIDE EXCHANGE SELECTOR.**  Once the outside vector has
energy above one, some pair of the four unit block vectors makes the exact
exchange determinant scalar positive. -/
theorem exists_heavyOutside_exchangeScalar_pos_of_unit_totalGap_posDef
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    {outside : Fin 3 → ℝ} (houtside : 1 < outside ⬝ᵥ outside) :
    ∃ first second : Fin 4, first ≠ second
      ∧ 0 < (atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
            - (1 + outside ⬝ᵥ outside) * (atom first ⬝ᵥ atom second)) := by
  let energy : ℝ := outside ⬝ᵥ outside
  have henergyNonneg : 0 ≤ energy := by
    exact dotProduct_self_nonneg_fintype outside
  let scale : ℝ := Real.sqrt (1 + energy)
  have hscalePos : 0 < scale := Real.sqrt_pos.2 (by nlinarith)
  have hscaleNe : scale ≠ 0 := ne_of_gt hscalePos
  have hscaleSq : scale ^ 2 = 1 + energy := by
    exact Real.sq_sqrt (by nlinarith)
  let normalized : Fin 3 → ℝ := scale⁻¹ • outside
  have hnormalizedEnergy : normalized ⬝ᵥ normalized = energy / (1 + energy) := by
    simp only [normalized, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [hscaleNe]
    nlinarith [hscaleSq]
  have hnormalizedHeavy : 1 / 2 < normalized ⬝ᵥ normalized := by
    rw [hnormalizedEnergy]
    apply (div_lt_div_iff₀ (by nlinarith : 0 < (2 : ℝ)) (by nlinarith : 0 < 1 + energy)).mpr
    change 1 * (1 + energy) < energy * 2
    nlinarith
  obtain ⟨first, second, hdistinct, hpositive⟩ :=
    exists_heavyOutside_scalar_pos_of_unit_totalGap_posDef
      atom hunit hgap hnormalizedHeavy
  have hscaleSqPos : 0 < scale ^ 2 := sq_pos_of_ne_zero hscaleNe
  have hscaled := mul_pos hscaleSqPos hpositive
  have hidentity :
      scale ^ 2 * ((atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ normalized) * (atom second ⬝ᵥ normalized)
            - atom first ⬝ᵥ atom second))
        = (atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
            - (1 + energy) * (atom first ⬝ᵥ atom second)) := by
    simp only [normalized, dotProduct_smul, smul_eq_mul]
    field_simp [hscaleNe]
    rw [hscaleSq]
    ring
  refine ⟨first, second, hdistinct, ?_⟩
  change 0 < (atom first ⬝ᵥ atom second)
      * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
        - (1 + energy) * (atom first ⬝ᵥ atom second))
  rw [← hidentity]
  exact hscaled

/-- **A HEAVY OUTSIDE VECTOR FORCES A STRICT EXCHANGE.**  This is the matrix
form of the selector: one of the six matrices

`I + yy^T - u_i u_i^T - u_j u_j^T`

is positive definite. -/
theorem exists_posDef_exchange_of_unit_totalGap_posDef_of_heavy
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    {outside : Fin 3 → ℝ} (houtside : 1 < outside ⬝ᵥ outside) :
    ∃ first second : Fin 4, first ≠ second
      ∧ ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix outside
        - atomMatrix (atom first) - atomMatrix (atom second)).PosDef := by
  obtain ⟨first, second, hdistinct, hscalar⟩ :=
    exists_heavyOutside_exchangeScalar_pos_of_unit_totalGap_posDef
      atom hunit hgap houtside
  have henergyNonneg : 0 ≤ outside ⬝ᵥ outside :=
    dotProduct_self_nonneg_fintype outside
  have hread : atom first ⬝ᵥ outside ≠ 0 := by
    intro hzero
    rw [hzero] at hscalar
    nlinarith [sq_nonneg (atom first ⬝ᵥ atom second)]
  refine ⟨first, second, hdistinct, ?_⟩
  exact (posDef_one_add_atomMatrix_sub_two_unit_iff_scalar_pos
    outside (atom first) (atom second) (hunit first) (hunit second) hread).mpr hscalar

/-! ## 6. Pullback to an arbitrary positive four-block -/

/-- **THE FOUR-BLOCK STRICT-EXCHANGE JAW.**  Let a positive four-atom block
have all four atoms on its inverse unit shell.  Every outside atom strictly
past that shell replaces some two block atoms and leaves a positive-definite
gap.  This is the coordinate-free form consumed by the total-block seesaw. -/
theorem exists_posDef_exchange_of_fourBlock_inverseShell
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hshell : ∀ index, atom index ⬝ᵥ
      (((∑ other, atomMatrix (atom other))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ atom index) = 1)
    {outside : Fin 3 → ℝ}
    (houtside : 1 < outside ⬝ᵥ
      (((∑ index, atomMatrix (atom index))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ outside)) :
    ∃ first second : Fin 4, first ≠ second
      ∧ (((∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ))
        + atomMatrix outside - atomMatrix (atom first)
        - atomMatrix (atom second)).PosDef := by
  let form : Matrix (Fin 3) (Fin 3) ℝ :=
    (∑ index, atomMatrix (atom index)) - 1
  obtain ⟨whitener, hwhitenerUnit, hwhiten⟩ := exists_congruence_to_one hgap
  have hwhitenForm : whitenerᵀ * form * whitener = 1 := by
    simpa only [form] using hwhiten
  have hwhitenerInv : whitener * whitenerᵀ = form⁻¹ :=
    mul_transpose_eq_inv_of_congruence_to_one hwhitenerUnit hwhitenForm
  let normalized : Fin 4 → (Fin 3 → ℝ) := fun index => whitenerᵀ *ᵥ atom index
  let normalizedOutside : Fin 3 → ℝ := whitenerᵀ *ᵥ outside
  have hnormalizedUnit : ∀ index,
      normalized index ⬝ᵥ normalized index = 1 := by
    intro index
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ atom index) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using hshell index
  have hsumConj :
      (∑ index, atomMatrix (normalized index))
        = whitenerᵀ * (∑ index, atomMatrix (atom index)) * whitener := by
    have hconj := sum_atomMatrix_conj atom whitener (Finset.univ : Finset (Fin 4))
    simpa only [Finset.sum_filter, Finset.mem_univ, ite_true, normalized] using hconj
  have hnormalizedGapShape :
      (∑ index, atomMatrix (normalized index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = whitenerᵀ * whitener := by
    rw [hsumConj]
    have hsumShape : (∑ index, atomMatrix (atom index)) = form + 1 := by
      simp only [form]
      abel
    rw [hsumShape, Matrix.mul_add, Matrix.add_mul, hwhitenForm]
    simp only [Matrix.mul_one]
    abel
  have hnormalizedGap :
      ((∑ index, atomMatrix (normalized index))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    rw [hnormalizedGapShape]
    have hcongr := (posDef_congr_right
      (X := (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (P := whitener) Matrix.transpose_one hwhitenerUnit).mp Matrix.PosDef.one
    simpa only [Matrix.mul_one] using hcongr
  have hnormalizedOutsideHeavy :
      1 < normalizedOutside ⬝ᵥ normalizedOutside := by
    rw [← leverageOf_eq_dotProduct]
    change 1 < leverageOf (whitenerᵀ *ᵥ outside)
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using houtside
  obtain ⟨first, second, hdistinct, hstrict⟩ :=
    exists_posDef_exchange_of_unit_totalGap_posDef_of_heavy
      normalized hnormalizedUnit hnormalizedGap hnormalizedOutsideHeavy
  let exchange : Matrix (Fin 3) (Fin 3) ℝ :=
    form + atomMatrix outside - atomMatrix (atom first) - atomMatrix (atom second)
  have hformSymm : formᵀ = form := by
    simpa only [form] using PosDef.transpose_eq hgap
  have hexchangeSymm : exchangeᵀ = exchange := by
    simp only [exchange, Matrix.transpose_sub, Matrix.transpose_add,
      hformSymm, transpose_atomMatrix]
  have hcongrShape : whitenerᵀ * exchange * whitener
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix normalizedOutside
          - atomMatrix (normalized first) - atomMatrix (normalized second) := by
    simp only [exchange, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
      Matrix.add_mul, transpose_mul_atomMatrix_mul, normalized, normalizedOutside]
    rw [hwhitenForm]
  have hexchange : exchange.PosDef :=
    (posDef_congr_right hexchangeSymm hwhitenerUnit).mpr (hcongrShape ▸ hstrict)
  exact ⟨first, second, hdistinct, hexchange⟩

/-! ## 7. The tie wrapper kills the strict seesaw -/

/-- At a tie, every outside atom of a tight positive four-block lies at or
below the block's inverse unit shell.  An atom above the shell would produce a
strict exchange triple by `exists_posDef_exchange_of_fourBlock_inverseShell`. -/
theorem fourBlock_outside_invReading_le_one_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outside : Fin 6} (houtside : outside ∉ F) :
    D.atom outside ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outside) ≤ 1 := by
  classical
  by_contra hnotLe
  have houtsideHeavy :
      1 < D.atom outside ⬝ᵥ ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outside) :=
    lt_of_not_ge hnotLe
  let pick : Fin 4 → Fin 6 := subsetPick F hcard
  let atom : Fin 4 → (Fin 3 → ℝ) := fun index => D.atom (pick index)
  have hpickInj : Function.Injective pick := subsetPick_injective F hcard
  have hpickMem : ∀ index, pick index ∈ F := subsetPick_mem F hcard
  have himage : Finset.image pick Finset.univ = F := by
    ext label
    constructor
    · intro hmem
      obtain ⟨index, _hindex, rfl⟩ := Finset.mem_image.mp hmem
      exact hpickMem index
    · intro hmem
      obtain ⟨index, hindex⟩ := subsetPick_surjOn F hcard hmem
      exact Finset.mem_image.mpr ⟨index, Finset.mem_univ index, hindex⟩
  have hsumAtom : (∑ index, atomMatrix (atom index)) = subsetSum D F := by
    rw [← himage, subsetSum]
    rw [Finset.sum_image fun first _ second _ heq => hpickInj heq]
  have hdetUnit : IsUnit (subsetSum D F - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hgap.det_pos)
  have heraseZero := fourBlock_erase_gapDet_eq_zero_of_isTie D htie F hcard hall
  have hshell : ∀ index, atom index ⬝ᵥ
      (((∑ other, atomMatrix (atom other)) - 1)⁻¹ *ᵥ atom index) = 1 := by
    intro index
    rw [hsumAtom]
    exact fourBlock_member_invReading_eq_one
      D F hdetUnit heraseZero (hpickMem index)
  have houtsideRaw : 1 < D.atom outside ⬝ᵥ
      (((∑ index, atomMatrix (atom index)) - 1)⁻¹ *ᵥ D.atom outside) := by
    rw [hsumAtom]
    exact houtsideHeavy
  obtain ⟨first, second, hdistinct, hstrict⟩ :=
    exists_posDef_exchange_of_fourBlock_inverseShell
      atom (hsumAtom ▸ hgap) hshell houtsideRaw
  rw [hsumAtom] at hstrict
  let left : Fin 6 := pick first
  let right : Fin 6 := pick second
  have hleftMem : left ∈ F := hpickMem first
  have hrightMem : right ∈ F := hpickMem second
  have hleftRight : left ≠ right := fun heq => hdistinct (hpickInj heq)
  have hrightErase : right ∈ F.erase left :=
    Finset.mem_erase.mpr ⟨Ne.symm hleftRight, hrightMem⟩
  let rest : Finset (Fin 6) := (F.erase left).erase right
  have hrestCard : rest.card = 2 := by
    simp only [rest]
    rw [Finset.card_erase_of_mem hrightErase,
      Finset.card_erase_of_mem hleftMem, hcard]
  have houtsideRest : outside ∉ rest := by
    intro hmem
    exact houtside (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
  let selected : Finset (Fin 6) := insert outside rest
  have hselectedCard : selected.card = 3 := by
    simp only [selected]
    rw [Finset.card_insert_of_notMem houtsideRest, hrestCard]
  have hrestSum : subsetSum D rest
      = subsetSum D F - atomMatrix (D.atom left) - atomMatrix (D.atom right) := by
    simp only [rest]
    rw [subsetSum_erase D hrightErase, subsetSum_erase D hleftMem]
  have hselectedSum : subsetSum D selected
      = atomMatrix (D.atom outside) + subsetSum D rest := by
    simp only [selected, subsetSum]
    rw [Finset.sum_insert houtsideRest]
  have hselectedGap : subsetSum D selected - 1
      = (subsetSum D F - 1) + atomMatrix (D.atom outside)
          - atomMatrix (D.atom left) - atomMatrix (D.atom right) := by
    rw [hselectedSum, hrestSum]
    abel
  have hstrictSelected : (subsetSum D selected - 1).PosDef := by
    rw [hselectedGap]
    simpa only [atom, left, right] using hstrict
  exact htie.2 selected hselectedCard hstrictSelected

/-- **THE STRICT SEESAW BRANCH IS EMPTY.**  The two atoms outside a tight
positive four-block at a tie both have inverse reading exactly one. -/
theorem two_compl_fourBlock_invReading_eq_one_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    D.atom outsideFirst ⬝ᵥ
          ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideFirst) = 1
      ∧ D.atom outsideSecond ⬝ᵥ
          ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideSecond) = 1 := by
  have hfirstCompl : outsideFirst ∈ Fᶜ := by
    rw [houtside]
    simp
  have hsecondCompl : outsideSecond ∈ Fᶜ := by
    rw [houtside]
    simp
  have hfirstOutside : outsideFirst ∉ F := Finset.mem_compl.mp hfirstCompl
  have hsecondOutside : outsideSecond ∉ F := Finset.mem_compl.mp hsecondCompl
  have hfirstLe := fourBlock_outside_invReading_le_one_of_isTie
    D htie F hcard hgap hall hfirstOutside
  have hsecondLe := fourBlock_outside_invReading_le_one_of_isTie
    D htie F hcard hgap hall hsecondOutside
  have hstrictIff := two_compl_fourBlock_invReading_lt_one_iff_one_lt_of_isTie
    D htie F hcard hgap hall houtside hdistinct
  have hfirstGe : 1 ≤ D.atom outsideFirst ⬝ᵥ
      ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideFirst) := by
    by_contra hnot
    have hfirstLt := lt_of_not_ge hnot
    have hsecondGt := hstrictIff.mp hfirstLt
    linarith
  have hfirstEq := le_antisymm hfirstLe hfirstGe
  have hsecondEq : D.atom outsideSecond ⬝ᵥ
      ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outsideSecond) = 1 := by
    have hbalance := two_compl_fourBlock_invReading_balance
      D F hcard (isUnit_iff_ne_zero.mpr (ne_of_gt hgap.det_pos))
        (fourBlock_erase_gapDet_eq_zero_of_isTie D htie F hcard hall)
        houtside hdistinct
    rw [hfirstEq, sub_self, mul_zero, zero_add] at hbalance
    have hweightPos := D.weight_pos outsideSecond
    nlinarith
  exact ⟨hfirstEq, hsecondEq⟩

end Gtz
