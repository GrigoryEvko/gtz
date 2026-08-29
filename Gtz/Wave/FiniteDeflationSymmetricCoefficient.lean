/-
# Positivity of the symmetric endpoint radical coefficient

The remaining sign input for safe radical elimination is a degree `(4,2,2)`
polynomial.  Its 45 exact Bernstein coefficients are all at least `2595`.
-/
import Gtz.Wave.FiniteDeflationSymmetricSemantic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gtz

def finiteCollarFinThree {α : Type} (a0 a1 a2 : α) : Fin 3 -> α :=
  Fin.cases a0 (Fin.cases a1 (fun _ => a2))

def finiteCollarFinFive {α : Type} (a0 a1 a2 a3 a4 : α) : Fin 5 -> α :=
  Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3 (fun _ => a4))))

@[simp] theorem finiteCollarFinThree_apply_0 {α : Type} (a0 a1 a2 : α) {h : 0 < 3} :
    finiteCollarFinThree a0 a1 a2 ⟨0, h⟩ = a0 := by rfl

@[simp] theorem finiteCollarFinThree_numeral_0 {α : Type} (a0 a1 a2 : α) :
    finiteCollarFinThree a0 a1 a2 0 = a0 := by rfl

@[simp] theorem finiteCollarFinThree_apply_1 {α : Type} (a0 a1 a2 : α) {h : 1 < 3} :
    finiteCollarFinThree a0 a1 a2 ⟨1, h⟩ = a1 := by rfl

@[simp] theorem finiteCollarFinThree_numeral_1 {α : Type} (a0 a1 a2 : α) :
    finiteCollarFinThree a0 a1 a2 1 = a1 := by rfl

@[simp] theorem finiteCollarFinThree_apply_2 {α : Type} (a0 a1 a2 : α) {h : 2 < 3} :
    finiteCollarFinThree a0 a1 a2 ⟨2, h⟩ = a2 := by rfl

@[simp] theorem finiteCollarFinThree_numeral_2 {α : Type} (a0 a1 a2 : α) :
    finiteCollarFinThree a0 a1 a2 2 = a2 := by rfl

@[simp] theorem finiteCollarFinFive_apply_0 {α : Type} (a0 a1 a2 a3 a4 : α) {h : 0 < 5} :
    finiteCollarFinFive a0 a1 a2 a3 a4 ⟨0, h⟩ = a0 := by rfl

@[simp] theorem finiteCollarFinFive_numeral_0 {α : Type} (a0 a1 a2 a3 a4 : α) :
    finiteCollarFinFive a0 a1 a2 a3 a4 0 = a0 := by rfl

@[simp] theorem finiteCollarFinFive_apply_1 {α : Type} (a0 a1 a2 a3 a4 : α) {h : 1 < 5} :
    finiteCollarFinFive a0 a1 a2 a3 a4 ⟨1, h⟩ = a1 := by rfl

@[simp] theorem finiteCollarFinFive_numeral_1 {α : Type} (a0 a1 a2 a3 a4 : α) :
    finiteCollarFinFive a0 a1 a2 a3 a4 1 = a1 := by rfl

@[simp] theorem finiteCollarFinFive_apply_2 {α : Type} (a0 a1 a2 a3 a4 : α) {h : 2 < 5} :
    finiteCollarFinFive a0 a1 a2 a3 a4 ⟨2, h⟩ = a2 := by rfl

@[simp] theorem finiteCollarFinFive_numeral_2 {α : Type} (a0 a1 a2 a3 a4 : α) :
    finiteCollarFinFive a0 a1 a2 a3 a4 2 = a2 := by rfl

@[simp] theorem finiteCollarFinFive_apply_3 {α : Type} (a0 a1 a2 a3 a4 : α) {h : 3 < 5} :
    finiteCollarFinFive a0 a1 a2 a3 a4 ⟨3, h⟩ = a3 := by rfl

@[simp] theorem finiteCollarFinFive_numeral_3 {α : Type} (a0 a1 a2 a3 a4 : α) :
    finiteCollarFinFive a0 a1 a2 a3 a4 3 = a3 := by rfl

@[simp] theorem finiteCollarFinFive_apply_4 {α : Type} (a0 a1 a2 a3 a4 : α) {h : 4 < 5} :
    finiteCollarFinFive a0 a1 a2 a3 a4 ⟨4, h⟩ = a4 := by rfl

@[simp] theorem finiteCollarFinFive_numeral_4 {α : Type} (a0 a1 a2 a3 a4 : α) :
    finiteCollarFinFive a0 a1 a2 a3 a4 4 = a4 := by rfl

theorem finiteCollar_sum_fin_three (f : Fin 3 -> ℝ) :
    (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem finiteCollar_sum_fin_five (f : Fin 5 -> ℝ) :
    (∑ i : Fin 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ, add_assoc]

def symmetricEndpointCoefficientBernsteinData :
    Fin 5 -> Fin 3 -> Fin 3 -> ℚ≥0 :=
  fun i j k => finiteCollarFinFive (finiteCollarFinThree (finiteCollarFinThree (6400) (6400) (6400)) (finiteCollarFinThree (6400) (6400) (6400)) (finiteCollarFinThree (6400) (6400) (6400))) (finiteCollarFinThree (finiteCollarFinThree (6000) (5600) (5200)) (finiteCollarFinThree (5980) (5560) (5140)) (finiteCollarFinThree (5960) (5520) (5080))) (finiteCollarFinThree (finiteCollarFinThree ((16600 / 3)) ((14600 / 3)) (4200)) (finiteCollarFinThree ((16490 / 3)) ((14390 / 3)) (4110)) (finiteCollarFinThree ((16378 / 3)) ((14182 / 3)) (4022))) (finiteCollarFinThree (finiteCollarFinThree (5000) (4200) (3400)) (finiteCollarFinThree ((19805 / 4)) (4110) ((13195 / 4))) (finiteCollarFinThree ((19603 / 4)) (4022) ((12805 / 4)))) (finiteCollarFinThree (finiteCollarFinThree (4400) (3600) (2800)) (finiteCollarFinThree (4345) (3500) (2695)) (finiteCollarFinThree (4287) ((6807 / 2)) (2595))) i j k

theorem symmetricEndpointCoefficientBernsteinData_ge
    (i : Fin 5) (j : Fin 3) (k : Fin 3) :
    (2595 : ℚ) <= symmetricEndpointCoefficientBernsteinData i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [symmetricEndpointCoefficientBernsteinData]

noncomputable def symmetricEndpointCoefficientBernsteinCoeff
    (i : Fin 5) (j : Fin 3) (k : Fin 3) : ℝ :=
  ((symmetricEndpointCoefficientBernsteinData i j k : ℚ) : ℝ)

theorem symmetricEndpointCoefficientBernsteinCoeff_ge
    (i : Fin 5) (j : Fin 3) (k : Fin 3) :
    (2595 : ℝ) <= symmetricEndpointCoefficientBernsteinCoeff i j k := by
  rw [symmetricEndpointCoefficientBernsteinCoeff]
  exact_mod_cast symmetricEndpointCoefficientBernsteinData_ge i j k

noncomputable def symmetricEndpointCoefficientBernsteinValue
    (x ratio e : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 3, ∑ k : Fin 3,
    symmetricEndpointCoefficientBernsteinCoeff i j k *
      ((bernsteinPolynomial ℝ 4 i.val).eval x *
        (bernsteinPolynomial ℝ 2 j.val).eval ratio *
        (bernsteinPolynomial ℝ 2 k.val).eval e)

theorem symmetricEndpointCoefficientBernsteinValue_ge
    {x ratio e : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1)
    (heZero : 0 <= e) (heOne : e <= 1) :
    (2595 : ℝ) <= symmetricEndpointCoefficientBernsteinValue x ratio e := by
  rw [symmetricEndpointCoefficientBernsteinValue]
  have hinner : ∀ i : Fin 5, ∀ j : Fin 3,
      (2595 : ℝ) <= ∑ k : Fin 3,
        symmetricEndpointCoefficientBernsteinCoeff i j k *
          (bernsteinPolynomial ℝ 2 k.val).eval e := by
    intro i j
    exact bernstein_coeff_floor_fin 2 _
      (fun k => symmetricEndpointCoefficientBernsteinCoeff_ge i j k)
      heZero heOne
  have hmiddle : ∀ i : Fin 5,
      (2595 : ℝ) <= ∑ j : Fin 3,
        (∑ k : Fin 3, symmetricEndpointCoefficientBernsteinCoeff i j k *
          (bernsteinPolynomial ℝ 2 k.val).eval e) *
          (bernsteinPolynomial ℝ 2 j.val).eval ratio := by
    intro i
    exact bernstein_coeff_floor_fin 2 _ (hinner i) hratioZero hratioOne
  have houter := bernstein_coeff_floor_fin 4 _ hmiddle hxZero hxOne
  calc
    (2595 : ℝ) <= ∑ i : Fin 5,
        (∑ j : Fin 3,
          (∑ k : Fin 3, symmetricEndpointCoefficientBernsteinCoeff i j k *
            (bernsteinPolynomial ℝ 2 k.val).eval e) *
            (bernsteinPolynomial ℝ 2 j.val).eval ratio) *
          (bernsteinPolynomial ℝ 4 i.val).eval x := houter
    _ = ∑ i : Fin 5, ∑ j : Fin 3, ∑ k : Fin 3,
        symmetricEndpointCoefficientBernsteinCoeff i j k *
          ((bernsteinPolynomial ℝ 4 i.val).eval x *
            (bernsteinPolynomial ℝ 2 j.val).eval ratio *
            (bernsteinPolynomial ℝ 2 k.val).eval e) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring

theorem symmetricEndpointCoefficientBernsteinValue_eq_polynomial
    (x ratio e : ℝ) :
    symmetricEndpointCoefficientBernsteinValue x ratio e =
      symmetricLargeEndpointCoefficientPolynomial x ratio e := by
  rw [symmetricEndpointCoefficientBernsteinValue,
    finiteCollar_sum_fin_five]
  simp_rw [finiteCollar_sum_fin_three]
  norm_num [
    symmetricEndpointCoefficientBernsteinCoeff,
    symmetricEndpointCoefficientBernsteinData,
    bernsteinPolynomial, Nat.choose,
    symmetricLargeEndpointCoefficientPolynomial]
  <;> ring

theorem symmetricLargeEndpointCoefficientPolynomial_pos
    {x ratio e : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1)
    (heZero : 0 <= e) (heOne : e <= 1) :
    0 < symmetricLargeEndpointCoefficientPolynomial x ratio e := by
  rw [← symmetricEndpointCoefficientBernsteinValue_eq_polynomial]
  linarith [symmetricEndpointCoefficientBernsteinValue_ge
    hxZero hxOne hratioZero hratioOne heZero heOne]

theorem symmetricLargeEndpointRadicand_pos
    {x ratio : ℝ}
    (hxZero : 0 <= x) (hxOne : x <= 1)
    (hratioZero : 0 <= ratio) (hratioOne : ratio <= 1) :
    0 < symmetricLargeEndpointRadicand x ratio := by
  have hdelta := symmetricLargeEndpointDelta_pos
    hxZero hxOne hratioZero hratioOne
  rw [symmetricLargeEndpointRadicand]
  exact div_pos (by nlinarith) hdelta

theorem symmetricLargeEndpointCoefficient_pos
    {x ratio e : ℝ}
    (hxZero : 0 < x) (hxOne : x <= 1)
    (hratioZero : 0 < ratio) (hratioOne : ratio <= 1)
    (heZero : 0 < e) (heOne : e < 1) :
    0 < symmetricLargeEndpointCoefficient x ratio e := by
  have hxNonneg : 0 <= x := hxZero.le
  have hratioNonneg : 0 <= ratio := hratioZero.le
  have heNonneg : 0 <= e := heZero.le
  have heLe : e <= 1 := heOne.le
  have hdelta := symmetricLargeEndpointDelta_pos
    hxNonneg hxOne hratioNonneg hratioOne
  have hweight := symmetricLargeEndpointWeightFactor_neg
    hxNonneg hxOne heNonneg heLe
  have hpoly := symmetricLargeEndpointCoefficientPolynomial_pos
    hxNonneg hxOne hratioNonneg hratioOne heNonneg heLe
  have hratioCompl : 0 <= 1-ratio := by linarith
  have hratioProductLe : ratio*x <= x := by
    nlinarith [mul_nonneg hratioCompl hxNonneg]
  have hratioFactor : ratio*x-20 < 0 := by nlinarith
  have heFactor : e-1 < 0 := by linarith
  have hnumOne : (-2:ℝ)*e < 0 := mul_neg_of_neg_of_pos (by norm_num) heZero
  have hnumTwo : 0 < (-2:ℝ)*e*(e-1) :=
    mul_pos_of_neg_of_neg hnumOne heFactor
  have hnumThree : (-2:ℝ)*e*(e-1)*(ratio*x-20) < 0 :=
    mul_neg_of_pos_of_neg hnumTwo hratioFactor
  have hnumerator :
      (-2:ℝ)*e*(e-1)*(ratio*x-20) *
        symmetricLargeEndpointCoefficientPolynomial x ratio e < 0 :=
    mul_neg_of_neg_of_pos hnumThree hpoly
  have hdenOne : 0 < (5:ℝ)*ratio*x := by positivity
  have hdenTwo : (5:ℝ)*ratio*x*(e*x-2) < 0 :=
    mul_neg_of_pos_of_neg hdenOne hweight
  have hdenominator :
      (5:ℝ)*ratio*x*(e*x-2)*symmetricLargeEndpointDelta x ratio < 0 :=
    mul_neg_of_neg_of_pos hdenTwo hdelta
  rw [symmetricLargeEndpointCoefficient]
  exact div_pos_of_neg_of_neg hnumerator hdenominator

/-- **The symmetric large endpoint is strictly separated.**  This is the
unsquared rho/cap residual consumed by the direction-chord reduction. -/
theorem symmetricLargeEndpointRadicalResidual_pos
    {x ratio e : ℝ}
    (hxZero : 0 < x) (hxOne : x <= 1)
    (hratioZero : 0 < ratio) (hratioOne : ratio <= 1)
    (heZero : 0 < e) (heOne : e < 1) :
    0 < symmetricLargeEndpointBase x ratio e +
      symmetricLargeEndpointCoefficient x ratio e *
        Real.sqrt (symmetricLargeEndpointRadicand x ratio) := by
  have hradicand := symmetricLargeEndpointRadicand_pos
    hxZero.le hxOne hratioZero.le hratioOne
  have hcoefficient := symmetricLargeEndpointCoefficient_pos
    hxZero hxOne hratioZero hratioOne heZero heOne
  have hsquared := symmetricLargeEndpointSquaredResidual_pos
    hxZero hxOne hratioZero hratioOne heZero heOne
  have hlt :
      symmetricLargeEndpointBase x ratio e ^ 2 <
        symmetricLargeEndpointCoefficient x ratio e ^ 2 *
          symmetricLargeEndpointRadicand x ratio := by
    rw [symmetricLargeEndpointSquaredResidual] at hsquared
    linarith
  exact base_add_mul_sqrt_pos_of_sq_lt hradicand.le hcoefficient hlt

end Gtz
