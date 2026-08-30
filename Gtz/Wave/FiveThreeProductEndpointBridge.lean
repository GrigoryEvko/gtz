/-
# The product multiplier lies between the two actual five-three endpoints

The four explicit endpoint vectors make the canonical product point visible.
Its moving table is the independent coupling of the two class-member weight
splits.  In each of the four endpoint chambers it is an explicit convex
combination of the actual lower and upper vertices.

Therefore the smaller actual physical-null cost is bounded by one completely
explicit product-multiplier quadratic form.  This is the finite five-three
side of the bridge to the spike product-cost certificate.
-/
import Gtz.Wave.FiveThreeExplicitEndpointWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable section

/-- The strictly positive independent coupling of the two moving class
splits, together with the four forced fixed coefficients. -/
noncomputable def fiveThreeRawProductMultiplier
    (t0 t1 t2 t3 t4 : ℝ) : Fin 8 → ℝ :=
  let scale := fiveThreeRawEndpointScale t0 (t1+t2) (t3+t4)
  ![scale*t2*t4,
    scale*t2*t3,
    scale*t1*t4,
    scale*t1*t3,
    t4*(t1+t2)/(5*(t0+t1+t2)),
    t3*(t1+t2)/(5*(t0+t1+t2)),
    t2*(t3+t4)/(5*(t0+t3+t4)),
    t1*(t3+t4)/(5*(t0+t3+t4))]

theorem fiveThreeRawProductMultiplier_pos
    {t0 t1 t2 t3 t4 : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4) :
    ∀ active : Fin 8, 0 < fiveThreeRawProductMultiplier t0 t1 t2 t3 t4 active := by
  have hscale := fiveThreeRawEndpointScale_pos ht0 (add_pos ht1 ht2)
    (add_pos ht3 ht4)
  intro active
  fin_cases active
  · simp [fiveThreeRawProductMultiplier]
    positivity
  · simp [fiveThreeRawProductMultiplier]
    positivity
  · simp [fiveThreeRawProductMultiplier]
    positivity
  · simp [fiveThreeRawProductMultiplier]
    positivity
  · simp [fiveThreeRawProductMultiplier]
    positivity
  · simp [fiveThreeRawProductMultiplier]
    positivity
  · simp [fiveThreeRawProductMultiplier]
    positivity
  · simp [fiveThreeRawProductMultiplier]
    positivity

/-- Product point between endpoint `013=0` and endpoint `014=0`. -/
theorem fiveThreeRawProduct_eq_zero0_zero1_convex
    {t0 t1 t2 t3 t4 : ℝ} (ht34 : t3+t4 ≠ 0) :
    fiveThreeRawProductMultiplier t0 t1 t2 t3 t4
      = fun active =>
          (1-t4/(t3+t4))*fiveThreeRawEndpointZero0 t0 t1 t2 t3 t4 active
            +(t4/(t3+t4))*fiveThreeRawEndpointZero1 t0 t1 t2 t3 t4 active := by
  funext active
  fin_cases active <;>
    simp [fiveThreeRawProductMultiplier, fiveThreeRawEndpointZero0,
      fiveThreeRawEndpointZero1]
  all_goals field_simp [ht34] <;> ring

/-- Product point between endpoint `013=0` and endpoint `023=0`. -/
theorem fiveThreeRawProduct_eq_zero0_zero2_convex
    {t0 t1 t2 t3 t4 : ℝ} (ht12 : t1+t2 ≠ 0) :
    fiveThreeRawProductMultiplier t0 t1 t2 t3 t4
      = fun active =>
          (1-t2/(t1+t2))*fiveThreeRawEndpointZero0 t0 t1 t2 t3 t4 active
            +(t2/(t1+t2))*fiveThreeRawEndpointZero2 t0 t1 t2 t3 t4 active := by
  funext active
  fin_cases active <;>
    simp [fiveThreeRawProductMultiplier, fiveThreeRawEndpointZero0,
      fiveThreeRawEndpointZero2]
  all_goals field_simp [ht12] <;> ring

/-- Product point between endpoint `024=0` and endpoint `014=0`. -/
theorem fiveThreeRawProduct_eq_zero3_zero1_convex
    {t0 t1 t2 t3 t4 : ℝ} (ht12 : t1+t2 ≠ 0) :
    fiveThreeRawProductMultiplier t0 t1 t2 t3 t4
      = fun active =>
          (1-t1/(t1+t2))*fiveThreeRawEndpointZero3 t0 t1 t2 t3 t4 active
            +(t1/(t1+t2))*fiveThreeRawEndpointZero1 t0 t1 t2 t3 t4 active := by
  funext active
  fin_cases active <;>
    simp [fiveThreeRawProductMultiplier, fiveThreeRawEndpointZero3,
      fiveThreeRawEndpointZero1]
  all_goals field_simp [ht12] <;> ring

/-- Product point between endpoint `024=0` and endpoint `023=0`. -/
theorem fiveThreeRawProduct_eq_zero3_zero2_convex
    {t0 t1 t2 t3 t4 : ℝ} (ht34 : t3+t4 ≠ 0) :
    fiveThreeRawProductMultiplier t0 t1 t2 t3 t4
      = fun active =>
          (1-t3/(t3+t4))*fiveThreeRawEndpointZero3 t0 t1 t2 t3 t4 active
            +(t3/(t3+t4))*fiveThreeRawEndpointZero2 t0 t1 t2 t3 t4 active := by
  funext active
  fin_cases active <;>
    simp [fiveThreeRawProductMultiplier, fiveThreeRawEndpointZero3,
      fiveThreeRawEndpointZero2]
  all_goals field_simp [ht34] <;> ring

/-- A convex combination lies above the smaller endpoint. -/
theorem min_le_convexCombination
    {lower upper ratio : ℝ} (hratioZero : 0 ≤ ratio) (hratioOne : ratio ≤ 1) :
    min lower upper ≤ (1-ratio)*lower+ratio*upper := by
  rcases le_total lower upper with hle | hle
  · rw [min_eq_left hle]
    nlinarith [mul_nonneg hratioZero (sub_nonneg.mpr hle)]
  · rw [min_eq_right hle]
    nlinarith [mul_nonneg (sub_nonneg.mpr hratioOne) (sub_nonneg.mpr hle)]

/-- Quadratic evaluation is affine in the multiplier. -/
theorem rawAssemblyForm_convex
    {rows : Fin 8 → Fin 5 → ℝ} {lower upper : Fin 8 → ℝ}
    (ratio : ℝ) (z : Fin 5 → ℝ) :
    z ⬝ᵥ (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        (fun active => (1-ratio)*lower active+ratio*upper active) rows *ᵥ z)
      = (1-ratio)*(z ⬝ᵥ (chartMultiplierAssembly
          (Finset.univ : Finset (Fin 8)) lower rows *ᵥ z))
        +ratio*(z ⬝ᵥ (chartMultiplierAssembly
          (Finset.univ : Finset (Fin 8)) upper rows *ᵥ z)) := by
  rw [dotProduct_mulVec_chartMultiplierAssembly,
    dotProduct_mulVec_chartMultiplierAssembly,
    dotProduct_mulVec_chartMultiplierAssembly]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro active _
  ring

namespace FiveThreeOrientedCheckerboardData

/-- Quadratic evaluation of an arbitrary raw multiplier on the datum. -/
noncomputable def rawMultiplierForm {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) (rawMultiplier : Fin 8 → ℝ) : ℝ :=
  let z := scaledAtomRows design *ᵥ inserted
  5*(z ⬝ᵥ (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
    rawMultiplier data.rawRow *ᵥ z))

/-- The explicit raw product quadratic form attached to the datum. -/
noncomputable def rawProductForm {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) : ℝ :=
  data.rawMultiplierForm inserted
    (fiveThreeRawProductMultiplier
      (design.weight (data.relabel 0))
      (design.weight (data.relabel 1))
      (design.weight (data.relabel 2))
      (design.weight (data.relabel 3))
      (design.weight (data.relabel 4)))

/-- **THE BETTER ACTUAL ENDPOINT COST IS AT MOST THE PRODUCT COST.** -/
theorem min_endpointPhysicalCost_le_rawProductForm
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) :
    min
      (fiveThreePhysicalCost design data.relabel
        data.lowerMultiplier data.tightRow inserted)
      (fiveThreePhysicalCost design data.relabel
        data.upperMultiplier data.tightRow inserted)
      ≤ data.rawProductForm inserted := by
  let t0 := design.weight (data.relabel 0)
  let t1 := design.weight (data.relabel 1)
  let t2 := design.weight (data.relabel 2)
  let t3 := design.weight (data.relabel 3)
  let t4 := design.weight (data.relabel 4)
  let z := scaledAtomRows design *ᵥ inserted
  have ht0 : 0 < t0 := design.weight_pos (data.relabel 0)
  have ht1 : 0 < t1 := design.weight_pos (data.relabel 1)
  have ht2 : 0 < t2 := design.weight_pos (data.relabel 2)
  have ht3 : 0 < t3 := design.weight_pos (data.relabel 3)
  have ht4 : 0 < t4 := design.weight_pos (data.relabel 4)
  have hlower := data.physicalCost_eq_five_mul_rawAssemblyForm
    data.lowerMultiplier data.stationary_lowerMultiplier inserted
  have hupper := data.physicalCost_eq_five_mul_rawAssemblyForm
    data.upperMultiplier data.stationary_upperMultiplier inserted
  have hrawLower :
      (data.rawStationaryOf data.lowerMultiplier
        data.stationary_lowerMultiplier).rawMultiplier
        = data.lowerRawStationary.rawMultiplier := by rfl
  have hrawUpper :
      (data.rawStationaryOf data.upperMultiplier
        data.stationary_upperMultiplier).rawMultiplier
        = data.upperRawStationary.rawMultiplier := by rfl
  rw [hrawLower] at hlower
  rw [hrawUpper] at hupper
  have hlowerForm :
      fiveThreePhysicalCost design data.relabel data.lowerMultiplier
          data.tightRow inserted
        = data.rawMultiplierForm inserted
            data.lowerRawStationary.rawMultiplier := by
    simpa only [rawMultiplierForm] using hlower
  have hupperForm :
      fiveThreePhysicalCost design data.relabel data.upperMultiplier
          data.tightRow inserted
        = data.rawMultiplierForm inserted
            data.upperRawStationary.rawMultiplier := by
    simpa only [rawMultiplierForm] using hupper
  rcases data.lowerRawStationary_eq_explicit with hlow0 | hlow3 <;>
    rcases data.upperRawStationary_eq_explicit with hup1 | hup2
  · have hproduct := fiveThreeRawProduct_eq_zero0_zero1_convex
      (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4)
      (add_pos ht3 ht4).ne'
    have hform := rawAssemblyForm_convex (t4/(t3+t4)) z
      (rows := data.rawRow)
      (lower := fiveThreeRawEndpointZero0 t0 t1 t2 t3 t4)
      (upper := fiveThreeRawEndpointZero1 t0 t1 t2 t3 t4)
    rw [← hproduct] at hform
    have hproductForm : data.rawProductForm inserted
        = (1-t4/(t3+t4))*data.rawMultiplierForm inserted
            (fiveThreeRawEndpointZero0 t0 t1 t2 t3 t4)
          +(t4/(t3+t4))*data.rawMultiplierForm inserted
            (fiveThreeRawEndpointZero1 t0 t1 t2 t3 t4) := by
      dsimp only [rawProductForm, rawMultiplierForm]
      rw [hform]
      ring
    have hratioZero : 0 ≤ t4/(t3+t4) := (div_pos ht4 (add_pos ht3 ht4)).le
    have hratioOne : t4/(t3+t4) ≤ 1 := (div_le_one (add_pos ht3 ht4)).2 (by linarith)
    rw [hlowerForm, hupperForm, hlow0, hup1, hproductForm]
    exact min_le_convexCombination hratioZero hratioOne
  · have hproduct := fiveThreeRawProduct_eq_zero0_zero2_convex
      (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4)
      (add_pos ht1 ht2).ne'
    have hform := rawAssemblyForm_convex (t2/(t1+t2)) z
      (rows := data.rawRow)
      (lower := fiveThreeRawEndpointZero0 t0 t1 t2 t3 t4)
      (upper := fiveThreeRawEndpointZero2 t0 t1 t2 t3 t4)
    rw [← hproduct] at hform
    have hproductForm : data.rawProductForm inserted
        = (1-t2/(t1+t2))*data.rawMultiplierForm inserted
            (fiveThreeRawEndpointZero0 t0 t1 t2 t3 t4)
          +(t2/(t1+t2))*data.rawMultiplierForm inserted
            (fiveThreeRawEndpointZero2 t0 t1 t2 t3 t4) := by
      dsimp only [rawProductForm, rawMultiplierForm]
      rw [hform]
      ring
    have hratioZero : 0 ≤ t2/(t1+t2) := (div_pos ht2 (add_pos ht1 ht2)).le
    have hratioOne : t2/(t1+t2) ≤ 1 := (div_le_one (add_pos ht1 ht2)).2 (by linarith)
    rw [hlowerForm, hupperForm, hlow0, hup2, hproductForm]
    exact min_le_convexCombination hratioZero hratioOne
  · have hproduct := fiveThreeRawProduct_eq_zero3_zero1_convex
      (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4)
      (add_pos ht1 ht2).ne'
    have hform := rawAssemblyForm_convex (t1/(t1+t2)) z
      (rows := data.rawRow)
      (lower := fiveThreeRawEndpointZero3 t0 t1 t2 t3 t4)
      (upper := fiveThreeRawEndpointZero1 t0 t1 t2 t3 t4)
    rw [← hproduct] at hform
    have hproductForm : data.rawProductForm inserted
        = (1-t1/(t1+t2))*data.rawMultiplierForm inserted
            (fiveThreeRawEndpointZero3 t0 t1 t2 t3 t4)
          +(t1/(t1+t2))*data.rawMultiplierForm inserted
            (fiveThreeRawEndpointZero1 t0 t1 t2 t3 t4) := by
      dsimp only [rawProductForm, rawMultiplierForm]
      rw [hform]
      ring
    have hratioZero : 0 ≤ t1/(t1+t2) := (div_pos ht1 (add_pos ht1 ht2)).le
    have hratioOne : t1/(t1+t2) ≤ 1 := (div_le_one (add_pos ht1 ht2)).2 (by linarith)
    rw [hlowerForm, hupperForm, hlow3, hup1, hproductForm]
    exact min_le_convexCombination hratioZero hratioOne
  · have hproduct := fiveThreeRawProduct_eq_zero3_zero2_convex
      (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4)
      (add_pos ht3 ht4).ne'
    have hform := rawAssemblyForm_convex (t3/(t3+t4)) z
      (rows := data.rawRow)
      (lower := fiveThreeRawEndpointZero3 t0 t1 t2 t3 t4)
      (upper := fiveThreeRawEndpointZero2 t0 t1 t2 t3 t4)
    rw [← hproduct] at hform
    have hproductForm : data.rawProductForm inserted
        = (1-t3/(t3+t4))*data.rawMultiplierForm inserted
            (fiveThreeRawEndpointZero3 t0 t1 t2 t3 t4)
          +(t3/(t3+t4))*data.rawMultiplierForm inserted
            (fiveThreeRawEndpointZero2 t0 t1 t2 t3 t4) := by
      dsimp only [rawProductForm, rawMultiplierForm]
      rw [hform]
      ring
    have hratioZero : 0 ≤ t3/(t3+t4) := (div_pos ht3 (add_pos ht3 ht4)).le
    have hratioOne : t3/(t3+t4) ≤ 1 := (div_le_one (add_pos ht3 ht4)).2 (by linarith)
    rw [hlowerForm, hupperForm, hlow3, hup2, hproductForm]
    exact min_le_convexCombination hratioZero hratioOne

end FiveThreeOrientedCheckerboardData

end

end Gtz
