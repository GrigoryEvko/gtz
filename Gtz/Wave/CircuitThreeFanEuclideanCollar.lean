/-
# From Lorentz residual energy to an explicit Euclidean wedge floor

The finite Lorentz collar prices `q^2-1`.  This module translates that
quantity into ordinary pair separation.  For

```
  M = K + xx^T,   q = x^T K^-1 y,
  r = K^-1(y+qx), d = Mr = y+qx,
```

the wedge is invariant under adding a multiple of `x`, and the landed PSD
trace bound gives

```
  wedge(x,y) = wedge(x,d)
    <= |x|^2 |d|^2
    <= |x|^2 tr(M) (q^2-1).
```

At a weak completed triple whose three atoms have leverage at most `L`, this
is at most `3 L^2 (q^2-1)`.  Combined with the sharp `2 tau^3` Lorentz collar,
one Euclidean wedge floor `delta` yields the denominator-free plane-weight
floor

```
  2 tau^3 delta <= 3 L^2 (t_a+t_b+t_c).
```
-/
import Gtz.Wave.CircuitThreeFanLorentzCollar
import Gtz.Wave.DiamondNeighborhoodMirror

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-! ## 1. Wedge invariance -/

/-- Adding a multiple of the first vector does not change the squared wedge. -/
theorem crossNormSq_add_smul_right (x y : Fin 3 → ℝ) (ratio : ℝ) :
    crossNormSq x (y + ratio • x) = crossNormSq x y := by
  rw [crossNormSq_eq_leverage_mul_sub_sq,
    crossNormSq_eq_leverage_mul_sub_sq]
  simp only [leverageOf, dotProduct, Fin.sum_univ_three, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-! ## 2. The abstract trace bound -/

/-- **EUCLIDEAN WEDGE IS PRICED BY REVERSE-CAUCHY EXCESS.** -/
theorem crossNormSq_le_leverage_trace_mul_invCrossExcess
    {K : Matrix (Fin 3) (Fin 3) ℝ} (hKsymm : Kᵀ = K)
    (hKunit : IsUnit K.det) {x y : Fin 3 → ℝ}
    (hrx : x ⬝ᵥ (K⁻¹ *ᵥ x) = -1)
    (hry : y ⬝ᵥ (K⁻¹ *ᵥ y) = -1)
    (hpsd : (K + atomMatrix x).PosSemidef) :
    crossNormSq x y
      ≤ leverageOf x * Matrix.trace (K + atomMatrix x)
          * ((x ⬝ᵥ (K⁻¹ *ᵥ y)) ^ 2 - 1) := by
  let q := x ⬝ᵥ (K⁻¹ *ᵥ y)
  let residual := lorentzParallelResidual K x y
  let defect := y + q • x
  have himage : (K + atomMatrix x) *ᵥ residual = defect := by
    exact pairShift_mulVec_lorentzParallelResidual hKunit hrx
  have henergy : residual ⬝ᵥ ((K + atomMatrix x) *ᵥ residual) = q ^ 2 - 1 := by
    exact lorentzParallelResidual_energy_eq_sq_sub_one hKsymm hKunit hrx hry
  have hthrow : defect ⬝ᵥ defect ≤ Matrix.trace (K + atomMatrix x)
      * (residual ⬝ᵥ ((K + atomMatrix x) *ᵥ residual)) := by
    rw [← himage]
    exact psd_mulVec_normSq_le_trace_mul_quadForm hpsd residual
  have hwedge : crossNormSq x y = crossNormSq x defect := by
    dsimp only [defect, q]
    exact (crossNormSq_add_smul_right x y _).symm
  have hwedgeLe : crossNormSq x defect ≤ leverageOf x * (defect ⬝ᵥ defect) := by
    rw [crossNormSq_eq_leverage_mul_sub_sq,
      show leverageOf defect = defect ⬝ᵥ defect from leverageOf_eq_dotProduct defect]
    nlinarith [sq_nonneg (x ⬝ᵥ defect)]
  have hlevNonneg : 0 ≤ leverageOf x := by
    rw [leverageOf_eq_dotProduct]
    exact dotProduct_self_nonneg _
  calc
    crossNormSq x y = crossNormSq x defect := hwedge
    _ ≤ leverageOf x * (defect ⬝ᵥ defect) := hwedgeLe
    _ ≤ leverageOf x *
        (Matrix.trace (K + atomMatrix x)
          * (residual ⬝ᵥ ((K + atomMatrix x) *ᵥ residual))) :=
      mul_le_mul_of_nonneg_left hthrow hlevNonneg
    _ = leverageOf x * Matrix.trace (K + atomMatrix x)
        * ((x ⬝ᵥ (K⁻¹ *ᵥ y)) ^ 2 - 1) := by
      rw [henergy]
      dsimp only [q]
      ring

/-! ## 3. The weak-completion leverage cap -/

/-- **A LEVERAGE CAP TURNS THE TRACE PRICE INTO `3 L^2`.** -/
theorem completionWedge_le_three_mul_leverageCap_sq_mul_invCrossExcess
    (D : WeightedDesign 6 3) (htie : IsTie D)
    {first second completionOne completionTwo : Fin 6}
    (hfirstSecond : first ≠ second)
    (hOneFirst : completionOne ≠ first) (hOneSecond : completionOne ≠ second)
    (hTwoFirst : completionTwo ≠ first) (hTwoSecond : completionTwo ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hdomOne : Dominates D {first, second, completionOne})
    (hdomTwo : Dominates D {first, second, completionTwo})
    {leverageCap : ℝ} (hcapNonneg : 0 ≤ leverageCap)
    (hcapFirst : leverageOf (D.atom first) ≤ leverageCap)
    (hcapSecond : leverageOf (D.atom second) ≤ leverageCap)
    (hcapOne : leverageOf (D.atom completionOne) ≤ leverageCap) :
    let pairGap := subsetSum D {first, second} - 1
    crossNormSq (D.atom completionOne) (D.atom completionTwo)
      ≤ 3 * leverageCap ^ 2
          * ((D.atom completionOne ⬝ᵥ
            (pairGap⁻¹ *ᵥ D.atom completionTwo)) ^ 2 - 1) := by
  dsimp
  let pairGap := subsetSum D {first, second} - 1
  let completedGap := pairGap + atomMatrix (D.atom completionOne)
  have hsymm : pairGapᵀ = pairGap := by
    dsimp only [pairGap]
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  have hunit : IsUnit pairGap.det := by
    dsimp only [pairGap]
    rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hfirstSecond]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt hminor))
  have hselfOne := pairInv_reading_eq_neg_one_of_dominates_of_isTie
    D htie hfirstSecond hOneFirst hOneSecond hminor hdomOne
  have hselfTwo := pairInv_reading_eq_neg_one_of_dominates_of_isTie
    D htie hfirstSecond hTwoFirst hTwoSecond hminor hdomTwo
  have hpsd : completedGap.PosSemidef := by
    exact posSemidef_pairShift_add_atom_of_dominates
      D hOneFirst hOneSecond hdomOne
  have hraw := crossNormSq_le_leverage_trace_mul_invCrossExcess
    hsymm hunit hselfOne hselfTwo hpsd
  have htrace : Matrix.trace completedGap
      = leverageOf (D.atom first) + leverageOf (D.atom second)
          + leverageOf (D.atom completionOne) - 3 := by
    dsimp only [completedGap, pairGap]
    rw [Matrix.trace_add, Matrix.trace_sub, trace_subsetSum, trace_atomMatrix,
      Matrix.trace_one, Fintype.card_fin, Finset.sum_pair hfirstSecond]
    norm_num
    ring
  have htraceNonneg : 0 ≤ Matrix.trace completedGap :=
    trace_nonneg_of_posSemidef hpsd
  have htraceCap : Matrix.trace completedGap ≤ 3 * leverageCap := by
    rw [htrace]
    linarith
  have hlevNonneg : 0 ≤ leverageOf (D.atom completionOne) := by
    rw [leverageOf_eq_dotProduct]
    exact dotProduct_self_nonneg _
  have hcoefficient : leverageOf (D.atom completionOne)
      * Matrix.trace completedGap ≤ 3 * leverageCap ^ 2 := by
    calc
      leverageOf (D.atom completionOne) * Matrix.trace completedGap
          ≤ leverageCap * (3 * leverageCap) :=
        mul_le_mul hcapOne htraceCap htraceNonneg hcapNonneg
      _ = 3 * leverageCap ^ 2 := by ring
  have hexcess : 0 ≤ (D.atom completionOne ⬝ᵥ
      (pairGap⁻¹ *ᵥ D.atom completionTwo)) ^ 2 - 1 := by
    have henergy := pairInvCross_sq_sub_one_eq_parallelResidual_energy
      D htie hfirstSecond hOneFirst hOneSecond hTwoFirst hTwoSecond hminor
        hdomOne hdomTwo
    rw [← henergy]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _
  exact le_trans hraw (mul_le_mul_of_nonneg_right hcoefficient hexcess)

/-! ## 4. The actual circuit-plane Euclidean floor -/

/-- **ONE EUCLIDEAN WEDGE FLOOR FORCES CIRCUIT-PLANE WEIGHT.** -/
theorem circuitPlane_weight_floor_of_completionWedge_of_caps
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second circuit completionOne completionTwo completionThree : Fin 6}
    (hfirstSecond : first ≠ second)
    (hcircuitFirst : circuit ≠ first) (hcircuitSecond : circuit ≠ second)
    (hOneTwo : completionOne ≠ completionTwo)
    (hOneThree : completionOne ≠ completionThree)
    (hTwoThree : completionTwo ≠ completionThree)
    (hcompl : ({first, second, circuit} : Finset (Fin 6))ᶜ
      = {completionOne, completionTwo, completionThree})
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hcircuitBracket :
      tripleBracket (D.atom first) (D.atom second) (D.atom circuit) = 0)
    (hdomOne : Dominates D {first, second, completionOne})
    (hdomTwo : Dominates D {first, second, completionTwo})
    (hdomThree : Dominates D {first, second, completionThree})
    {tau leverageCap wedgeFloor : ℝ}
    (htau : 0 ≤ tau)
    (hweightOne : tau ≤ D.weight completionOne)
    (hweightTwo : tau ≤ D.weight completionTwo)
    (hweightThree : tau ≤ D.weight completionThree)
    (hcapNonneg : 0 ≤ leverageCap)
    (hcapFirst : leverageOf (D.atom first) ≤ leverageCap)
    (hcapSecond : leverageOf (D.atom second) ≤ leverageCap)
    (hcapOne : leverageOf (D.atom completionOne) ≤ leverageCap)
    (hwedge : wedgeFloor ≤
      crossNormSq (D.atom completionOne) (D.atom completionTwo)) :
    2 * tau ^ 3 * wedgeFloor
      ≤ 3 * leverageCap ^ 2
          * (D.weight first + D.weight second + D.weight circuit) := by
  have hcollar := circuitPlane_lorentzExcess_caps_of_completionWeightFloor
    D htie hprimitive hfirstSecond hcircuitFirst hcircuitSecond
      hOneTwo hOneThree hTwoThree hcompl hminor hcircuitBracket
      hdomOne hdomTwo hdomThree htau hweightOne hweightTwo hweightThree
  have hwedgePrice := completionWedge_le_three_mul_leverageCap_sq_mul_invCrossExcess
    D htie hfirstSecond
      (by have := Finset.mem_compl.mp (by rw [hcompl]; simp : completionOne ∈
        ({first, second, circuit} : Finset (Fin 6))ᶜ); simp_all)
      (by have := Finset.mem_compl.mp (by rw [hcompl]; simp : completionOne ∈
        ({first, second, circuit} : Finset (Fin 6))ᶜ); simp_all)
      (by have := Finset.mem_compl.mp (by rw [hcompl]; simp : completionTwo ∈
        ({first, second, circuit} : Finset (Fin 6))ᶜ); simp_all)
      (by have := Finset.mem_compl.mp (by rw [hcompl]; simp : completionTwo ∈
        ({first, second, circuit} : Finset (Fin 6))ᶜ); simp_all)
      hminor hdomOne hdomTwo hcapNonneg hcapFirst hcapSecond hcapOne
  dsimp only at hcollar hwedgePrice
  have hleft : 2 * tau ^ 3 * wedgeFloor
      ≤ 2 * tau ^ 3 *
        (3 * leverageCap ^ 2
          * ((D.atom completionOne ⬝ᵥ
            ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionTwo)) ^ 2 - 1)) := by
    have hfactor : 0 ≤ 2 * tau ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_left (le_trans hwedge hwedgePrice) hfactor
  have hright : 2 * tau ^ 3 *
        (3 * leverageCap ^ 2
          * ((D.atom completionOne ⬝ᵥ
            ((subsetSum D {first, second} - 1)⁻¹ *ᵥ D.atom completionTwo)) ^ 2 - 1))
      ≤ 3 * leverageCap ^ 2
          * (D.weight first + D.weight second + D.weight circuit) := by
    have hfactor : 0 ≤ 3 * leverageCap ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcollar.1 hfactor]
  exact le_trans hleft hright

end Gtz
