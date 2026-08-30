/-
# The Lorentz weight balance of the unique-circuit three-fan

Fix a positive pair `{a,b}` and its three weakly dominating completions
`e,f,h`.  Put `K = S_ab-I` and

```
  q_ef = g_e^T K⁻¹ g_f,   z_e = g_e · (g_a × g_b),
```

and similarly in the other slots.  The weak completions have self-reading
`-1`.  Parseval at the pair normal gives the exact kernel equation

```
  (I + Q diag(t_e,t_f,t_h)) z = 0,
```

where `Q` is the inverse-pair Gram with diagonal `-1`.  Since every completion
is independent, every height is nonzero.  Hence the determinant vanishes.

Expanding and subtracting the reverse-Cauchy boundary
`q_ij^2 = 1`, `q_ef q_eh q_fh = -1` gives the load-bearing identity

```
  t_a+t_b+t_c
    = (1-t_e)t_f t_h (q_fh^2-1)
      + (1-t_f)t_e t_h (q_eh^2-1)
      + (1-t_h)t_e t_f (q_ef^2-1)
      + 2 t_e t_f t_h (-q_ef q_eh q_fh-1).
```

All four terms on the right are strictly positive at a primitive tie.  Thus
the weight of the circuit plane is exactly the total Lorentz separation from
the nonprimitive boundary; this is the finite identity behind the measured
two-light-atom escape.
-/
import Gtz.Wave.UniqueCircuitThreeFanBudget
import Gtz.Wave.BracketLayer
import Gtz.Design.ChartlessKill
import Gtz.Design.NormalSchurClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

/-! ## 1. The scalar determinant and excess identities -/

/-- A nonzero kernel vector forces the weighted Lorentz determinant to vanish. -/
theorem lorentzWeight_det_eq_zero_of_kernel
    {tOne tTwo tThree qOneTwo qOneThree qTwoThree zOne zTwo zThree : ℝ}
    (hzOne : zOne ≠ 0)
    (hOne : (1 - tOne) * zOne + tTwo * qOneTwo * zTwo
      + tThree * qOneThree * zThree = 0)
    (hTwo : tOne * qOneTwo * zOne + (1 - tTwo) * zTwo
      + tThree * qTwoThree * zThree = 0)
    (hThree : tOne * qOneThree * zOne + tTwo * qTwoThree * zTwo
      + (1 - tThree) * zThree = 0) :
    (1 - tOne) * (1 - tTwo) * (1 - tThree)
        - (1 - tOne) * tTwo * tThree * qTwoThree ^ 2
        - (1 - tTwo) * tOne * tThree * qOneThree ^ 2
        - (1 - tThree) * tOne * tTwo * qOneTwo ^ 2
        + 2 * tOne * tTwo * tThree * qOneTwo * qOneThree * qTwoThree = 0 := by
  let determinant :=
    (1 - tOne) * (1 - tTwo) * (1 - tThree)
      - (1 - tOne) * tTwo * tThree * qTwoThree ^ 2
      - (1 - tTwo) * tOne * tThree * qOneThree ^ 2
      - (1 - tThree) * tOne * tTwo * qOneTwo ^ 2
      + 2 * tOne * tTwo * tThree * qOneTwo * qOneThree * qTwoThree
  have hdetMul : determinant * zOne = 0 := by
    dsimp only [determinant]
    linear_combination
      ((1 - tTwo) * (1 - tThree) - tTwo * tThree * qTwoThree ^ 2) * hOne
      + (tTwo * tThree * qOneThree * qTwoThree
          - tTwo * qOneTwo * (1 - tThree)) * hTwo
      + (tTwo * tThree * qOneTwo * qTwoThree
          - tThree * qOneThree * (1 - tTwo)) * hThree
  have hdet : determinant = 0 := (mul_eq_zero.mp hdetMul).resolve_right hzOne
  exact hdet

/-- **THE LORENTZ EXCESS DECOMPOSITION.**  The determinant kernel rewrites
the missing total weight as four deviations from the reverse-Cauchy boundary. -/
theorem lorentzWeight_excess_identity_of_kernel
    {tOne tTwo tThree qOneTwo qOneThree qTwoThree zOne zTwo zThree : ℝ}
    (hzOne : zOne ≠ 0)
    (hOne : (1 - tOne) * zOne + tTwo * qOneTwo * zTwo
      + tThree * qOneThree * zThree = 0)
    (hTwo : tOne * qOneTwo * zOne + (1 - tTwo) * zTwo
      + tThree * qTwoThree * zThree = 0)
    (hThree : tOne * qOneThree * zOne + tTwo * qTwoThree * zTwo
      + (1 - tThree) * zThree = 0) :
    1 - (tOne + tTwo + tThree)
      = (1 - tOne) * tTwo * tThree * (qTwoThree ^ 2 - 1)
        + (1 - tTwo) * tOne * tThree * (qOneThree ^ 2 - 1)
        + (1 - tThree) * tOne * tTwo * (qOneTwo ^ 2 - 1)
        + 2 * tOne * tTwo * tThree
            * (-(qOneTwo * qOneThree * qTwoThree) - 1) := by
  have hdet := lorentzWeight_det_eq_zero_of_kernel hzOne hOne hTwo hThree
  nlinarith [hdet]

/-! ## 2. Parseval restricted off a flat -/

/-- Polarized Parseval restricted to the complement of a flat set. -/
theorem sum_compl_weight_mul_normalReading_mul_reading
    {size rank : ℕ} (D : WeightedDesign size rank)
    (flat : Finset (Fin size)) (normalVec probeVec : Fin rank → ℝ)
    (hflat : ∀ label ∈ flat, D.atom label ⬝ᵥ normalVec = 0) :
    ∑ label ∈ flatᶜ, D.weight label
        * ((D.atom label ⬝ᵥ normalVec) * (D.atom label ⬝ᵥ probeVec))
      = normalVec ⬝ᵥ probeVec := by
  have hall := sum_weight_mul_dotProduct_pair D normalVec probeVec
  have hflatZero : ∑ label ∈ flat, D.weight label
      * ((D.atom label ⬝ᵥ normalVec) * (D.atom label ⬝ᵥ probeVec)) = 0 :=
    Finset.sum_eq_zero fun label hlabel => by rw [hflat label hlabel]; ring
  have hsplit := Finset.sum_add_sum_compl flat
    (fun label => D.weight label
      * ((D.atom label ⬝ᵥ normalVec) * (D.atom label ⬝ᵥ probeVec)))
  rw [hflatZero, zero_add] at hsplit
  linarith

/-! ## 3. The actual unique-circuit three-fan -/

/-- The inverse pair gap sends the pair normal to its negative. -/
theorem pairGap_inv_mulVec_crossProduct
    (D : WeightedDesign 6 3) {first second : Fin 6}
    (hfirstSecond : first ≠ second)
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second)) :
    (subsetSum D {first, second} - 1)⁻¹ *ᵥ
        crossProduct (D.atom first) (D.atom second)
      = -crossProduct (D.atom first) (D.atom second) := by
  let pairGap := subsetSum D {first, second} - 1
  let normalVec := crossProduct (D.atom first) (D.atom second)
  have hunit : IsUnit pairGap.det := by
    dsimp only [pairGap]
    rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hfirstSecond]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt hminor))
  have hpairNormal : subsetSum D {first, second} *ᵥ normalVec = 0 := by
    rw [subsetSum, Finset.sum_pair hfirstSecond, Matrix.add_mulVec,
      atomMatrix_mulVec_eq_smul, atomMatrix_mulVec_eq_smul]
    change (D.atom first ⬝ᵥ normalVec) • D.atom first
        + (D.atom second ⬝ᵥ normalVec) • D.atom second = 0
    rw [show D.atom first ⬝ᵥ normalVec = 0 from cross_dot_left _ _,
      show D.atom second ⬝ᵥ normalVec = 0 from cross_dot_right _ _,
      zero_smul, zero_smul, add_zero]
  have hgapNormal : pairGap *ᵥ normalVec = -normalVec := by
    dsimp only [pairGap]
    rw [Matrix.sub_mulVec, hpairNormal, Matrix.one_mulVec, zero_sub]
  have hpull := congrArg (fun vector => pairGap⁻¹ *ᵥ vector) hgapNormal
  have hleft : pairGap⁻¹ *ᵥ (pairGap *ᵥ normalVec) = normalVec := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  rw [hleft, Matrix.mulVec_neg] at hpull
  have hneg := congrArg Neg.neg hpull.symm
  simpa only [neg_neg] using hneg

/-- **THE DESIGN-SIDE LORENTZ EXCESS IDENTITY.**  Three independent weak
completions of a positive pair, with the remaining three atoms in the pair
plane, carry an exact four-term decomposition of the plane weight. -/
theorem circuitPlane_weight_eq_threeFan_lorentzExcess
    (D : WeightedDesign 6 3) (htie : IsTie D)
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
    (hdomThree : Dominates D {first, second, completionThree}) :
    let pairGap := subsetSum D {first, second} - 1
    let qOneTwo := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)
    let qOneThree := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
    let qTwoThree := D.atom completionTwo ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
    D.weight first + D.weight second + D.weight circuit
      = (1 - D.weight completionOne) * D.weight completionTwo
          * D.weight completionThree * (qTwoThree ^ 2 - 1)
        + (1 - D.weight completionTwo) * D.weight completionOne
          * D.weight completionThree * (qOneThree ^ 2 - 1)
        + (1 - D.weight completionThree) * D.weight completionOne
          * D.weight completionTwo * (qOneTwo ^ 2 - 1)
        + 2 * D.weight completionOne * D.weight completionTwo
          * D.weight completionThree
            * (-(qOneTwo * qOneThree * qTwoThree) - 1) := by
  classical
  dsimp
  let pairGap := subsetSum D {first, second} - 1
  let normalVec := crossProduct (D.atom first) (D.atom second)
  let flat : Finset (Fin 6) := {first, second, circuit}
  let qOneTwo := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)
  let qOneThree := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
  let qTwoThree := D.atom completionTwo ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
  let zOne := D.atom completionOne ⬝ᵥ normalVec
  let zTwo := D.atom completionTwo ⬝ᵥ normalVec
  let zThree := D.atom completionThree ⬝ᵥ normalVec
  have hOneMem : completionOne ∈ flatᶜ := by rw [show flatᶜ = _ from hcompl]; simp
  have hTwoMem : completionTwo ∈ flatᶜ := by rw [show flatᶜ = _ from hcompl]; simp
  have hThreeMem : completionThree ∈ flatᶜ := by rw [show flatᶜ = _ from hcompl]; simp
  have hOneNot := Finset.mem_compl.mp hOneMem
  have hTwoNot := Finset.mem_compl.mp hTwoMem
  have hThreeNot := Finset.mem_compl.mp hThreeMem
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hOneNot
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hTwoNot
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hThreeNot
  have hflat : ∀ label ∈ flat, D.atom label ⬝ᵥ normalVec = 0 := by
    intro label hlabel
    simp only [flat, Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl
    · exact cross_dot_left _ _
    · exact cross_dot_right _ _
    · rw [dotProduct_crossProduct_eq_bracket, hcircuitBracket]
  have hpairSymm : pairGapᵀ = pairGap := by
    dsimp only [pairGap]
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  have hpairInvSymm : (pairGap⁻¹)ᵀ = pairGap⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hpairSymm]
  have hnormalInv : pairGap⁻¹ *ᵥ normalVec = -normalVec := by
    exact pairGap_inv_mulVec_crossProduct D hfirstSecond hminor
  have hselfOne : D.atom completionOne ⬝ᵥ
      (pairGap⁻¹ *ᵥ D.atom completionOne) = -1 :=
    pairInv_reading_eq_neg_one_of_dominates_of_isTie D htie hfirstSecond
      hOneNot.1 hOneNot.2.1 hminor hdomOne
  have hselfTwo : D.atom completionTwo ⬝ᵥ
      (pairGap⁻¹ *ᵥ D.atom completionTwo) = -1 :=
    pairInv_reading_eq_neg_one_of_dominates_of_isTie D htie hfirstSecond
      hTwoNot.1 hTwoNot.2.1 hminor hdomTwo
  have hselfThree : D.atom completionThree ⬝ᵥ
      (pairGap⁻¹ *ᵥ D.atom completionThree) = -1 :=
    pairInv_reading_eq_neg_one_of_dominates_of_isTie D htie hfirstSecond
      hThreeNot.1 hThreeNot.2.1 hminor hdomThree
  have hswap : ∀ left right : Fin 6,
      D.atom left ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom right)
        = D.atom right ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom left) := by
    intro left right
    exact dotProduct_mulVec_swap_of_transpose_eq hpairInvSymm _ _
  have hrhs : ∀ completion : Fin 6,
      normalVec ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completion)
        = -(D.atom completion ⬝ᵥ normalVec) := by
    intro completion
    rw [dotProduct_mulVec_swap_of_transpose_eq hpairInvSymm,
      hnormalInv, dotProduct_neg, dotProduct_comm]
  have hparseOne := sum_compl_weight_mul_normalReading_mul_reading
    D flat normalVec (pairGap⁻¹ *ᵥ D.atom completionOne) hflat
  have hparseTwo := sum_compl_weight_mul_normalReading_mul_reading
    D flat normalVec (pairGap⁻¹ *ᵥ D.atom completionTwo) hflat
  have hparseThree := sum_compl_weight_mul_normalReading_mul_reading
    D flat normalVec (pairGap⁻¹ *ᵥ D.atom completionThree) hflat
  rw [show flatᶜ = {completionOne, completionTwo, completionThree} from hcompl,
    Finset.sum_insert (by simp [hOneTwo, hOneThree]),
    Finset.sum_insert (by simp [hTwoThree]), Finset.sum_singleton] at hparseOne
  rw [show flatᶜ = {completionOne, completionTwo, completionThree} from hcompl,
    Finset.sum_insert (by simp [hOneTwo, hOneThree]),
    Finset.sum_insert (by simp [hTwoThree]), Finset.sum_singleton] at hparseTwo
  rw [show flatᶜ = {completionOne, completionTwo, completionThree} from hcompl,
    Finset.sum_insert (by simp [hOneTwo, hOneThree]),
    Finset.sum_insert (by simp [hTwoThree]), Finset.sum_singleton] at hparseThree
  have hkernelOne :
      (1 - D.weight completionOne) * zOne
        + D.weight completionTwo * qOneTwo * zTwo
        + D.weight completionThree * qOneThree * zThree = 0 := by
    dsimp only [zOne, zTwo, zThree, qOneTwo, qOneThree] at hparseOne ⊢
    rw [hselfOne, hswap completionTwo completionOne,
      hswap completionThree completionOne, hrhs completionOne] at hparseOne
    nlinarith
  have hkernelTwo :
      D.weight completionOne * qOneTwo * zOne
        + (1 - D.weight completionTwo) * zTwo
        + D.weight completionThree * qTwoThree * zThree = 0 := by
    dsimp only [zOne, zTwo, zThree, qOneTwo, qTwoThree] at hparseTwo ⊢
    rw [hselfTwo, hswap completionThree completionTwo, hrhs completionTwo] at hparseTwo
    nlinarith
  have hkernelThree :
      D.weight completionOne * qOneThree * zOne
        + D.weight completionTwo * qTwoThree * zTwo
        + (1 - D.weight completionThree) * zThree = 0 := by
    dsimp only [zOne, zTwo, zThree, qOneThree, qTwoThree] at hparseThree ⊢
    rw [hselfThree, hrhs completionThree] at hparseThree
    nlinarith
  have hzOne : zOne ≠ 0 := by
    have hbr := tripleBracket_ne_zero_of_dominates D hfirstSecond
      (Ne.symm hOneNot.1) (Ne.symm hOneNot.2.1) hdomOne
    dsimp only [zOne, normalVec]
    rw [dotProduct_crossProduct_eq_bracket]
    exact hbr
  have hexcess := lorentzWeight_excess_identity_of_kernel hzOne
    hkernelOne hkernelTwo hkernelThree
  have hweightSplit : D.weight first + D.weight second + D.weight circuit
      = 1 - (D.weight completionOne + D.weight completionTwo
          + D.weight completionThree) := by
    have hsum := D.weight_sum_one
    have hflatCompl := Finset.sum_add_sum_compl flat D.weight
    have hflatSum : ∑ label ∈ flat, D.weight label
        = D.weight first + D.weight second + D.weight circuit := by
      dsimp only [flat]
      rw [Finset.sum_insert (by simp [hfirstSecond, Ne.symm hcircuitFirst]),
        Finset.sum_insert (by simp [Ne.symm hcircuitSecond]), Finset.sum_singleton]
      ring
    have hcomplSum : ∑ label ∈ flatᶜ, D.weight label
        = D.weight completionOne + D.weight completionTwo
          + D.weight completionThree := by
      rw [show flatᶜ = {completionOne, completionTwo, completionThree} from hcompl,
        Finset.sum_insert (by simp [hOneTwo, hOneThree]),
        Finset.sum_insert (by simp [hTwoThree]), Finset.sum_singleton]
      ring
    linarith
  rw [hweightSplit]
  exact hexcess

/-- **ALL FOUR LORENTZ EXCESSES ARE STRICT AT A PRIMITIVE TIE.**  Reverse
Cauchy makes each squared cross-reading exceed one, and the three-factor law
makes their product strictly below `-1`. -/
theorem circuitPlane_threeFan_lorentzExcess_terms_pos
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {first second circuit completionOne completionTwo completionThree : Fin 6}
    (hfirstSecond : first ≠ second)
    (hOneTwo : completionOne ≠ completionTwo)
    (hOneThree : completionOne ≠ completionThree)
    (hTwoThree : completionTwo ≠ completionThree)
    (hcompl : ({first, second, circuit} : Finset (Fin 6))ᶜ
      = {completionOne, completionTwo, completionThree})
    (hminor : 0 < pairGapMinor (D.atom first) (D.atom second))
    (hdomOne : Dominates D {first, second, completionOne})
    (hdomTwo : Dominates D {first, second, completionTwo})
    (hdomThree : Dominates D {first, second, completionThree}) :
    let pairGap := subsetSum D {first, second} - 1
    let qOneTwo := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)
    let qOneThree := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
    let qTwoThree := D.atom completionTwo ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
    0 < (1 - D.weight completionOne) * D.weight completionTwo
          * D.weight completionThree * (qTwoThree ^ 2 - 1)
      ∧ 0 < (1 - D.weight completionTwo) * D.weight completionOne
          * D.weight completionThree * (qOneThree ^ 2 - 1)
      ∧ 0 < (1 - D.weight completionThree) * D.weight completionOne
          * D.weight completionTwo * (qOneTwo ^ 2 - 1)
      ∧ 0 < 2 * D.weight completionOne * D.weight completionTwo
          * D.weight completionThree
            * (-(qOneTwo * qOneThree * qTwoThree) - 1) := by
  classical
  dsimp
  let pairGap := subsetSum D {first, second} - 1
  let flat : Finset (Fin 6) := {first, second, circuit}
  let qOneTwo := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionTwo)
  let qOneThree := D.atom completionOne ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
  let qTwoThree := D.atom completionTwo ⬝ᵥ (pairGap⁻¹ *ᵥ D.atom completionThree)
  have hOneMem : completionOne ∈ flatᶜ := by rw [show flatᶜ = _ from hcompl]; simp
  have hTwoMem : completionTwo ∈ flatᶜ := by rw [show flatᶜ = _ from hcompl]; simp
  have hThreeMem : completionThree ∈ flatᶜ := by rw [show flatᶜ = _ from hcompl]; simp
  have hOneNot := Finset.mem_compl.mp hOneMem
  have hTwoNot := Finset.mem_compl.mp hTwoMem
  have hThreeNot := Finset.mem_compl.mp hThreeMem
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hOneNot
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hTwoNot
  simp only [flat, Finset.mem_insert, Finset.mem_singleton, not_or] at hThreeNot
  have hpairSymm : pairGapᵀ = pairGap := by
    dsimp only [pairGap]
    rw [Matrix.transpose_sub, subsetSum_transpose, Matrix.transpose_one]
  have hunit : IsUnit pairGap.det := by
    dsimp only [pairGap]
    rw [det_subsetSum_pair_sub_one_eq_neg_pairGapMinor D hfirstSecond]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt hminor))
  have hselfOne := pairInv_reading_eq_neg_one_of_dominates_of_isTie
    D htie hfirstSecond hOneNot.1 hOneNot.2.1 hminor hdomOne
  have hselfTwo := pairInv_reading_eq_neg_one_of_dominates_of_isTie
    D htie hfirstSecond hTwoNot.1 hTwoNot.2.1 hminor hdomTwo
  have hselfThree := pairInv_reading_eq_neg_one_of_dominates_of_isTie
    D htie hfirstSecond hThreeNot.1 hThreeNot.2.1 hminor hdomThree
  have hpsdOne := posSemidef_pairShift_add_atom_of_dominates
    D hOneNot.1 hOneNot.2.1 hdomOne
  have hpsdTwo := posSemidef_pairShift_add_atom_of_dominates
    D hTwoNot.1 hTwoNot.2.1 hdomTwo
  have hqOneTwo : 1 < qOneTwo ^ 2 := by
    exact one_lt_sq_inv_cross_reading hpairSymm hunit hselfOne hselfTwo hpsdOne
      (fun ratio => hprimitive completionOne completionTwo ratio hOneTwo)
  have hqOneThree : 1 < qOneThree ^ 2 := by
    exact one_lt_sq_inv_cross_reading hpairSymm hunit hselfOne hselfThree hpsdOne
      (fun ratio => hprimitive completionOne completionThree ratio hOneThree)
  have hqTwoThree : 1 < qTwoThree ^ 2 := by
    exact one_lt_sq_inv_cross_reading hpairSymm hunit hselfTwo hselfThree hpsdTwo
      (fun ratio => hprimitive completionTwo completionThree ratio hTwoThree)
  have hproduct : qOneTwo * qOneThree * qTwoThree < -1 := by
    exact inv_cross_reading_product_lt_neg_one D htie hprimitive hfirstSecond
      hOneNot.1 hOneNot.2.1 hTwoNot.1 hTwoNot.2.1 hThreeNot.1 hThreeNot.2.1
      hOneTwo hOneThree hTwoThree hminor hdomOne hdomTwo hdomThree
  have hproductExcess : 0 < -(qOneTwo * qOneThree * qTwoThree) - 1 := by
    linarith
  have hcoOne : 0 < 1 - D.weight completionOne := by
    linarith [weight_lt_one D (by norm_num) completionOne]
  have hcoTwo : 0 < 1 - D.weight completionTwo := by
    linarith [weight_lt_one D (by norm_num) completionTwo]
  have hcoThree : 0 < 1 - D.weight completionThree := by
    linarith [weight_lt_one D (by norm_num) completionThree]
  have hwOne := D.weight_pos completionOne
  have hwTwo := D.weight_pos completionTwo
  have hwThree := D.weight_pos completionThree
  dsimp only [qOneTwo, qOneThree, qTwoThree] at hqOneTwo
  dsimp only [qOneTwo, qOneThree, qTwoThree] at hqOneThree
  dsimp only [qOneTwo, qOneThree, qTwoThree] at hqTwoThree
  dsimp only [qOneTwo, qOneThree, qTwoThree] at hproduct
  dsimp only [qOneTwo, qOneThree, qTwoThree] at hproductExcess
  constructor
  · positivity
  constructor
  · positivity
  constructor
  · positivity
  · positivity

end Gtz
