/-
# An isotropic vector of the unit quadric gives a dominating triple

## The statement

A summed conic `N` of a `(6,3)` design has the value one at each atom. A nonzero vector
`x` is ISOTROPIC for `N` when `xᵀ N x = 0`.

The theorem of this module: a `(6,3)` design that has a summed conic with an isotropic
vector has a dominating triple. The theorem has no crux hypothesis and no minimality
hypothesis.

Four results follow.

* A stress-free design with a negative chart objective has a positive definite summed
  conic. `SixThreeCrux.summedConic_posDef` gave this law only at a crux.
* A design with a summed conic that is not positive definite has a dominating triple. This
  result includes the indefinite conic and the singular semidefinite conic.
* A design with a summed conic of rank one has a dominating triple. This result completes
  rung one of the unit quadric ladder of `Gtz.Wave.UnitQuadricRankLadder`.
* `PlanarZeroCentroidTarget` is a theorem. `Gtz.Wave.PlanarRungOne` gave it as a target
  without a proof.

The part of the `(6,3)` cell without a proof is the stress-free design with a positive
definite summed conic. This module does not change that part.

## The proof

The proof is the proof of `SixThreeCrux.summedConic_posDef` at a general level `-s`.

The dyad `x xᵀ` is symmetric, and the trace of its product with the conic is zero. The
spanning lemma `exists_coefficients_of_orthogonal_summedConic` writes the dyad as a
combination `∑ a_c X_c` of the atom excesses `X_c = t_c g_c g_cᵀ - t_c 1`. The proof
subtracts the minimum coefficient, which occurs at the atom `d`. The proof then adds `ε`
at the five other atoms. The five-atom frame at the level `-s` is then

    `x xᵀ + ε t_d 1 - ε t_d g_d g_dᵀ + s (S + 5 ε) 1`.

The sum `S = ∑_c (a_c - a_d)` is positive. Cauchy-Schwarz makes this matrix positive
definite at `ε = s S / (2 t_d (|g_d|² + 1))`. The five-atom frame law
`lt_chartObjective_of_fiveFrame` then gives `-s < chartObjective`.

The frame law is applicable when `s` is less than each weight. The crux proof used the
chart value as the level. The all-heavy field of a crux gave that condition. In this
module, `s` is a variable. A negative chart objective and the value
`s = min (-chartObjective) (t_min / 2)` give a contradiction. No minimality is necessary.

## The planar target

The lift puts the six planar points `w_c` at height one: `g_c = (w_c, 1)`. The zero
centroid, the plane frame equation and the weight sum are the entries of Parseval for
these atoms. The dyad of `e₃` has the value one at each atom. The vector `e₁` is isotropic
for this dyad.

The dominating triple of the lifted design gives the gap inequality at the vector
`(direction, t)` for each `t`. `schurScalar_nonneg_iff` gives the Schur complement of the
target from these inequalities.

## Dependence

The two chart forms of the isotropic law have `IsStressFreeDesign design` as a hypothesis.
The three statements that give a dominating triple do not have this hypothesis. The walk
`exists_dominating_sixThree_of_stress` gives the dominating triple of a design with a
stress.
-/

import Gtz.Wave.ConicLeverageFloor
import Gtz.Wave.PlanarRungOne
import Gtz.Quantitative.DesignQuadraticFloors
import Gtz.Reduction.StressConditionalWalk

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ### The frame law at a general level -/

/-- **The isotropic law at a general level.** A stress-free design has a summed conic with
an isotropic vector. The variable `slack` is positive and less than each of the six
weights. The chart objective is then more than `-slack`. -/
theorem neg_lt_chartObjective_of_isotropic_summedConic (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (conic : Matrix (Fin 3) (Fin 3) ℝ)
    (hconic : IsSummedConic design conic) {probe : Fin 3 → ℝ} (hprobeNe : probe ≠ 0)
    (hprobeZero : probe ⬝ᵥ (conic *ᵥ probe) = 0) {slack : ℝ} (hslackPos : 0 < slack)
    (hslackLt : ∀ atomIndex : Fin 6, slack < design.weight atomIndex) :
    -slack < chartObjective (chartPointOfDesign design) := by
  classical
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
  obtain ⟨coeff, hcoeff⟩ := exists_coefficients_of_orthogonal_summedConic design hstressFree
    conic hconic form hformSymm hformTrace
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
      congrArg (fun scalar : ℝ => scalar • atomExcess design atomIndex) (hconst atomIndex),
      ← Finset.smul_sum, sum_atomExcess_eq_zero, smul_zero]
  set gram : ℝ := design.atom dropIndex ⬝ᵥ design.atom dropIndex with hgram
  have hgramNonneg : 0 ≤ gram := dotProduct_self_nonneg _
  have htdPos : 0 < design.weight dropIndex := design.weight_pos dropIndex
  have hdenPos : 0 < 2 * (design.weight dropIndex * (gram + 1)) := by
    have : 0 < gram + 1 := by linarith
    positivity
  set eps : ℝ := slack * gapSum / (2 * (design.weight dropIndex * (gram + 1))) with heps
  have hepsPos : 0 < eps := div_pos (mul_pos hslackPos hgapSumPos) hdenPos
  have hepsKey : eps * (design.weight dropIndex * (gram + 1)) = slack * gapSum / 2 := by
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
  have hshift : ∀ survivor : Fin 5,
      0 < design.weight (dropIndex.succAbove survivor) + -slack :=
    fun survivor => by linarith [hslackLt (dropIndex.succAbove survivor)]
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
  have hlevelPos : 0 < fiveFrameLevel design nu (-slack) := by
    rw [fiveFrameLevel_eq_sum_succAbove design nu _ dropIndex hdrop]
    exact Finset.sum_pos (fun survivor _ => mul_pos (hnuPos survivor) (hshift survivor))
      Finset.univ_nonempty
  have hframe : fiveFrame design nu
      - fiveFrameLevel design nu (-slack) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = atomMatrix probe
        + (eps * design.weight dropIndex + slack * (gapSum + 5 * eps))
          • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - (eps * design.weight dropIndex) • atomMatrix (design.atom dropIndex) := by
    rw [fiveFrame_sub_level_eq_sum_excess_of_value, hnuSum]
    simp only [hnu, sub_smul, add_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.smul_sum, ← Finset.smul_sum, sum_atomExcess_eq_zero, smul_zero, smul_zero,
      hcoeff, hform, atomExcess, smul_sub, smul_smul, smul_smul]
    rw [neg_mul, neg_smul, sub_neg_eq_add]
    abel
  have hpd : (fiveFrame design nu
      - fiveFrameLevel design nu (-slack) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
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
      have hprod : 0 < eps * design.weight dropIndex := mul_pos hepsPos htdPos
      have hbound := mul_le_mul_of_nonneg_left hcs hprod.le
      nlinarith [hbound, hsq, hself, hepsKey, mul_pos hslackPos hgapSumPos,
        mul_pos (mul_pos hslackPos hepsPos) hself, mul_pos hprod hself]
  exact lt_chartObjective_of_fiveFrame design nu (-slack) dropIndex hdrop hnuPos hshift
    hlevelPos hpd

/-! ### The chart objective and the strict positivity -/

/-- **The isotropic law.** A stress-free design that has a summed conic with an isotropic
vector has a nonnegative chart objective. -/
theorem chartObjective_nonneg_of_isotropic_summedConic (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (conic : Matrix (Fin 3) (Fin 3) ℝ)
    (hconic : IsSummedConic design conic) {probe : Fin 3 → ℝ} (hprobeNe : probe ≠ 0)
    (hprobeZero : probe ⬝ᵥ (conic *ᵥ probe) = 0) :
    0 ≤ chartObjective (chartPointOfDesign design) := by
  by_contra hnot
  have hneg : chartObjective (chartPointOfDesign design) < 0 := not_le.mp hnot
  obtain ⟨lightIndex, -, hlight⟩ :=
    Finset.exists_min_image Finset.univ design.weight Finset.univ_nonempty
  have hlightPos : 0 < design.weight lightIndex := design.weight_pos lightIndex
  set slack : ℝ :=
    min (-chartObjective (chartPointOfDesign design)) (design.weight lightIndex / 2) with hslack
  have hslackPos : 0 < slack := lt_min (by linarith) (by linarith)
  have hslackLt : ∀ atomIndex : Fin 6, slack < design.weight atomIndex := by
    intro atomIndex
    have hle := hlight atomIndex (Finset.mem_univ _)
    have hhalf : slack ≤ design.weight lightIndex / 2 := min_le_right _ _
    linarith
  have hlt := neg_lt_chartObjective_of_isotropic_summedConic design hstressFree conic hconic
    hprobeNe hprobeZero hslackPos hslackLt
  have hcap : slack ≤ -chartObjective (chartPointOfDesign design) := min_le_left _ _
  linarith

/-- **The strict positivity at a negative chart value.** The summed conic of a stress-free
design with a negative chart objective is positive definite. This is
`SixThreeCrux.summedConic_posDef` without the crux. -/
theorem summedConic_posDef_of_chartObjective_neg (design : WeightedDesign 6 3)
    (hstressFree : IsStressFreeDesign design) (conic : Matrix (Fin 3) (Fin 3) ℝ)
    (hconic : IsSummedConic design conic)
    (hneg : chartObjective (chartPointOfDesign design) < 0) : conic.PosDef := by
  have hpsd := summedConic_posSemidef_of_chartObjective_nonpos design hstressFree conic hconic
    hneg.le
  have hherm : conic.IsHermitian := isHermitian_of_transpose_eq hconic.1
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun direction hne => ?_⟩
  rw [star_trivial]
  have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 direction
  rw [star_trivial] at hge
  refine lt_of_le_of_ne hge fun hzero => ?_
  exact absurd (chartObjective_nonneg_of_isotropic_summedConic design hstressFree conic hconic
    hne hzero.symm) (not_le.mpr hneg)

/-! ### The dominating triple -/

/-- A `(6,3)` design has a dominating triple when stress-freeness gives a nonnegative chart
objective. The walk `exists_dominating_sixThree_of_stress` gives the triple of a design
with a stress. -/
private theorem exists_dominating_of_stressFree_imp_nonneg (design : WeightedDesign 6 3)
    (hvalue : IsStressFreeDesign design → 0 ≤ chartObjective (chartPointOfDesign design)) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates design selected := by
  by_cases hstressFree : IsStressFreeDesign design
  · obtain ⟨selected, hcard, hdominates⟩ :=
      (zero_le_chartObjective_iff_exists_chartDominates (chartPointOfDesign design)).mp
        (hvalue hstressFree)
    exact ⟨selected, hcard, (dominates_iff_chartDominates design selected hcard).mpr hdominates⟩
  · unfold IsStressFreeDesign at hstressFree
    push Not at hstressFree
    obtain ⟨stress, hstress, hnonzero⟩ := hstressFree
    exact exists_dominating_sixThree_of_stress design hnonzero hstress

/-- **AN ISOTROPIC VECTOR GIVES A DOMINATING TRIPLE.** A `(6,3)` design that has a summed
conic with an isotropic vector has a dominating triple. The statement has no stress-free
hypothesis and no minimality hypothesis. -/
theorem exists_dominating_sixThree_of_isotropic_summedConic (design : WeightedDesign 6 3)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic design conic)
    {probe : Fin 3 → ℝ} (hprobeNe : probe ≠ 0) (hprobeZero : probe ⬝ᵥ (conic *ᵥ probe) = 0) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates design selected :=
  exists_dominating_of_stressFree_imp_nonneg design fun hstressFree =>
    chartObjective_nonneg_of_isotropic_summedConic design hstressFree conic hconic hprobeNe
      hprobeZero

/-- **A SUMMED CONIC THAT IS NOT POSITIVE DEFINITE GIVES A DOMINATING TRIPLE.** The
statement includes the indefinite conic and the singular semidefinite conic. The part of
the `(6,3)` cell without a proof is the design with a positive definite summed conic. -/
theorem exists_dominating_sixThree_of_not_posDef_summedConic (design : WeightedDesign 6 3)
    (conic : Matrix (Fin 3) (Fin 3) ℝ) (hconic : IsSummedConic design conic)
    (hnot : ¬ conic.PosDef) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates design selected :=
  exists_dominating_of_stressFree_imp_nonneg design fun hstressFree =>
    not_lt.mp fun hneg =>
      hnot (summedConic_posDef_of_chartObjective_neg design hstressFree conic hconic hneg)

/-- **RUNG ONE IS COMPLETED.** A `(6,3)` design with a summed conic that is the dyad of one
direction has a dominating triple. A companion of the direction is the isotropic vector. -/
theorem exists_dominating_sixThree_of_rankOne_summedConic (design : WeightedDesign 6 3)
    (direction : Fin 3 → ℝ) (hconic : IsSummedConic design (atomMatrix direction)) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates design selected := by
  have hdirectionNe : direction ≠ 0 := by
    intro hzero
    have hunit := dotProduct_self_eq_one_of_isSummedConic_atomMatrix hconic
    rw [hzero, zero_dotProduct] at hunit
    exact zero_ne_one hunit
  rcases companion_ne_zero_of_ne_zero hdirectionNe with hcompanion | hcompanion
  · refine exists_dominating_sixThree_of_isotropic_summedConic design _ hconic hcompanion ?_
    rw [dotProduct_atomMatrix_mulVec_probe, dotProduct_companionOne_eq_zero, sq, mul_zero]
  · refine exists_dominating_sixThree_of_isotropic_summedConic design _ hconic hcompanion ?_
    rw [dotProduct_atomMatrix_mulVec_probe, dotProduct_companionThree_eq_zero, sq, mul_zero]

/-! ### The planar target -/

/-- The lift of a planar design with zero weighted centroid. The atom of the point `w_c`
is `(w_c, 1)`. The plane frame equation, the zero centroid and the weight sum are the nine
entries of Parseval. -/
private def planarHeightLift (weight : Fin 6 → ℝ) (point : Fin 6 → Fin 2 → ℝ)
    (hpos : ∀ atomIndex, 0 < weight atomIndex) (hsum : (∑ atomIndex, weight atomIndex) = 1)
    (hcentroid : ∀ coordinate, (∑ atomIndex, weight atomIndex * point atomIndex coordinate) = 0)
    (hframe : ∀ rowIndex columnIndex, (∑ atomIndex, weight atomIndex * point atomIndex rowIndex
        * point atomIndex columnIndex) = if rowIndex = columnIndex then 1 else 0) :
    WeightedDesign 6 3 where
  atom := fun atomIndex => ![point atomIndex 0, point atomIndex 1, 1]
  weight := weight
  weight_pos := hpos
  weight_sum_one := hsum
  isParseval := by
    ext rowIndex colIndex
    rw [sum_smul_atomMatrix_apply]
    fin_cases rowIndex <;> fin_cases colIndex
    · simpa [mul_assoc] using hframe 0 0
    · simpa [mul_assoc] using hframe 0 1
    · simpa using hcentroid 0
    · simpa [mul_assoc] using hframe 1 0
    · simpa [mul_assoc] using hframe 1 1
    · simpa using hcentroid 1
    · simpa using hcentroid 0
    · simpa using hcentroid 1
    · simpa using hsum

/-- **THE PLANAR TARGET IS A THEOREM.** Each `(6,2)` design with zero weighted centroid has
one triple with a nonnegative Schur complement in all directions. The lifted design has
the dyad of `e₃` as a summed conic. The vector `e₁` is isotropic for that conic. -/
theorem planarZeroCentroidTarget : PlanarZeroCentroidTarget := by
  intro weight point hpos hsum hcentroid hframe
  classical
  set design : WeightedDesign 6 3 := planarHeightLift weight point hpos hsum hcentroid hframe
    with hdesign
  have hatom : ∀ atomIndex : Fin 6,
      design.atom atomIndex = ![point atomIndex 0, point atomIndex 1, 1] := fun _ => rfl
  have hconic : IsSummedConic design (atomMatrix ![0, 0, 1]) := by
    refine ⟨atomMatrix_transpose_eq _, fun atomIndex => ?_⟩
    rw [dotProduct_atomMatrix_mulVec_probe, hatom]
    simp
  have hprobeNe : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro hzero
    have hentry := congrFun hzero 0
    simp at hentry
  have hprobeZero :
      (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (atomMatrix ![0, 0, 1] *ᵥ ![1, 0, 0]) = 0 := by
    rw [dotProduct_atomMatrix_mulVec_probe]
    simp
  obtain ⟨selected, hcard, hdominates⟩ :=
    exists_dominating_sixThree_of_isotropic_summedConic design _ hconic hprobeNe hprobeZero
  obtain ⟨first, second, third, hfirstSecond, hfirstThird, hsecondThird, rfl⟩ :=
    Finset.card_eq_three.mp hcard
  refine ⟨first, second, third, hfirstSecond, hfirstThird, hsecondThird, fun direction => ?_⟩
  simp only [planarSchurForm]
  refine (schurScalar_nonneg_iff _ _).mp fun shift => ?_
  have hmoment := (dominates_iff_forall_moment_ge design _).mp hdominates
    ![direction 0, direction 1, shift]
  rw [Finset.sum_insert (by simp [hfirstSecond, hfirstThird]),
    Finset.sum_insert (by simp [hsecondThird]), Finset.sum_singleton] at hmoment
  simp only [momentCoord, hatom, Matrix.vec3_dotProduct, Fin.isValue, cons_val_zero,
    cons_val_one, cons_val, Nat.succ_eq_add_one, Nat.reduceAdd, one_mul] at hmoment
  simp only [Fin.sum_univ_two]
  linarith [hmoment]

end Gtz
