/-
# Transporting four-three split coefficients to the explicit chart profile

The explicit row `q_i` normalizes to an actual chart-tight direction of the
total triple omitting `i`.  Its transported physical null reads every atom in
that triple nontrivially.  The full four-set determinant makes the transverse
second invariant positive.  Consequently a vanishing physical adjugate
line-pair coefficient is exactly a vanishing chart split profile.
-/
import Gtz.Wave.FourThreeSplitProfileNullSpan
import Gtz.Wave.FiveThreePhysicalCostAssembly
import Gtz.Wave.NullProbeFourSetLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

noncomputable def fourThreeUnitNullRow
    (coVector : Fin 4 → ℝ) (excluded : Fin 4) : Fin 4 → ℝ :=
  normalizedDirection (fourThreeNullRow coVector excluded)

theorem fourThreeNullRow_ne_zero
    (weight coVector : Fin 4 → ℝ)
    (hpos : ∀ label, 0 < weight label)
    (hsum : ∑ label, weight label = 1)
    (hsq : ∀ label, 3*coVector label^2 = 1-weight label)
    (excluded : Fin 4) : fourThreeNullRow coVector excluded ≠ 0 := by
  have hc0 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 0
  have hc1 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 1
  have hc2 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 2
  have hc3 := fourThree_coVector_ne_zero weight coVector hpos hsum hsq 3
  intro hzero
  fin_cases excluded
  · have h := congrFun hzero 1
    simp [fourThreeNullRow, hc1] at h
  · have h := congrFun hzero 0
    simp [fourThreeNullRow, hc0] at h
  · have h := congrFun hzero 0
    simp [fourThreeNullRow, hc0] at h
  · have h := congrFun hzero 0
    simp [fourThreeNullRow, hc0] at h

/-- The normalized explicit row is tight on the triple omitting `excluded`. -/
theorem fourThreeUnitNullRow_isChartTight
    (design : WeightedDesign 4 3) (htie : IsTie design)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection design left right = coVector left*coVector right)
    (excluded : Fin 4) :
    IsChartTightDirection (projectionOfDesign design) design.weight 0
      (Finset.univ.erase excluded) (fourThreeUnitNullRow coVector excluded) := by
  have hcoDot : coVector ⬝ᵥ coVector = 1 := by
    simpa only [dotProduct] using hcoUnit
  have hprojection : projectionOfDesign design = 1-atomMatrix coVector := by
    ext row column
    have hentry := hcoEntry row column
    rw [complementProjection, Matrix.sub_apply] at hentry
    simp only [atomMatrix, Matrix.vecMulVec_apply, Matrix.sub_apply]
    linarith
  have hsq (label : Fin 4) :
      3*coVector label^2 = 1-design.weight label := by
    have hentry := hcoEntry label label
    have hleverage := leverage_of_isTie (by norm_num) design htie label
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hentry
    have hweightNe := (design.weight_pos label).ne'
    field_simp [hweightNe] at hentry
    norm_num at hentry ⊢
    nlinarith
  have hrawNe := fourThreeNullRow_ne_zero design.weight coVector
    design.weight_pos design.weight_sum_one hsq excluded
  have hcoRow := dotProduct_fourThreeNullRow_coVector
    design.weight coVector design.weight_pos design.weight_sum_one hsq excluded
  refine {
    isUnit := normalizedDirection_isUnit _ hrawNe
    hasSupport := ?_
    isTight := ?_ }
  · intro label hnotMem
    have heq : label = excluded := by
      by_contra hne
      exact hnotMem (by simp [hne])
    subst label
    rw [fourThreeUnitNullRow, normalizedDirection, Pi.smul_apply]
    simp [fourThreeNullRow]
  · intro label hmem
    have hne : label ≠ excluded := (Finset.mem_erase.mp hmem).1
    let raw := fourThreeNullRow coVector excluded
    have hcNe := fourThree_coVector_ne_zero design.weight coVector
      design.weight_pos design.weight_sum_one hsq label
    have hrawGap :
        (chartStationaryGap (projectionOfDesign design) design.weight *ᵥ raw)
          label = 0 := by
      rw [chartStationaryGap, hprojection, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Matrix.mulVec_diagonal,
        atomMatrix_mulVec_eq_smul, hcoRow, Pi.smul_apply, smul_eq_mul,
        raw, fourThreeNullRow,
        if_neg hne]
      field_simp [hcNe]
      nlinarith [hsq label]
    rw [fourThreeUnitNullRow, normalizedDirection,
      Matrix.mulVec_smul, Pi.smul_apply, hrawGap, smul_eq_mul, mul_zero,
      zero_mul]

/-- The chart null row reads the inserted atom at a nonzero value whenever
the target belongs to its triple. -/
theorem fourThreeUnitNullRow_reads_scaledAtom_nonzero
    (design : WeightedDesign 4 3) (htie : IsTie design)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection design left right = coVector left*coVector right)
    {target excluded : Fin 4} (hne : target ≠ excluded) :
    fourThreeUnitNullRow coVector excluded ⬝ᵥ
      (scaledAtomRows design *ᵥ design.atom target) ≠ 0 := by
  have hsq (label : Fin 4) :
      3*coVector label^2 = 1-design.weight label := by
    have hentry := hcoEntry label label
    have hleverage := leverage_of_isTie (by norm_num) design htie label
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hentry
    have hweightNe := (design.weight_pos label).ne'
    field_simp [hweightNe] at hentry
    norm_num at hentry ⊢
    nlinarith
  have htight := fourThreeUnitNullRow_isChartTight
    design htie coVector hcoUnit hcoEntry excluded
  let row := fourThreeUnitNullRow coVector excluded
  let scaled := scaledAtomRows design *ᵥ design.atom target
  have htargetMem : target ∈ (Finset.univ : Finset (Fin 4)).erase excluded := by
    simp [hne]
  have htightTarget := htight.isTight target htargetMem
  have hprojectionReading :
      (projectionOfDesign design *ᵥ row) target
        = design.weight target*row target := by
    rw [chartStationaryGap, Matrix.sub_mulVec] at htightTarget
    simp only [Pi.sub_apply, Matrix.mulVec_diagonal, zero_mul] at htightTarget
    change (projectionOfDesign design *ᵥ row) target
      - design.weight target*row target = 0 at htightTarget
    exact sub_eq_zero.mp htightTarget
  have hbridge : (projectionOfDesign design *ᵥ row) target
      = Real.sqrt (design.weight target)*(row ⬝ᵥ scaled) := by
    dsimp only [scaled]
    simp only [Matrix.mulVec, dotProduct, scaledAtomRows, Matrix.of_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro label _
    rw [projectionOfDesign_apply]
    have hscaledEntry :
        (∑ coordinate, Real.sqrt (design.weight label)
            * design.atom label coordinate * design.atom target coordinate)
          = Real.sqrt (design.weight label)
              * (design.atom label ⬝ᵥ design.atom target) := by
      rw [dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro coordinate _
      ring
    rw [hscaledEntry]
    rw [dotProduct_comm (design.atom target)]
    ring
  have hrowTarget : row target ≠ 0 := by
    have hrawNe := fourThree_coVector_ne_zero design.weight coVector
      design.weight_pos design.weight_sum_one hsq target
    change fourThreeUnitNullRow coVector excluded target ≠ 0
    rw [fourThreeUnitNullRow, normalizedDirection, Pi.smul_apply,
      fourThreeNullRow, if_neg hne]
    exact mul_ne_zero
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr
        (dotProduct_self_pos (fourThreeNullRow_ne_zero design.weight coVector
          design.weight_pos design.weight_sum_one hsq excluded))))
      (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hrawNe))
  have hrootPos := Real.sqrt_pos.mpr (design.weight_pos target)
  intro hzero
  rw [hbridge, hzero, mul_zero] at hprojectionReading
  exact hrowTarget ((mul_eq_zero.mp hprojectionReading.symm).resolve_left
    (design.weight_pos target).ne')

/-- A zero physical adjugate split coefficient is a zero explicit chart
profile. -/
theorem fourThreeSplitProfile_eq_zero_of_trace
    (design : WeightedDesign 4 3) (htie : IsTie design)
    (coVector : Fin 4 → ℝ)
    (hcoUnit : ∑ index, coVector index*coVector index = 1)
    (hcoEntry : ∀ left right,
      complementProjection design left right = coVector left*coVector right)
    {target excluded : Fin 4} (hne : target ≠ excluded)
    (velocity : Fin 3 → ℝ)
    (htrace : Matrix.trace
      ((subsetSum design ((Finset.univ : Finset (Fin 4)).erase excluded)-1).adjugate
        * linePairForm (design.atom target) velocity) = 0) :
    fourThreeSplitProfile design coVector target velocity excluded = 0 := by
  let selected : Finset (Fin 4) := Finset.univ.erase excluded
  have hcard : selected.card = 3 := by
    dsimp only [selected]
    rw [Finset.card_erase_of_mem (Finset.mem_univ excluded),
      Finset.card_univ, Fintype.card_fin]
  have htight := fourThreeUnitNullRow_isChartTight
    design htie coVector hcoUnit hcoEntry excluded
  let tightRow := fourThreeUnitNullRow coVector excluded
  let rawNull := chartTightDesignRawNull design selected hcard tightRow
  have hrawNe : rawNull ≠ 0 :=
    chartTightDesignRawNull_ne_zero design selected hcard tightRow htight
  let unitNull := unitize rawNull
  have hunit : unitNull ⬝ᵥ unitNull = 1 := unitize_dotProduct_self hrawNe
  have hrawNull : (subsetSum design selected-1) *ᵥ rawNull = 0 :=
    chartTightDesignRawNull_isNull design selected hcard tightRow htight
  have hnull : (subsetSum design selected-1) *ᵥ unitNull = 0 := by
    dsimp only [unitNull, unitize]
    rw [Matrix.mulVec_smul, hrawNull, smul_zero]
  have hexcluded : excluded ∉ selected := by simp [selected]
  have hinsert : insert excluded selected = Finset.univ := by
    ext label
    simp [selected]
  have hupdate : (subsetSum design selected-1)+atomMatrix (design.atom excluded)
      = subsetSum design Finset.univ-1 := by
    rw [← insertGap_eq_gap_add_atomMatrix design hexcluded, hinsert]
  have hfull : (subsetSum design Finset.univ-1).PosDef :=
    posDef_fullExcess design (by norm_num)
  have hdetUpdate := det_add_atomMatrix_of_unit_null
    (subsetSum_sub_one_transpose design selected) hnull hunit
      (design.atom excluded)
  rw [hupdate] at hdetUpdate
  have hproductPos : 0 < secondInvariantOfThree (subsetSum design selected-1)
      * (design.atom excluded ⬝ᵥ unitNull)^2 := by
    rw [← hdetUpdate]
    exact hfull.det_pos
  have he2 : 0 < secondInvariantOfThree (subsetSum design selected-1) := by
    nlinarith [sq_nonneg (design.atom excluded ⬝ᵥ unitNull)]
  have htargetRaw : design.atom target ⬝ᵥ rawNull ≠ 0 := by
    have hchart := fourThreeUnitNullRow_reads_scaledAtom_nonzero
      design htie coVector hcoUnit hcoEntry hne
    have htransport := dot_chartTightDesignRawNull_eq_dot_tightRow_scaledAtomRows
      design selected hcard tightRow (design.atom target) htight
    simpa only [selected, tightRow, rawNull] using htransport.trans_ne hchart
  have hrootPos : 0 < Real.sqrt (rawNull ⬝ᵥ rawNull) :=
    Real.sqrt_pos.mpr (dotProduct_self_pos hrawNe)
  have htargetUnit : design.atom target ⬝ᵥ unitNull ≠ 0 := by
    dsimp only [unitNull, unitize]
    rw [dotProduct_smul]
    exact mul_ne_zero (inv_ne_zero hrootPos.ne') htargetRaw
  have htraceFormula := trace_adjugate_mul_linePairForm_eq
    (subsetSum_sub_one_transpose design selected) hnull hunit
      (design.atom target) velocity
  have htrace' : Matrix.trace
      ((subsetSum design selected-1).adjugate
        * linePairForm (design.atom target) velocity) = 0 := by
    simpa only [selected] using htrace
  rw [htrace'] at htraceFormula
  have hvelocityUnit : velocity ⬝ᵥ unitNull = 0 := by
    have hproduct : (design.atom target ⬝ᵥ unitNull)
        * (velocity ⬝ᵥ unitNull) = 0 := by
      nlinarith
    exact (mul_eq_zero.mp hproduct).resolve_left htargetUnit
  have hvelocityRaw : velocity ⬝ᵥ rawNull = 0 := by
    dsimp only [unitNull, unitize] at hvelocityUnit
    rw [dotProduct_smul, smul_eq_mul] at hvelocityUnit
    exact (mul_eq_zero.mp hvelocityUnit).resolve_left
      (inv_ne_zero hrootPos.ne')
  have htransport := dot_chartTightDesignRawNull_eq_dot_tightRow_scaledAtomRows
    design selected hcard tightRow velocity htight
  rw [hvelocityRaw] at htransport
  rw [fourThreeSplitProfile, if_neg (Ne.symm hne)]
  have htightZero : tightRow ⬝ᵥ (scaledAtomRows design *ᵥ velocity) = 0 :=
    htransport.symm
  dsimp only [tightRow, fourThreeUnitNullRow, normalizedDirection] at htightZero
  rw [smul_dotProduct, smul_eq_mul] at htightZero
  have hrawRowNe := fourThreeNullRow_ne_zero design.weight coVector
    design.weight_pos design.weight_sum_one
    (fun label => by
      have hentry := hcoEntry label label
      have hleverage := leverage_of_isTie (by norm_num) design htie label
      rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
        projectionOfDesign_diagonal, hleverage] at hentry
      have hweightNe := (design.weight_pos label).ne'
      field_simp [hweightNe] at hentry
      norm_num at hentry ⊢
      nlinarith) excluded
  have hnormPos := Real.sqrt_pos.mpr (dotProduct_self_pos hrawRowNe)
  exact (mul_eq_zero.mp htightZero).resolve_left (inv_ne_zero hnormPos.ne')

end Gtz
