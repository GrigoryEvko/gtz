/-
# The four-atom raw defect face

This is the semantic consumer of `fourJaw_axisEnergy_lt_half`.  A positive
four-atom raw defect object whose plane shadow is a rank-two tie has canonical
class pattern `(alpha)(beta beta)(gamma)`.  The defect cross moment puts its
axis readings on the usual one-dimensional class ray, and the four distinct
triple refusals become the doubled-class and two line refusals of the scalar
four-jaw.  The jaw then forces the missing spike share above one half.
-/
import Gtz.Wave.SelectionFourClassData
import Gtz.Wave.SelectionFourJaw
import Gtz.Wave.SelectionDefectMomentData
import Gtz.Wave.SelectionCostBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The raw defect cross moment, for any finite number of atoms. -/
theorem defectParseval_rawPlaneShadow_cross {size : ℕ}
    (atom : Fin size → (Fin 3 → ℝ)) (weight : Fin size → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis) :
    ∑ label, (weight label * (atom label ⬝ᵥ frame.axis))
      • rawPlaneShadow atom frame label = 0 := by
  have hperpOne : frame.axis ⬝ᵥ frame.pOne = 0 := by
    rw [dotProduct_comm]
    exact frame.oneAxis
  have hperpTwo : frame.axis ⬝ᵥ frame.pTwo = 0 := by
    rw [dotProduct_comm]
    exact frame.twoAxis
  have hcrossOne := defectParseval_axisCross atom weight hperpOne sigma hparseval
  have hcrossTwo := defectParseval_axisCross atom weight hperpTwo sigma hparseval
  funext coordinate
  fin_cases coordinate
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      rawPlaneShadow, Matrix.cons_val_zero, Pi.zero_apply]
    simpa [mul_assoc] using hcrossOne
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      rawPlaneShadow, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
    simpa [mul_assoc] using hcrossTwo

/-- The two-weight reading chart, including the actual weight identities,
without assuming that the contrast is nonzero. -/
theorem exists_twoWeight_readingSplit_with_weights
    {firstWeight secondWeight total firstReading secondReading mean : ℝ}
    (hfirst : 0 < firstWeight) (hsecond : 0 < secondWeight)
    (htotal : firstWeight + secondWeight = total)
    (hmean : firstWeight * firstReading + secondWeight * secondReading
      = total * mean) :
    ∃ r contrast : ℝ, 0 < r ∧ r < 1
      ∧ firstWeight = r * total ∧ secondWeight = (1-r) * total
      ∧ firstReading = mean + (1-r) * contrast
      ∧ secondReading = mean - r * contrast := by
  have htotalPos : 0 < total := by linarith
  let r : ℝ := firstWeight / total
  let contrast : ℝ := firstReading - secondReading
  have hrPos : 0 < r := div_pos hfirst htotalPos
  have hrLt : r < 1 := by
    rw [div_lt_one htotalPos]
    linarith
  have hfirstWeight : firstWeight = r * total := by
    dsimp only [r]
    field_simp [ne_of_gt htotalPos]
  have hsecondWeight : secondWeight = (1-r) * total := by
    calc
      secondWeight = total - firstWeight := by linarith [htotal]
      _ = (1-r) * total := by rw [hfirstWeight]; ring
  refine ⟨r, contrast, hrPos, hrLt, hfirstWeight, hsecondWeight, ?_, ?_⟩
  · dsimp only [contrast]
    rw [← htotal] at hmean
    rw [hfirstWeight, hsecondWeight] at hmean
    have htotalNe := ne_of_gt htotalPos
    apply (mul_left_cancel₀ htotalNe)
    nlinarith
  · dsimp only [contrast]
    rw [← htotal] at hmean
    rw [hfirstWeight, hsecondWeight] at hmean
    have htotalNe := ne_of_gt htotalPos
    apply (mul_left_cancel₀ htotalNe)
    nlinarith

/-- A five-entry shadow obtained by repeating the third representative has
the fixed `(1,2,2)` selection Gram.  This small lemma keeps the semantic
capstone from unfolding the raw frame in all twenty-five entries. -/
theorem selectionShadowGram_of_representatives
    (shadow : Fin 5 → (Fin 2 → ℝ)) (alpha beta gamma : Fin 2 → ℝ)
    {a b g : ℝ}
    (hzero : shadow 0 = alpha) (hone : shadow 1 = beta)
    (htwo : shadow 2 = beta) (hthree : shadow 3 = gamma)
    (hfour : shadow 4 = gamma)
    (haa : alpha ⬝ᵥ alpha = 1+a^2) (hbb : beta ⬝ᵥ beta = 1+b^2)
    (hgg : gamma ⬝ᵥ gamma = 1+g^2)
    (hab : alpha ⬝ᵥ beta = a*b) (hag : alpha ⬝ᵥ gamma = a*g)
    (hbg : beta ⬝ᵥ gamma = -(b*g)) :
    ∀ i j : Fin 5, shadow i ⬝ᵥ shadow j
      = selectionStratumPlaneGram a b g
          (selectionStratumClass i) (selectionStratumClass j) := by
  have hshadow : shadow = ![alpha, beta, beta, gamma, gamma] := by
    funext i
    fin_cases i
    · exact hzero
    · exact hone
    · exact htwo
    · exact hthree
    · exact hfour
  rw [hshadow]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [selectionStratumPlaneGram, selectionStratumClass, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four]
  all_goals first
    | exact haa
    | exact hbb
    | exact hgg
    | exact hab
    | exact hag
    | exact hbg
    | rw [dotProduct_comm]; exact hab
    | rw [dotProduct_comm]; exact hag
    | rw [dotProduct_comm]; exact hbg
/-- **FOUR RAW DEFECT ATOMS FORCE SHARE ABOVE ONE HALF.** -/
theorem fourRawDefect_share_gt_half
    (atom : Fin 4 → (Fin 3 → ℝ)) (weight : Fin 4 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (hshadowTie : IsTie (rawDefectShadowDesign atom weight frame sigma
      hweightPos hweightSum hparseval))
    (hrefusal : ∀ first second third : Fin 4,
      first ≠ second → first ≠ third → second ≠ third →
        tripleGapDet (atom first) (atom second) (atom third) ≤ 0) :
    1 / 2 < sigma := by
  let shadow := rawDefectShadowDesign atom weight frame sigma
    hweightPos hweightSum hparseval
  obtain ⟨relabel, hclassAlpha, hclassBetaOne, hclassBetaTwo, hclassGamma⟩ :=
    exists_one_two_one_tieClassPermutation shadow hshadowTie
  have hheavy := heavy_of_isTie shadow hshadowTie
  have hnostrict := noStrictPair_of_isTie shadow hshadowTie
  let Ta : ℝ := weight (relabel 0)
  let Tb : ℝ := weight (relabel 1) + weight (relabel 2)
  let Tg : ℝ := weight (relabel 3)
  let ea : ℝ := leverageOf (shadow.atom (relabel 0)) - 1
  let eb : ℝ := leverageOf (shadow.atom (relabel 1)) - 1
  let eg : ℝ := leverageOf (shadow.atom (relabel 3)) - 1
  let cab : ℝ := shadow.atom (relabel 0) ⬝ᵥ shadow.atom (relabel 1)
  let cag : ℝ := shadow.atom (relabel 0) ⬝ᵥ shadow.atom (relabel 3)
  let cbg : ℝ := shadow.atom (relabel 1) ⬝ᵥ shadow.atom (relabel 3)
  have hTa : 0 < Ta := hweightPos (relabel 0)
  have hTb : 0 < Tb := add_pos (hweightPos (relabel 1)) (hweightPos (relabel 2))
  have hTg : 0 < Tg := hweightPos (relabel 3)
  have hsumRelabel : ∑ index : Fin 4, weight (relabel index) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact hweightSum
  have hclassSum : Ta + Tb + Tg = 1 := by
    simpa [Ta, Tb, Tg, Fin.sum_univ_four, add_assoc] using hsumRelabel
  have hselfAlpha := self_mem_tieClass shadow hheavy (relabel 0)
  have hselfBeta := self_mem_tieClass shadow hheavy (relabel 1)
  have hselfGamma := self_mem_tieClass shadow hheavy (relabel 3)
  have hclassARaw := two_leverage_sub_one_mul_classWeight shadow hheavy hnostrict
    (relabel 0) hselfAlpha
  have hclassBRaw := two_leverage_sub_one_mul_classWeight shadow hheavy hnostrict
    (relabel 1) hselfBeta
  have hclassGRaw := two_leverage_sub_one_mul_classWeight shadow hheavy hnostrict
    (relabel 3) hselfGamma
  have h12 : relabel 1 ≠ relabel 2 := relabel.injective.ne (by decide)
  rw [hclassAlpha, Finset.sum_singleton] at hclassARaw
  rw [hclassBetaOne, Finset.sum_pair h12] at hclassBRaw
  rw [hclassGamma, Finset.sum_singleton] at hclassGRaw
  change (2 * leverageOf (shadow.atom (relabel 0)) - 1)
    * weight (relabel 0) = 1 at hclassARaw
  change (2 * leverageOf (shadow.atom (relabel 1)) - 1)
    * (weight (relabel 1) + weight (relabel 2)) = 1 at hclassBRaw
  change (2 * leverageOf (shadow.atom (relabel 3)) - 1)
    * weight (relabel 3) = 1 at hclassGRaw
  have hclassA : (2*ea+1)*Ta = 1 := by
    dsimp only [ea, Ta]
    nlinarith only [hclassARaw]
  have hclassB : (2*eb+1)*Tb = 1 := by
    dsimp only [eb, Tb]
    nlinarith only [hclassBRaw]
  have hclassG : (2*eg+1)*Tg = 1 := by
    dsimp only [eg, Tg]
    nlinarith only [hclassGRaw]
  have hTaLt : Ta < 1 := by nlinarith only [hclassSum, hTb, hTg]
  have hTbLt : Tb < 1 := by nlinarith only [hclassSum, hTa, hTg]
  have hTgLt : Tg < 1 := by nlinarith only [hclassSum, hTa, hTb]
  have hea : 0 < ea := by
    by_contra hnot
    push Not at hnot
    have := mul_nonpos_of_nonpos_of_nonneg hnot hTa.le
    nlinarith only [hnot, hTa, hTaLt, hclassA, this]
  have heb : 0 < eb := by
    by_contra hnot
    push Not at hnot
    have := mul_nonpos_of_nonpos_of_nonneg hnot hTb.le
    nlinarith only [hnot, hTb, hTbLt, hclassB, this]
  have heg : 0 < eg := by
    by_contra hnot
    push Not at hnot
    have := mul_nonpos_of_nonpos_of_nonneg hnot hTg.le
    nlinarith only [hnot, hTg, hTgLt, hclassG, this]
  have h01 : relabel 1 ∉ tieClass shadow (relabel 0) := by
    rw [hclassAlpha]
    simp
  have h03 : relabel 3 ∉ tieClass shadow (relabel 0) := by
    rw [hclassAlpha]
    simp
  have h13 : relabel 3 ∉ tieClass shadow (relabel 1) := by
    rw [hclassBetaOne]
    simp
  have hcabSq : cab^2 = ea*eb :=
    sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
      shadow hshadowTie (relabel 0) (relabel 1) h01
  have hcagSq : cag^2 = ea*eg :=
    sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
      shadow hshadowTie (relabel 0) (relabel 3) h03
  have hcbgSq : cbg^2 = eb*eg :=
    sq_pairing_eq_excess_mul_excess_of_not_mem_tieClass
      shadow hshadowTie (relabel 1) (relabel 3) h13
  have hexcessRaw : 4*ea*eb*eg = ea+eb+eg+1 :=
    rankTwoClass_excess_relation hea heb heg hclassA hclassB hclassG hclassSum
  have hgramRaw := gram_three_fin_two_identity
    (shadow.atom (relabel 0)) (shadow.atom (relabel 1)) (shadow.atom (relabel 3))
  have hgram : (ea+1)*(eb+1)*(eg+1) + 2*cab*cag*cbg
      - (ea+1)*cbg^2 - (eb+1)*cag^2 - (eg+1)*cab^2 = 0 := by
    simpa [ea, eb, eg, cab, cag, cbg, leverageOf_eq_dotProduct] using hgramRaw
  have hproduct : cab*cag*cbg = -(ea*eb*eg) :=
    rankTwoClass_pairing_product hexcessRaw hcabSq hcagSq hcbgSq hgram
  obtain ⟨a, b, g, ha, hb, hg, ha2, hb2, hg2, hexcess⟩ :=
    exists_selectionSqrtExcesses hea heb heg hexcessRaw
  have hcabChart : cab^2 = a^2*b^2 := by rw [ha2, hb2]; exact hcabSq
  have hcagChart : cag^2 = a^2*g^2 := by rw [ha2, hg2]; exact hcagSq
  have hproductChart : cab*cag*cbg = -(a^2*b^2*g^2) := by
    rw [ha2, hb2, hg2]
    exact hproduct
  obtain ⟨betaClassSign, gammaClassSign, hbetaClassSq, hgammaClassSq,
      hAB, hAG, hBG⟩ :=
    exists_selectionClass_orientation ha hb hg hcabChart hcagChart hproductChart
  have hbetaMem : relabel 2 ∈ tieClass shadow (relabel 1) := by
    rw [hclassBetaOne]
    simp
  obtain ⟨betaMemberSign, hbetaMemberSq, hbetaMember⟩ :=
    exists_sq_eq_one_smul_of_mem_tieClass shadow hshadowTie hbetaMem
  have hnormA : shadow.atom (relabel 0) ⬝ᵥ shadow.atom (relabel 0) = 1+a^2 := by
    rw [← leverageOf_eq_dotProduct]
    dsimp only [ea] at ha2
    nlinarith only [ha2]
  have hnormB : (betaClassSign • shadow.atom (relabel 1))
      ⬝ᵥ (betaClassSign • shadow.atom (relabel 1)) = 1+b^2 := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hraw : shadow.atom (relabel 1) ⬝ᵥ shadow.atom (relabel 1)
        = 1+b^2 := by
      rw [← leverageOf_eq_dotProduct]
      dsimp only [eb] at hb2
      nlinarith only [hb2]
    nlinarith only [hbetaClassSq, hraw]
  have hnormG : (gammaClassSign • shadow.atom (relabel 3))
      ⬝ᵥ (gammaClassSign • shadow.atom (relabel 3)) = 1+g^2 := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hraw : shadow.atom (relabel 3) ⬝ᵥ shadow.atom (relabel 3)
        = 1+g^2 := by
      rw [← leverageOf_eq_dotProduct]
      dsimp only [eg] at hg2
      nlinarith only [hg2]
    nlinarith only [hgammaClassSq, hraw]
  have hpairAB : shadow.atom (relabel 0)
      ⬝ᵥ (betaClassSign • shadow.atom (relabel 1)) = a*b := by
    simpa [cab, dotProduct_smul, smul_eq_mul] using hAB
  have hpairAG : shadow.atom (relabel 0)
      ⬝ᵥ (gammaClassSign • shadow.atom (relabel 3)) = a*g := by
    simpa [cag, dotProduct_smul, smul_eq_mul] using hAG
  have hpairBG : (betaClassSign • shadow.atom (relabel 1))
      ⬝ᵥ (gammaClassSign • shadow.atom (relabel 3)) = -(b*g) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    dsimp only [cbg] at hBG
    nlinarith only [hBG]
  change rawPlaneShadow atom frame (relabel 2)
      = betaMemberSign • rawPlaneShadow atom frame (relabel 1) at hbetaMember
  change rawPlaneShadow atom frame (relabel 0)
      ⬝ᵥ rawPlaneShadow atom frame (relabel 0) = 1+a^2 at hnormA
  change (betaClassSign • rawPlaneShadow atom frame (relabel 1))
      ⬝ᵥ (betaClassSign • rawPlaneShadow atom frame (relabel 1)) = 1+b^2 at hnormB
  change (gammaClassSign • rawPlaneShadow atom frame (relabel 3))
      ⬝ᵥ (gammaClassSign • rawPlaneShadow atom frame (relabel 3)) = 1+g^2 at hnormG
  change rawPlaneShadow atom frame (relabel 0)
      ⬝ᵥ (betaClassSign • rawPlaneShadow atom frame (relabel 1)) = a*b at hpairAB
  change rawPlaneShadow atom frame (relabel 0)
      ⬝ᵥ (gammaClassSign • rawPlaneShadow atom frame (relabel 3)) = a*g at hpairAG
  change (betaClassSign • rawPlaneShadow atom frame (relabel 1))
      ⬝ᵥ (gammaClassSign • rawPlaneShadow atom frame (relabel 3)) = -(b*g) at hpairBG
  let height : Fin 4 → ℝ := fun label => atom label ⬝ᵥ frame.axis
  let Ma : ℝ := weight (relabel 0)*height (relabel 0)
  let Mb : ℝ := weight (relabel 1)*(betaClassSign*height (relabel 1))
    + weight (relabel 2)*(betaClassSign*betaMemberSign*height (relabel 2))
  let Mg : ℝ := weight (relabel 3)*(gammaClassSign*height (relabel 3))
  have hcross := defectParseval_rawPlaneShadow_cross atom weight frame sigma hparseval
  have hcrossRelabel : ∑ index : Fin 4,
      (weight (relabel index)*height (relabel index))
        • rawPlaneShadow atom frame (relabel index) = 0 := by
    exact (Equiv.sum_comp relabel (fun label =>
      (weight label*height label) • rawPlaneShadow atom frame label)).trans hcross
  have hshadowBeta : rawPlaneShadow atom frame (relabel 2)
      = betaMemberSign • rawPlaneShadow atom frame (relabel 1) := by
    exact hbetaMember
  have hvector :
      Ma • rawPlaneShadow atom frame (relabel 0)
        + Mb • (betaClassSign • rawPlaneShadow atom frame (relabel 1))
        + Mg • (gammaClassSign • rawPlaneShadow atom frame (relabel 3)) = 0 := by
    rw [Fin.sum_univ_four, hshadowBeta] at hcrossRelabel
    funext coordinate
    have hc := congrFun hcrossRelabel coordinate
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hc ⊢
    dsimp only [Ma, Mb, Mg]
    ring_nf
    rw [hbetaClassSq, hgammaClassSq]
    ring_nf
    simpa only [mul_assoc, mul_comm, mul_left_comm, add_assoc, add_comm,
      add_left_comm] using hc
  have hkernelA := congrArg
    (fun vec => rawPlaneShadow atom frame (relabel 0) ⬝ᵥ vec) hvector
  have hkernelB := congrArg
    (fun vec => (betaClassSign • rawPlaneShadow atom frame (relabel 1)) ⬝ᵥ vec)
    hvector
  have hkernelG := congrArg
    (fun vec => (gammaClassSign • rawPlaneShadow atom frame (relabel 3)) ⬝ᵥ vec)
    hvector
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_zero]
    at hkernelA hkernelB hkernelG
  have hAA : rawPlaneShadow atom frame (relabel 0)
      ⬝ᵥ rawPlaneShadow atom frame (relabel 0) = 1+a^2 := hnormA
  have hABs : betaClassSign * (rawPlaneShadow atom frame (relabel 0)
      ⬝ᵥ rawPlaneShadow atom frame (relabel 1)) = a*b := by
    simpa only [dotProduct_smul, smul_eq_mul] using hpairAB
  have hAGs : gammaClassSign * (rawPlaneShadow atom frame (relabel 0)
      ⬝ᵥ rawPlaneShadow atom frame (relabel 3)) = a*g := by
    simpa only [dotProduct_smul, smul_eq_mul] using hpairAG
  have hBAs : betaClassSign * (rawPlaneShadow atom frame (relabel 1)
      ⬝ᵥ rawPlaneShadow atom frame (relabel 0)) = a*b := by
    rw [dotProduct_comm]
    exact hABs
  have hBBs : betaClassSign * (betaClassSign
      * (rawPlaneShadow atom frame (relabel 1)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 1))) = 1+b^2 := by
    simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul] using hnormB
  have hBGs : gammaClassSign * (betaClassSign
      * (rawPlaneShadow atom frame (relabel 1)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 3))) = -(b*g) := by
    have h := hpairBG
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
    nlinarith only [h]
  have hGAs : gammaClassSign * (rawPlaneShadow atom frame (relabel 3)
      ⬝ᵥ rawPlaneShadow atom frame (relabel 0)) = a*g := by
    rw [dotProduct_comm]
    exact hAGs
  have hGBs : betaClassSign * (gammaClassSign
      * (rawPlaneShadow atom frame (relabel 3)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 1))) = -(b*g) := by
    rw [dotProduct_comm (rawPlaneShadow atom frame (relabel 3))]
    nlinarith only [hBGs]
  have hGGs : gammaClassSign * (gammaClassSign
      * (rawPlaneShadow atom frame (relabel 3)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 3))) = 1+g^2 := by
    simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul] using hnormG
  have hkernelFirst : (1+a^2)*Ma + a*b*Mb + a*g*Mg = 0 := by
    rw [hAA, hABs, hAGs] at hkernelA
    nlinarith only [hkernelA]
  have hkernelSecond : a*b*Ma + (1+b^2)*Mb - b*g*Mg = 0 := by
    change Ma*(betaClassSign*(rawPlaneShadow atom frame (relabel 1)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 0)))
      + Mb*(betaClassSign*(betaClassSign*(rawPlaneShadow atom frame (relabel 1)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 1))))
      + Mg*(gammaClassSign*(betaClassSign*(rawPlaneShadow atom frame (relabel 1)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 3)))) = 0 at hkernelB
    rw [hBAs, hBBs, hBGs] at hkernelB
    nlinarith only [hkernelB]
  have hkernelThird : a*g*Ma - b*g*Mb + (1+g^2)*Mg = 0 := by
    change Ma*(gammaClassSign*(rawPlaneShadow atom frame (relabel 3)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 0)))
      + Mb*(betaClassSign*(gammaClassSign*(rawPlaneShadow atom frame (relabel 3)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 1))))
      + Mg*(gammaClassSign*(gammaClassSign*(rawPlaneShadow atom frame (relabel 3)
        ⬝ᵥ rawPlaneShadow atom frame (relabel 3)))) = 0 at hkernelG
    rw [hGAs, hGBs, hGGs] at hkernelG
    nlinarith only [hkernelG]
  have hclassAChart : (2*a^2+1)*Ta = 1 := by rw [ha2]; exact hclassA
  have hclassBChart : (2*b^2+1)*Tb = 1 := by rw [hb2]; exact hclassB
  have hclassGChart : (2*g^2+1)*Tg = 1 := by rw [hg2]; exact hclassG
  obtain ⟨k, hmeanA, hmeanB, hmeanG⟩ :=
    exists_selectionOrientedMomentScale ha hb hg hTa hTb hTg
      hclassAChart hclassBChart hclassGChart hexcess
      hkernelFirst hkernelSecond hkernelThird
  have hheightA : height (relabel 0) = k*a := by
    have hcleared := (div_eq_iff (ne_of_gt hTa)).mp hmeanA
    dsimp only [Ma, Ta] at hcleared
    have hcancel : weight (relabel 0)*height (relabel 0)
        = weight (relabel 0)*(k*a) := by
      calc
        _ = (k*a)*weight (relabel 0) := hcleared
        _ = _ := by ring
    exact mul_left_cancel₀ (ne_of_gt (hweightPos (relabel 0))) hcancel
  have hmeanBCleared := (div_eq_iff (ne_of_gt hTb)).mp hmeanB
  have hbetaMean : weight (relabel 1)*(betaClassSign*height (relabel 1))
      + weight (relabel 2)*(betaClassSign*betaMemberSign*height (relabel 2))
        = Tb*(-(k*b)) := by
    exact hmeanBCleared.trans (by ring)
  obtain ⟨r, dl, hrzero, hrone, hweightOne, hweightTwo,
      hreadingOne, hreadingTwo⟩ :=
    exists_twoWeight_readingSplit_with_weights
      (hweightPos (relabel 1)) (hweightPos (relabel 2)) rfl hbetaMean
  have hheightG : gammaClassSign*height (relabel 3) = -(k*g) := by
    have hcleared := (div_eq_iff (ne_of_gt hTg)).mp hmeanG
    dsimp only [Mg, Tg] at hcleared
    have hcancel : weight (relabel 3)*(gammaClassSign*height (relabel 3))
        = weight (relabel 3)*(-(k*g)) := by
      calc
        _ = (-(k*g))*weight (relabel 3) := hcleared
        _ = _ := by ring
    exact mul_left_cancel₀ (ne_of_gt (hweightPos (relabel 3))) hcancel
  let ordered : Fin 5 → (Fin 3 → ℝ) :=
    ![atom (relabel 0), betaClassSign • atom (relabel 1),
      (betaClassSign*betaMemberSign) • atom (relabel 2),
      gammaClassSign • atom (relabel 3), gammaClassSign • atom (relabel 3)]
  have honeSq : (1 : ℝ)^2 = 1 := by norm_num
  have hbetaBothSq : (betaClassSign*betaMemberSign)^2 = 1 := by
    nlinarith only [hbetaClassSq, hbetaMemberSq]
  let orderedShadow : Fin 5 → (Fin 2 → ℝ) :=
    fun index => selectionRawOrientedShadow ordered frame (Equiv.refl _) 1 1 1 1 index
  let alphaShadow := rawPlaneShadow atom frame (relabel 0)
  let betaShadow := betaClassSign • rawPlaneShadow atom frame (relabel 1)
  let gammaShadow := gammaClassSign • rawPlaneShadow atom frame (relabel 3)
  have horderedZero : orderedShadow 0 = alphaShadow := by
    funext coordinate
    fin_cases coordinate <;>
      simp [orderedShadow, ordered, alphaShadow, selectionRawOrientedShadow,
        selectionRawOrientationSign, selectionRawShadow, rawPlaneShadow]
  have horderedOne : orderedShadow 1 = betaShadow := by
    funext coordinate
    fin_cases coordinate <;>
      simp [orderedShadow, ordered, betaShadow, selectionRawOrientedShadow,
        selectionRawOrientationSign, selectionRawShadow, rawPlaneShadow,
        smul_dotProduct]
  have horderedTwo : orderedShadow 2 = betaShadow := by
    funext coordinate
    have hm := congrFun hbetaMember coordinate
    fin_cases coordinate <;>
      simp [orderedShadow, ordered, betaShadow, selectionRawOrientedShadow,
        selectionRawOrientationSign, selectionRawShadow, rawPlaneShadow,
        smul_dotProduct] at hm ⊢ <;>
      rw [hm] <;> ring_nf <;> rw [hbetaMemberSq] <;> ring
  have horderedThree : orderedShadow 3 = gammaShadow := by
    funext coordinate
    fin_cases coordinate <;>
      simp [orderedShadow, ordered, gammaShadow, selectionRawOrientedShadow,
        selectionRawOrientationSign, selectionRawShadow, rawPlaneShadow,
        smul_dotProduct]
  have horderedFour : orderedShadow 4 = gammaShadow := by
    funext coordinate
    fin_cases coordinate <;>
      simp [orderedShadow, ordered, gammaShadow, selectionRawOrientedShadow,
        selectionRawOrientationSign, selectionRawShadow, rawPlaneShadow,
        smul_dotProduct]
  have hnormAlphaShadow : alphaShadow ⬝ᵥ alphaShadow = 1+a^2 := hnormA
  have hnormBetaShadow : betaShadow ⬝ᵥ betaShadow = 1+b^2 := hnormB
  have hnormGammaShadow : gammaShadow ⬝ᵥ gammaShadow = 1+g^2 := hnormG
  have hpairAlphaBeta : alphaShadow ⬝ᵥ betaShadow = a*b := hpairAB
  have hpairAlphaGamma : alphaShadow ⬝ᵥ gammaShadow = a*g := hpairAG
  have hpairBetaGamma : betaShadow ⬝ᵥ gammaShadow = -(b*g) := hpairBG
  have horderedShadowGram : ∀ i j : Fin 5,
      selectionRawOrientedShadow ordered frame (Equiv.refl _) 1 1 1 1 i
        ⬝ᵥ selectionRawOrientedShadow ordered frame (Equiv.refl _) 1 1 1 1 j
      = selectionStratumPlaneGram a b g
          (selectionStratumClass i) (selectionStratumClass j) := by
    exact selectionShadowGram_of_representatives orderedShadow alphaShadow betaShadow
      gammaShadow horderedZero horderedOne horderedTwo horderedThree horderedFour
      hnormAlphaShadow hnormBetaShadow hnormGammaShadow hpairAlphaBeta
      hpairAlphaGamma hpairBetaGamma
  have horderedReading : ∀ index : Fin 5,
      selectionRawOrientationSign 1 1 1 1 index
          * (ordered (Equiv.refl _ index) ⬝ᵥ frame.axis)
        = selectionStratumReading a b g k dl 0 r 0 index := by
    intro index
    fin_cases index
    · simpa [ordered, selectionRawOrientationSign, selectionStratumReading,
        height] using hheightA
    · simpa [ordered, selectionRawOrientationSign, selectionStratumReading,
        height, smul_dotProduct] using hreadingOne
    · simpa [ordered, selectionRawOrientationSign, selectionStratumReading,
        height, smul_dotProduct, mul_assoc] using hreadingTwo
    · simpa [ordered, selectionRawOrientationSign, selectionStratumReading,
        height, smul_dotProduct] using hheightG
    · simpa [ordered, selectionRawOrientationSign, selectionStratumReading,
        height, smul_dotProduct] using hheightG
  have htransport := tripleGapDet_eq_selectionStratumTripleDet ordered frame
    (Equiv.refl _) 1 1 1 1 a b g k dl 0 r 0
    honeSq honeSq honeSq honeSq horderedShadowGram horderedReading
  have hne01 : relabel 0 ≠ relabel 1 := relabel.injective.ne (by decide)
  have hne02 : relabel 0 ≠ relabel 2 := relabel.injective.ne (by decide)
  have hne03 : relabel 0 ≠ relabel 3 := relabel.injective.ne (by decide)
  have hne12 : relabel 1 ≠ relabel 2 := relabel.injective.ne (by decide)
  have hne13 : relabel 1 ≠ relabel 3 := relabel.injective.ne (by decide)
  have hne23 : relabel 2 ≠ relabel 3 := relabel.injective.ne (by decide)
  have horientBeta : tripleGapDet (ordered 0) (ordered 1) (ordered 2)
      = tripleGapDet (atom (relabel 0)) (atom (relabel 1)) (atom (relabel 2)) := by
    simpa [ordered] using
      (tripleGapDet_smul_sq_one honeSq hbetaClassSq hbetaBothSq
        (first := atom (relabel 0)) (second := atom (relabel 1))
        (third := atom (relabel 2)))
  have horientLineOne : tripleGapDet (ordered 0) (ordered 1) (ordered 3)
      = tripleGapDet (atom (relabel 0)) (atom (relabel 1)) (atom (relabel 3)) := by
    simpa [ordered] using
      (tripleGapDet_smul_sq_one honeSq hbetaClassSq hgammaClassSq
        (first := atom (relabel 0)) (second := atom (relabel 1))
        (third := atom (relabel 3)))
  have horientLineTwo : tripleGapDet (ordered 0) (ordered 2) (ordered 3)
      = tripleGapDet (atom (relabel 0)) (atom (relabel 2)) (atom (relabel 3)) := by
    simpa [ordered] using
      (tripleGapDet_smul_sq_one honeSq hbetaBothSq hgammaClassSq
        (first := atom (relabel 0)) (second := atom (relabel 2))
        (third := atom (relabel 3)))
  have htransportBeta := htransport 0 1 2
  rw [selectionStratumTripleDet_zero_one_two] at htransportBeta
  have htransportLineOne := htransport 0 1 3
  rw [selectionStratumTripleDet_zero_one_three _ _ _ _ _ _ _ _ hexcess]
    at htransportLineOne
  norm_num at htransportLineOne
  have htransportLineTwo := htransport 0 2 3
  rw [selectionStratumTripleDet_zero_two_three _ _ _ _ _ _ _ _ hexcess]
    at htransportLineTwo
  norm_num at htransportLineTwo
  have htransportBeta' : tripleGapDet (ordered 0) (ordered 1) (ordered 2)
      = stratumWDet a b k dl r := by simpa using htransportBeta
  have htransportLineOne' : tripleGapDet (ordered 0) (ordered 1) (ordered 3)
      = stratumLineDet a b g k ((1-r)*dl) 0 := by simpa using htransportLineOne
  have htransportLineTwo' : tripleGapDet (ordered 0) (ordered 2) (ordered 3)
      = stratumLineDet a b g k (-r*dl) 0 := by
    convert htransportLineTwo using 1 <;> ring
  have hbetaRef : stratumWDet a b k dl r ≤ 0 := by
    calc
      _ = tripleGapDet (ordered 0) (ordered 1) (ordered 2) := htransportBeta'.symm
      _ = tripleGapDet (atom (relabel 0)) (atom (relabel 1))
          (atom (relabel 2)) := horientBeta
      _ ≤ 0 := hrefusal (relabel 0) (relabel 1) (relabel 2) hne01 hne02 hne12
  have hlineOne : stratumLineDet a b g k ((1-r)*dl) 0 ≤ 0 := by
    calc
      _ = tripleGapDet (ordered 0) (ordered 1) (ordered 3) := htransportLineOne'.symm
      _ = tripleGapDet (atom (relabel 0)) (atom (relabel 1))
          (atom (relabel 3)) := horientLineOne
      _ ≤ 0 := hrefusal (relabel 0) (relabel 1) (relabel 3) hne01 hne03 hne13
  have hlineTwo : stratumLineDet a b g k (-r*dl) 0 ≤ 0 := by
    calc
      _ = tripleGapDet (ordered 0) (ordered 2) (ordered 3) := htransportLineTwo'.symm
      _ = tripleGapDet (atom (relabel 0)) (atom (relabel 2))
          (atom (relabel 3)) := horientLineTwo
      _ ≤ 0 := hrefusal (relabel 0) (relabel 2) (relabel 3) hne02 hne03 hne23
  have hjaw := fourJaw_axisEnergy_lt_half ha hb hg hrzero.le hrone.le
    hexcess hbetaRef hlineOne hlineTwo
  have haxis := defectParseval_axisEnergy atom weight frame.axisAxis sigma hparseval
  have haxisRelabel : ∑ index : Fin 4,
      weight (relabel index)*(height (relabel index))^2 = 1-sigma := by
    calc
      _ = ∑ label : Fin 4, weight label*(height label)^2 :=
        Equiv.sum_comp relabel (fun label => weight label*(height label)^2)
      _ = 1-sigma := haxis
  have hreadingOneSq : height (relabel 1)^2
      = (-(k*b)+(1-r)*dl)^2 := by
    have hs := congrArg (fun value : ℝ => value^2) hreadingOne
    simpa [mul_pow, hbetaClassSq] using hs
  have hreadingTwoSq : height (relabel 2)^2
      = (-(k*b)-r*dl)^2 := by
    have hs := congrArg (fun value : ℝ => value^2) hreadingTwo
    simpa [mul_pow, hbetaClassSq, hbetaMemberSq] using hs
  have hheightGSq : height (relabel 3)^2 = (-(k*g))^2 := by
    have hs := congrArg (fun value : ℝ => value^2) hheightG
    simpa [mul_pow, hgammaClassSq] using hs
  rw [Fin.sum_univ_four, hheightA, hreadingOneSq, hreadingTwoSq,
    hheightGSq] at haxisRelabel
  have haxisChart : Ta*(k*a)^2
      + r*Tb*(-(k*b)+(1-r)*dl)^2
      + (1-r)*Tb*(-(k*b)-r*dl)^2
      + Tg*(-(k*g))^2 = 1-sigma := by
    dsimp only [Ta, Tb, Tg]
    rw [← hweightOne, ← hweightTwo]
    exact haxisRelabel
  have hchartEnergy := selectionStratum_axisEnergy_eq hclassAChart hclassBChart
    hclassGChart hclassSum (k := k) (dl := dl) (et := 0) (r1 := r) (r3 := 0)
  have henergy : k^2 + Tb*r*(1-r)*dl^2 = 1-sigma := by
    norm_num at hchartEnergy
    nlinarith only [haxisChart, hchartEnergy]
  have hTbEq : Tb = 1/(2*b^2+1) := by
    have hden : 0 < 2*b^2+1 := by positivity
    rw [eq_div_iff (ne_of_gt hden)]
    nlinarith only [hclassBChart]
  rw [hTbEq] at henergy
  have henergy' : k^2 + r*(1-r)*dl^2/(2*b^2+1) = 1-sigma := by
    convert henergy using 1 <;> ring
  linarith only [hjaw, henergy']

end Gtz
