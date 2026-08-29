/-
# The genuine rank-two shadow of a raw defect boundary

The five surviving atoms on the spike boundary are not a rank-three
`WeightedDesign`: their moment is `I - sigma dd^T`.  Their two-coordinate
shadow perpendicular to the unit defect axis IS nevertheless an honest
rank-two weighted design with the same positive weights.  This module proves
that fact directly from the raw defect equation.

It also removes the last inappropriate use of a full `WeightedDesign` in the
strict-split extraction.  Proportional raw shadows with proportional axis
readings reconstruct proportional full atoms using only the orthonormal frame;
Parseval is irrelevant.  Thus raw primitivity supplies nonzero contrasts at
the actual defect boundary.
-/
import Gtz.Wave.SelectionDeterminantTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- A raw rank-one defect equation is ordinary Parseval after reading against
two vectors perpendicular to the defect axis. -/
theorem defectParseval_perpPair
    {size : ℕ} (atom : Fin size → (Fin 3 → ℝ)) (weight : Fin size → ℝ)
    {axis left right : Fin 3 → ℝ} (hleft : axis ⬝ᵥ left = 0) (sigma : ℝ)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix axis) :
    ∑ label, weight label
        * ((atom label ⬝ᵥ left) * (atom label ⬝ᵥ right))
      = left ⬝ᵥ right := by
  have hread := congrArg (fun form => left ⬝ᵥ (form *ᵥ right)) hparseval
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, atomMatrix_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
    Matrix.one_mulVec, dotProduct_sub] at hread
  have hatomComm : ∀ label : Fin size,
      left ⬝ᵥ atom label = atom label ⬝ᵥ left := by
    intro label
    exact dotProduct_comm _ _
  have hleftAxis : left ⬝ᵥ axis = 0 := by
    rw [dotProduct_comm]
    exact hleft
  simpa only [hatomComm, hleftAxis, zero_mul, mul_zero, sub_zero,
    mul_assoc, mul_comm] using hread

/-- The two-coordinate raw shadows resolve the rank-two identity. -/
theorem defectParseval_shadowParseval
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis) :
    ∑ label, weight label • atomMatrix (selectionRawShadow atom frame label)
      = 1 := by
  have haxisOne : frame.axis ⬝ᵥ frame.pOne = 0 := by
    rw [dotProduct_comm]
    exact frame.oneAxis
  have haxisTwo : frame.axis ⬝ᵥ frame.pTwo = 0 := by
    rw [dotProduct_comm]
    exact frame.twoAxis
  have h11 := defectParseval_perpPair atom weight haxisOne sigma hparseval
    (right := frame.pOne)
  have h12 := defectParseval_perpPair atom weight haxisOne sigma hparseval
    (right := frame.pTwo)
  have h21 := defectParseval_perpPair atom weight haxisTwo sigma hparseval
    (right := frame.pOne)
  have h22 := defectParseval_perpPair atom weight haxisTwo sigma hparseval
    (right := frame.pTwo)
  rw [frame.oneOne] at h11
  rw [frame.oneTwo] at h12
  have htwoOne : frame.pTwo ⬝ᵥ frame.pOne = 0 := by
    rw [dotProduct_comm]
    exact frame.oneTwo
  rw [htwoOne] at h21
  rw [frame.twoTwo] at h22
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, selectionRawShadow, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      not_false_eq_true]
  · simpa [mul_assoc] using h11
  · simpa [mul_assoc] using h12
  · simpa [mul_assoc] using h21
  · simpa [mul_assoc] using h22

/-- **THE RAW DEFECT SHADOW IS A GENUINE RANK-TWO WEIGHTED DESIGN.** -/
noncomputable def selectionDefectShadowDesign
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis) : WeightedDesign 5 2 where
  atom := selectionRawShadow atom frame
  weight := weight
  weight_pos := hweightPos
  weight_sum_one := hweightSum
  isParseval := defectParseval_shadowParseval atom weight frame sigma hparseval

@[simp] theorem selectionDefectShadowDesign_atom
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (label : Fin 5) :
    (selectionDefectShadowDesign atom weight frame sigma hweightPos hweightSum
      hparseval).atom label = selectionRawShadow atom frame label := rfl

@[simp] theorem selectionDefectShadowDesign_weight
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (label : Fin 5) :
    (selectionDefectShadowDesign atom weight frame sigma hweightPos hweightSum
      hparseval).weight label = weight label := rfl

/-- Proportional raw shadows cannot carry proportional axis readings when the
raw full atom family has no parallel pair. -/
theorem axisReading_ne_smul_of_rawShadow_smul_of_noParallel
    {size : ℕ} (atom : Fin size → (Fin 3 → ℝ)) (frame : AxisFrame)
    (hprimitive : ∀ (keptLabel dropLabel : Fin size) (ratio : ℝ),
      keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel)
    {firstLabel secondLabel : Fin size} (hdistinct : firstLabel ≠ secondLabel)
    (ratio : ℝ)
    (hshadow : ![atom secondLabel ⬝ᵥ frame.pOne,
          atom secondLabel ⬝ᵥ frame.pTwo]
      = ratio • ![atom firstLabel ⬝ᵥ frame.pOne,
          atom firstLabel ⬝ᵥ frame.pTwo]) :
    atom secondLabel ⬝ᵥ frame.axis
      ≠ ratio * (atom firstLabel ⬝ᵥ frame.axis) := by
  intro hheight
  have hsecondOne : atom secondLabel ⬝ᵥ frame.pOne
      = ratio * (atom firstLabel ⬝ᵥ frame.pOne) := by
    have hentry := congrFun hshadow 0
    simpa using hentry
  have hsecondTwo : atom secondLabel ⬝ᵥ frame.pTwo
      = ratio * (atom firstLabel ⬝ᵥ frame.pTwo) := by
    have hentry := congrFun hshadow 1
    simpa using hentry
  have hresolveFirst := orthonormalFrame_resolution frame.oneOne frame.twoTwo
    frame.axisAxis frame.oneTwo frame.oneAxis frame.twoAxis (atom firstLabel)
  have hresolveSecond := orthonormalFrame_resolution frame.oneOne frame.twoTwo
    frame.axisAxis frame.oneTwo frame.oneAxis frame.twoAxis (atom secondLabel)
  have hparallel : atom secondLabel = ratio • atom firstLabel := by
    rw [hresolveSecond, hsecondOne, hsecondTwo, hheight]
    conv_rhs => rw [hresolveFirst]
    module
  exact (hprimitive firstLabel secondLabel ratio hdistinct) hparallel

/-- **A POSITIVE RAW TWO-ATOM SHADOW CLASS HAS A STRICT SPLIT.** -/
theorem exists_twoWeight_orientedAxisSplit_of_raw_shadowClass
    {size : ℕ} (atom : Fin size → (Fin 3 → ℝ)) (weight : Fin size → ℝ)
    (frame : AxisFrame)
    (hweightPos : ∀ label, 0 < weight label)
    (hprimitive : ∀ (keptLabel dropLabel : Fin size) (ratio : ℝ),
      keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel)
    {firstLabel secondLabel : Fin size} (hdistinct : firstLabel ≠ secondLabel)
    (ratio total mean : ℝ)
    (hshadow : ![atom secondLabel ⬝ᵥ frame.pOne,
          atom secondLabel ⬝ᵥ frame.pTwo]
      = ratio • ![atom firstLabel ⬝ᵥ frame.pOne,
          atom firstLabel ⬝ᵥ frame.pTwo])
    (htotal : weight firstLabel + weight secondLabel = total)
    (hmean : weight firstLabel
          * (ratio * (atom firstLabel ⬝ᵥ frame.axis))
        + weight secondLabel * (atom secondLabel ⬝ᵥ frame.axis)
          = total*mean) :
    ∃ r contrast : ℝ, 0 < r ∧ r < 1 ∧ contrast ≠ 0
      ∧ ratio * (atom firstLabel ⬝ᵥ frame.axis)
          = mean + (1-r)*contrast
      ∧ atom secondLabel ⬝ᵥ frame.axis = mean-r*contrast := by
  have hreadingNe : atom secondLabel ⬝ᵥ frame.axis
      ≠ ratio * (atom firstLabel ⬝ᵥ frame.axis) :=
    axisReading_ne_smul_of_rawShadow_smul_of_noParallel
      atom frame hprimitive hdistinct ratio hshadow
  obtain ⟨r, contrast, hrzero, hrone, hfirst, hsecond⟩ :=
    exists_twoWeight_readingSplit
      (hweightPos firstLabel) (hweightPos secondLabel) htotal hmean
  have hcontrast : contrast ≠ 0 := by
    intro hzero
    apply hreadingNe
    simp [hzero] at hfirst hsecond
    exact hsecond.trans hfirst.symm
  exact ⟨r, contrast, hrzero, hrone, hcontrast, hfirst, hsecond⟩

/-- The raw strict split remains strict after a square-one global class
orientation. -/
theorem exists_twoWeight_fullyOrientedAxisSplit_of_raw_shadowClass
    {size : ℕ} (atom : Fin size → (Fin 3 → ℝ)) (weight : Fin size → ℝ)
    (frame : AxisFrame)
    (hweightPos : ∀ label, 0 < weight label)
    (hprimitive : ∀ (keptLabel dropLabel : Fin size) (ratio : ℝ),
      keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel)
    {firstLabel secondLabel : Fin size} (hdistinct : firstLabel ≠ secondLabel)
    (pairRatio classSign total rawMean : ℝ)
    (hclassSign : classSign^2 = 1)
    (hshadow : ![atom secondLabel ⬝ᵥ frame.pOne,
          atom secondLabel ⬝ᵥ frame.pTwo]
      = pairRatio • ![atom firstLabel ⬝ᵥ frame.pOne,
          atom firstLabel ⬝ᵥ frame.pTwo])
    (htotal : weight firstLabel + weight secondLabel = total)
    (hmean : weight firstLabel
          * (pairRatio * (atom firstLabel ⬝ᵥ frame.axis))
        + weight secondLabel * (atom secondLabel ⬝ᵥ frame.axis)
          = total*rawMean) :
    ∃ r contrast : ℝ, 0 < r ∧ r < 1 ∧ contrast ≠ 0
      ∧ classSign*pairRatio*(atom firstLabel ⬝ᵥ frame.axis)
          = classSign*rawMean + (1-r)*contrast
      ∧ classSign*(atom secondLabel ⬝ᵥ frame.axis)
          = classSign*rawMean-r*contrast := by
  obtain ⟨r, rawContrast, hrzero, hrone, hrawNe, hfirst, hsecond⟩ :=
    exists_twoWeight_orientedAxisSplit_of_raw_shadowClass
      atom weight frame hweightPos hprimitive hdistinct pairRatio total rawMean
      hshadow htotal hmean
  have hclassSignNe : classSign ≠ 0 := by
    intro hzero
    rw [hzero] at hclassSign
    norm_num at hclassSign
  refine ⟨r, classSign*rawContrast, hrzero, hrone,
    mul_ne_zero hclassSignNe hrawNe, ?_, ?_⟩
  · calc
      classSign*pairRatio*(atom firstLabel ⬝ᵥ frame.axis)
          = classSign*(pairRatio*(atom firstLabel ⬝ᵥ frame.axis)) := by ring
      _ = classSign*(rawMean+(1-r)*rawContrast) := by rw [hfirst]
      _ = classSign*rawMean+(1-r)*(classSign*rawContrast) := by ring
  · calc
      classSign*(atom secondLabel ⬝ᵥ frame.axis)
          = classSign*(rawMean-r*rawContrast) := by rw [hsecond]
      _ = classSign*rawMean-r*(classSign*rawContrast) := by ring

/-- The strict split in the exact orientation used by
`selectionRawOrientationSign`: the representative carries the class sign and
the second member carries class sign times member sign. -/
theorem exists_twoWeight_selectionOrientedSplit_of_raw_shadowClass
    {size : ℕ} (atom : Fin size → (Fin 3 → ℝ)) (weight : Fin size → ℝ)
    (frame : AxisFrame)
    (hweightPos : ∀ label, 0 < weight label)
    (hprimitive : ∀ (keptLabel dropLabel : Fin size) (ratio : ℝ),
      keptLabel ≠ dropLabel → atom dropLabel ≠ ratio • atom keptLabel)
    {firstLabel secondLabel : Fin size} (hdistinct : firstLabel ≠ secondLabel)
    (memberSign classSign total mean : ℝ)
    (hmemberSq : memberSign^2 = 1) (hclassSq : classSign^2 = 1)
    (hshadow : ![atom secondLabel ⬝ᵥ frame.pOne,
          atom secondLabel ⬝ᵥ frame.pTwo]
      = memberSign • ![atom firstLabel ⬝ᵥ frame.pOne,
          atom firstLabel ⬝ᵥ frame.pTwo])
    (htotal : weight firstLabel + weight secondLabel = total)
    (hmean : weight firstLabel
          * (classSign*(atom firstLabel ⬝ᵥ frame.axis))
        + weight secondLabel
          * (classSign*memberSign*(atom secondLabel ⬝ᵥ frame.axis))
          = total*mean) :
    ∃ r contrast : ℝ, 0 < r ∧ r < 1 ∧ contrast ≠ 0
      ∧ weight firstLabel = r*total
      ∧ weight secondLabel = (1-r)*total
      ∧ classSign*(atom firstLabel ⬝ᵥ frame.axis)
          = mean+(1-r)*contrast
      ∧ classSign*memberSign*(atom secondLabel ⬝ᵥ frame.axis)
          = mean-r*contrast := by
  obtain ⟨r, contrast, hrzero, hrone, hfirst, hsecond⟩ :=
    exists_twoWeight_readingSplit
      (hweightPos firstLabel) (hweightPos secondLabel) htotal hmean
  have hreadingNe : atom secondLabel ⬝ᵥ frame.axis
      ≠ memberSign*(atom firstLabel ⬝ᵥ frame.axis) :=
    axisReading_ne_smul_of_rawShadow_smul_of_noParallel
      atom frame hprimitive hdistinct memberSign hshadow
  have hclassNe : classSign ≠ 0 := by
    intro hzero
    rw [hzero] at hclassSq
    norm_num at hclassSq
  have hmemberNe : memberSign ≠ 0 := by
    intro hzero
    rw [hzero] at hmemberSq
    norm_num at hmemberSq
  have hcontrast : contrast ≠ 0 := by
    intro hzero
    have hfirstMean : classSign*(atom firstLabel ⬝ᵥ frame.axis) = mean := by
      simpa [hzero] using hfirst
    have hsecondMean : classSign*memberSign*(atom secondLabel ⬝ᵥ frame.axis)
        = mean := by
      simpa [hzero] using hsecond
    have horiented : classSign*(atom firstLabel ⬝ᵥ frame.axis)
        = classSign*memberSign*(atom secondLabel ⬝ᵥ frame.axis) :=
      hfirstMean.trans hsecondMean.symm
    have hfirstRaw : atom firstLabel ⬝ᵥ frame.axis
        = memberSign*(atom secondLabel ⬝ᵥ frame.axis) := by
      apply (mul_left_cancel₀ hclassNe)
      simpa [mul_assoc] using horiented
    apply hreadingNe
    calc
      atom secondLabel ⬝ᵥ frame.axis
          = memberSign^2*(atom secondLabel ⬝ᵥ frame.axis) := by rw [hmemberSq]; ring
      _ = memberSign*(atom firstLabel ⬝ᵥ frame.axis) := by rw [hfirstRaw]; ring
  have hmeanExpanded :
      weight firstLabel*(mean+(1-r)*contrast)
          + weight secondLabel*(mean-r*contrast) = total*mean := by
    rw [← hfirst, ← hsecond]
    exact hmean
  have hbalance :
      (weight firstLabel*(1-r)-weight secondLabel*r)*contrast = 0 := by
    calc
      _ = weight firstLabel*(mean+(1-r)*contrast)
          + weight secondLabel*(mean-r*contrast) - total*mean := by
            rw [← htotal]
            ring
      _ = 0 := by rw [hmeanExpanded]; ring
  have hcoefficient : weight firstLabel*(1-r)-weight secondLabel*r = 0 :=
    (mul_eq_zero.mp hbalance).resolve_right hcontrast
  have hfirstWeight : weight firstLabel = r*total := by
    nlinarith [htotal, hcoefficient]
  have hsecondWeight : weight secondLabel = (1-r)*total := by
    nlinarith [htotal, hcoefficient]
  exact ⟨r, contrast, hrzero, hrone, hcontrast,
    hfirstWeight, hsecondWeight, hfirst, hsecond⟩

/-- **REPRESENTATIVE CLASS DATA DETERMINE THE ENTIRE ORIENTED SHADOW GRAM.**

The canonical orientation theorem gives only the three representative norms
and pairings.  The two square-one member signs propagate those six values to
all twenty-five entries needed by the raw determinant transport. -/
theorem selectionRawOrientedShadow_gram_of_classData
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign a b g : ℝ)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (hbetaMember : selectionRawShadow atom frame (relabel 2)
      = betaMemberSign • selectionRawShadow atom frame (relabel 1))
    (hgammaMember : selectionRawShadow atom frame (relabel 4)
      = gammaMemberSign • selectionRawShadow atom frame (relabel 3))
    (halphaNorm : selectionRawShadow atom frame (relabel 0)
        ⬝ᵥ selectionRawShadow atom frame (relabel 0) = 1+a^2)
    (hbetaNorm : (betaClassSign • selectionRawShadow atom frame (relabel 1))
        ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 1)) = 1+b^2)
    (hgammaNorm : (gammaClassSign • selectionRawShadow atom frame (relabel 3))
        ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = 1+g^2)
    (halphaBeta : selectionRawShadow atom frame (relabel 0)
        ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 1)) = a*b)
    (halphaGamma : selectionRawShadow atom frame (relabel 0)
        ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = a*g)
    (hbetaGamma : (betaClassSign • selectionRawShadow atom frame (relabel 1))
        ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = -(b*g)) :
    ∀ left right : Fin 5,
      selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign left
        ⬝ᵥ selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign right
      = selectionStratumPlaneGram a b g
          (selectionStratumClass left) (selectionStratumClass right) := by
  have hbetaMemberOriented :
      (betaClassSign*betaMemberSign) • selectionRawShadow atom frame (relabel 2)
        = betaClassSign • selectionRawShadow atom frame (relabel 1) := by
    rw [hbetaMember]
    rw [smul_smul]
    apply congrArg (fun coefficient : ℝ =>
      coefficient • selectionRawShadow atom frame (relabel 1))
    calc
      (betaClassSign*betaMemberSign)*betaMemberSign
          = betaClassSign*(betaMemberSign^2) := by ring
      _ = betaClassSign := by rw [hbetaMemberSq]; ring
  have hgammaMemberOriented :
      (gammaClassSign*gammaMemberSign) • selectionRawShadow atom frame (relabel 4)
        = gammaClassSign • selectionRawShadow atom frame (relabel 3) := by
    rw [hgammaMember]
    rw [smul_smul]
    apply congrArg (fun coefficient : ℝ =>
      coefficient • selectionRawShadow atom frame (relabel 3))
    calc
      (gammaClassSign*gammaMemberSign)*gammaMemberSign
          = gammaClassSign*(gammaMemberSign^2) := by ring
      _ = gammaClassSign := by rw [hgammaMemberSq]; ring
  let alphaShadow := selectionRawShadow atom frame (relabel 0)
  let betaShadow := betaClassSign • selectionRawShadow atom frame (relabel 1)
  let gammaShadow := gammaClassSign • selectionRawShadow atom frame (relabel 3)
  have horiented : ∀ label : Fin 5,
      selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign label
        = ![alphaShadow, betaShadow, betaShadow, gammaShadow, gammaShadow] label := by
    intro label
    fin_cases label
    · simp [selectionRawOrientedShadow, selectionRawOrientationSign, alphaShadow]
    · simp [selectionRawOrientedShadow, selectionRawOrientationSign, betaShadow]
    · simpa [selectionRawOrientedShadow, selectionRawOrientationSign, betaShadow]
        using hbetaMemberOriented
    · simp [selectionRawOrientedShadow, selectionRawOrientationSign, gammaShadow]
    · simpa [selectionRawOrientedShadow, selectionRawOrientationSign, gammaShadow]
        using hgammaMemberOriented
  have hAA : alphaShadow ⬝ᵥ alphaShadow = 1+a^2 := halphaNorm
  have hBB : betaShadow ⬝ᵥ betaShadow = 1+b^2 := hbetaNorm
  have hGG : gammaShadow ⬝ᵥ gammaShadow = 1+g^2 := hgammaNorm
  have hAB : alphaShadow ⬝ᵥ betaShadow = a*b := halphaBeta
  have hAG : alphaShadow ⬝ᵥ gammaShadow = a*g := halphaGamma
  have hBG : betaShadow ⬝ᵥ gammaShadow = -(b*g) := hbetaGamma
  have hBA : betaShadow ⬝ᵥ alphaShadow = a*b := by
    rw [dotProduct_comm]
    exact hAB
  have hGA : gammaShadow ⬝ᵥ alphaShadow = a*g := by
    rw [dotProduct_comm]
    exact hAG
  have hGB : gammaShadow ⬝ᵥ betaShadow = -(b*g) := by
    rw [dotProduct_comm]
    exact hBG
  intro left right
  rw [horiented left, horiented right]
  fin_cases left <;> fin_cases right <;>
    simp only [selectionStratumPlaneGram, selectionStratumClass, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four]
  all_goals assumption

/-- **A POSITIVE CLASSIFIED DEFECT SHADOW ENTERS THE COMPLETE CANONICAL
PLANE CHART.**

Starting only from the raw defect equation, positivity of the five weights,
and the rank-two tie/cap classification of its genuine shadow design, this
theorem produces the canonical `(1,2,2)` relabeling, all four square-one
orientation signs, the three positive excess coordinates, the class leverage
laws, and the entire oriented `5 x 5` shadow Gram required by the determinant
transport. -/
theorem exists_selectionDefectCanonicalShadowData
    (atom : Fin 5 → (Fin 3 → ℝ)) (weight : Fin 5 → ℝ)
    (frame : AxisFrame) (sigma : ℝ)
    (hweightPos : ∀ label, 0 < weight label)
    (hweightSum : ∑ label, weight label = 1)
    (hparseval : ∑ label, weight label • atomMatrix (atom label)
      = 1 - sigma • atomMatrix frame.axis)
    (hshadowTie : IsTie (selectionDefectShadowDesign atom weight frame sigma
      hweightPos hweightSum hparseval))
    (hclassCap : ∀ pivot : Fin 5,
      (tieClass (selectionDefectShadowDesign atom weight frame sigma
        hweightPos hweightSum hparseval) pivot).card ≤ 2) :
    ∃ relabel : Equiv.Perm (Fin 5),
      ∃ a b g betaMemberSign gammaMemberSign betaClassSign gammaClassSign : ℝ,
        0 < a ∧ 0 < b ∧ 0 < g
          ∧ a^2+b^2+g^2+1 = 4*a^2*b^2*g^2
          ∧ betaMemberSign^2 = 1 ∧ gammaMemberSign^2 = 1
          ∧ betaClassSign^2 = 1 ∧ gammaClassSign^2 = 1
          ∧ selectionRawShadow atom frame (relabel 2)
              = betaMemberSign • selectionRawShadow atom frame (relabel 1)
          ∧ selectionRawShadow atom frame (relabel 4)
              = gammaMemberSign • selectionRawShadow atom frame (relabel 3)
          ∧ (2*a^2+1)*weight (relabel 0) = 1
          ∧ (2*b^2+1)*(weight (relabel 1)+weight (relabel 2)) = 1
          ∧ (2*g^2+1)*(weight (relabel 3)+weight (relabel 4)) = 1
          ∧ weight (relabel 0)
              + (weight (relabel 1)+weight (relabel 2))
              + (weight (relabel 3)+weight (relabel 4)) = 1
          ∧ ∀ left right : Fin 5,
            selectionRawOrientedShadow atom frame relabel betaMemberSign
                gammaMemberSign betaClassSign gammaClassSign left
              ⬝ᵥ selectionRawOrientedShadow atom frame relabel betaMemberSign
                gammaMemberSign betaClassSign gammaClassSign right
            = selectionStratumPlaneGram a b g
                (selectionStratumClass left) (selectionStratumClass right) := by
  let shadow := selectionDefectShadowDesign atom weight frame sigma
    hweightPos hweightSum hparseval
  have hshadowHeavy : ∀ label : Fin 5, 1 ≤ leverageOf (shadow.atom label) :=
    heavy_of_isTie shadow hshadowTie
  have hshadowNoStrict : NoStrictPair shadow :=
    noStrictPair_of_isTie shadow hshadowTie
  obtain ⟨relabel, halpha, hbeta, -, hgamma, -⟩ :=
    exists_two_two_one_tieClassPermutation shadow hshadowHeavy hshadowNoStrict hclassCap
  obtain ⟨a, b, g, betaClassSign, gammaClassSign,
      ha, hb, hg, haSq, hbSq, hgSq, hexcess,
      hbetaClassSq, hgammaClassSq, hAB, hAG, hBG⟩ :=
    exists_selectionCanonicalClass_orientation shadow hshadowTie relabel
      halpha hbeta hgamma
  obtain ⟨betaMemberSign, gammaMemberSign, hbetaMemberSq, hgammaMemberSq,
      hbetaMemberShadow, hgammaMemberShadow⟩ :=
    exists_selectionPairClass_memberSigns shadow hshadowTie relabel hbeta hgamma
  have hmemberBeta : selectionRawShadow atom frame (relabel 2)
      = betaMemberSign • selectionRawShadow atom frame (relabel 1) := by
    exact hbetaMemberShadow
  have hmemberGamma : selectionRawShadow atom frame (relabel 4)
      = gammaMemberSign • selectionRawShadow atom frame (relabel 3) := by
    exact hgammaMemberShadow
  obtain ⟨hclassAlphaRaw, hclassBetaRaw, hclassGammaRaw⟩ :=
    selectionClass_leverage_laws shadow hshadowTie relabel halpha hbeta hgamma
  have hclassAlpha : (2*a^2+1)*weight (relabel 0) = 1 := by
    rw [haSq]
    exact hclassAlphaRaw
  have hclassBeta : (2*b^2+1)*(weight (relabel 1)+weight (relabel 2)) = 1 := by
    rw [hbSq]
    exact hclassBetaRaw
  have hclassGamma : (2*g^2+1)*(weight (relabel 3)+weight (relabel 4)) = 1 := by
    rw [hgSq]
    exact hclassGammaRaw
  have hweightRelabel : ∑ label : Fin 5, weight (relabel label) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact hweightSum
  have hclassSum : weight (relabel 0)
      + (weight (relabel 1)+weight (relabel 2))
      + (weight (relabel 3)+weight (relabel 4)) = 1 := by
    simpa [Fin.sum_univ_five, add_assoc] using hweightRelabel
  have halphaNormShadow : shadow.atom (relabel 0) ⬝ᵥ shadow.atom (relabel 0)
      = 1+a^2 := by
    rw [← leverageOf_eq_dotProduct]
    dsimp [selectionAlphaClassExcess] at haSq
    nlinarith [haSq]
  have hbetaNormShadow : (betaClassSign • shadow.atom (relabel 1))
      ⬝ᵥ (betaClassSign • shadow.atom (relabel 1)) = 1+b^2 := by
    rw [← leverageOf_eq_dotProduct, leverageOf_smul, hbetaClassSq, one_mul]
    dsimp [selectionBetaClassExcess] at hbSq
    nlinarith [hbSq]
  have hgammaNormShadow : (gammaClassSign • shadow.atom (relabel 3))
      ⬝ᵥ (gammaClassSign • shadow.atom (relabel 3)) = 1+g^2 := by
    rw [← leverageOf_eq_dotProduct, leverageOf_smul, hgammaClassSq, one_mul]
    dsimp [selectionGammaClassExcess] at hgSq
    nlinarith [hgSq]
  have halphaNorm : selectionRawShadow atom frame (relabel 0)
      ⬝ᵥ selectionRawShadow atom frame (relabel 0) = 1+a^2 := by
    exact halphaNormShadow
  have hbetaNorm : (betaClassSign • selectionRawShadow atom frame (relabel 1))
      ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 1)) = 1+b^2 := by
    exact hbetaNormShadow
  have hgammaNorm : (gammaClassSign • selectionRawShadow atom frame (relabel 3))
      ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = 1+g^2 := by
    exact hgammaNormShadow
  have halphaBeta : selectionRawShadow atom frame (relabel 0)
      ⬝ᵥ (betaClassSign • selectionRawShadow atom frame (relabel 1)) = a*b := by
    simpa [selectionAlphaBetaPairing, shadow, selectionDefectShadowDesign,
      dotProduct_smul, smul_eq_mul]
      using hAB
  have halphaGamma : selectionRawShadow atom frame (relabel 0)
      ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = a*g := by
    simpa [selectionAlphaGammaPairing, shadow, selectionDefectShadowDesign,
      dotProduct_smul, smul_eq_mul]
      using hAG
  have hbetaGamma : (betaClassSign • selectionRawShadow atom frame (relabel 1))
      ⬝ᵥ (gammaClassSign • selectionRawShadow atom frame (relabel 3)) = -(b*g) := by
    simpa [selectionBetaGammaPairing, shadow, selectionDefectShadowDesign,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc, mul_comm,
      mul_left_comm]
      using hBG
  have hgram := selectionRawOrientedShadow_gram_of_classData atom frame relabel
    betaMemberSign gammaMemberSign betaClassSign gammaClassSign a b g
    hbetaMemberSq hgammaMemberSq hmemberBeta hmemberGamma
    halphaNorm hbetaNorm hgammaNorm halphaBeta halphaGamma hbetaGamma
  exact ⟨relabel, a, b, g, betaMemberSign, gammaMemberSign,
    betaClassSign, gammaClassSign, ha, hb, hg, hexcess,
    hbetaMemberSq, hgammaMemberSq, hbetaClassSq, hgammaClassSq,
    hmemberBeta, hmemberGamma, hclassAlpha, hclassBeta, hclassGamma,
    hclassSum, hgram⟩

end Gtz
