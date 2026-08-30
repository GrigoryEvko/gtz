/-
# The raw primitive-tie form of the four-block equality alternative

The six-case theorem is proved in the unit coordinates of a positive
four-block.  This module pulls it through an arbitrary congruence whitener and
then discharges every local hypothesis from an actual primitive `(6,3)` tie.

Its public capstone has no matrix gauge, orientation, dependency coefficients,
or inverse-shell assumptions: a positive four-set whose four erasures are
weak dominators forces the two complementary atoms into one of six explicit
raw circuit-diagonal incidence patterns.
-/
import Gtz.Wave.FourBlockEqualityOriented
import Gtz.Wave.AllHeavyWedgeCollapse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- Triple-bracket zero is invariant under an invertible common congruence. -/
theorem tripleBracket_transpose_mulVec_eq_zero_iff
    (P : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit P.det)
    (first second third : Fin 3 → ℝ) :
    tripleBracket (Pᵀ *ᵥ first) (Pᵀ *ᵥ second) (Pᵀ *ᵥ third) = 0
      ↔ tripleBracket first second third = 0 := by
  rw [tripleBracket_transpose_mulVec]
  constructor
  · intro hzero
    exact (mul_eq_zero.mp hzero).resolve_right hunit.ne_zero
  · intro hzero
    rw [hzero, zero_mul]

/-- An invertible common congruence preserves strict pair independence. -/
theorem pairGramDet_pos_transpose_mulVec_of_pos
    (P : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit P.det)
    (left right : Fin 3 → ℝ) (hpair : 0 < pairGramDet left right) :
    0 < pairGramDet (Pᵀ *ᵥ left) (Pᵀ *ᵥ right) := by
  have hPTUnit : IsUnit Pᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact hunit
  have hinjective : Function.Injective Pᵀ.mulVec :=
    Matrix.mulVec_injective_of_isUnit hPTUnit
  have hleftNe : left ≠ 0 := by
    intro hzero
    rw [hzero] at hpair
    simp [pairGramDet] at hpair
  have hnormalizedLeftNe : Pᵀ *ᵥ left ≠ 0 := by
    intro hzero
    apply hleftNe
    apply hinjective
    rw [Matrix.mulVec_zero]
    exact hzero
  have hnonneg := pairGramDet_nonneg (Pᵀ *ᵥ left) (Pᵀ *ᵥ right)
  refine lt_of_le_of_ne hnonneg ?_
  intro hzeroSymm
  have hzero : pairGramDet (Pᵀ *ᵥ left) (Pᵀ *ᵥ right) = 0 :=
    hzeroSymm.symm
  obtain ⟨ratio, hparallel⟩ :=
    exists_smul_of_pairGramDet_eq_zero hnormalizedLeftNe hzero
  have hrawParallel : right = ratio • left := by
    apply hinjective
    rw [Matrix.mulVec_smul]
    exact hparallel
  rw [hrawParallel, pairGramDet_smul_self] at hpair
  linarith

/-- **THE RAW FOUR-BLOCK EQUALITY ALTERNATIVE.**  An arbitrary positive
four-block with all six vectors on its inverse unit shell is congruent to the
unit theorem.  If both outside atoms refuse all exchanges and all raw pairs
are independent, their raw pair planes choose one of six distinct patterns. -/
theorem two_outside_fourBlock_inverseShell_distinct_pairPlanes
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hshell : ∀ index, atom index ⬝ᵥ
      (((∑ other, atomMatrix (atom other))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ atom index) = 1)
    (left right : Fin 3 → ℝ)
    (hleftShell : left ⬝ᵥ
      (((∑ index, atomMatrix (atom index))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ left) = 1)
    (hrightShell : right ⬝ᵥ
      (((∑ index, atomMatrix (atom index))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ right) = 1)
    (hrefusalLeft : ∀ first second, first ≠ second →
      ¬ (((∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ))
        + atomMatrix left - atomMatrix (atom first)
        - atomMatrix (atom second)).PosDef)
    (hrefusalRight : ∀ first second, first ≠ second →
      ¬ (((∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ))
        + atomMatrix right - atomMatrix (atom first)
        - atomMatrix (atom second)).PosDef)
    (hblockPair : ∀ first second, first ≠ second →
      0 < pairGramDet (atom first) (atom second))
    (hleftPair : ∀ index, 0 < pairGramDet (atom index) left)
    (hrightPair : ∀ index, 0 < pairGramDet (atom index) right)
    (houtsidePair : 0 < pairGramDet left right) :
    ((tripleBracket (atom 0) (atom 1) left = 0 ∧
        tripleBracket (atom 2) (atom 3) left = 0) ∧
      (tripleBracket (atom 0) (atom 2) right = 0 ∧
        tripleBracket (atom 1) (atom 3) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 1) left = 0 ∧
        tripleBracket (atom 2) (atom 3) left = 0) ∧
      (tripleBracket (atom 0) (atom 3) right = 0 ∧
        tripleBracket (atom 1) (atom 2) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 2) left = 0 ∧
        tripleBracket (atom 1) (atom 3) left = 0) ∧
      (tripleBracket (atom 0) (atom 1) right = 0 ∧
        tripleBracket (atom 2) (atom 3) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 2) left = 0 ∧
        tripleBracket (atom 1) (atom 3) left = 0) ∧
      (tripleBracket (atom 0) (atom 3) right = 0 ∧
        tripleBracket (atom 1) (atom 2) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 3) left = 0 ∧
        tripleBracket (atom 1) (atom 2) left = 0) ∧
      (tripleBracket (atom 0) (atom 1) right = 0 ∧
        tripleBracket (atom 2) (atom 3) right = 0)) ∨
    ((tripleBracket (atom 0) (atom 3) left = 0 ∧
        tripleBracket (atom 1) (atom 2) left = 0) ∧
      (tripleBracket (atom 0) (atom 2) right = 0 ∧
        tripleBracket (atom 1) (atom 3) right = 0)) := by
  let form : Matrix (Fin 3) (Fin 3) ℝ :=
    (∑ index, atomMatrix (atom index)) - 1
  obtain ⟨whitener, hwhitenerUnit, hwhiten⟩ := exists_congruence_to_one hgap
  have hwhitenForm : whitenerᵀ * form * whitener = 1 := by
    simpa only [form] using hwhiten
  have hwhitenerInv : whitener * whitenerᵀ = form⁻¹ :=
    mul_transpose_eq_inv_of_congruence_to_one hwhitenerUnit hwhitenForm
  let normalized : Fin 4 → (Fin 3 → ℝ) := fun index => whitenerᵀ *ᵥ atom index
  let normalizedLeft : Fin 3 → ℝ := whitenerᵀ *ᵥ left
  let normalizedRight : Fin 3 → ℝ := whitenerᵀ *ᵥ right
  have hnormalizedUnit : ∀ index,
      normalized index ⬝ᵥ normalized index = 1 := by
    intro index
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ atom index) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using hshell index
  have hnormalizedLeftUnit : normalizedLeft ⬝ᵥ normalizedLeft = 1 := by
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ left) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using hleftShell
  have hnormalizedRightUnit : normalizedRight ⬝ᵥ normalizedRight = 1 := by
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ right) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using hrightShell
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
  have hformSymm : formᵀ = form := by
    simpa only [form] using PosDef.transpose_eq hgap
  have hallNormalizedLeft : ∀ first second, first ≠ second →
      (normalized first ⬝ᵥ normalized second)
        * (2 * (normalized first ⬝ᵥ normalizedLeft)
              * (normalized second ⬝ᵥ normalizedLeft)
          - 2 * (normalized first ⬝ᵥ normalized second)) ≤ 0 := by
    intro first second hne
    by_contra hnotLe
    have hscalarPos := lt_of_not_ge hnotLe
    have hread : normalized first ⬝ᵥ normalizedLeft ≠ 0 := by
      intro hzero
      rw [hzero] at hscalarPos
      nlinarith [sq_nonneg (normalized first ⬝ᵥ normalized second)]
    have hstrictNormalized :=
      (posDef_one_add_atomMatrix_sub_two_unit_iff_scalar_pos
        normalizedLeft (normalized first) (normalized second)
        (hnormalizedUnit first) (hnormalizedUnit second) hread).mpr (by
          simpa only [hnormalizedLeftUnit, one_add_one_eq_two] using hscalarPos)
    let exchange : Matrix (Fin 3) (Fin 3) ℝ :=
      form + atomMatrix left - atomMatrix (atom first) - atomMatrix (atom second)
    have hexchangeSymm : exchangeᵀ = exchange := by
      simp only [exchange, Matrix.transpose_sub, Matrix.transpose_add,
        hformSymm, transpose_atomMatrix]
    have hcongrShape : whitenerᵀ * exchange * whitener
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix normalizedLeft
            - atomMatrix (normalized first) - atomMatrix (normalized second) := by
      simp only [exchange, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, transpose_mul_atomMatrix_mul, normalized, normalizedLeft]
      rw [hwhitenForm]
    have hstrictRaw : exchange.PosDef :=
      (posDef_congr_right hexchangeSymm hwhitenerUnit).mpr
        (hcongrShape ▸ hstrictNormalized)
    exact hrefusalLeft first second hne
      (by simpa only [form, exchange] using hstrictRaw)
  have hallNormalizedRight : ∀ first second, first ≠ second →
      (normalized first ⬝ᵥ normalized second)
        * (2 * (normalized first ⬝ᵥ normalizedRight)
              * (normalized second ⬝ᵥ normalizedRight)
          - 2 * (normalized first ⬝ᵥ normalized second)) ≤ 0 := by
    intro first second hne
    by_contra hnotLe
    have hscalarPos := lt_of_not_ge hnotLe
    have hread : normalized first ⬝ᵥ normalizedRight ≠ 0 := by
      intro hzero
      rw [hzero] at hscalarPos
      nlinarith [sq_nonneg (normalized first ⬝ᵥ normalized second)]
    have hstrictNormalized :=
      (posDef_one_add_atomMatrix_sub_two_unit_iff_scalar_pos
        normalizedRight (normalized first) (normalized second)
        (hnormalizedUnit first) (hnormalizedUnit second) hread).mpr (by
          simpa only [hnormalizedRightUnit, one_add_one_eq_two] using hscalarPos)
    let exchange : Matrix (Fin 3) (Fin 3) ℝ :=
      form + atomMatrix right - atomMatrix (atom first) - atomMatrix (atom second)
    have hexchangeSymm : exchangeᵀ = exchange := by
      simp only [exchange, Matrix.transpose_sub, Matrix.transpose_add,
        hformSymm, transpose_atomMatrix]
    have hcongrShape : whitenerᵀ * exchange * whitener
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix normalizedRight
            - atomMatrix (normalized first) - atomMatrix (normalized second) := by
      simp only [exchange, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, transpose_mul_atomMatrix_mul, normalized, normalizedRight]
      rw [hwhitenForm]
    have hstrictRaw : exchange.PosDef :=
      (posDef_congr_right hexchangeSymm hwhitenerUnit).mpr
        (hcongrShape ▸ hstrictNormalized)
    exact hrefusalRight first second hne
      (by simpa only [form, exchange] using hstrictRaw)
  have hnormalizedBlockPair : ∀ first second, first ≠ second →
      0 < pairGramDet (normalized first) (normalized second) := by
    intro first second hne
    exact pairGramDet_pos_transpose_mulVec_of_pos whitener hwhitenerUnit
      (atom first) (atom second) (hblockPair first second hne)
  have hnormalizedLeftPair : ∀ index,
      0 < pairGramDet (normalized index) normalizedLeft := by
    intro index
    exact pairGramDet_pos_transpose_mulVec_of_pos whitener hwhitenerUnit
      (atom index) left (hleftPair index)
  have hnormalizedRightPair : ∀ index,
      0 < pairGramDet (normalized index) normalizedRight := by
    intro index
    exact pairGramDet_pos_transpose_mulVec_of_pos whitener hwhitenerUnit
      (atom index) right (hrightPair index)
  have hnormalizedOutsidePair : 0 < pairGramDet normalizedLeft normalizedRight :=
    pairGramDet_pos_transpose_mulVec_of_pos whitener hwhitenerUnit
      left right houtsidePair
  have hcases := two_unitOutside_refusals_distinct_pairPlanes
    normalized normalizedLeft normalizedRight hnormalizedUnit hnormalizedGap
    hnormalizedLeftUnit hnormalizedRightUnit hallNormalizedLeft hallNormalizedRight
    hnormalizedBlockPair hnormalizedLeftPair hnormalizedRightPair hnormalizedOutsidePair
  have hleftTransfer : ∀ first second,
      tripleBracket (normalized first) (normalized second) normalizedLeft = 0 →
        tripleBracket (atom first) (atom second) left = 0 := by
    intro first second hzero
    exact (tripleBracket_transpose_mulVec_eq_zero_iff whitener hwhitenerUnit
      (atom first) (atom second) left).mp (by
        simpa only [normalized, normalizedLeft] using hzero)
  have hrightTransfer : ∀ first second,
      tripleBracket (normalized first) (normalized second) normalizedRight = 0 →
        tripleBracket (atom first) (atom second) right = 0 := by
    intro first second hzero
    exact (tripleBracket_transpose_mulVec_eq_zero_iff whitener hwhitenerUnit
      (atom first) (atom second) right).mp (by
        simpa only [normalized, normalizedRight] using hzero)
  rcases hcases with hcase | hcase | hcase | hcase | hcase | hcase
  · exact Or.inl ⟨⟨hleftTransfer 0 1 hcase.1.1,
      hleftTransfer 2 3 hcase.1.2⟩,
      ⟨hrightTransfer 0 2 hcase.2.1, hrightTransfer 1 3 hcase.2.2⟩⟩
  · exact Or.inr (Or.inl ⟨⟨hleftTransfer 0 1 hcase.1.1,
      hleftTransfer 2 3 hcase.1.2⟩,
      ⟨hrightTransfer 0 3 hcase.2.1, hrightTransfer 1 2 hcase.2.2⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨hleftTransfer 0 2 hcase.1.1,
      hleftTransfer 1 3 hcase.1.2⟩,
      ⟨hrightTransfer 0 1 hcase.2.1, hrightTransfer 2 3 hcase.2.2⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨hleftTransfer 0 2 hcase.1.1, hleftTransfer 1 3 hcase.1.2⟩,
        ⟨hrightTransfer 0 3 hcase.2.1, hrightTransfer 1 2 hcase.2.2⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨⟨hleftTransfer 0 3 hcase.1.1, hleftTransfer 1 2 hcase.1.2⟩,
        ⟨hrightTransfer 0 1 hcase.2.1, hrightTransfer 2 3 hcase.2.2⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨hleftTransfer 0 3 hcase.1.1, hleftTransfer 1 2 hcase.1.2⟩,
        ⟨hrightTransfer 0 2 hcase.2.1, hrightTransfer 1 3 hcase.2.2⟩⟩))))

/-- **THE PRIMITIVE-TIE FOUR-BLOCK HAS SIX RAW PATTERNS.**  This discharges
the inverse-shell, refusal and pair-independence hypotheses from the actual
tie and its four-label subset. -/
theorem primitiveTie_fourBlock_distinct_pairPlanes
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    let pick := subsetPick F hcard
    ((tripleBracket (D.atom (pick 0)) (D.atom (pick 1)) (D.atom outsideFirst) = 0 ∧
        tripleBracket (D.atom (pick 2)) (D.atom (pick 3)) (D.atom outsideFirst) = 0) ∧
      (tripleBracket (D.atom (pick 0)) (D.atom (pick 2)) (D.atom outsideSecond) = 0 ∧
        tripleBracket (D.atom (pick 1)) (D.atom (pick 3)) (D.atom outsideSecond) = 0)) ∨
    ((tripleBracket (D.atom (pick 0)) (D.atom (pick 1)) (D.atom outsideFirst) = 0 ∧
        tripleBracket (D.atom (pick 2)) (D.atom (pick 3)) (D.atom outsideFirst) = 0) ∧
      (tripleBracket (D.atom (pick 0)) (D.atom (pick 3)) (D.atom outsideSecond) = 0 ∧
        tripleBracket (D.atom (pick 1)) (D.atom (pick 2)) (D.atom outsideSecond) = 0)) ∨
    ((tripleBracket (D.atom (pick 0)) (D.atom (pick 2)) (D.atom outsideFirst) = 0 ∧
        tripleBracket (D.atom (pick 1)) (D.atom (pick 3)) (D.atom outsideFirst) = 0) ∧
      (tripleBracket (D.atom (pick 0)) (D.atom (pick 1)) (D.atom outsideSecond) = 0 ∧
        tripleBracket (D.atom (pick 2)) (D.atom (pick 3)) (D.atom outsideSecond) = 0)) ∨
    ((tripleBracket (D.atom (pick 0)) (D.atom (pick 2)) (D.atom outsideFirst) = 0 ∧
        tripleBracket (D.atom (pick 1)) (D.atom (pick 3)) (D.atom outsideFirst) = 0) ∧
      (tripleBracket (D.atom (pick 0)) (D.atom (pick 3)) (D.atom outsideSecond) = 0 ∧
        tripleBracket (D.atom (pick 1)) (D.atom (pick 2)) (D.atom outsideSecond) = 0)) ∨
    ((tripleBracket (D.atom (pick 0)) (D.atom (pick 3)) (D.atom outsideFirst) = 0 ∧
        tripleBracket (D.atom (pick 1)) (D.atom (pick 2)) (D.atom outsideFirst) = 0) ∧
      (tripleBracket (D.atom (pick 0)) (D.atom (pick 1)) (D.atom outsideSecond) = 0 ∧
        tripleBracket (D.atom (pick 2)) (D.atom (pick 3)) (D.atom outsideSecond) = 0)) ∨
    ((tripleBracket (D.atom (pick 0)) (D.atom (pick 3)) (D.atom outsideFirst) = 0 ∧
        tripleBracket (D.atom (pick 1)) (D.atom (pick 2)) (D.atom outsideFirst) = 0) ∧
      (tripleBracket (D.atom (pick 0)) (D.atom (pick 2)) (D.atom outsideSecond) = 0 ∧
        tripleBracket (D.atom (pick 1)) (D.atom (pick 3)) (D.atom outsideSecond) = 0)) := by
  classical
  dsimp only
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
  have hfirstCompl : outsideFirst ∈ Fᶜ := by rw [houtside]; simp
  have hsecondCompl : outsideSecond ∈ Fᶜ := by rw [houtside]; simp
  have hfirstOutside : outsideFirst ∉ F := Finset.mem_compl.mp hfirstCompl
  have hsecondOutside : outsideSecond ∉ F := Finset.mem_compl.mp hsecondCompl
  obtain ⟨hfirstShellRaw, hsecondShellRaw⟩ :=
    two_compl_fourBlock_invReading_eq_one_of_isTie
      D htie F hcard hgap hall houtside hdistinct
  have hfirstShell : D.atom outsideFirst ⬝ᵥ
      (((∑ index, atomMatrix (atom index)) - 1)⁻¹ *ᵥ D.atom outsideFirst) = 1 := by
    rwa [hsumAtom]
  have hsecondShell : D.atom outsideSecond ⬝ᵥ
      (((∑ index, atomMatrix (atom index)) - 1)⁻¹ *ᵥ D.atom outsideSecond) = 1 := by
    rwa [hsumAtom]
  have hrefusal : ∀ outside, outside ∉ F → ∀ first second, first ≠ second →
      ¬ (((∑ index, atomMatrix (atom index)) - 1)
        + atomMatrix (D.atom outside) - atomMatrix (atom first)
        - atomMatrix (atom second)).PosDef := by
    intro outside hout first second hne hpd
    have hcardExchange := fourBlockExchangeSet_card_eq_three
      F hcard hout hne
    have hgapExchange := fourBlockExchangeSet_gap_eq
      D F hcard hout hne
    apply htie.2 (fourBlockExchangeSet F hcard outside first second) hcardExchange
    rw [hgapExchange, ← hsumAtom]
    simpa only [atom, pick] using hpd
  have hblockPair : ∀ first second, first ≠ second →
      0 < pairGramDet (atom first) (atom second) := by
    intro first second hne
    have hraw := pairGramDet_pos_of_primitive D hprimitive
      (fun heq => hne (hpickInj heq))
    simpa only [pairGramDet, leverageOf_eq_dotProduct, gapPairingOf, atom] using hraw
  have hfirstPair : ∀ index, 0 < pairGramDet (atom index) (D.atom outsideFirst) := by
    intro index
    have hne : pick index ≠ outsideFirst := by
      intro heq
      exact hfirstOutside (heq ▸ hpickMem index)
    have hraw := pairGramDet_pos_of_primitive D hprimitive hne
    simpa only [pairGramDet, leverageOf_eq_dotProduct, gapPairingOf, atom] using hraw
  have hsecondPair : ∀ index, 0 < pairGramDet (atom index) (D.atom outsideSecond) := by
    intro index
    have hne : pick index ≠ outsideSecond := by
      intro heq
      exact hsecondOutside (heq ▸ hpickMem index)
    have hraw := pairGramDet_pos_of_primitive D hprimitive hne
    simpa only [pairGramDet, leverageOf_eq_dotProduct, gapPairingOf, atom] using hraw
  have houtsidePair : 0 < pairGramDet (D.atom outsideFirst) (D.atom outsideSecond) := by
    have hraw := pairGramDet_pos_of_primitive D hprimitive hdistinct
    simpa only [pairGramDet, leverageOf_eq_dotProduct, gapPairingOf] using hraw
  simpa only [atom, pick] using
    two_outside_fourBlock_inverseShell_distinct_pairPlanes atom (hsumAtom ▸ hgap)
      hshell (D.atom outsideFirst) (D.atom outsideSecond) hfirstShell hsecondShell
      (hrefusal outsideFirst hfirstOutside) (hrefusal outsideSecond hsecondOutside)
      hblockPair hfirstPair hsecondPair houtsidePair

end Gtz
