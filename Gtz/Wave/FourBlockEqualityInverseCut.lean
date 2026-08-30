/-
# The inverse-metric cuts of the primitive four-block

Bracket incidences alone lose the four scalar equalities selected by the
positive-kernel Z-matrix.  This module retains them.  Under an arbitrary
four-block whitener, a normalized defect zero is exactly

    g_iᵀ B⁻¹ g_j = (g_iᵀ B⁻¹ x)(g_jᵀ B⁻¹ x).

At an actual primitive tie both complementary outside atoms satisfy one of the
three raw inverse-metric `2+2` cuts.  These equations are the load-bearing
input absent from the bracket-only refuter.
-/
import Gtz.Wave.FourBlockEqualityCongruence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The raw inverse-metric selector defect. -/
noncomputable def inverseShellDefect
    (form : Matrix (Fin 3) (Fin 3) ℝ)
    (first second outside : Fin 3 → ℝ) : ℝ :=
  first ⬝ᵥ (form⁻¹ *ᵥ second)
    - (first ⬝ᵥ (form⁻¹ *ᵥ outside))
      * (second ⬝ᵥ (form⁻¹ *ᵥ outside))

/-- One of the three genuine `2+2` zero cuts of the raw inverse-shell defect. -/
def InverseShellTwoCut
    (form : Matrix (Fin 3) (Fin 3) ℝ)
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ) : Prop :=
  (inverseShellDefect form (atom 0) (atom 2) outside = 0 ∧
      inverseShellDefect form (atom 0) (atom 3) outside = 0 ∧
      inverseShellDefect form (atom 1) (atom 2) outside = 0 ∧
      inverseShellDefect form (atom 1) (atom 3) outside = 0) ∨
    (inverseShellDefect form (atom 0) (atom 1) outside = 0 ∧
      inverseShellDefect form (atom 0) (atom 3) outside = 0 ∧
      inverseShellDefect form (atom 2) (atom 1) outside = 0 ∧
      inverseShellDefect form (atom 2) (atom 3) outside = 0) ∨
    (inverseShellDefect form (atom 0) (atom 1) outside = 0 ∧
      inverseShellDefect form (atom 0) (atom 2) outside = 0 ∧
      inverseShellDefect form (atom 3) (atom 1) outside = 0 ∧
      inverseShellDefect form (atom 3) (atom 2) outside = 0)

/-- The bilinear pairing of the raw inverse-shell metric. -/
noncomputable def inverseShellPairing
    (form : Matrix (Fin 3) (Fin 3) ℝ)
    (first second : Fin 3 → ℝ) : ℝ :=
  first ⬝ᵥ (form⁻¹ *ᵥ second)

/-- Four zero entries of a `2+2` inverse-shell cut make its cross pairing
block rank one. -/
theorem inverseShell_cross_product_eq_of_cut
    (form : Matrix (Fin 3) (Fin 3) ℝ)
    (first second third fourth outside : Fin 3 → ℝ)
    (hfirstThird : inverseShellDefect form first third outside = 0)
    (hfirstFourth : inverseShellDefect form first fourth outside = 0)
    (hsecondThird : inverseShellDefect form second third outside = 0)
    (hsecondFourth : inverseShellDefect form second fourth outside = 0) :
    inverseShellPairing form first third * inverseShellPairing form second fourth
      = inverseShellPairing form first fourth * inverseShellPairing form second third := by
  have h13 : inverseShellPairing form first third
      = inverseShellPairing form first outside
          * inverseShellPairing form third outside := by
    simpa only [inverseShellDefect, inverseShellPairing, sub_eq_zero] using hfirstThird
  have h14 : inverseShellPairing form first fourth
      = inverseShellPairing form first outside
          * inverseShellPairing form fourth outside := by
    simpa only [inverseShellDefect, inverseShellPairing, sub_eq_zero] using hfirstFourth
  have h23 : inverseShellPairing form second third
      = inverseShellPairing form second outside
          * inverseShellPairing form third outside := by
    simpa only [inverseShellDefect, inverseShellPairing, sub_eq_zero] using hsecondThird
  have h24 : inverseShellPairing form second fourth
      = inverseShellPairing form second outside
          * inverseShellPairing form fourth outside := by
    simpa only [inverseShellDefect, inverseShellPairing, sub_eq_zero] using hsecondFourth
  rw [h13, h14, h23, h24]
  ring

/-- Two distinct canonical cuts equate all three opposite-edge products of
the inverse-shell Gram matrix. -/
theorem inverseShell_all_opposite_products_eq_of_cutAB
    (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hformSymm : formᵀ = form)
    (atom : Fin 4 → (Fin 3 → ℝ)) (outsideA outsideB : Fin 3 → ℝ)
    (hA02 : inverseShellDefect form (atom 0) (atom 2) outsideA = 0)
    (hA03 : inverseShellDefect form (atom 0) (atom 3) outsideA = 0)
    (hA12 : inverseShellDefect form (atom 1) (atom 2) outsideA = 0)
    (hA13 : inverseShellDefect form (atom 1) (atom 3) outsideA = 0)
    (hB01 : inverseShellDefect form (atom 0) (atom 1) outsideB = 0)
    (hB03 : inverseShellDefect form (atom 0) (atom 3) outsideB = 0)
    (hB21 : inverseShellDefect form (atom 2) (atom 1) outsideB = 0)
    (hB23 : inverseShellDefect form (atom 2) (atom 3) outsideB = 0) :
    inverseShellPairing form (atom 0) (atom 2)
          * inverseShellPairing form (atom 1) (atom 3)
        = inverseShellPairing form (atom 0) (atom 3)
          * inverseShellPairing form (atom 1) (atom 2)
      ∧ inverseShellPairing form (atom 0) (atom 1)
          * inverseShellPairing form (atom 2) (atom 3)
        = inverseShellPairing form (atom 0) (atom 3)
          * inverseShellPairing form (atom 1) (atom 2) := by
  constructor
  · exact inverseShell_cross_product_eq_of_cut form
      (atom 0) (atom 1) (atom 2) (atom 3) outsideA hA02 hA03 hA12 hA13
  · have hraw := inverseShell_cross_product_eq_of_cut form
      (atom 0) (atom 2) (atom 1) (atom 3) outsideB hB01 hB03 hB21 hB23
    have hcomm : inverseShellPairing form (atom 2) (atom 1)
        = inverseShellPairing form (atom 1) (atom 2) := by
      apply dotProduct_mulVec_comm_of_transpose_eq
      rw [Matrix.transpose_nonsing_inv, hformSymm]
    rw [hcomm] at hraw
    exact hraw

theorem transpose_mulVec_pairing_eq
    (P : Matrix (Fin 3) (Fin 3) ℝ) (first second : Fin 3 → ℝ) :
    (Pᵀ *ᵥ first) ⬝ᵥ (Pᵀ *ᵥ second)
      = first ⬝ᵥ ((P * Pᵀ) *ᵥ second) := by
  rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec]

/-- The normalized selector defect is exactly the raw inverse-metric defect. -/
theorem unitOutsideDefect_congruence_eq_inverseShellDefect
    (P form : Matrix (Fin 3) (Fin 3) ℝ)
    (hmetric : P * Pᵀ = form⁻¹)
    (first second outside : Fin 3 → ℝ) :
    (Pᵀ *ᵥ first) ⬝ᵥ (Pᵀ *ᵥ second)
        - ((Pᵀ *ᵥ first) ⬝ᵥ (Pᵀ *ᵥ outside))
          * ((Pᵀ *ᵥ second) ⬝ᵥ (Pᵀ *ᵥ outside))
      = inverseShellDefect form first second outside := by
  simp only [transpose_mulVec_pairing_eq, hmetric, inverseShellDefect]

/-- **THE RAW INVERSE-SHELL CUT.**  Refusing every exchange into one outside
atom forces either a raw parallel pair or one of three inverse-metric `2+2`
zero cuts. -/
theorem fourBlock_inverseShell_parallel_or_twoCut
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hshell : ∀ index, atom index ⬝ᵥ
      (((∑ other, atomMatrix (atom other))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ atom index) = 1)
    (outside : Fin 3 → ℝ)
    (houtsideShell : outside ⬝ᵥ
      (((∑ index, atomMatrix (atom index))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ outside) = 1)
    (hrefusal : ∀ first second, first ≠ second →
      ¬ (((∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ))
        + atomMatrix outside - atomMatrix (atom first)
        - atomMatrix (atom second)).PosDef) :
    (∃ index : Fin 4, ∃ ratio : ℝ, atom index = ratio • outside) ∨
      (inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 0) (atom 2) outside = 0 ∧
        inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 0) (atom 3) outside = 0 ∧
        inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 1) (atom 2) outside = 0 ∧
        inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 1) (atom 3) outside = 0) ∨
      (inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 0) (atom 1) outside = 0 ∧
        inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 0) (atom 3) outside = 0 ∧
        inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 2) (atom 1) outside = 0 ∧
        inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 2) (atom 3) outside = 0) ∨
      (inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 0) (atom 1) outside = 0 ∧
        inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 0) (atom 2) outside = 0 ∧
        inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 3) (atom 1) outside = 0 ∧
        inverseShellDefect ((∑ index, atomMatrix (atom index)) - 1)
          (atom 3) (atom 2) outside = 0) := by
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
  have hnormalizedOutsideUnit : normalizedOutside ⬝ᵥ normalizedOutside = 1 := by
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ outside) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using houtsideShell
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
  have hallNormalized : ∀ first second, first ≠ second →
      (normalized first ⬝ᵥ normalized second)
        * (2 * (normalized first ⬝ᵥ normalizedOutside)
              * (normalized second ⬝ᵥ normalizedOutside)
          - 2 * (normalized first ⬝ᵥ normalized second)) ≤ 0 := by
    intro first second hne
    by_contra hnotLe
    have hscalarPos := lt_of_not_ge hnotLe
    have hread : normalized first ⬝ᵥ normalizedOutside ≠ 0 := by
      intro hzero
      rw [hzero] at hscalarPos
      nlinarith [sq_nonneg (normalized first ⬝ᵥ normalized second)]
    have hstrictNormalized :=
      (posDef_one_add_atomMatrix_sub_two_unit_iff_scalar_pos
        normalizedOutside (normalized first) (normalized second)
        (hnormalizedUnit first) (hnormalizedUnit second) hread).mpr (by
          simpa only [hnormalizedOutsideUnit, one_add_one_eq_two] using hscalarPos)
    let exchange : Matrix (Fin 3) (Fin 3) ℝ :=
      form + atomMatrix outside - atomMatrix (atom first) - atomMatrix (atom second)
    have hexchangeSymm : exchangeᵀ = exchange := by
      simp only [exchange, Matrix.transpose_sub, Matrix.transpose_add,
        hformSymm, transpose_atomMatrix]
    have hcongrShape : whitenerᵀ * exchange * whitener
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix normalizedOutside
            - atomMatrix (normalized first) - atomMatrix (normalized second) := by
      simp only [exchange, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, transpose_mul_atomMatrix_mul, normalized, normalizedOutside]
      rw [hwhitenForm]
    have hstrictRaw : exchange.PosDef :=
      (posDef_congr_right hexchangeSymm hwhitenerUnit).mpr
        (hcongrShape ▸ hstrictNormalized)
    exact hrefusal first second hne
      (by simpa only [form, exchange] using hstrictRaw)
  have hparallelPull : ∀ (index : Fin 4) (ratio : ℝ),
      normalized index = ratio • normalizedOutside → atom index = ratio • outside := by
    intro index ratio hparallel
    have htransposeUnit : IsUnit whitenerᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact hwhitenerUnit
    apply Matrix.mulVec_injective_of_isUnit htransposeUnit
    rw [Matrix.mulVec_smul]
    exact hparallel
  have hzeroPull : ∀ first second,
      unitOutsideDefect normalized normalizedOutside first second = 0 →
        inverseShellDefect form (atom first) (atom second) outside = 0 := by
    intro first second hzero
    change (normalized first ⬝ᵥ normalized second)
        - (normalized first ⬝ᵥ normalizedOutside)
          * (normalized second ⬝ᵥ normalizedOutside) = 0 at hzero
    rw [show (normalized first ⬝ᵥ normalized second)
          - (normalized first ⬝ᵥ normalizedOutside)
            * (normalized second ⬝ᵥ normalizedOutside)
        = inverseShellDefect form (atom first) (atom second) outside by
          simpa only [normalized, normalizedOutside] using
            unitOutsideDefect_congruence_eq_inverseShellDefect
              whitener form hwhitenerInv (atom first) (atom second) outside] at hzero
    exact hzero
  rcases orientedFour_parallel_or_twoCut_of_unitOutside_refusal
      normalized hnormalizedUnit hnormalizedGap normalizedOutside
      hnormalizedOutsideUnit hallNormalized with hparallel | hcut
  · obtain ⟨index, ratio, hparallel⟩ := hparallel
    exact Or.inl ⟨index, ratio, hparallelPull index ratio hparallel⟩
  rcases hcut with hcut | hcut | hcut
  · exact Or.inr (Or.inl ⟨hzeroPull 0 2 hcut.1,
      hzeroPull 0 3 hcut.2.1, hzeroPull 1 2 hcut.2.2.1,
      hzeroPull 1 3 hcut.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hzeroPull 0 1 hcut.1,
      hzeroPull 0 3 hcut.2.1, hzeroPull 2 1 hcut.2.2.1,
      hzeroPull 2 3 hcut.2.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hzeroPull 0 1 hcut.1,
      hzeroPull 0 2 hcut.2.1, hzeroPull 3 1 hcut.2.2.1,
      hzeroPull 3 2 hcut.2.2.2⟩))

/-- **AN ACTUAL PRIMITIVE TIE CARRIES TWO RAW INVERSE CUTS.** -/
theorem primitiveTie_fourBlock_two_inverseCuts
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    let pick := subsetPick F hcard
    let atom : Fin 4 → (Fin 3 → ℝ) := fun index => D.atom (pick index)
    InverseShellTwoCut (subsetSum D F - 1) atom (D.atom outsideFirst) ∧
      InverseShellTwoCut (subsetSum D F - 1) atom (D.atom outsideSecond) := by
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
    have hcardExchange := fourBlockExchangeSet_card_eq_three F hcard hout hne
    have hgapExchange := fourBlockExchangeSet_gap_eq D F hcard hout hne
    apply htie.2 (fourBlockExchangeSet F hcard outside first second) hcardExchange
    rw [hgapExchange, ← hsumAtom]
    simpa only [atom, pick] using hpd
  have hnotParallel : ∀ outside, outside ∉ F →
      ¬ ∃ index : Fin 4, ∃ ratio : ℝ, atom index = ratio • D.atom outside := by
    intro outside hout hparallel
    obtain ⟨index, ratio, hparallel⟩ := hparallel
    have hne : pick index ≠ outside := by
      intro heq
      exact hout (heq ▸ hpickMem index)
    have hp := pairGramDet_pos_of_primitive D hprimitive hne
    have hp' : 0 < pairGramDet (atom index) (D.atom outside) := by
      simpa only [pairGramDet, leverageOf_eq_dotProduct, gapPairingOf, atom] using hp
    rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp'
    linarith
  have hfirst := fourBlock_inverseShell_parallel_or_twoCut atom (hsumAtom ▸ hgap)
    hshell (D.atom outsideFirst) hfirstShell (hrefusal outsideFirst hfirstOutside)
  have hsecond := fourBlock_inverseShell_parallel_or_twoCut atom (hsumAtom ▸ hgap)
    hshell (D.atom outsideSecond) hsecondShell (hrefusal outsideSecond hsecondOutside)
  constructor
  · rcases hfirst with hparallel | hcut
    · exact absurd hparallel (hnotParallel outsideFirst hfirstOutside)
    · simpa only [InverseShellTwoCut, hsumAtom] using hcut
  · rcases hsecond with hparallel | hcut
    · exact absurd hparallel (hnotParallel outsideSecond hsecondOutside)
    · simpa only [InverseShellTwoCut, hsumAtom] using hcut

end Gtz
