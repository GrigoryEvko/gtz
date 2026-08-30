/-
# The positive-weight kill of two distinct four-block cuts

A selector cut splits the four block shadows into two orthogonal lines.  The
mixed Parseval slot between those lines annihilates the block and the first
outside atom, leaving one product multiplied by the second outside weight.
Strict positivity of that weight makes one factor vanish.  A distinct second
cut then pins the second outside atom to a block line by Cramer, producing a
parallel pair.

This is the exact weight-positivity mechanism suggested by the numerical merge
face.  It has no margin and fails at the regular tetrahedral boundary when the
two outside weights are zero.
-/
import Gtz.Wave.FourBlockEqualityInverseCut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- A raw atom pairs with another atom's unit-axis shadow by the same selector
defect entry. -/
theorem atom_dot_unitOutsideShadow_eq_defect
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (_houtside : outside ⬝ᵥ outside = 1) (first second : Fin 4) :
    atom first ⬝ᵥ unitOutsideShadow atom outside second
      = unitOutsideDefect atom outside first second := by
  simp only [unitOutsideShadow, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    unitOutsideDefect]
  ring

/-- **THE MIXED PARSEVAL JAW OF ONE CUT.**  A `2+2` selector cut splits the
four block shadows into orthogonal lines.  In the mixed slot, Parseval leaves
only the other outside atom. -/
theorem otherOutside_mixed_reading_product_eq_zero_of_cut
    (atom : Fin 4 → (Fin 3 → ℝ)) (blockWeight : Fin 4 → ℝ)
    (cutOutside otherOutside : Fin 3 → ℝ)
    (cutWeight otherWeight : ℝ)
    (hcutUnit : cutOutside ⬝ᵥ cutOutside = 1)
    (hcut02 : unitOutsideDefect atom cutOutside 0 2 = 0)
    (hcut03 : unitOutsideDefect atom cutOutside 0 3 = 0)
    (hcut12 : unitOutsideDefect atom cutOutside 1 2 = 0)
    (hmoment :
      (∑ index, blockWeight index • atomMatrix (atom index))
          + cutWeight • atomMatrix cutOutside
          + otherWeight • atomMatrix otherOutside
        = (∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    otherWeight *
      ((otherOutside ⬝ᵥ unitOutsideShadow atom cutOutside 0)
        * (otherOutside ⬝ᵥ unitOutsideShadow atom cutOutside 2)) = 0 := by
  let firstShadow := unitOutsideShadow atom cutOutside 0
  let secondShadow := unitOutsideShadow atom cutOutside 2
  have hcutOrthFirst : cutOutside ⬝ᵥ firstShadow = 0 := by
    rw [dotProduct_comm]
    exact unitOutsideShadow_dot_outside atom cutOutside hcutUnit 0
  have hcutOrthSecond : cutOutside ⬝ᵥ secondShadow = 0 := by
    rw [dotProduct_comm]
    exact unitOutsideShadow_dot_outside atom cutOutside hcutUnit 2
  have hshadowOrth : firstShadow ⬝ᵥ secondShadow = 0 := by
    change unitOutsideShadow atom cutOutside 0 ⬝ᵥ
      unitOutsideShadow atom cutOutside 2 = 0
    rw [unitOutsideShadow_pairing atom cutOutside hcutUnit 0 2, hcut02]
  have h0Second : atom 0 ⬝ᵥ secondShadow = 0 := by
    change atom 0 ⬝ᵥ unitOutsideShadow atom cutOutside 2 = 0
    rw [atom_dot_unitOutsideShadow_eq_defect atom cutOutside hcutUnit 0 2, hcut02]
  have h1Second : atom 1 ⬝ᵥ secondShadow = 0 := by
    change atom 1 ⬝ᵥ unitOutsideShadow atom cutOutside 2 = 0
    rw [atom_dot_unitOutsideShadow_eq_defect atom cutOutside hcutUnit 1 2, hcut12]
  have h2First : atom 2 ⬝ᵥ firstShadow = 0 := by
    change atom 2 ⬝ᵥ unitOutsideShadow atom cutOutside 0 = 0
    rw [atom_dot_unitOutsideShadow_eq_defect atom cutOutside hcutUnit 2 0]
    have hcomm : unitOutsideDefect atom cutOutside 2 0
        = unitOutsideDefect atom cutOutside 0 2 := by
      exact congrFun (congrFun (unitOutsideDefect_transpose atom cutOutside) 0) 2
    rw [hcomm, hcut02]
  have h3First : atom 3 ⬝ᵥ firstShadow = 0 := by
    change atom 3 ⬝ᵥ unitOutsideShadow atom cutOutside 0 = 0
    rw [atom_dot_unitOutsideShadow_eq_defect atom cutOutside hcutUnit 3 0]
    have hcomm : unitOutsideDefect atom cutOutside 3 0
        = unitOutsideDefect atom cutOutside 0 3 := by
      exact congrFun (congrFun (unitOutsideDefect_transpose atom cutOutside) 0) 3
    rw [hcomm, hcut03]
  have hread := congrArg
    (fun form : Matrix (Fin 3) (Fin 3) ℝ =>
      firstShadow ⬝ᵥ (form *ᵥ secondShadow)) hmoment
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul,
    dotProduct_atomMatrix_mulVec_pair, Fin.sum_univ_four] at hread
  rw [h0Second, h1Second, h2First, h3First,
    hcutOrthFirst, hcutOrthSecond, hshadowOrth] at hread
  simpa only [zero_mul, mul_zero, add_zero, zero_add, sub_zero,
    firstShadow, secondShadow] using hread

/-- Two plane incidences sharing the middle vector pin the intersection line. -/
theorem eq_smul_middle_of_two_tripleBrackets_zero
    (first middle third vector : Fin 3 → ℝ)
    (hbase : tripleBracket first middle third ≠ 0)
    (hfirst : tripleBracket middle third vector = 0)
    (hsecond : tripleBracket first middle vector = 0) :
    ∃ ratio : ℝ, vector = ratio • middle := by
  have hcramer := tripleBracket_pole_cramer vector first middle third
  have hA : tripleBracket vector middle third = 0 := by
    rw [tripleBracket_rotate]
    exact hfirst
  have hB : tripleBracket vector first middle = 0 := by
    rw [tripleBracket_rotate]
    exact hsecond
  simp only [hA, hB, zero_smul, zero_sub, add_zero] at hcramer
  let ratio : ℝ := -(tripleBracket vector first third) /
    tripleBracket first middle third
  refine ⟨ratio, funext fun coord => ?_⟩
  have hcoord := congrFun hcramer coord
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hcoord ⊢
  dsimp only [ratio]
  field_simp [hbase]
  nlinarith

/-- Three members of a unit positive four-block are linearly independent. -/
theorem tripleBracket_ne_zero_of_unit_fourBlock_posDef
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (first middle third omitted : Fin 4)
    (hcover : ({first, middle, third, omitted} : Finset (Fin 4)) = Finset.univ)
    (hfm : first ≠ middle) (hft : first ≠ third) (hfo : first ≠ omitted)
    (hmt : middle ≠ third) (hmo : middle ≠ omitted)
    (hto : third ≠ omitted) :
    tripleBracket (atom first) (atom middle) (atom third) ≠ 0 := by
  have hprojector := posSemidef_one_sub_atomMatrix_of_unit
    (a := atom omitted) (by
      rw [leverageOf_eq_dotProduct]
      exact hunit omitted)
  have hsumShape : atomMatrix (atom first) + atomMatrix (atom middle)
        + atomMatrix (atom third)
      = ((∑ index, atomMatrix (atom index)) - 1)
          + (1 - atomMatrix (atom omitted)) := by
    rw [← hcover, Finset.sum_insert (by simp [hfm, hft, hfo]),
      Finset.sum_insert (by simp [hmt, hmo]),
      Finset.sum_insert (by simp [hto]), Finset.sum_singleton]
    abel
  have hsumPos : (atomMatrix (atom first) + atomMatrix (atom middle)
      + atomMatrix (atom third)).PosDef := by
    rw [hsumShape]
    exact hgap.add_posSemidef hprojector
  have hdetPos := hsumPos.det_pos
  have hdetShape :
      (atomMatrix (atom first) + atomMatrix (atom middle)
        + atomMatrix (atom third)).det
        = tripleBracket (atom first) (atom middle) (atom third) ^ 2 := by
    simp only [Matrix.det_fin_three, atomMatrix, Matrix.add_apply,
      Matrix.vecMulVec_apply, tripleBracket_eq]
    ring
  rw [hdetShape] at hdetPos
  exact fun hzero => by rw [hzero] at hdetPos; norm_num at hdetPos

/-- **THE CANONICAL DISTINCT-CUT JAW.**  Positive weight on the second outside
atom and two distinct cuts force a parallel pair. -/
theorem parallel_of_positive_otherWeight_of_cutAB
    (atom : Fin 4 → (Fin 3 → ℝ)) (blockWeight : Fin 4 → ℝ)
    (cutOutside otherOutside : Fin 3 → ℝ)
    (cutWeight otherWeight : ℝ)
    (hatomUnit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hcutUnit : cutOutside ⬝ᵥ cutOutside = 1)
    (hotherUnit : otherOutside ⬝ᵥ otherOutside = 1)
    (hotherWeight : 0 < otherWeight)
    (hcut02 : unitOutsideDefect atom cutOutside 0 2 = 0)
    (hcut03 : unitOutsideDefect atom cutOutside 0 3 = 0)
    (hcut12 : unitOutsideDefect atom cutOutside 1 2 = 0)
    (_hcut13 : unitOutsideDefect atom cutOutside 1 3 = 0)
    (hother01 : unitOutsideDefect atom otherOutside 0 1 = 0)
    (hother03 : unitOutsideDefect atom otherOutside 0 3 = 0)
    (hother21 : unitOutsideDefect atom otherOutside 2 1 = 0)
    (_hother23 : unitOutsideDefect atom otherOutside 2 3 = 0)
    (hmoment :
      (∑ index, blockWeight index • atomMatrix (atom index))
          + cutWeight • atomMatrix cutOutside
          + otherWeight • atomMatrix otherOutside
        = (∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    (∃ index : Fin 4, ∃ ratio : ℝ, atom index = ratio • cutOutside) ∨
      ∃ index : Fin 4, ∃ ratio : ℝ, otherOutside = ratio • atom index := by
  let firstShadow := unitOutsideShadow atom cutOutside 0
  let secondShadow := unitOutsideShadow atom cutOutside 2
  have hmixed := otherOutside_mixed_reading_product_eq_zero_of_cut
    atom blockWeight cutOutside otherOutside cutWeight otherWeight hcutUnit
    hcut02 hcut03 hcut12 hmoment
  have hproduct : (otherOutside ⬝ᵥ firstShadow)
      * (otherOutside ⬝ᵥ secondShadow) = 0 :=
    (mul_eq_zero.mp hmixed).resolve_left (ne_of_gt hotherWeight)
  rcases mul_eq_zero.mp hproduct with hfirstRead | hsecondRead
  · by_cases hfirstZero : firstShadow = 0
    · exact Or.inl ⟨0, atom 0 ⬝ᵥ cutOutside, by
        simpa only [firstShadow, unitOutsideShadow, sub_eq_zero] using hfirstZero⟩
    have h2First : atom 2 ⬝ᵥ firstShadow = 0 := by
      change atom 2 ⬝ᵥ unitOutsideShadow atom cutOutside 0 = 0
      rw [atom_dot_unitOutsideShadow_eq_defect atom cutOutside hcutUnit 2 0]
      have hcomm : unitOutsideDefect atom cutOutside 2 0
          = unitOutsideDefect atom cutOutside 0 2 := by
        exact congrFun (congrFun (unitOutsideDefect_transpose atom cutOutside) 0) 2
      rw [hcomm, hcut02]
    have h3First : atom 3 ⬝ᵥ firstShadow = 0 := by
      change atom 3 ⬝ᵥ unitOutsideShadow atom cutOutside 0 = 0
      rw [atom_dot_unitOutsideShadow_eq_defect atom cutOutside hcutUnit 3 0]
      have hcomm : unitOutsideDefect atom cutOutside 3 0
          = unitOutsideDefect atom cutOutside 0 3 := by
        exact congrFun (congrFun (unitOutsideDefect_transpose atom cutOutside) 0) 3
      rw [hcomm, hcut03]
    have h23Other : tripleBracket (atom 2) (atom 3) otherOutside = 0 :=
      tripleBracket_eq_zero_of_pole_orthogonal (atom 2) (atom 3) otherOutside
        (dotProduct_self_pos hfirstZero) h2First h3First hfirstRead
    rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
        atom otherOutside hotherUnit 0 2 1 3 hother01 hother03 hother21 with
      hparallel | hparallel | hplanes
    · exact Or.inr ⟨0, by
        have hzero : pairGramDet (atom 0) otherOutside = 0 := by
          rw [hparallel, pairGramDet_comm, pairGramDet_smul_self]
        obtain ⟨ratio, hratio⟩ := exists_smul_of_pairGramDet_eq_zero
          (by intro hzero; have := hatomUnit 0; rw [hzero, zero_dotProduct] at this; norm_num at this)
          hzero
        exact ⟨ratio, hratio⟩⟩
    · exact Or.inr ⟨1, by
        have hzero : pairGramDet (atom 1) otherOutside = 0 := by
          rw [hparallel, pairGramDet_comm, pairGramDet_smul_self]
        obtain ⟨ratio, hratio⟩ := exists_smul_of_pairGramDet_eq_zero
          (by intro hzero; have := hatomUnit 1; rw [hzero, zero_dotProduct] at this; norm_num at this)
          hzero
        exact ⟨ratio, hratio⟩⟩
    · have hbase := tripleBracket_ne_zero_of_unit_fourBlock_posDef atom hatomUnit hgap
          0 2 3 1 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      exact Or.inr ⟨2,
        eq_smul_middle_of_two_tripleBrackets_zero
          (atom 0) (atom 2) (atom 3) otherOutside hbase h23Other hplanes.1⟩
  · by_cases hsecondZero : secondShadow = 0
    · exact Or.inl ⟨2, atom 2 ⬝ᵥ cutOutside, by
        simpa only [secondShadow, unitOutsideShadow, sub_eq_zero] using hsecondZero⟩
    have h0Second : atom 0 ⬝ᵥ secondShadow = 0 := by
      change atom 0 ⬝ᵥ unitOutsideShadow atom cutOutside 2 = 0
      rw [atom_dot_unitOutsideShadow_eq_defect atom cutOutside hcutUnit 0 2, hcut02]
    have h1Second : atom 1 ⬝ᵥ secondShadow = 0 := by
      change atom 1 ⬝ᵥ unitOutsideShadow atom cutOutside 2 = 0
      rw [atom_dot_unitOutsideShadow_eq_defect atom cutOutside hcutUnit 1 2, hcut12]
    have h01Other : tripleBracket (atom 0) (atom 1) otherOutside = 0 :=
      tripleBracket_eq_zero_of_pole_orthogonal (atom 0) (atom 1) otherOutside
        (dotProduct_self_pos hsecondZero) h0Second h1Second hsecondRead
    rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
        atom otherOutside hotherUnit 0 2 1 3 hother01 hother03 hother21 with
      hparallel | hparallel | hplanes
    · exact Or.inr ⟨0, by
        have hzero : pairGramDet (atom 0) otherOutside = 0 := by
          rw [hparallel, pairGramDet_comm, pairGramDet_smul_self]
        obtain ⟨ratio, hratio⟩ := exists_smul_of_pairGramDet_eq_zero
          (by intro hzero; have := hatomUnit 0; rw [hzero, zero_dotProduct] at this; norm_num at this)
          hzero
        exact ⟨ratio, hratio⟩⟩
    · exact Or.inr ⟨1, by
        have hzero : pairGramDet (atom 1) otherOutside = 0 := by
          rw [hparallel, pairGramDet_comm, pairGramDet_smul_self]
        obtain ⟨ratio, hratio⟩ := exists_smul_of_pairGramDet_eq_zero
          (by intro hzero; have := hatomUnit 1; rw [hzero, zero_dotProduct] at this; norm_num at this)
          hzero
        exact ⟨ratio, hratio⟩⟩
    · have hbase := tripleBracket_ne_zero_of_unit_fourBlock_posDef atom hatomUnit hgap
          1 0 2 3 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      have h10Other : tripleBracket (atom 1) (atom 0) otherOutside = 0 := by
        rw [tripleBracket_swapLeft, h01Other, neg_zero]
      exact Or.inr ⟨0,
        eq_smul_middle_of_two_tripleBrackets_zero
          (atom 1) (atom 0) (atom 2) otherOutside hbase hplanes.1 h10Other⟩

end Gtz
