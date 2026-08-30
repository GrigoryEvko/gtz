/-
# The actual oriented equality alternative of a positive four-block

The equality graph is naturally a Z-matrix only after the canonical
antibalanced orientation of the four unit block atoms.  Those orientation
scales are nonzero but do not preserve unit length.  This module removes that
normalization mismatch, transports the resulting pair planes back to the
original atoms, and compares the two outside atoms at once.

The conclusion is finite: two independent outside atoms which refuse every
exchange must choose two different circuit-diagonal partitions, hence one of
six ordered patterns.
-/
import Gtz.Wave.FourBlockEqualityPartition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- Equality in Cauchy--Schwarz against a unit vector, without any
normalization assumption on the other vector. -/
theorem eq_reading_smul_of_unitEnergy_general
    (vector outside : Fin 3 → ℝ)
    (houtside : outside ⬝ᵥ outside = 1)
    (hdiag : vector ⬝ᵥ vector
      - (vector ⬝ᵥ outside) * (vector ⬝ᵥ outside) = 0) :
    vector = (vector ⬝ᵥ outside) • outside := by
  let residue : Fin 3 → ℝ := vector - (vector ⬝ᵥ outside) • outside
  have hresidueEnergy : residue ⬝ᵥ residue = 0 := by
    simp only [residue, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm outside vector, houtside]
    nlinarith
  have hresidueZero : residue = 0 :=
    eq_zero_of_dotProduct_self_eq_zero_fintype hresidueEnergy
  simpa only [residue, sub_eq_zero] using hresidueZero

/-- An isolated row of the unit-outside defect is parallel to the outside
vector even when the block atoms have arbitrary norms. -/
theorem atom_eq_reading_smul_outside_of_isolated_unitOutsideDefect_general
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (dependency : Fin 4 → ℝ) (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (houtside : outside ⬝ᵥ outside = 1)
    (index : Fin 4)
    (hisolated : ∀ other, other ≠ index →
      unitOutsideDefect atom outside index other = 0) :
    atom index = (atom index ⬝ᵥ outside) • outside := by
  have hkernel := unitOutsideDefect_mulVec_dependency
    atom outside dependency hdependency
  have hdiag := diag_eq_zero_of_posKernel_of_isolated
    (unitOutsideDefect atom outside) dependency hdependencyPos hkernel index hisolated
  change atom index ⬝ᵥ atom index
      - (atom index ⬝ᵥ outside) * (atom index ⬝ᵥ outside) = 0 at hdiag
  exact eq_reading_smul_of_unitEnergy_general (atom index) outside houtside hdiag

/-- The geometric pair-plane alternative needs no norm normalization on the
four block atoms. -/
theorem unitOutsideDefect_parallel_or_pairPlanes_general
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (dependency coefficient : Fin 4 → ℝ)
    (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (hcoefficient : atomBlend atom coefficient = outside)
    (houtside : outside ⬝ᵥ outside = 1)
    (hoff : ∀ first second, first ≠ second →
      unitOutsideDefect atom outside first second ≤ 0) :
    (∃ index, atom index = (atom index ⬝ᵥ outside) • outside) ∨
      (tripleBracket (atom 0) (atom 1) outside = 0 ∧
        tripleBracket (atom 2) (atom 3) outside = 0) ∨
      (tripleBracket (atom 0) (atom 2) outside = 0 ∧
        tripleBracket (atom 1) (atom 3) outside = 0) ∨
      (tripleBracket (atom 0) (atom 3) outside = 0 ∧
        tripleBracket (atom 1) (atom 2) outside = 0) := by
  rcases unitOutsideDefect_disconnected atom outside dependency coefficient
      hdependencyPos hdependency hcoefficient houtside hoff with
    ⟨index, hisolated⟩ | hcut
  · exact Or.inl ⟨index,
      atom_eq_reading_smul_outside_of_isolated_unitOutsideDefect_general
        atom outside dependency hdependencyPos hdependency houtside index hisolated⟩
  rcases hcut with hcut | hcut | hcut
  · rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
      atom outside houtside 0 1 2 3 hcut.1 hcut.2.1 hcut.2.2.1 with
      hpar | hpar | hplanes
    · exact Or.inl ⟨0, hpar⟩
    · exact Or.inl ⟨2, hpar⟩
    · exact Or.inr (Or.inl hplanes)
  · rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
      atom outside houtside 0 2 1 3 hcut.1 hcut.2.1 hcut.2.2.1 with
      hpar | hpar | hplanes
    · exact Or.inl ⟨0, hpar⟩
    · exact Or.inl ⟨1, hpar⟩
    · exact Or.inr (Or.inr (Or.inl hplanes))
  · rcases parallel_or_pairBrackets_zero_of_unitOutsideDefect_cut
      atom outside houtside 0 3 1 2 hcut.1 hcut.2.1 hcut.2.2.1 with
      hpar | hpar | hplanes
    · exact Or.inl ⟨0, hpar⟩
    · exact Or.inl ⟨1, hpar⟩
    · exact Or.inr (Or.inr (Or.inr hplanes))

/-- The full unit-shell exchange scalar is invariant under the explicit
four-vector orientation, up to a nonnegative square. -/
theorem orientedFour_unitOutside_exchangeScalar_eq
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (first second : Fin 4) :
    (orientedFour atom first ⬝ᵥ orientedFour atom second)
        * (2 * (orientedFour atom first ⬝ᵥ outside)
              * (orientedFour atom second ⬝ᵥ outside)
            - 2 * (orientedFour atom first ⬝ᵥ orientedFour atom second))
      = (orientedFourScale atom first * orientedFourScale atom second) ^ 2
          * ((atom first ⬝ᵥ atom second)
            * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
              - 2 * (atom first ⬝ᵥ atom second))) := by
  rw [orientedFour_eq_scale_smul, orientedFour_eq_scale_smul]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The selector defect itself transforms by the product of the two
orientation scales. -/
theorem orientedFour_unitOutsideDefect_eq
    (atom : Fin 4 → (Fin 3 → ℝ)) (outside : Fin 3 → ℝ)
    (first second : Fin 4) :
    unitOutsideDefect (orientedFour atom) outside first second
      = orientedFourScale atom first * orientedFourScale atom second
          * unitOutsideDefect atom outside first second := by
  simp only [unitOutsideDefect]
  rw [orientedFour_eq_scale_smul, orientedFour_eq_scale_smul]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Refusal of all six unit-shell exchanges makes the explicitly oriented
selector defect a Z-matrix. -/
theorem orientedFour_unitOutsideDefect_offDiag_nonpos_of_refusal
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (outside : Fin 3 → ℝ)
    (hall : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
          - 2 * (atom first ⬝ᵥ atom second)) ≤ 0) :
    ∀ first second, first ≠ second →
      unitOutsideDefect (orientedFour atom) outside first second ≤ 0 := by
  have hpairNeg := orientedFour_pairing_neg_of_unit_totalGap_posDef atom hunit hgap
  intro first second hne
  have hidentity := orientedFour_unitOutside_exchangeScalar_eq
    atom outside first second
  have hscaledNonneg : 0 ≤
      (orientedFourScale atom first * orientedFourScale atom second) ^ 2 := sq_nonneg _
  have horiginal := hall first second hne
  have hfull :
      (orientedFour atom first ⬝ᵥ orientedFour atom second)
        * (2 * (orientedFour atom first ⬝ᵥ outside)
              * (orientedFour atom second ⬝ᵥ outside)
            - 2 * (orientedFour atom first ⬝ᵥ orientedFour atom second)) ≤ 0 := by
    rw [hidentity]
    exact mul_nonpos_of_nonneg_of_nonpos hscaledNonneg horiginal
  have hp := hpairNeg first second hne
  change orientedFour atom first ⬝ᵥ orientedFour atom second
      - (orientedFour atom first ⬝ᵥ outside)
        * (orientedFour atom second ⬝ᵥ outside) ≤ 0
  nlinarith

/-- **THE ORIENTED UNIT-SHELL EQUALITY ALTERNATIVE.**  For the original unit
four-block, refusal of all six exchanges forces either an original block atom
parallel to the outside vector or one of the three original pair-plane
partitions. -/
theorem orientedFour_parallel_or_pairPlanes_of_unitOutside_refusal
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (outside : Fin 3 → ℝ) (houtside : outside ⬝ᵥ outside = 1)
    (hall : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
          - 2 * (atom first ⬝ᵥ atom second)) ≤ 0) :
    (∃ index : Fin 4, ∃ ratio : ℝ, atom index = ratio • outside) ∨
      (tripleBracket (atom 0) (atom 1) outside = 0 ∧
        tripleBracket (atom 2) (atom 3) outside = 0) ∨
      (tripleBracket (atom 0) (atom 2) outside = 0 ∧
        tripleBracket (atom 1) (atom 3) outside = 0) ∨
      (tripleBracket (atom 0) (atom 3) outside = 0 ∧
        tripleBracket (atom 1) (atom 2) outside = 0) := by
  have htriangle := fourUnit_triangle_pairing_products_neg atom hunit hgap
  have hpairNeg := orientedFour_pairing_neg atom htriangle
  obtain ⟨dependency, hdependencyPos, hdependency⟩ :=
    exists_pos_dependency_of_isPairwiseObtuse_fin_four
      (orientedFour atom) hpairNeg
  obtain ⟨coefficient, hcoefficient⟩ :=
    exists_atomBlend_eq_of_isPairwiseObtuse_fin_four
      (orientedFour atom) hpairNeg outside
  have hoff := orientedFour_unitOutsideDefect_offDiag_nonpos_of_refusal
    atom hunit hgap outside hall
  have hscaleNe := orientedFourScale_ne_zero atom htriangle
  have htransfer : ∀ first second,
      tripleBracket (orientedFour atom first) (orientedFour atom second) outside = 0 →
        tripleBracket (atom first) (atom second) outside = 0 := by
    intro first second hzero
    have hfactor :
        tripleBracket (orientedFour atom first) (orientedFour atom second) outside
          = orientedFourScale atom first * orientedFourScale atom second
              * tripleBracket (atom first) (atom second) outside := by
      calc
        tripleBracket (orientedFour atom first) (orientedFour atom second) outside
            = tripleBracket (orientedFourScale atom first • atom first)
                (orientedFourScale atom second • atom second) (1 • outside) := by
                  rw [orientedFour_eq_scale_smul, orientedFour_eq_scale_smul,
                    one_smul]
        _ = orientedFourScale atom first * orientedFourScale atom second * 1
              * tripleBracket (atom first) (atom second) outside :=
                tripleBracket_smul_slots _ _ _ _ _ _
        _ = _ := by ring
    rw [hfactor] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero (hscaleNe first) (hscaleNe second))
  rcases unitOutsideDefect_parallel_or_pairPlanes_general
      (orientedFour atom) outside dependency coefficient hdependencyPos
      hdependency hcoefficient houtside hoff with hparallel | hplanes
  · obtain ⟨index, hparallel⟩ := hparallel
    let scale := orientedFourScale atom index
    let ratio := atom index ⬝ᵥ outside
    refine Or.inl ⟨index, ratio, ?_⟩
    have hscaled : scale • atom index = scale • (ratio • outside) := by
      rw [show scale • atom index = orientedFour atom index by
          exact (orientedFour_eq_scale_smul atom index).symm,
        hparallel]
      simp only [scale, ratio, orientedFour_eq_scale_smul, smul_dotProduct,
        smul_eq_mul, smul_smul]
    exact smul_right_injective (Fin 3 → ℝ) (hscaleNe index) hscaled
  rcases hplanes with hplanes | hplanes | hplanes
  · exact Or.inr (Or.inl ⟨htransfer 0 1 hplanes.1,
      htransfer 2 3 hplanes.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨htransfer 0 2 hplanes.1,
      htransfer 1 3 hplanes.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨htransfer 0 3 hplanes.1,
      htransfer 1 2 hplanes.2⟩))

/-- The same oriented equality theorem retaining all four zero entries of the
selector defect, rather than only their pair-plane consequence. -/
theorem orientedFour_parallel_or_twoCut_of_unitOutside_refusal
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (outside : Fin 3 → ℝ) (houtside : outside ⬝ᵥ outside = 1)
    (hall : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
          - 2 * (atom first ⬝ᵥ atom second)) ≤ 0) :
    (∃ index : Fin 4, ∃ ratio : ℝ, atom index = ratio • outside) ∨
      (unitOutsideDefect atom outside 0 2 = 0 ∧
        unitOutsideDefect atom outside 0 3 = 0 ∧
        unitOutsideDefect atom outside 1 2 = 0 ∧
        unitOutsideDefect atom outside 1 3 = 0) ∨
      (unitOutsideDefect atom outside 0 1 = 0 ∧
        unitOutsideDefect atom outside 0 3 = 0 ∧
        unitOutsideDefect atom outside 2 1 = 0 ∧
        unitOutsideDefect atom outside 2 3 = 0) ∨
      (unitOutsideDefect atom outside 0 1 = 0 ∧
        unitOutsideDefect atom outside 0 2 = 0 ∧
        unitOutsideDefect atom outside 3 1 = 0 ∧
        unitOutsideDefect atom outside 3 2 = 0) := by
  have htriangle := fourUnit_triangle_pairing_products_neg atom hunit hgap
  have hpairNeg := orientedFour_pairing_neg atom htriangle
  obtain ⟨dependency, hdependencyPos, hdependency⟩ :=
    exists_pos_dependency_of_isPairwiseObtuse_fin_four
      (orientedFour atom) hpairNeg
  obtain ⟨coefficient, hcoefficient⟩ :=
    exists_atomBlend_eq_of_isPairwiseObtuse_fin_four
      (orientedFour atom) hpairNeg outside
  have hoff := orientedFour_unitOutsideDefect_offDiag_nonpos_of_refusal
    atom hunit hgap outside hall
  have hscaleNe := orientedFourScale_ne_zero atom htriangle
  have hzeroTransfer : ∀ first second,
      unitOutsideDefect (orientedFour atom) outside first second = 0 →
        unitOutsideDefect atom outside first second = 0 := by
    intro first second hzero
    rw [orientedFour_unitOutsideDefect_eq] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero (hscaleNe first) (hscaleNe second))
  rcases unitOutsideDefect_disconnected (orientedFour atom) outside
      dependency coefficient hdependencyPos hdependency hcoefficient houtside hoff with
    ⟨index, hisolated⟩ | hcut
  · have hparallel :=
      atom_eq_reading_smul_outside_of_isolated_unitOutsideDefect_general
        (orientedFour atom) outside dependency hdependencyPos hdependency
        houtside index hisolated
    let scale := orientedFourScale atom index
    let ratio := atom index ⬝ᵥ outside
    refine Or.inl ⟨index, ratio, ?_⟩
    have hscaled : scale • atom index = scale • (ratio • outside) := by
      rw [show scale • atom index = orientedFour atom index by
          exact (orientedFour_eq_scale_smul atom index).symm,
        hparallel]
      simp only [scale, ratio, orientedFour_eq_scale_smul, smul_dotProduct,
        smul_eq_mul, smul_smul]
    exact smul_right_injective (Fin 3 → ℝ) (hscaleNe index) hscaled
  rcases hcut with hcut | hcut | hcut
  · exact Or.inr (Or.inl ⟨hzeroTransfer 0 2 hcut.1,
      hzeroTransfer 0 3 hcut.2.1, hzeroTransfer 1 2 hcut.2.2.1,
      hzeroTransfer 1 3 hcut.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hzeroTransfer 0 1 hcut.1,
      hzeroTransfer 0 3 hcut.2.1, hzeroTransfer 2 1 hcut.2.2.1,
      hzeroTransfer 2 3 hcut.2.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hzeroTransfer 0 1 hcut.1,
      hzeroTransfer 0 2 hcut.2.1, hzeroTransfer 3 1 hcut.2.2.1,
      hzeroTransfer 3 2 hcut.2.2.2⟩))

/-- **THE ACTUAL TWO-OUTSIDE EQUALITY SHELL HAS SIX CASES.**  For a unit
positive four-block, two pairwise-independent unit outside vectors which
refuse every exchange choose two distinct circuit-diagonal partitions. -/
theorem two_unitOutside_refusals_distinct_pairPlanes
    (atom : Fin 4 → (Fin 3 → ℝ)) (left right : Fin 3 → ℝ)
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hleftUnit : left ⬝ᵥ left = 1) (hrightUnit : right ⬝ᵥ right = 1)
    (hallLeft : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ left) * (atom second ⬝ᵥ left)
          - 2 * (atom first ⬝ᵥ atom second)) ≤ 0)
    (hallRight : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ right) * (atom second ⬝ᵥ right)
          - 2 * (atom first ⬝ᵥ atom second)) ≤ 0)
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
  have hleftPlanes := orientedFour_parallel_or_pairPlanes_of_unitOutside_refusal
    atom hunit hgap left hleftUnit hallLeft
  have hrightPlanes := orientedFour_parallel_or_pairPlanes_of_unitOutside_refusal
    atom hunit hgap right hrightUnit hallRight
  rcases hleftPlanes with ⟨index, ratio, hparallel⟩ | hleftPlanes
  · have hp := hleftPair index
    rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
    linarith
  rcases hrightPlanes with ⟨index, ratio, hparallel⟩ | hrightPlanes
  · have hp := hrightPair index
    rw [hparallel, pairGramDet_comm, pairGramDet_smul_self] at hp
    linarith
  have hgapExpanded :
      (atomMatrix (atom 0) + atomMatrix (atom 1) + atomMatrix (atom 2)
        + atomMatrix (atom 3) - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    convert hgap using 1
    rw [Fin.sum_univ_four]
  have hgapB :
      (atomMatrix (atom 0) + atomMatrix (atom 2) + atomMatrix (atom 1)
        + atomMatrix (atom 3) - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    simpa only [add_assoc, add_left_comm, add_comm] using hgapExpanded
  have hgapC :
      (atomMatrix (atom 0) + atomMatrix (atom 3) + atomMatrix (atom 1)
        + atomMatrix (atom 2) - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    simpa only [add_assoc, add_left_comm, add_comm] using hgapExpanded
  rcases hleftPlanes with hleftA | hleftB | hleftC <;>
    rcases hrightPlanes with hrightA | hrightB | hrightC
  · exact (false_of_two_outside_same_pairPlanes
      (atom 0) (atom 1) (atom 2) (atom 3) left right hgapExpanded
      (hblockPair 0 1 (by decide)) (hblockPair 2 3 (by decide)) houtsidePair
      hleftA.1 hrightA.1 hleftA.2 hrightA.2).elim
  · exact Or.inl ⟨hleftA, hrightB⟩
  · exact Or.inr (Or.inl ⟨hleftA, hrightC⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hleftB, hrightA⟩))
  · exact (false_of_two_outside_same_pairPlanes
      (atom 0) (atom 2) (atom 1) (atom 3) left right hgapB
      (hblockPair 0 2 (by decide)) (hblockPair 1 3 (by decide)) houtsidePair
      hleftB.1 hrightB.1 hleftB.2 hrightB.2).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hleftB, hrightC⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hleftC, hrightA⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hleftC, hrightB⟩))))
  · exact (false_of_two_outside_same_pairPlanes
      (atom 0) (atom 3) (atom 1) (atom 2) left right hgapC
      (hblockPair 0 3 (by decide)) (hblockPair 1 2 (by decide)) houtsidePair
      hleftC.1 hrightC.1 hleftC.2 hrightC.2).elim

end Gtz
