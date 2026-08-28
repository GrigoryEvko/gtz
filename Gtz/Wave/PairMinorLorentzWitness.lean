/-
# The exact Lorentz witness of the pair-minor grid

The previous wave identified the negated pair-minor grid as

  `-Q = squaredPairingGrid - x x^T`,

where `x` is the leverage-excess vector.  Off the conic locus the first term
is positive definite and the inverse reading of `x` is strictly above one.
This module turns that determinant observation into the full, de-spectralized
signature witness consumed by `Gtz.cap_criterion`.

Under the pair family, `-Q` is also a symmetric Z-matrix.  Taking coordinatewise
absolute values cannot increase its quadratic form, so its negative cone meets
the nonnegative orthant.  This is the valid sign consequence of the Z-matrix
structure; principal cofactor signs do *not* follow (an exact rational
counterexample is recorded in `scratchpad/uniform_pair_cofactor_counterexample.py`).
-/
import Gtz.Wave.UniformPairMinorFloor
import Gtz.Corner.CapCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- The canonical negative direction of the rank-one downdate. -/
noncomputable def pairMinorNegativeDirection (D : WeightedDesign 6 3) : Fin 6 → ℝ :=
  (squaredPairingGrid D.atom)⁻¹ *ᵥ leverageExcessVector D

/-- The negated pair-minor grid is the squared Gram minus one outer square. -/
theorem neg_pairGapMinorGrid_eq_squaredPairingGrid_sub_excess_outer
    (D : WeightedDesign 6 3) :
    -pairGapMinorGrid D
      = squaredPairingGrid D.atom - atomMatrix (leverageExcessVector D) := by
  rw [squaredPairingGrid_eq_excess_outer_sub_pairGapMinorGrid]
  module

/-- The pair-minor grid is symmetric. -/
theorem neg_pairGapMinorGrid_transpose (D : WeightedDesign 6 3) :
    (-pairGapMinorGrid D)ᵀ = -pairGapMinorGrid D := by
  ext left right
  simp only [Matrix.transpose_apply, Matrix.neg_apply, pairGapMinorGrid, Matrix.of_apply]
  rw [pairGapMinor_comm]

/-- The canonical direction solves the positive-definite squared-Gram system. -/
theorem squaredPairingGrid_mulVec_pairMinorNegativeDirection
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D) :
    squaredPairingGrid D.atom *ᵥ pairMinorNegativeDirection D
      = leverageExcessVector D := by
  have hunit : IsUnit (squaredPairingGrid D.atom).det :=
    isUnit_iff_ne_zero.mpr (det_squaredPairingGrid_ne_zero_of_stressFree D hstressFree)
  rw [pairMinorNegativeDirection, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- The pair-minor grid sends its canonical negative direction to a negative
multiple of the excess vector. -/
theorem neg_pairGapMinorGrid_mulVec_pairMinorNegativeDirection
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D) :
    (-pairGapMinorGrid D) *ᵥ pairMinorNegativeDirection D
      = (1 - leverageExcessVector D
          ⬝ᵥ pairMinorNegativeDirection D) • leverageExcessVector D := by
  rw [neg_pairGapMinorGrid_eq_squaredPairingGrid_sub_excess_outer,
    Matrix.sub_mulVec,
    squaredPairingGrid_mulVec_pairMinorNegativeDirection D hstressFree,
    show atomMatrix (leverageExcessVector D)
        = Matrix.vecMulVec (leverageExcessVector D) (leverageExcessVector D) from rfl,
    vecMulVec_mulVec_eq]
  module

/-- **THE CANONICAL DIRECTION IS STRICTLY NEGATIVE.** -/
theorem pairMinorNegativeDirection_form_neg
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D) :
    pairMinorNegativeDirection D
        ⬝ᵥ ((-pairGapMinorGrid D) *ᵥ pairMinorNegativeDirection D) < 0 := by
  have hfloor := four_thirds_le_excess_squaredPairingGrid_inv_form D hstressFree
  have haction := neg_pairGapMinorGrid_mulVec_pairMinorNegativeDirection D hstressFree
  rw [haction, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (pairMinorNegativeDirection D) (leverageExcessVector D)]
  change (1 - leverageExcessVector D ⬝ᵥ pairMinorNegativeDirection D)
      * (leverageExcessVector D ⬝ᵥ pairMinorNegativeDirection D) < 0
  change (4 : ℝ) / 3 ≤ leverageExcessVector D
      ⬝ᵥ pairMinorNegativeDirection D at hfloor
  nlinarith

/-- The canonical negative direction is nonzero. -/
theorem pairMinorNegativeDirection_ne_zero
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D) :
    pairMinorNegativeDirection D ≠ 0 := by
  intro hzero
  have hneg := pairMinorNegativeDirection_form_neg D hstressFree
  rw [hzero, zero_dotProduct] at hneg
  exact lt_irrefl 0 hneg

/-- **THE ORTHOGONAL COMPLEMENT IS STRICTLY POSITIVE.**  Orthogonality is for
the `-Q` bilinear form, exactly as required by the cap criterion. -/
theorem neg_pairGapMinorGrid_form_pos_of_orthogonal
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D)
    {probe : Fin 6 → ℝ} (hprobe : probe ≠ 0)
    (horthogonal : probe ⬝ᵥ ((-pairGapMinorGrid D)
      *ᵥ pairMinorNegativeDirection D) = 0) :
    0 < probe ⬝ᵥ ((-pairGapMinorGrid D) *ᵥ probe) := by
  have hfloor := four_thirds_le_excess_squaredPairingGrid_inv_form D hstressFree
  have haction := neg_pairGapMinorGrid_mulVec_pairMinorNegativeDirection D hstressFree
  rw [haction, dotProduct_smul, smul_eq_mul] at horthogonal
  have hfactor : 1 - leverageExcessVector D ⬝ᵥ pairMinorNegativeDirection D ≠ 0 := by
    change (4 : ℝ) / 3 ≤ leverageExcessVector D
      ⬝ᵥ pairMinorNegativeDirection D at hfloor
    linarith
  have hexcessOrth : probe ⬝ᵥ leverageExcessVector D = 0 :=
    (mul_eq_zero.mp horthogonal).resolve_left hfactor
  have hform : probe ⬝ᵥ ((-pairGapMinorGrid D) *ᵥ probe)
      = probe ⬝ᵥ (squaredPairingGrid D.atom *ᵥ probe)
        - (leverageExcessVector D ⬝ᵥ probe) ^ 2 := by
    rw [neg_pairGapMinorGrid_eq_squaredPairingGrid_sub_excess_outer,
      Matrix.sub_mulVec, dotProduct_sub,
      show atomMatrix (leverageExcessVector D)
          = Matrix.vecMulVec (leverageExcessVector D) (leverageExcessVector D) from rfl,
      vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul,
      dotProduct_comm probe (leverageExcessVector D)]
    ring
  have hgramPos := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (squaredPairingGrid_posDef_of_stressFree D hstressFree)).2 hprobe
  rw [star_trivial] at hgramPos
  rw [hform, dotProduct_comm (leverageExcessVector D) probe, hexcessOrth]
  simpa using hgramPos

/-- The weak complement form used directly by `Gtz.cap_criterion`. -/
theorem neg_pairGapMinorGrid_form_nonneg_of_orthogonal
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D)
    (probe : Fin 6 → ℝ)
    (horthogonal : probe ⬝ᵥ ((-pairGapMinorGrid D)
      *ᵥ pairMinorNegativeDirection D) = 0) :
    0 ≤ probe ⬝ᵥ ((-pairGapMinorGrid D) *ᵥ probe) := by
  rcases eq_or_ne probe 0 with rfl | hprobe
  · simp
  · exact (neg_pairGapMinorGrid_form_pos_of_orthogonal
      D hstressFree hprobe horthogonal).le

/-- **THE PAIR-MINOR CAP CRITERION.**  The preceding two theorems pin the
signature without eigenvalues, so every rank-one completion is decided by one
inverse reading. -/
theorem posSemidef_neg_pairGapMinorGrid_add_atomMatrix_iff
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D)
    (probe : Fin 6 → ℝ) :
    ((-pairGapMinorGrid D) + atomMatrix probe).PosSemidef
      ↔ probe ⬝ᵥ ((-pairGapMinorGrid D)⁻¹ *ᵥ probe) ≤ -1 := by
  apply cap_criterion (neg_pairGapMinorGrid_transpose D)
    (isUnit_iff_ne_zero.mpr
      (ne_of_lt (det_neg_pairGapMinorGrid_lt_zero_of_stressFree D hstressFree)))
    (pairMinorNegativeDirection_form_neg D hstressFree)
    (neg_pairGapMinorGrid_form_nonneg_of_orthogonal D hstressFree)

/-! ## The Z-matrix sign supplied by the pair family -/

/-- A heavy atom gives a positive diagonal in the negated pair-minor grid. -/
theorem neg_pairGapMinorGrid_diag_pos_of_heavy
    (D : WeightedDesign 6 3) {label : Fin 6}
    (hheavy : 1 < leverageOf (D.atom label)) :
    0 < (-pairGapMinorGrid D) label label := by
  change 0 < -pairGapMinor (D.atom label) (D.atom label)
  rw [pairGapMinor_self]
  linarith

/-- Pair-minor nonnegativity is exactly the nonpositive off-diagonal sign of
the negated grid. -/
theorem neg_pairGapMinorGrid_offDiag_nonpos_of_pairMinorNonneg
    (D : WeightedDesign 6 3)
    (hpairs : ∀ left right : Fin 6, left ≠ right →
      0 ≤ pairGapMinor (D.atom left) (D.atom right))
    {left right : Fin 6} (hne : left ≠ right) :
    (-pairGapMinorGrid D) left right ≤ 0 := by
  change -pairGapMinor (D.atom left) (D.atom right) ≤ 0
  linarith [hpairs left right hne]

/-- One row of the negated grid is its positive diagonal contribution minus
the pair-minor-weighted contributions of the other five labels. -/
theorem neg_pairGapMinorGrid_mulVec_apply_eq_diag_sub_offDiag
    (D : WeightedDesign 6 3) (vector : Fin 6 → ℝ) (label : Fin 6) :
    ((-pairGapMinorGrid D) *ᵥ vector) label
      = (2 * leverageOf (D.atom label) - 1) * vector label
        - ∑ other ∈ (Finset.univ : Finset (Fin 6)).erase label,
            pairGapMinor (D.atom label) (D.atom other) * vector other := by
  change (∑ other, -pairGapMinor (D.atom label) (D.atom other) * vector other)
      = _
  have hsplit := Finset.sum_erase_add
    (s := (Finset.univ : Finset (Fin 6)))
    (f := fun other => pairGapMinor (D.atom label) (D.atom other) * vector other)
    (Finset.mem_univ label)
  rw [pairGapMinor_self] at hsplit
  have hneg : (∑ other, -pairGapMinor (D.atom label) (D.atom other) * vector other)
      = -(∑ other, pairGapMinor (D.atom label) (D.atom other) * vector other) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun other _ => ?_
    ring
  rw [hneg, ← hsplit]
  ring

/-- Coordinatewise absolute value cannot increase a quadratic form whose
off-diagonal entries are nonpositive. -/
theorem abs_quadForm_le_of_offDiag_nonpos
    {n : ℕ} (form : Matrix (Fin n) (Fin n) ℝ)
    (hoffDiag : ∀ left right : Fin n, left ≠ right → form left right ≤ 0)
    (vector : Fin n → ℝ) :
    (fun index => |vector index|)
        ⬝ᵥ (form *ᵥ fun index => |vector index|)
      ≤ vector ⬝ᵥ (form *ᵥ vector) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun left _ => Finset.sum_le_sum fun right _ => ?_
  rcases eq_or_ne left right with rfl | hne
  · have heq : |vector left| * (form left left * |vector left|)
        = vector left * (form left left * vector left) := by
      calc
        |vector left| * (form left left * |vector left|)
            = form left left * |vector left| ^ 2 := by ring
        _ = form left left * vector left ^ 2 := by rw [sq_abs]
        _ = vector left * (form left left * vector left) := by ring
    exact heq.le
  · have hprod : vector left * vector right
        ≤ |vector left| * |vector right| := by
      rw [← abs_mul]
      exact le_abs_self (vector left * vector right)
    have hmul := mul_le_mul_of_nonpos_left hprod (hoffDiag left right hne)
    nlinarith

/-- **THE NEGATIVE CONE MEETS THE NONNEGATIVE ORTHANT.**  Under the pair
family, take absolute values of the canonical negative direction. -/
theorem abs_pairMinorNegativeDirection_form_neg
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D)
    (hpairs : ∀ left right : Fin 6, left ≠ right →
      0 ≤ pairGapMinor (D.atom left) (D.atom right)) :
    (fun index => |pairMinorNegativeDirection D index|)
        ⬝ᵥ ((-pairGapMinorGrid D)
          *ᵥ fun index => |pairMinorNegativeDirection D index|) < 0 := by
  have hle := abs_quadForm_le_of_offDiag_nonpos (-pairGapMinorGrid D)
    (fun left right hne =>
      neg_pairGapMinorGrid_offDiag_nonpos_of_pairMinorNonneg D hpairs hne)
    (pairMinorNegativeDirection D)
  exact lt_of_le_of_lt hle (pairMinorNegativeDirection_form_neg D hstressFree)

/-- **A CONCRETE NEGATIVE ROW IN THE POSITIVE CONE.**  The absolute canonical
direction is coordinatewise nonnegative and has negative total quadratic
form, so one positive coordinate is sent to a strictly negative coordinate.
This is the vertex-level inequality available to any later refusal argument. -/
theorem exists_pos_absNegativeDirection_and_mulVec_neg
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D)
    (hpairs : ∀ left right : Fin 6, left ≠ right →
      0 ≤ pairGapMinor (D.atom left) (D.atom right)) :
    ∃ label : Fin 6,
      0 < |pairMinorNegativeDirection D label|
        ∧ ((-pairGapMinorGrid D)
          *ᵥ fun index => |pairMinorNegativeDirection D index|) label < 0 := by
  set positiveDirection : Fin 6 → ℝ :=
    fun index => |pairMinorNegativeDirection D index|
  have hneg := abs_pairMinorNegativeDirection_form_neg D hstressFree hpairs
  change positiveDirection
      ⬝ᵥ ((-pairGapMinorGrid D) *ᵥ positiveDirection) < 0 at hneg
  rw [dotProduct] at hneg
  have hexists : ∃ label : Fin 6,
      positiveDirection label
        * ((-pairGapMinorGrid D) *ᵥ positiveDirection) label < 0 := by
    by_contra hnone
    push Not at hnone
    have hsum : 0 ≤ ∑ label,
        positiveDirection label
          * ((-pairGapMinorGrid D) *ᵥ positiveDirection) label :=
      Finset.sum_nonneg fun label _ => hnone label
    linarith
  obtain ⟨label, hproduct⟩ := hexists
  have hcoord : 0 ≤ positiveDirection label := abs_nonneg _
  have hcoordPos : 0 < positiveDirection label := by
    rcases hcoord.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul] at hproduct
      exact absurd hproduct (not_lt.mpr le_rfl)
    · exact hpos
  have haction : ((-pairGapMinorGrid D) *ᵥ positiveDirection) label < 0 := by
    nlinarith [hproduct, hcoordPos]
  exact ⟨label, hcoordPos, haction⟩

/-- **THE LOCAL PAIR-MINOR OVERLOAD.**  The negative row says that at one
positive coordinate the weighted sum of the other five pair minors strictly
beats the diagonal price `2 leverage - 1`. -/
theorem exists_pairMinor_neighbor_overload
    (D : WeightedDesign 6 3) (hstressFree : IsStressFreeDesign D)
    (hpairs : ∀ left right : Fin 6, left ≠ right →
      0 ≤ pairGapMinor (D.atom left) (D.atom right)) :
    ∃ label : Fin 6,
      0 < |pairMinorNegativeDirection D label|
        ∧ (2 * leverageOf (D.atom label) - 1)
              * |pairMinorNegativeDirection D label|
          < ∑ other ∈ (Finset.univ : Finset (Fin 6)).erase label,
              pairGapMinor (D.atom label) (D.atom other)
                * |pairMinorNegativeDirection D other| := by
  obtain ⟨label, hpositive, hnegative⟩ :=
    exists_pos_absNegativeDirection_and_mulVec_neg D hstressFree hpairs
  rw [neg_pairGapMinorGrid_mulVec_apply_eq_diag_sub_offDiag] at hnegative
  exact ⟨label, hpositive, by linarith⟩

end Gtz
