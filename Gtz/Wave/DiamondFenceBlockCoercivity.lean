/-
# The transverse coercivity of the eight diamond blocks

The moving-eigenvector comparison needed at the diamond fence is already the
generic theorem `Gtz.probe_coercivity_pinch`.  This module supplies its one
missing static input: the exact coercivity of every active diamond block on
the plane perpendicular to its null vector.  The four spine blocks have floor
`3/10`; the four rim blocks have floor `11/20`.
-/
import Gtz.Wave.DiamondFenceTraceSupport
import Gtz.Wave.DiamondNeighborhoodMirror
import Gtz.Wave.TieParallelPairWeightRegular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Gtz

open Matrix

theorem diamondChartSubset_card_three (activeLabel : Fin 8) :
    (diamondChartSubset activeLabel).card = 3 := by
  fin_cases activeLabel <;> decide

def diamondChartActivePick (activeLabel : Fin 8) : Fin 3 → Fin 5 :=
  ![![0, 1, 2], ![0, 1, 4], ![0, 2, 3], ![0, 3, 4],
    ![1, 2, 3], ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]] activeLabel

theorem diamondChartActivePick_injective (activeLabel : Fin 8) :
    Function.Injective (diamondChartActivePick activeLabel) := by
  fin_cases activeLabel <;> intro first second <;>
    fin_cases first <;> fin_cases second <;>
    simp [diamondChartActivePick]

noncomputable def diamondChartActiveBlock (activeLabel : Fin 8) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![1/5, rootSix/10, rootSix/10;
        rootSix/10, 9/20, 3/20;
        rootSix/10, 3/20, 9/20],
    !![1/5, rootSix/10, -(rootSix/10);
        rootSix/10, 9/20, -3/20;
        -(rootSix/10), -3/20, 9/20],
    !![1/5, rootSix/10, -(rootSix/10);
        rootSix/10, 9/20, -3/20;
        -(rootSix/10), -3/20, 9/20],
    !![1/5, -(rootSix/10), -(rootSix/10);
        -(rootSix/10), 9/20, 3/20;
        -(rootSix/10), 3/20, 9/20],
    !![9/20, 3/20, 7/20;
        3/20, 9/20, -3/20;
        7/20, -3/20, 9/20],
    !![9/20, 3/20, -3/20;
        3/20, 9/20, 7/20;
        -3/20, 7/20, 9/20],
    !![9/20, 7/20, -3/20;
        7/20, 9/20, 3/20;
        -3/20, 3/20, 9/20],
    !![9/20, -3/20, 7/20;
        -3/20, 9/20, 3/20;
        7/20, 3/20, 9/20]] activeLabel

theorem diamondChartActiveBlock_eq_submatrix (activeLabel : Fin 8) :
    diamondChartActiveBlock activeLabel =
      (chartStationaryGap diamondChartProjection diamondChartWeight).submatrix
        (diamondChartActivePick activeLabel) (diamondChartActivePick activeLabel) := by
  ext row column
  fin_cases activeLabel <;> fin_cases row <;> fin_cases column <;>
    simp [diamondChartActiveBlock, diamondChartActivePick, chartStationaryGap,
      diamondChartProjection, diamondChartWeight, diamondAxisFirst,
      diamondAxisSecond, diamondAxisThird, Matrix.submatrix_apply,
      Matrix.sub_apply, Matrix.diagonal, atomMatrix, Matrix.vecMulVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.tail_cons] <;>
    ring_nf <;> nlinarith [rootSix_sq]

noncomputable def diamondChartActiveTightDir (activeLabel : Fin 8) : Fin 3 → ℝ :=
  ![(Real.sqrt 8)⁻¹ • ![-rootSix, 1, 1],
    (Real.sqrt 8)⁻¹ • ![rootSix, -1, 1],
    (Real.sqrt 8)⁻¹ • ![rootSix, -1, 1],
    (Real.sqrt 8)⁻¹ • ![rootSix, 1, 1],
    (Real.sqrt 22)⁻¹ • ![-3, 2, 3],
    (Real.sqrt 22)⁻¹ • ![2, -3, 3],
    (Real.sqrt 22)⁻¹ • ![3, -3, 2],
    (Real.sqrt 22)⁻¹ • ![-3, -2, 3]] activeLabel

theorem diamondChartActiveTightDir_eq_restrict (activeLabel : Fin 8) :
    diamondChartActiveTightDir activeLabel = fun blockIndex =>
      diamondChartTightDir activeLabel (diamondChartActivePick activeLabel blockIndex) := by
  funext blockIndex
  fin_cases activeLabel <;> fin_cases blockIndex <;>
    simp [diamondChartActiveTightDir, diamondChartTightDir,
      diamondChartActivePick, diamondChartNormSquare, diamondChartRawDirection,
      diamondRawSpineFirst, diamondRawSpineSecond, diamondRawSpineThird,
      diamondRawSpineFourth, diamondRawRimFirst, diamondRawRimSecond,
      diamondRawRimThird, diamondRawRimFourth]

noncomputable def diamondChartActiveCoercivity (activeLabel : Fin 8) : ℝ :=
  if activeLabel.val < 4 then 3 / 10 else 11 / 20

theorem diamondChartActiveCoercivity_pos (activeLabel : Fin 8) :
    0 < diamondChartActiveCoercivity activeLabel := by
  rw [diamondChartActiveCoercivity]
  split <;> norm_num

theorem diamondChartActiveTightDir_dot_self (activeLabel : Fin 8) :
    diamondChartActiveTightDir activeLabel ⬝ᵥ
      diamondChartActiveTightDir activeLabel = 1 := by
  fin_cases activeLabel <;>
    simp [diamondChartActiveTightDir, diamondChartActivePick, diamondChartSubset,
      diamondChartTightDir, diamondChartNormSquare, diamondChartRawDirection,
      diamondRawSpineFirst, diamondRawSpineSecond, diamondRawSpineThird,
      diamondRawSpineFourth, diamondRawRimFirst, diamondRawRimSecond,
      diamondRawRimThird, diamondRawRimFourth, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> nlinarith [rootSix_sq,
      Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 22 by norm_num)]

noncomputable def diamondChartActiveRemainderVec (activeLabel : Fin 8) : Fin 3 → ℝ :=
  ![![Real.sqrt 2, Real.sqrt 3, Real.sqrt 3],
    ![Real.sqrt 2, Real.sqrt 3, -(Real.sqrt 3)],
    ![Real.sqrt 2, Real.sqrt 3, -(Real.sqrt 3)],
    ![Real.sqrt 2, -(Real.sqrt 3), -(Real.sqrt 3)],
    ![1, 0, 1], ![0, 1, 1], ![1, 1, 0], ![1, 0, 1]] activeLabel

noncomputable def diamondChartActiveRemainderScale (activeLabel : Fin 8) : ℝ :=
  if activeLabel.val < 4 then 1 / 16 else 1 / 8

theorem diamondChartActiveRemainderScale_nonneg (activeLabel : Fin 8) :
    0 ≤ diamondChartActiveRemainderScale activeLabel := by
  rw [diamondChartActiveRemainderScale]
  split <;> norm_num

theorem diamondChartActiveBlock_transpose (activeLabel : Fin 8) :
    (diamondChartActiveBlock activeLabel)ᵀ = diamondChartActiveBlock activeLabel := by
  rw [diamondChartActiveBlock_eq_submatrix, Matrix.transpose_submatrix,
    chartStationaryGap_transpose diamondChartProjection_transpose]

/-- The exact spectral remainder.  After removing the coercivity floor on the
plane perpendicular to the null direction, one positive rank-one line remains. -/
theorem diamondChartActiveBlock_sub_floor_eq (activeLabel : Fin 8) :
    diamondChartActiveBlock activeLabel
        - diamondChartActiveCoercivity activeLabel •
            (1 - atomMatrix (diamondChartActiveTightDir activeLabel))
      = diamondChartActiveRemainderScale activeLabel •
          atomMatrix (diamondChartActiveRemainderVec activeLabel) := by
  ext row column
  fin_cases activeLabel <;> fin_cases row <;> fin_cases column <;>
    simp [diamondChartActiveBlock, diamondChartActiveCoercivity,
      diamondChartActiveRemainderScale, diamondChartActiveRemainderVec,
      diamondChartActiveTightDir, diamondChartActivePick,
      diamondChartTightDir, diamondChartNormSquare, diamondChartRawDirection,
      diamondRawSpineFirst, diamondRawSpineSecond, diamondRawSpineThird,
      diamondRawSpineFourth, diamondRawRimFirst, diamondRawRimSecond,
      diamondRawRimThird, diamondRawRimFourth, chartStationaryGap,
      diamondChartProjection, diamondChartWeight, diamondAxisFirst,
      diamondAxisSecond, diamondAxisThird, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.submatrix_apply, Matrix.one_apply, Matrix.diagonal, atomMatrix,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.tail_cons] <;>
    field_simp <;> ring_nf <;>
    simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 22 by norm_num), rootSix_sq,
      rootSix] <;>
    ring_nf
  all_goals nlinarith [diamondFence_sqrt_two_mul_sqrt_three]

theorem diamondChartActiveBlock_sub_floor_posSemidef (activeLabel : Fin 8) :
    (diamondChartActiveBlock activeLabel
        - diamondChartActiveCoercivity activeLabel •
            (1 - atomMatrix (diamondChartActiveTightDir activeLabel))).PosSemidef := by
  rw [diamondChartActiveBlock_sub_floor_eq]
  exact (posSemidef_atomMatrix (diamondChartActiveRemainderVec activeLabel)).smul
    (diamondChartActiveRemainderScale_nonneg activeLabel)

/-- **THE EIGHT EXACT TRANSVERSE FLOORS.** -/
theorem diamondChartActiveBlock_coercive (activeLabel : Fin 8)
    (vec : Fin 3 → ℝ)
    (horth : vec ⬝ᵥ diamondChartActiveTightDir activeLabel = 0) :
    diamondChartActiveCoercivity activeLabel * (vec ⬝ᵥ vec)
      ≤ vec ⬝ᵥ (diamondChartActiveBlock activeLabel *ᵥ vec) := by
  have hinner :
      vec ⬝ᵥ ((1 - atomMatrix (diamondChartActiveTightDir activeLabel)) *ᵥ vec)
        = vec ⬝ᵥ vec := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, atomMatrix_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (diamondChartActiveTightDir activeLabel) vec, horth,
      zero_mul, sub_zero]
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (diamondChartActiveBlock_sub_floor_posSemidef activeLabel)).2 vec
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hinner] at hform
  linarith

/-! ## The moving block and the exact pinch -/

noncomputable def diamondChartBlockAt
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (weight : Fin 5 → ℝ)
    (activeLabel : Fin 8) : Matrix (Fin 3) (Fin 3) ℝ :=
  (chartStationaryGap projection weight).submatrix
    (diamondChartActivePick activeLabel) (diamondChartActivePick activeLabel)

theorem diamondChartBlockAt_diamond (activeLabel : Fin 8) :
    diamondChartBlockAt diamondChartProjection diamondChartWeight activeLabel
      = diamondChartActiveBlock activeLabel := by
  rw [diamondChartBlockAt, diamondChartActiveBlock_eq_submatrix]

theorem diamondChartBlockAt_transpose
    {projection : Matrix (Fin 5) (Fin 5) ℝ} (hsymmetric : projectionᵀ = projection)
    (weight : Fin 5 → ℝ) (activeLabel : Fin 8) :
    (diamondChartBlockAt projection weight activeLabel)ᵀ
      = diamondChartBlockAt projection weight activeLabel := by
  rw [diamondChartBlockAt, Matrix.transpose_submatrix,
    chartStationaryGap_transpose hsymmetric]

theorem diamondChartBlockAt_projectionBlock (design : WeightedDesign 5 3)
    (activeLabel : Fin 8) :
    diamondChartBlockAt (projectionOfDesign design) design.weight activeLabel
      = (projectionOfDesign design).submatrix
          (diamondChartActivePick activeLabel) (diamondChartActivePick activeLabel)
        - Matrix.diagonal
            (fun blockIndex => design.weight (diamondChartActivePick activeLabel blockIndex)) := by
  ext row column
  rcases eq_or_ne row column with rfl | hne
  · simp [diamondChartBlockAt, chartStationaryGap, Matrix.submatrix_apply,
      Matrix.sub_apply]
  · have hpickNe : diamondChartActivePick activeLabel row
        ≠ diamondChartActivePick activeLabel column :=
      Function.Injective.ne (diamondChartActivePick_injective activeLabel) hne
    simp [diamondChartBlockAt, chartStationaryGap, Matrix.submatrix_apply,
      Matrix.sub_apply, hne, hpickNe]

theorem not_posDef_diamondChartBlockAt_of_isTie (design : WeightedDesign 5 3)
    (htie : IsTie design) (activeLabel : Fin 8) :
    ¬ (diamondChartBlockAt (projectionOfDesign design) design.weight activeLabel).PosDef := by
  intro hposDef
  let pick := diamondChartActivePick activeLabel
  have hinjective : Function.Injective pick := diamondChartActivePick_injective activeLabel
  have hcard : (Finset.image pick Finset.univ).card = 3 := by
    rw [Finset.card_image_of_injective _ hinjective, Finset.card_univ, Fintype.card_fin]
  apply htie.2 (Finset.image pick Finset.univ) hcard
  apply (posDef_gap_iff_posDef_projectionBlock design pick hinjective).mpr
  rw [← diamondChartBlockAt_projectionBlock]
  exact hposDef

/-- A quadratic lower bound on the perturbation spends exactly `eta` from the
static coercivity constant. -/
theorem diamondChartBlockAt_coercive_of_perturbation
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (weight : Fin 5 → ℝ)
    (activeLabel : Fin 8) (eta : ℝ)
    (hperturb : ∀ vec : Fin 3 → ℝ,
      vec ⬝ᵥ diamondChartActiveTightDir activeLabel = 0 →
        -(eta * (vec ⬝ᵥ vec))
          ≤ vec ⬝ᵥ ((diamondChartBlockAt projection weight activeLabel
              - diamondChartActiveBlock activeLabel) *ᵥ vec)) :
    ∀ vec : Fin 3 → ℝ, vec ⬝ᵥ diamondChartActiveTightDir activeLabel = 0 →
      (diamondChartActiveCoercivity activeLabel - eta) * (vec ⬝ᵥ vec)
        ≤ vec ⬝ᵥ (diamondChartBlockAt projection weight activeLabel *ᵥ vec) := by
  intro vec horth
  have hbase := diamondChartActiveBlock_coercive activeLabel vec horth
  have hmove := hperturb vec horth
  have hsplit :
      diamondChartBlockAt projection weight activeLabel
        = diamondChartActiveBlock activeLabel
          + (diamondChartBlockAt projection weight activeLabel
              - diamondChartActiveBlock activeLabel) := by
    abel
  rw [hsplit, Matrix.add_mulVec, dotProduct_add]
  nlinarith

/-- **THE MOVING-EIGENVECTOR COMPARISON, SHARP FORM.**  If the perturbed
active block is not positive definite and its transverse compression has lost
at most `eta` from the diamond floor, then its FROZEN null form is priced by
the squared off-null coupling.  This is `probe_coercivity_pinch` with all
diamond constants discharged. -/
theorem diamondChartBlockAt_fixedProbe_pinch
    (projection : Matrix (Fin 5) (Fin 5) ℝ) (weight : Fin 5 → ℝ)
    (hsymmetric : projectionᵀ = projection)
    (activeLabel : Fin 8) (eta : ℝ)
    (hmu : 0 < diamondChartActiveCoercivity activeLabel - eta)
    (hperturb : ∀ vec : Fin 3 → ℝ,
      vec ⬝ᵥ diamondChartActiveTightDir activeLabel = 0 →
        -(eta * (vec ⬝ᵥ vec))
          ≤ vec ⬝ᵥ ((diamondChartBlockAt projection weight activeLabel
              - diamondChartActiveBlock activeLabel) *ᵥ vec))
    (hnot : ¬ (diamondChartBlockAt projection weight activeLabel).PosDef) :
    (diamondChartActiveTightDir activeLabel ⬝ᵥ
        (diamondChartBlockAt projection weight activeLabel *ᵥ
          diamondChartActiveTightDir activeLabel))
        * (diamondChartActiveCoercivity activeLabel - eta)
      ≤ (diamondChartBlockAt projection weight activeLabel *ᵥ
            diamondChartActiveTightDir activeLabel
          - (diamondChartActiveTightDir activeLabel ⬝ᵥ
              (diamondChartBlockAt projection weight activeLabel *ᵥ
                diamondChartActiveTightDir activeLabel)) •
              diamondChartActiveTightDir activeLabel)
          ⬝ᵥ
        (diamondChartBlockAt projection weight activeLabel *ᵥ
            diamondChartActiveTightDir activeLabel
          - (diamondChartActiveTightDir activeLabel ⬝ᵥ
              (diamondChartBlockAt projection weight activeLabel *ᵥ
                diamondChartActiveTightDir activeLabel)) •
              diamondChartActiveTightDir activeLabel) := by
  exact probe_coercivity_pinch
    (diamondChartBlockAt_transpose hsymmetric weight activeLabel)
    (diamondChartActiveTightDir_dot_self activeLabel) hmu
    (diamondChartBlockAt_coercive_of_perturbation projection weight activeLabel eta hperturb)
    hnot

/-- The moving-eigenvector comparison with non-positive-definiteness supplied
directly by a five-atom tie. -/
theorem diamondTie_fixedProbe_pinch
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (activeLabel : Fin 8) (eta : ℝ)
    (hmu : 0 < diamondChartActiveCoercivity activeLabel - eta)
    (hperturb : ∀ vec : Fin 3 → ℝ,
      vec ⬝ᵥ diamondChartActiveTightDir activeLabel = 0 →
        -(eta * (vec ⬝ᵥ vec))
          ≤ vec ⬝ᵥ ((diamondChartBlockAt (projectionOfDesign design) design.weight activeLabel
              - diamondChartActiveBlock activeLabel) *ᵥ vec)) :
    (diamondChartActiveTightDir activeLabel ⬝ᵥ
        (diamondChartBlockAt (projectionOfDesign design) design.weight activeLabel *ᵥ
          diamondChartActiveTightDir activeLabel))
        * (diamondChartActiveCoercivity activeLabel - eta)
      ≤ (diamondChartBlockAt (projectionOfDesign design) design.weight activeLabel *ᵥ
            diamondChartActiveTightDir activeLabel
          - (diamondChartActiveTightDir activeLabel ⬝ᵥ
              (diamondChartBlockAt (projectionOfDesign design) design.weight activeLabel *ᵥ
                diamondChartActiveTightDir activeLabel)) •
              diamondChartActiveTightDir activeLabel)
          ⬝ᵥ
        (diamondChartBlockAt (projectionOfDesign design) design.weight activeLabel *ᵥ
            diamondChartActiveTightDir activeLabel
          - (diamondChartActiveTightDir activeLabel ⬝ᵥ
              (diamondChartBlockAt (projectionOfDesign design) design.weight activeLabel *ᵥ
                diamondChartActiveTightDir activeLabel)) •
              diamondChartActiveTightDir activeLabel) := by
  exact diamondChartBlockAt_fixedProbe_pinch
    (projectionOfDesign design) design.weight (projectionOfDesign_transpose design)
    activeLabel eta hmu hperturb
    (not_posDef_diamondChartBlockAt_of_isTie design htie activeLabel)

end Gtz
