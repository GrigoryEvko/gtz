/-
# Polar support of the five-three common quadric

A homogeneous quadratic form on a plane has degree two.  If it vanishes on
three distinct lines in that plane, it vanishes identically there.  In the
primitive `(5,3)` tie, the two dependent triples share one atom and give two
such planes.  Therefore the common quadric has the shared atom in its radical
and vanishes polar-wise inside each plane.

After the scaled-frame lift, the chart balance direction has zero shared row,
zero diagonal, and zero entries inside each of the two pair classes.  Its only
possible support is the `2 x 2` cross block between those classes—the exact
transportation block observed numerically.
-/
import Gtz.Wave.FiveAtomQuadricChartDirection
import Gtz.Wave.FiveThreeSharpBracketPattern
import Gtz.Wave.CapturedPlaneProportionalKill
import Gtz.Design.KOneCappedMinimiser

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- **THREE DISTINCT NULL LINES KILL THE POLAR FORM ON THEIR PLANE.** -/
theorem quadric_polar_zero_of_primitive_dependent_triple
    {size : ℕ} (D : WeightedDesign size 3)
    (hprimitive : IsPrimitiveDesign D)
    {first second third : Fin size}
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third)
    {form : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : formᵀ = form)
    (hquadric : ∀ label, D.atom label ⬝ᵥ (form *ᵥ D.atom label) = 0)
    (hdependent : tripleBracket (D.atom first) (D.atom second)
      (D.atom third) = 0) :
    D.atom first ⬝ᵥ (form *ᵥ D.atom second) = 0
      ∧ D.atom first ⬝ᵥ (form *ᵥ D.atom third) = 0
      ∧ D.atom second ⬝ᵥ (form *ᵥ D.atom third) = 0 := by
  have hfirstNe : D.atom first ≠ 0 :=
    atom_ne_zero_of_isPrimitiveDesign (by omega) D hprimitive first
  have harea : 0 < crossNormSq (D.atom first) (D.atom second) :=
    crossNormSq_pos_of_not_parallel (D.atom first) (D.atom second) hfirstNe
      (fun ratio => hprimitive first second ratio hfirstSecond)
  have hareaNe : leverageOf (D.atom first) * leverageOf (D.atom second)
      - (D.atom first ⬝ᵥ D.atom second) ^ 2 ≠ 0 := by
    rw [← crossNormSq_eq_leverage_mul_sub_sq]
    exact harea.ne'
  obtain ⟨alpha, beta, hthird⟩ := exists_planeCoeff_of_tripleBracket_eq_zero
    (D.atom first) (D.atom second) (D.atom third) hareaNe hdependent
  have halpha : alpha ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul, zero_add] at hthird
    exact hprimitive second third beta hsecondThird hthird
  have hbeta : beta ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul, add_zero] at hthird
    exact hprimitive first third alpha hfirstThird hthird
  have hcrossSymm : D.atom second ⬝ᵥ (form *ᵥ D.atom first)
      = D.atom first ⬝ᵥ (form *ᵥ D.atom second) :=
    dot_mulVec_comm hsymm (D.atom second) (D.atom first)
  have hquadricExpansion :
      D.atom third ⬝ᵥ (form *ᵥ D.atom third)
        = alpha ^ 2 * (D.atom first ⬝ᵥ (form *ᵥ D.atom first))
          + 2 * alpha * beta
            * (D.atom first ⬝ᵥ (form *ᵥ D.atom second))
          + beta ^ 2 * (D.atom second ⬝ᵥ (form *ᵥ D.atom second)) := by
    rw [hthird, Matrix.mulVec_add]
    simp only [Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hcrossSymm]
    ring
  have hcross : D.atom first ⬝ᵥ (form *ᵥ D.atom second) = 0 := by
    have hproduct : alpha * beta
        * (D.atom first ⬝ᵥ (form *ᵥ D.atom second)) = 0 := by
      rw [hquadric third, hquadric first, hquadric second] at hquadricExpansion
      nlinarith
    rcases mul_eq_zero.mp hproduct with hzero | hzero
    · exact False.elim ((mul_ne_zero halpha hbeta) hzero)
    · exact hzero
  have hfirstThird : D.atom first ⬝ᵥ (form *ᵥ D.atom third) = 0 := by
    rw [hthird, Matrix.mulVec_add]
    simp only [Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    rw [hquadric first, hcross]
    ring
  have hsecondThird : D.atom second ⬝ᵥ (form *ᵥ D.atom third) = 0 := by
    rw [hthird, Matrix.mulVec_add]
    simp only [Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    rw [hcrossSymm, hcross, hquadric second]
    ring
  exact ⟨hcross, hfirstThird, hsecondThird⟩

/-- **THE CANONICAL FIVE-THREE BALANCE DIRECTION IS A PURE `2 x 2` CROSS
BLOCK.**  The output gives the canonical relabeling and a nonzero signed chart
direction.  Its shared row, diagonal, and the two within-class entries vanish;
it is range-supported on both sides and commutes with the projection. -/
theorem exists_canonical_crossBlock_chartBalanceDirection_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) :
    ∃ (relabel : Equiv.Perm (Fin 5))
      (direction : Matrix (Fin 5) (Fin 5) ℝ),
      direction ≠ 0 ∧ directionᵀ = direction
        ∧ (∀ label, direction label label = 0)
        ∧ (∀ label, direction (relabel 0) label = 0)
        ∧ direction (relabel 1) (relabel 2) = 0
        ∧ direction (relabel 3) (relabel 4) = 0
        ∧ (direction (relabel 1) (relabel 3) ≠ 0
          ∨ direction (relabel 1) (relabel 4) ≠ 0
          ∨ direction (relabel 2) (relabel 3) ≠ 0
          ∨ direction (relabel 2) (relabel 4) ≠ 0)
        ∧ projectionOfDesign D * direction = direction
        ∧ direction * projectionOfDesign D = direction := by
  obtain ⟨relabel, pattern⟩ :=
    exists_canonicalFiveThreeBracketPattern D htie hprimitive
  obtain ⟨form, hformNe, hsymm, hquadric⟩ :=
    exists_commonQuadric_of_design_five D
  have hplaneOne := quadric_polar_zero_of_primitive_dependent_triple
    D hprimitive
      (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 1))
      (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 2))
      (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 2))
      hsymm hquadric pattern.dep012
  have hplaneTwo := quadric_polar_zero_of_primitive_dependent_triple
    D hprimitive
      (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 3))
      (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 4))
      (relabel.injective.ne (by decide : (3 : Fin 5) ≠ 4))
      hsymm hquadric pattern.dep034
  let direction := chartQuadricLift D form
  have hdirectionNe : direction ≠ 0 :=
    (chartQuadricLift_eq_zero_iff D form).not.mpr hformNe
  have hdirectionSymm : directionᵀ = direction :=
    chartQuadricLift_transpose D hsymm
  have hdiag : ∀ label, direction label label = 0 :=
    chartQuadricLift_diagonal_eq_zero_of_commonQuadric D hquadric
  have hshared : ∀ label, direction (relabel 0) label = 0 := by
    intro label
    obtain ⟨slot, rfl⟩ := relabel.surjective label
    dsimp only [direction]
    rw [chartQuadricLift_apply]
    fin_cases slot
    · have hzero : D.atom (relabel 0) ⬝ᵥ
          (form *ᵥ D.atom (relabel 0)) = 0 := hquadric (relabel 0)
      change Real.sqrt (D.weight (relabel 0)) * Real.sqrt (D.weight (relabel 0))
          * (D.atom (relabel 0) ⬝ᵥ (form *ᵥ D.atom (relabel 0))) = 0
      rw [hzero, mul_zero]
    · have hzero : D.atom (relabel 0) ⬝ᵥ
          (form *ᵥ D.atom (relabel 1)) = 0 := hplaneOne.1
      change Real.sqrt (D.weight (relabel 0)) * Real.sqrt (D.weight (relabel 1))
          * (D.atom (relabel 0) ⬝ᵥ (form *ᵥ D.atom (relabel 1))) = 0
      rw [hzero, mul_zero]
    · have hzero : D.atom (relabel 0) ⬝ᵥ
          (form *ᵥ D.atom (relabel 2)) = 0 := hplaneOne.2.1
      change Real.sqrt (D.weight (relabel 0)) * Real.sqrt (D.weight (relabel 2))
          * (D.atom (relabel 0) ⬝ᵥ (form *ᵥ D.atom (relabel 2))) = 0
      rw [hzero, mul_zero]
    · have hzero : D.atom (relabel 0) ⬝ᵥ
          (form *ᵥ D.atom (relabel 3)) = 0 := hplaneTwo.1
      change Real.sqrt (D.weight (relabel 0)) * Real.sqrt (D.weight (relabel 3))
          * (D.atom (relabel 0) ⬝ᵥ (form *ᵥ D.atom (relabel 3))) = 0
      rw [hzero, mul_zero]
    · have hzero : D.atom (relabel 0) ⬝ᵥ
          (form *ᵥ D.atom (relabel 4)) = 0 := hplaneTwo.2.1
      change Real.sqrt (D.weight (relabel 0)) * Real.sqrt (D.weight (relabel 4))
          * (D.atom (relabel 0) ⬝ᵥ (form *ᵥ D.atom (relabel 4))) = 0
      rw [hzero, mul_zero]
  have hbeta : direction (relabel 1) (relabel 2) = 0 := by
    dsimp only [direction]
    rw [chartQuadricLift_apply, hplaneOne.2.2]
    ring
  have hgamma : direction (relabel 3) (relabel 4) = 0 := by
    dsimp only [direction]
    rw [chartQuadricLift_apply, hplaneTwo.2.2]
    ring
  have hsymEntry : ∀ first second,
      direction first second = direction second first := by
    intro first second
    have hentry := congrFun (congrFun hdirectionSymm second) first
    simpa only [Matrix.transpose_apply] using hentry
  have hcrossNonzero : direction (relabel 1) (relabel 3) ≠ 0
      ∨ direction (relabel 1) (relabel 4) ≠ 0
      ∨ direction (relabel 2) (relabel 3) ≠ 0
      ∨ direction (relabel 2) (relabel 4) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hdirectionNe
    funext first second
    obtain ⟨firstSlot, rfl⟩ := relabel.surjective first
    obtain ⟨secondSlot, rfl⟩ := relabel.surjective second
    fin_cases firstSlot <;> fin_cases secondSlot
    all_goals first
      | exact hdiag _
      | exact hshared _
      | exact (hsymEntry _ _).trans (hshared _)
      | exact hbeta
      | exact (hsymEntry _ _).trans hbeta
      | exact hgamma
      | exact (hsymEntry _ _).trans hgamma
      | exact hnone.1
      | exact hnone.2.1
      | exact hnone.2.2.1
      | exact hnone.2.2.2
      | exact (hsymEntry _ _).trans hnone.1
      | exact (hsymEntry _ _).trans hnone.2.1
      | exact (hsymEntry _ _).trans hnone.2.2.1
      | exact (hsymEntry _ _).trans hnone.2.2.2
  exact ⟨relabel, direction, hdirectionNe, hdirectionSymm, hdiag,
    hshared, hbeta, hgamma, hcrossNonzero,
    projection_mul_chartQuadricLift D form,
    chartQuadricLift_mul_projection D form⟩

end Gtz
