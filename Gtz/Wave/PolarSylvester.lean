/-
# Sylvester in the frame of a pole

Read the gap of a triple in the orthonormal frame of a long pole: the unit
normal along the pole and the two frame vectors of its plane.  The congruence
by the frame matrix preserves positive definiteness and the determinant.
When the planar block of the gap covers the plane of the pole at a positive
margin, the two leading planar minors are positive, and Sylvester leaves one
condition: the triple is a strict dominator exactly when its gap determinant
is positive.

Two instances at a long pole of a tie:

* The lift of a pair that dominates the exact planar design covers at the
  margin `t_e/(1 - t_e)`.  At a tie its gap determinant is nonpositive.
* At a tie-branch pole, three atoms pairwise not coplanar with the pole form
  a transversal, which covers at the margin `t_e/(1 - t_e)` as well.  At a
  tie the gap determinant of that spike triple is nonpositive.
-/
import Gtz.Wave.RankTwoTransversalParseval
import Gtz.Wave.SymmetricCollapseFamily
import Gtz.Design.BalancedNormalForm
import Gtz.Quantitative.IsolatedBlockExclusion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. Sylvester with the planar block first -/

/-- The transposition of the first and last coordinates. -/
def swapPN : Fin 3 ≃ Fin 3 := Equiv.swap 0 2

theorem swapPN_zero : swapPN 0 = 2 := by
  simp [swapPN]

theorem swapPN_one : swapPN 1 = 1 := by
  simp [swapPN, Equiv.swap_apply_of_ne_of_ne]

theorem swapPN_two : swapPN 2 = 0 := by
  simp [swapPN]

theorem submatrix_swapPN_swapPN (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (M.submatrix swapPN swapPN).submatrix swapPN swapPN = M := by
  ext i j
  simp only [Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [swapPN]

theorem posDef_submatrix_swapPN_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    (M.submatrix swapPN swapPN).PosDef ↔ M.PosDef := by
  constructor
  · intro h
    have := h.submatrix swapPN.injective
    rwa [submatrix_swapPN_swapPN] at this
  · intro h
    exact h.submatrix swapPN.injective

/-- **SYLVESTER WITH THE PLANAR BLOCK FIRST.**  A symmetric `3 x 3` real
matrix is positive definite iff the entry `(2,2)`, the minor on `{1,2}`, and
the determinant are positive. -/
theorem posDef_fin_three_iff_planar {M : Matrix (Fin 3) (Fin 3) ℝ} (hsym : M.IsHermitian) :
    M.PosDef ↔ 0 < M 2 2 ∧ 0 < M 2 2 * M 1 1 - M 2 1 ^ 2 ∧ 0 < M.det := by
  rw [← posDef_submatrix_swapPN_iff, posDef_fin_three_iff (hsym.submatrix _),
    Matrix.det_submatrix_equiv_self]
  simp only [Matrix.submatrix_apply, swapPN_zero, swapPN_one]

/-! ## 2. The congruence by a frame -/

/-- An entry of a congruence is the bilinear form on two columns. -/
theorem congruence_entry_eq_form (F M : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    (Fᵀ * M * F) a b = (fun i => F i a) ⬝ᵥ (M *ᵥ fun i => F i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The gap form of a subset at two probes. -/
theorem gapForm_eq_sum_sub (D : WeightedDesign m 3) (T : Finset (Fin m)) (φ ψ : Fin 3 → ℝ) :
    φ ⬝ᵥ ((subsetSum D T - 1) *ᵥ ψ)
      = ∑ c ∈ T, (D.atom c ⬝ᵥ φ) * (D.atom c ⬝ᵥ ψ) - φ ⬝ᵥ ψ := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, subsetSum_mulVec_eq_sum,
    dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm φ (D.atom c)]
  ring

/-! ## 3. Positive definiteness at a pole is one determinant sign -/

/-- **A PLANAR COVER LEAVES ONE SIGN.**  At a long pole, a subset whose
atoms cover the plane of the pole at a positive margin has a positive
definite gap exactly when its gap determinant is positive. -/
theorem posDef_iff_gapDet_pos_of_planar_cover (D : WeightedDesign (m + 1) 3)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (T : Finset (Fin (m + 1))) {margin : ℝ} (hmargin : 0 < margin)
    (hcover : ∀ p : Fin 3 → ℝ, p ⬝ᵥ D.atom pole = 0 →
      (1 + margin) * (p ⬝ᵥ p) ≤ ∑ c ∈ T, (D.atom c ⬝ᵥ p) ^ 2) :
    (subsetSum D T - 1).PosDef ↔ 0 < (subsetSum D T - 1).det := by
  classical
  set M := subsetSum D T - 1 with hM
  set normal := poleUnitNormal D pole with hnormal
  set frame := poleFrame D pole with hframe
  set F := frameMatrix normal frame with hF
  have hunitNormal : normal ⬝ᵥ normal = 1 := poleUnitNormal_unit D hlong
  have hflat : ∀ j, normal ⬝ᵥ frame j = 0 := by
    intro j
    rw [hnormal, poleUnitNormal, smul_dotProduct, hframe, poleFrame_flat D hlong j, smul_zero]
  have horth : ∀ i j : Fin 2, frame i ⬝ᵥ frame j = if i = j then 1 else 0 :=
    poleFrame_orthonormal D pole
  have hdetSq : F.det ^ 2 = 1 := sq_det_frameMatrix normal frame hunitNormal hflat horth
  have hdetNe : F.det ≠ 0 := by
    intro h
    rw [h] at hdetSq
    norm_num at hdetSq
  have hunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hdetNe
  have hcongr : (Fᵀ * M * F).PosDef ↔ M.PosDef := posDef_congruence_iff hunit
  have hMsym : Mᵀ = M := subsetSum_sub_one_transpose D T
  have hsym : (Fᵀ * M * F)ᵀ = Fᵀ * M * F := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMsym,
      Matrix.mul_assoc]
  have hherm : (Fᵀ * M * F).IsHermitian := by
    unfold Matrix.IsHermitian
    ext row column
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact congrFun (congrFun hsym row) column
  have hdet : (Fᵀ * M * F).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc F.det * M.det * F.det = F.det ^ 2 * M.det := by ring
      _ = M.det := by rw [hdetSq, one_mul]
  -- the columns of the frame matrix
  have hcol : ∀ a : Fin 3, (fun i => F i a) = ![normal, frame 0, frame 1] a := fun a =>
    funext fun i => rfl
  have hcol1 : (fun i => F i 1) = frame 0 := by rw [hcol]; rfl
  have hcol2 : (fun i => F i 2) = frame 1 := by rw [hcol]; rfl
  have hentry : ∀ a b : Fin 3,
      (Fᵀ * M * F) a b
        = ∑ c ∈ T, (D.atom c ⬝ᵥ fun i => F i a) * (D.atom c ⬝ᵥ fun i => F i b)
          - (fun i => F i a) ⬝ᵥ (fun i => F i b) := fun a b => by
    rw [congruence_entry_eq_form, hM, gapForm_eq_sum_sub]
  -- the planar readings
  set S0 : ℝ := ∑ c ∈ T, (D.atom c ⬝ᵥ frame 0) ^ 2 with hS0
  set S1 : ℝ := ∑ c ∈ T, (D.atom c ⬝ᵥ frame 1) ^ 2 with hS1
  set S01 : ℝ := ∑ c ∈ T, (D.atom c ⬝ᵥ frame 0) * (D.atom c ⬝ᵥ frame 1) with hS01
  have h11 : (Fᵀ * M * F) 1 1 = S0 - 1 := by
    rw [hentry, hcol1, horth 0 0]
    simp only [ite_true, hS0, sq]
  have h22 : (Fᵀ * M * F) 2 2 = S1 - 1 := by
    rw [hentry, hcol2, horth 1 1]
    simp only [ite_true, hS1, sq]
  have h21 : (Fᵀ * M * F) 2 1 = S01 := by
    rw [hentry, hcol2, hcol1, horth 1 0]
    simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false, sub_zero, hS01]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  -- the frame vectors are orthogonal to the pole
  have hperp : ∀ j, frame j ⬝ᵥ D.atom pole = 0 := fun j => by
    rw [dotProduct_comm]
    exact hframe ▸ poleFrame_flat D hlong j
  -- the two planar minors are positive
  have hS0ge : 1 + margin ≤ S0 := by
    have h := hcover (frame 0) (hperp 0)
    rw [horth 0 0] at h
    simpa using h
  have hS1ge : 1 + margin ≤ S1 := by
    have h := hcover (frame 1) (hperp 1)
    rw [horth 1 1] at h
    simpa using h
  have hminor22 : 0 < (Fᵀ * M * F) 2 2 := by
    rw [h22]
    linarith
  have hminorTwo : 0 < (Fᵀ * M * F) 2 2 * (Fᵀ * M * F) 1 1 - (Fᵀ * M * F) 2 1 ^ 2 := by
    rw [h22, h11, h21]
    -- the probe `S01 f0 - (S0 - 1) f1` in the plane
    set A : ℝ := S0 - 1 with hA
    have hApos : 0 < A := by rw [hA]; linarith
    set p : Fin 3 → ℝ := S01 • frame 0 - A • frame 1 with hp
    have hpPerp : p ⬝ᵥ D.atom pole = 0 := by
      rw [hp, sub_dotProduct, smul_dotProduct, smul_dotProduct, hperp 0, hperp 1]
      ring
    have h00 : frame 0 ⬝ᵥ frame 0 = 1 := by simpa using horth 0 0
    have h01 : frame 0 ⬝ᵥ frame 1 = 0 := by simpa using horth 0 1
    have h10 : frame 1 ⬝ᵥ frame 0 = 0 := by simpa using horth 1 0
    have h11' : frame 1 ⬝ᵥ frame 1 = 1 := by simpa using horth 1 1
    have hpNorm : p ⬝ᵥ p = S01 ^ 2 + A ^ 2 := by
      simp only [hp, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, h00, h01, h10, h11']
      ring
    have hpRead : ∀ c, D.atom c ⬝ᵥ p = S01 * (D.atom c ⬝ᵥ frame 0) - A * (D.atom c ⬝ᵥ frame 1) :=
      fun c => by
        rw [hp, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hpSum : ∑ c ∈ T, (D.atom c ⬝ᵥ p) ^ 2
        = S01 ^ 2 * S0 - 2 * S01 * A * S01 + A ^ 2 * S1 := by
      have hterm : ∀ c ∈ T, (D.atom c ⬝ᵥ p) ^ 2
          = S01 ^ 2 * (D.atom c ⬝ᵥ frame 0) ^ 2
            - 2 * S01 * A * ((D.atom c ⬝ᵥ frame 0) * (D.atom c ⬝ᵥ frame 1))
            + A ^ 2 * (D.atom c ⬝ᵥ frame 1) ^ 2 := fun c _ => by
        rw [hpRead c]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hcov := hcover p hpPerp
    rw [hpSum, hpNorm] at hcov
    -- the cover reads `A (A (S1 - 1) - S01^2) >= margin (S01^2 + A^2) > 0`
    have hkey : 0 < A * (A * (S1 - 1) - S01 ^ 2) := by
      have hpos : 0 < S01 ^ 2 + A ^ 2 := by positivity
      nlinarith [mul_pos hmargin hpos]
    have := pos_of_mul_pos_right hkey hApos.le
    rw [hA] at this
    nlinarith [this]
  -- Sylvester in the frame, then transport
  rw [← hcongr, posDef_fin_three_iff_planar hherm, hdet]
  constructor
  · intro h
    exact h.2.2
  · intro h
    exact ⟨hminor22, hminorTwo, h⟩

/-! ## 4. The cross lift at a long pole -/

/-- **A DOMINATING PLANAR PAIR LIFTS TO ONE SIGN.**  At a long pole, the
lift of a pair that dominates the exact planar design is a strict dominator
exactly when its gap determinant is positive. -/
theorem crossLift_posDef_iff_gapDet_pos (D : WeightedDesign (m + 1) 3)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    {a b : Fin m} (hab : a ≠ b)
    (hdom : Dominates (polarPlanarDesignAt D hlong) {a, b}) :
    (subsetSum D {pole, pole.succAbove a, pole.succAbove b} - 1).PosDef
      ↔ 0 < (subsetSum D {pole, pole.succAbove a, pole.succAbove b} - 1).det := by
  classical
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hweightPos := D.weight_pos pole
  have hmarginPos : 0 < D.weight pole / (1 - D.weight pole) := div_pos hweightPos hslack
  have hfactor : (1 + D.weight pole / (1 - D.weight pole)) * (1 - D.weight pole) = 1 := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hslack.ne']
    ring
  have hplanar := (dominates_polarPlanarDesignAt_iff D hlong hab).mp hdom
  have hne : pole.succAbove a ≠ pole.succAbove b := fun h => hab (Fin.succAbove_right_injective h)
  have hnotMem : pole ∉ ({pole.succAbove a, pole.succAbove b} : Finset (Fin (m + 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => Fin.succAbove_ne pole a h.symm, fun h => Fin.succAbove_ne pole b h.symm⟩
  refine posDef_iff_gapDet_pos_of_planar_cover D hlong _ hmarginPos ?_
  intro p hp
  rw [Finset.sum_insert hnotMem, Finset.sum_pair hne, dotProduct_comm (D.atom pole) p, hp]
  have hcov := hplanar p hp
  calc (1 + D.weight pole / (1 - D.weight pole)) * (p ⬝ᵥ p)
      ≤ (1 + D.weight pole / (1 - D.weight pole)) * ((1 - D.weight pole)
          * ((D.atom (pole.succAbove a) ⬝ᵥ p) ^ 2 + (D.atom (pole.succAbove b) ⬝ᵥ p) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcov (by linarith)
    _ = ((1 + D.weight pole / (1 - D.weight pole)) * (1 - D.weight pole))
          * ((D.atom (pole.succAbove a) ⬝ᵥ p) ^ 2 + (D.atom (pole.succAbove b) ⬝ᵥ p) ^ 2) := by
        ring
    _ = _ := by rw [hfactor, one_mul]; ring

/-- **AT A TIE EVERY CROSS LIFT HAS NONPOSITIVE GAP DETERMINANT.** -/
theorem crossLift_gapDet_nonpos_of_isTie (D : WeightedDesign (m + 1) 3) (htie : IsTie D)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    {a b : Fin m} (hab : a ≠ b)
    (hdom : Dominates (polarPlanarDesignAt D hlong) {a, b}) :
    (subsetSum D {pole, pole.succAbove a, pole.succAbove b} - 1).det ≤ 0 := by
  classical
  by_contra hlt
  push Not at hlt
  have hpd := (crossLift_posDef_iff_gapDet_pos D hlong hab hdom).mpr hlt
  have hne : pole.succAbove a ≠ pole.succAbove b := fun h => hab (Fin.succAbove_right_injective h)
  have hnotMem : pole ∉ ({pole.succAbove a, pole.succAbove b} : Finset (Fin (m + 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => Fin.succAbove_ne pole a h.symm, fun h => Fin.succAbove_ne pole b h.symm⟩
  refine htie.2 _ ?_ hpd
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_pair hne]

/-! ## 5. The spike triple at a tie-branch pole -/

/-- A class weight of a rank-two design is at most one. -/
theorem classWeight_le_one (E : WeightedDesign m 2) (block : Finset (Fin m)) :
    classWeight E block ≤ 1 := by
  rw [classWeight, ← E.weight_sum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun label _ _ => (E.weight_pos label).le

/-- **A SPIKE TRIPLE AT A TIE-BRANCH POLE IS ONE SIGN.**  At a long pole
whose planar design is a rank-two tie, three atoms pairwise not coplanar with
the pole form a strict dominator exactly when their gap determinant is
positive. -/
theorem spikeTriple_posDef_iff_gapDet_pos (D : WeightedDesign 6 3)
    {pole : Fin 6} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (htieE : IsTie (polarPlanarDesignAt D hlong)) {x y z : Fin 5}
    (hxy : tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove y)) ≠ 0)
    (hxz : tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove z)) ≠ 0)
    (hyz : tripleBracket (D.atom pole) (D.atom (pole.succAbove y)) (D.atom (pole.succAbove z)) ≠ 0) :
    (subsetSum D {pole.succAbove x, pole.succAbove y, pole.succAbove z} - 1).PosDef
      ↔ 0 < (subsetSum D {pole.succAbove x, pole.succAbove y, pole.succAbove z} - 1).det := by
  classical
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hweightPos := D.weight_pos pole
  have hmarginPos : 0 < D.weight pole / (1 - D.weight pole) := div_pos hweightPos hslack
  have hfactor : (1 + D.weight pole / (1 - D.weight pole)) * (1 - D.weight pole) = 1 := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hslack.ne']
    ring
  have hbound : ∀ r : Fin 5, (1 - D.weight pole)
      * classWeight (polarPlanarDesignAt D hlong)
          (rankTwoParallelClass (polarPlanarDesignAt D hlong) r) ≤ 1 - D.weight pole := fun r =>
    mul_le_of_le_one_right hslack.le (classWeight_le_one _ _)
  -- the labels are distinct, so the triple is the image of `{x, y, z}`
  have hxy' : x ≠ y := fun h => hxy (by rw [h]; exact tripleBracket_eq_zero_of_repeatRight _ _)
  have hxz' : x ≠ z := fun h => hxz (by rw [h]; exact tripleBracket_eq_zero_of_repeatRight _ _)
  have hyz' : y ≠ z := fun h => hyz (by rw [h]; exact tripleBracket_eq_zero_of_repeatRight _ _)
  have himage : (subsetSum D {pole.succAbove x, pole.succAbove y, pole.succAbove z} - 1)
      = subsetSum D (Finset.image pole.succAbove {x, y, z}) - 1 := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  rw [himage]
  refine posDef_iff_gapDet_pos_of_planar_cover D hlong _ hmarginPos ?_
  intro p hp
  have hcov := transversal_planar_cover_of_polarPlanarDesignAt_isTie D hlong htieE hxy hxz hyz
    hbound p hp
  rw [Finset.sum_image (fun r _ r' _ h => Fin.succAbove_right_injective h)]
  calc (1 + D.weight pole / (1 - D.weight pole)) * (p ⬝ᵥ p)
      ≤ (1 + D.weight pole / (1 - D.weight pole)) * ((1 - D.weight pole)
          * ∑ r ∈ ({x, y, z} : Finset (Fin 5)), (D.atom (pole.succAbove r) ⬝ᵥ p) ^ 2) :=
        mul_le_mul_of_nonneg_left hcov (by linarith)
    _ = ((1 + D.weight pole / (1 - D.weight pole)) * (1 - D.weight pole))
          * ∑ r ∈ ({x, y, z} : Finset (Fin 5)), (D.atom (pole.succAbove r) ⬝ᵥ p) ^ 2 := by ring
    _ = _ := by rw [hfactor, one_mul]

/-- **AT A TIE EVERY SPIKE TRIPLE HAS NONPOSITIVE GAP DETERMINANT.** -/
theorem spikeTriple_gapDet_nonpos_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    {pole : Fin 6} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (htieE : IsTie (polarPlanarDesignAt D hlong)) {x y z : Fin 5}
    (hxy : tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove y)) ≠ 0)
    (hxz : tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove z)) ≠ 0)
    (hyz : tripleBracket (D.atom pole) (D.atom (pole.succAbove y)) (D.atom (pole.succAbove z)) ≠ 0) :
    (subsetSum D {pole.succAbove x, pole.succAbove y, pole.succAbove z} - 1).det ≤ 0 := by
  classical
  by_contra hlt
  push Not at hlt
  have hpd := (spikeTriple_posDef_iff_gapDet_pos D hlong htieE hxy hxz hyz).mpr hlt
  have hxy' : x ≠ y := fun h => hxy (by rw [h]; exact tripleBracket_eq_zero_of_repeatRight _ _)
  have hxz' : x ≠ z := fun h => hxz (by rw [h]; exact tripleBracket_eq_zero_of_repeatRight _ _)
  have hyz' : y ≠ z := fun h => hyz (by rw [h]; exact tripleBracket_eq_zero_of_repeatRight _ _)
  have hne1 : pole.succAbove y ≠ pole.succAbove z :=
    fun h => hyz' (Fin.succAbove_right_injective h)
  have hnot : pole.succAbove x ∉ ({pole.succAbove y, pole.succAbove z} : Finset (Fin 6)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hxy' (Fin.succAbove_right_injective h),
      fun h => hxz' (Fin.succAbove_right_injective h)⟩
  refine htie.2 _ ?_ hpd
  rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hne1]

end Gtz
