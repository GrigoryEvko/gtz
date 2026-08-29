/-
# A quantitative pair-minor floor in every five-atom complement

The normalized rank-two shadow used by
`exists_pair_away_pairGapMinor_pos` carries more than a sign.  If its selected
pair dominates, then on the original perpendicular plane

```
  S_ij - I >= t_e / (1-t_e) I.
```

The determinant of this positive plane block is therefore at least
`(t_e/(1-t_e))^2`.  Restoring the two axis readings is a positive rank-one
update of the two-by-two Gram gap, so it can only increase the determinant.
That determinant is the original pair minor.

Thus every atom `e` of every weighted `(6,3)` design has a complementary pair
whose pair minor is at least `(t_e/(1-t_e))^2`, strictly positive with a
completely explicit weight-dependent margin.
-/
import Gtz.Wave.ComplementAdmissiblePair
import Gtz.Wave.PlanarCompatibleNormalizer
import Gtz.Design.UniversalNeedle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. Scalar determinant lift -/

/-- **THE SCALED PLANE FLOOR SURVIVES AN AXIS RANK-ONE UPDATE.**

The three inequalities are exactly positive semidefiniteness of
`!![scale*aa-gap, scale*bb; scale*bb, scale*cc-gap]`, where
`gap = 1-scale`. -/
theorem sq_one_sub_le_sq_mul_frameBlockDet_rankOne
    {scale aa bb cc axisFirst axisSecond : ℝ}
    (hscalePos : 0 < scale) (hscaleLt : scale < 1)
    (hfirst : 0 ≤ scale * aa - (1 - scale))
    (hsecond : 0 ≤ scale * cc - (1 - scale))
    (hdet : 0 ≤ (scale * aa - (1 - scale))
        * (scale * cc - (1 - scale)) - (scale * bb) ^ 2) :
    (1 - scale) ^ 2 ≤ scale ^ 2 *
      frameBlockDet (aa + axisFirst ^ 2)
        (bb + axisFirst * axisSecond) (cc + axisSecond ^ 2) := by
  let gap : ℝ := 1 - scale
  have hgapPos : 0 < gap := by dsimp only [gap]; linarith
  have hfirstPaid : 0 ≤ gap * (scale * aa - gap) :=
    mul_nonneg hgapPos.le (by simpa only [gap] using hfirst)
  have hsecondPaid : 0 ≤ gap * (scale * cc - gap) :=
    mul_nonneg hgapPos.le (by simpa only [gap] using hsecond)
  have hplaneFloor : gap ^ 2 ≤ scale ^ 2 * frameBlockDet aa bb cc := by
    dsimp only [gap] at hfirstPaid hsecondPaid ⊢
    rw [frameBlockDet]
    nlinarith [hdet]
  have hsaaPos : 0 < scale * aa := by
    dsimp only [gap] at hgapPos
    nlinarith [hfirst]
  have haaPos : 0 < aa := pos_of_mul_pos_right hsaaPos hscalePos.le
  have hscaledBlockPos : 0 < scale ^ 2 * frameBlockDet aa bb cc :=
    lt_of_lt_of_le (sq_pos_of_pos hgapPos) hplaneFloor
  have hblockPos : 0 < frameBlockDet aa bb cc :=
    pos_of_mul_pos_right hscaledBlockPos (sq_nonneg scale)
  have halpha : 0 ≤ frameAlpha aa bb cc axisFirst axisSecond :=
    frameAlpha_nonneg haaPos hblockPos axisFirst axisSecond
  have hblockMono : frameBlockDet aa bb cc ≤
      frameBlockDet (aa + axisFirst ^ 2)
        (bb + axisFirst * axisSecond) (cc + axisSecond ^ 2) := by
    rw [frameBlockDet_rankOne]
    linarith
  have hscaledMono := mul_le_mul_of_nonneg_left hblockMono (sq_nonneg scale)
  exact hplaneFloor.trans hscaledMono

/-! ## 2. Extracting the scaled plane inequalities from the shadow -/

/-- The two normalized shadow atoms, unfolded in the chosen frame. -/
theorem normalizedShadowAtom_eq
    (D : WeightedDesign 6 3) (e : Fin 6) (frame : AxisFrame) (label : Fin 5) :
    selectionRawShadow (normalizedBaseAtom D e) frame label
      = Real.sqrt (1 - D.weight e) •
          ![D.atom (e.succAbove label) ⬝ᵥ frame.pOne,
            D.atom (e.succAbove label) ⬝ᵥ frame.pTwo] := by
  funext coordinate
  fin_cases coordinate <;>
    simp [selectionRawShadow, normalizedBaseAtom, smul_dotProduct]

/-- **A DOMINATING NORMALIZED SHADOW PAIR PAYS THE CLEARED ORIGINAL FLOOR.** -/
theorem weight_sq_le_slack_sq_mul_pairGapMinor_of_normalizedShadow_dominates
    (D : WeightedDesign 6 3) (e : Fin 6) (frame : AxisFrame)
    (shadow : WeightedDesign 5 2)
    (hatoms : ∀ label, shadow.atom label
      = selectionRawShadow (normalizedBaseAtom D e) frame label)
    {first second : Fin 5} (hne : first ≠ second)
    (hdom : (subsetSum shadow {first, second} - 1).PosSemidef) :
    D.weight e ^ 2 ≤ (1 - D.weight e) ^ 2 *
      pairGapMinor (D.atom (e.succAbove first))
        (D.atom (e.succAbove second)) := by
  let scale : ℝ := 1 - D.weight e
  let firstAtom := D.atom (e.succAbove first)
  let secondAtom := D.atom (e.succAbove second)
  let firstOne : ℝ := firstAtom ⬝ᵥ frame.pOne
  let firstTwo : ℝ := firstAtom ⬝ᵥ frame.pTwo
  let secondOne : ℝ := secondAtom ⬝ᵥ frame.pOne
  let secondTwo : ℝ := secondAtom ⬝ᵥ frame.pTwo
  let axisFirst : ℝ := firstAtom ⬝ᵥ frame.axis
  let axisSecond : ℝ := secondAtom ⬝ᵥ frame.axis
  let aa : ℝ := firstOne ^ 2 + firstTwo ^ 2 - 1
  let bb : ℝ := firstOne * secondOne + firstTwo * secondTwo
  let cc : ℝ := secondOne ^ 2 + secondTwo ^ 2 - 1
  have hscalePos : 0 < scale := by
    dsimp only [scale]
    exact sub_pos.mpr (spike_weight_lt_one D e)
  have hscaleLt : scale < 1 := by
    dsimp only [scale]
    linarith [D.weight_pos e]
  have hscaleNonneg : 0 ≤ scale := hscalePos.le
  have hfirstShadow : shadow.atom first = Real.sqrt scale • ![firstOne, firstTwo] := by
    rw [hatoms, normalizedShadowAtom_eq]
  have hsecondShadow : shadow.atom second = Real.sqrt scale • ![secondOne, secondTwo] := by
    rw [hatoms, normalizedShadowAtom_eq]
  let columns : Matrix (Fin 2) (Fin 2) ℝ :=
    planarColumnMatrix (shadow.atom first) (shadow.atom second)
  have hpairMatrix : subsetSum shadow {first, second} = columns * columnsᵀ := by
    ext row col
    fin_cases row <;> fin_cases col <;>
      simp [columns, planarColumnMatrix, subsetSum, Finset.sum_pair hne,
        atomMatrix, Matrix.mul_apply, hfirstShadow, hsecondShadow]
  have hdomColumns : (columns * columnsᵀ - 1).PosSemidef := by
    rwa [← hpairMatrix]
  have hgramPsd : (columnsᵀ * columns - 1).PosSemidef :=
    (posSemidef_transpose_mul_sub_one_comm columns).mpr hdomColumns
  have hdiagFirst := hgramPsd.diag_nonneg (i := (0 : Fin 2))
  have hdiagSecond := hgramPsd.diag_nonneg (i := (1 : Fin 2))
  have hdet := hgramPsd.det_nonneg
  simp only [columns, planarColumnMatrix, Matrix.transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
    Matrix.det_fin_two, hfirstShadow, hsecondShadow, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    at hdiagFirst hdiagSecond hdet
  norm_num at hdiagFirst hdiagSecond hdet
  ring_nf at hdiagFirst hdiagSecond hdet
  have hsqrtFourth : Real.sqrt scale ^ 4 = scale ^ 2 := by
    calc
      Real.sqrt scale ^ 4 = (Real.sqrt scale ^ 2) ^ 2 := by ring
      _ = scale ^ 2 := by rw [Real.sq_sqrt hscaleNonneg]
  rw [hsqrtFourth] at hdet
  have hfirst : 0 ≤ scale * aa - (1 - scale) := by
    dsimp only [aa, firstOne, firstTwo, scale]
    nlinarith [hdiagFirst]
  have hsecond : 0 ≤ scale * cc - (1 - scale) := by
    dsimp only [cc, secondOne, secondTwo, scale]
    nlinarith [hdiagSecond]
  have hdet' : 0 ≤ (scale * aa - (1 - scale))
      * (scale * cc - (1 - scale)) - (scale * bb) ^ 2 := by
    dsimp only [aa, bb, cc, firstOne, firstTwo, secondOne, secondTwo, scale]
    nlinarith [hdet]
  have hscalar := sq_one_sub_le_sq_mul_frameBlockDet_rankOne
    hscalePos hscaleLt hfirst hsecond hdet'
    (axisFirst := axisFirst) (axisSecond := axisSecond)
  have hfirstSplit := frame.dotProduct_self_split firstAtom
  have hsecondSplit := frame.dotProduct_self_split secondAtom
  have hcrossSplit := frame.dotProduct_split firstAtom secondAtom
  have hminor : pairGapMinor firstAtom secondAtom
      = frameBlockDet (aa + axisFirst ^ 2)
          (bb + axisFirst * axisSecond) (cc + axisSecond ^ 2) := by
    rw [pairGapMinor, leverageOf_eq_dotProduct, leverageOf_eq_dotProduct,
      hfirstSplit, hsecondSplit, hcrossSplit]
    dsimp only [aa, bb, cc, firstOne, firstTwo, secondOne, secondTwo,
      axisFirst, axisSecond]
    rw [frameBlockDet]
    ring
  rw [← hminor] at hscalar
  dsimp only [scale] at hscalar
  nlinarith

/-! ## 3. The quantitative complement theorem -/

/-- **THE CLEARED COMPLEMENTARY PAIR-MINOR FLOOR.**

For every atom `e`, some pair among the other five satisfies

```
  t_e^2 <= (1-t_e)^2 m_ij.
```

No division and no geometric hypothesis remain. -/
theorem exists_pair_away_pairGapMinor_weight_floor_cleared
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∃ first second : Fin 5, first ≠ second ∧
      D.weight e ^ 2 ≤ (1 - D.weight e) ^ 2 *
        pairGapMinor (D.atom (e.succAbove first))
          (D.atom (e.succAbove second)) := by
  by_cases hzero : D.atom e = 0
  · let axis : Fin 3 → ℝ := unitVector 0
    have haxisUnit : axis ⬝ᵥ axis = 1 := unitVector_dot_self 0
    obtain ⟨frame, hframeAxis⟩ := exists_axisFrame_of_unit haxisUnit
    have hatom : D.atom e = Real.sqrt 0 • frame.axis := by rw [hzero]; simp
    have hparseval0 :
        ∑ label, normalizedBaseWeight D e label • atomMatrix (normalizedBaseAtom D e label)
          = 1 - (0 : ℝ) • atomMatrix frame.axis := by
      simpa using normalizedBase_parseval D (by norm_num : (0 : ℝ) ≤ 0) hatom
    set shadow : WeightedDesign 5 2 :=
      selectionDefectShadowDesign (normalizedBaseAtom D e) (normalizedBaseWeight D e)
        frame 0 (normalizedBaseWeight_pos D e) (sum_normalizedBaseWeight D e)
        hparseval0 with hshadow
    obtain ⟨pair, hcard, hdom⟩ := gtz_rank_two 5 shadow
    obtain ⟨first, second, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    have hatoms : ∀ label, shadow.atom label
        = selectionRawShadow (normalizedBaseAtom D e) frame label := fun _ => rfl
    exact ⟨first, second, hne,
      weight_sq_le_slack_sq_mul_pairGapMinor_of_normalizedShadow_dominates
        D e frame shadow hatoms hne hdom⟩
  · have hlevPos : 0 < leverageOf (D.atom e) := by
      rw [leverageOf_eq_dotProduct]
      exact dotProduct_self_pos hzero
    have haxisUnit : unitAtom D e ⬝ᵥ unitAtom D e = 1 := by
      rw [← leverageOf_eq_dotProduct, leverageOf_unitAtom D hlevPos]
    obtain ⟨frame, hframeAxis⟩ := exists_axisFrame_of_unit haxisUnit
    have hsqrtPos : 0 < Real.sqrt (leverageOf (D.atom e)) :=
      Real.sqrt_pos.mpr hlevPos
    have hatom : D.atom e = Real.sqrt (leverageOf (D.atom e)) • frame.axis := by
      rw [hframeAxis, unitAtom, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hsqrtPos), one_smul]
    set shadow : WeightedDesign 5 2 :=
      selectionDefectShadowDesign (normalizedBaseAtom D e) (normalizedBaseWeight D e)
        frame (D.weight e * leverageOf (D.atom e))
        (normalizedBaseWeight_pos D e) (sum_normalizedBaseWeight D e)
        (normalizedBase_parseval D hlevPos.le hatom) with hshadow
    obtain ⟨pair, hcard, hdom⟩ := gtz_rank_two 5 shadow
    obtain ⟨first, second, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    have hatoms : ∀ label, shadow.atom label
        = selectionRawShadow (normalizedBaseAtom D e) frame label := fun _ => rfl
    exact ⟨first, second, hne,
      weight_sq_le_slack_sq_mul_pairGapMinor_of_normalizedShadow_dominates
        D e frame shadow hatoms hne hdom⟩

/-- **THE DIVIDED COMPLEMENTARY PAIR-MINOR FLOOR.** -/
theorem exists_pair_away_pairGapMinor_weight_floor
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∃ first second : Fin 5, first ≠ second ∧
      (D.weight e / (1 - D.weight e)) ^ 2
        ≤ pairGapMinor (D.atom (e.succAbove first))
          (D.atom (e.succAbove second)) := by
  obtain ⟨first, second, hne, hcleared⟩ :=
    exists_pair_away_pairGapMinor_weight_floor_cleared D e
  have hslack : 0 < 1 - D.weight e := sub_pos.mpr (spike_weight_lt_one D e)
  refine ⟨first, second, hne, ?_⟩
  rw [div_pow]
  exact (div_le_iff₀ (sq_pos_of_pos hslack)).mpr (by
    simpa only [mul_comm] using hcleared)

/-- Original-label interface for the sharp per-erasure floor. -/
theorem exists_pairGapMinor_weight_floor_avoiding
    (D : WeightedDesign 6 3) (excluded : Fin 6) :
    ∃ first second : Fin 6, first ≠ second ∧ first ≠ excluded
      ∧ second ≠ excluded ∧
        (D.weight excluded / (1 - D.weight excluded)) ^ 2
          ≤ pairGapMinor (D.atom first) (D.atom second) := by
  obtain ⟨first, second, hne, hfloor⟩ :=
    exists_pair_away_pairGapMinor_weight_floor D excluded
  exact ⟨excluded.succAbove first, excluded.succAbove second,
    Fin.succAbove_right_injective.ne hne,
    Fin.succAbove_ne excluded first, Fin.succAbove_ne excluded second, hfloor⟩

/-- **A HEAVY LABEL HAS A COMPLEMENTARY PAIR MINOR AT LEAST `1/25`.**

Some atom has weight at least `1/6`.  Applying the sharp complement theorem
to that atom gives two other labels whose pair minor is at least
`((1/6)/(5/6))^2 = 1/25`. -/
theorem exists_heavyLabel_complement_pairGapMinor_ge_oneTwentyFive
    (D : WeightedDesign 6 3) :
    ∃ excluded first second : Fin 6,
      excluded ≠ first ∧ excluded ≠ second ∧ first ≠ second
        ∧ (1 / 6 : ℝ) ≤ D.weight excluded
        ∧ (1 / 25 : ℝ) ≤ pairGapMinor (D.atom first) (D.atom second) := by
  obtain ⟨excluded, hweight⟩ := exists_weight_ge_inv_card D (by norm_num)
  obtain ⟨first, second, hne, hfirst, hsecond, hfloor⟩ :=
    exists_pairGapMinor_weight_floor_avoiding D excluded
  have hslack : 0 < 1 - D.weight excluded :=
    sub_pos.mpr (spike_weight_lt_one D excluded)
  have hratioNonneg : 0 ≤ D.weight excluded / (1 - D.weight excluded) :=
    (div_pos (D.weight_pos excluded) hslack).le
  have hratio : (1 / 5 : ℝ) ≤ D.weight excluded / (1 - D.weight excluded) := by
    rw [le_div_iff₀ hslack]
    nlinarith
  have hsquare : (1 / 5 : ℝ) ^ 2
      ≤ (D.weight excluded / (1 - D.weight excluded)) ^ 2 :=
    (sq_le_sq₀ (by norm_num) hratioNonneg).mpr hratio
  refine ⟨excluded, first, second, Ne.symm hfirst, Ne.symm hsecond, hne,
    by simpa using hweight, ?_⟩
  norm_num at hsquare ⊢
  exact hsquare.trans hfloor

end Gtz
