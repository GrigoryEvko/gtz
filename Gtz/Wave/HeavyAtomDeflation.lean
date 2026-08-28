/-
# Heavy-atom deflation at a tie: the weighted four-set dominator

Erase one atom `d` of a `(6,3)` tie.  The five other atoms carry the Parseval
mass `1 - t_d g_d g_dᵀ`, which is positive definite at every tie because every
atom share is below one.  The landed deflation whitens them into a `(5,3)`
design, and the `(5,3)` cell returns a dominating triple.  For a LIGHT atom the
tree lifts that triple to a dominator of the original design.  For a HEAVY atom
the lift is different.  The triple `C` and the erased atom together satisfy

  `(1 - t_d) S_C + t_d g_d g_dᵀ ⪰ 1`,

the weighted four-set domination.  At a tie the triple `C` is not positive
definite, and the erased atom overshoots every weak direction of `C`.

**The erased dichotomy.**  The erased design is a `(5,3)` tie, or it has a
strict dominator.  In the first case (branch A, the Prop `ErasedTieAt`) the
`(5,3)` support law makes every independent triple away from `d` a weighted
dominator.  In the second case (branch B) one triple away from `d` is a strict
weighted dominator.

**The weight-free four-set law.**  Adding an atom `e` to three atoms `a, b, c`
expands the four-set gap determinant into the triple gap determinant, the
second invariant of the triple, the three cross norms with `e`, the leverage of
`e`, and the three gap determinants of the pairs with `e`.  At a tie the three
pair caps and the singular dominator turn the identity into the overshoot cap:
the adjugate reading of `e` against a dominator is at most
`e_2 + Σ |g_i × e|² − 2 |e|²`.
-/
import Gtz.Wave.PivotFourDominatingTriples
import Gtz.Wave.ShareOneForcing
import Gtz.Reduction.SplitTransfer
import Gtz.Ties.RankTwoTieStructure
import Gtz.Design.LineBranchLineFreeCoordinates
import Gtz.Design.RigidityBridge
import Gtz.Wave.CrossLedgerRigidity
import Gtz.Wave.CornerFormBridge
import Gtz.Quantitative.ChartHadamard
import Gtz.Wave.TieSignLaw
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.NullProbeAdjugateLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. The weighted four-set gap -/

/-- The weighted four-set gap: the triple `C` at weight `1 - t_d`, the atom `d`
at weight `t_d`, against the identity. -/
noncomputable def weightedFourSetGap (D : WeightedDesign 6 3) (d : Fin 6)
    (C : Finset (Fin 6)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 : ℝ) - D.weight d) • subsetSum D C + D.weight d • atomMatrix (D.atom d) - 1

/-- The weighted gap is the deflated gap of the landed deflation. -/
theorem weightedFourSetGap_eq_deflatedGap (D : WeightedDesign 6 3) (d : Fin 6)
    (C : Finset (Fin 6)) :
    weightedFourSetGap D d C
      = (((1 : ℝ) - D.weight d) • subsetSum D C)
          - (1 - D.weight d • atomMatrix (D.atom d)) := by
  unfold weightedFourSetGap
  abel

/-- The weighted gap splits into the triple gap and the rank-one defect of the
erased atom. -/
theorem weightedFourSetGap_eq_combination (D : WeightedDesign 6 3) (d : Fin 6)
    (C : Finset (Fin 6)) :
    weightedFourSetGap D d C
      = ((1 : ℝ) - D.weight d) • (subsetSum D C - 1)
          + D.weight d • (atomMatrix (D.atom d) - 1) := by
  unfold weightedFourSetGap
  module

/-- At a tie the Parseval complement of every atom is positive definite. -/
theorem posDef_parsevalComplement_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    (d : Fin 6) : (1 - D.weight d • atomMatrix (D.atom d)).PosDef :=
  posDef_one_sub_smul_atomMatrix_of_share_lt_one (D.weight_pos d)
    (atomShare_lt_one_of_isTie D htie d)

/-- The surviving mass of an erased atom is positive. -/
theorem one_sub_weight_pos_sixThree (D : WeightedDesign 6 3) (d : Fin 6) :
    (0 : ℝ) < 1 - D.weight d := by
  linarith [weight_lt_one D (by norm_num) d]

/-- **EVERY ATOM OF A TIE HAS A WEIGHTED FOUR-SET DOMINATOR.**  The `(5,3)`
cell on the deflated design lifts to a triple away from `d` whose weighted gap
with `d` is positive semidefinite. -/
theorem exists_weightedFourSetGap_posSemidef_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) (d : Fin 6) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ d ∉ C ∧ (weightedFourSetGap D d C).PosSemidef := by
  have hslack := one_sub_weight_pos_sixThree D d
  obtain ⟨R, hunit, hcongr⟩ :=
    exists_congruence_to_one (posDef_parsevalComplement_of_isTie D htie d)
  have hrec : GtzWeighted 5 3 := gtzWeighted_corank_two 3 (by norm_num)
  obtain ⟨chosen, hcard, hdom⟩ := hrec (deflatedDesign D d R hslack hcongr)
  have hembed : Function.Injective d.succAbove := Fin.succAbove_right_injective
  refine ⟨chosen.image d.succAbove, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hembed, hcard]
  · intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact Fin.succAbove_ne d i hi
  · rw [weightedFourSetGap_eq_deflatedGap]
    refine (posSemidef_congr_right (deflatedGap_transpose D d _) hunit).mpr ?_
    rw [deflatedGap_congruence D d R hslack hcongr chosen]
    exact hdom

/-- **THE ERASED ATOM OVERSHOOTS EVERY WEAK DIRECTION OF ITS WEIGHTED
DOMINATOR.**  At a direction where the triple gap is not positive, the erased
atom reads at least the norm of the direction. -/
theorem sq_reading_ge_of_weightedFourSetGap_posSemidef (D : WeightedDesign 6 3)
    {d : Fin 6} {C : Finset (Fin 6)} (hpsd : (weightedFourSetGap D d C).PosSemidef)
    {x : Fin 3 → ℝ} (hweak : x ⬝ᵥ ((subsetSum D C - 1) *ᵥ x) ≤ 0) :
    x ⬝ᵥ x ≤ (D.atom d ⬝ᵥ x) ^ 2 := by
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
  rw [star_trivial, weightedFourSetGap_eq_combination] at hform
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec,
    dotProduct_atomMatrix_mulVec_self] at hform
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec] at hweak
  have htpos := D.weight_pos d
  have hslack := one_sub_weight_pos_sixThree D d
  nlinarith [hform, mul_nonneg hslack.le (neg_nonneg.mpr hweak), htpos]

/-! ## 2. The erased dichotomy -/

/-- **BRANCH A.**  No triple away from `d` is a strict weighted dominator.  The
deflated design is then a `(5,3)` tie. -/
def ErasedTieAt (D : WeightedDesign 6 3) (d : Fin 6) : Prop :=
  ∀ C : Finset (Fin 6), C.card = 3 → d ∉ C → ¬ (weightedFourSetGap D d C).PosDef

/-- The dichotomy: branch A, or a strict weighted dominator (branch B). -/
theorem erasedTieAt_or_exists_posDef (D : WeightedDesign 6 3) (d : Fin 6) :
    ErasedTieAt D d
      ∨ ∃ C : Finset (Fin 6), C.card = 3 ∧ d ∉ C ∧ (weightedFourSetGap D d C).PosDef := by
  by_cases herased : ErasedTieAt D d
  · exact Or.inl herased
  · right
    unfold ErasedTieAt at herased
    push Not at herased
    obtain ⟨C, hcard, hnot, hpd⟩ := herased
    exact ⟨C, hcard, hnot, hpd⟩

/-- **BRANCH A MAKES THE DEFLATED DESIGN A TIE.**  The `(5,3)` cell gives its
dominator, and a strict dominator of the deflated design would lift to a strict
weighted dominator of the original. -/
theorem isTie_deflatedDesign_of_erasedTieAt (D : WeightedDesign 6 3) (d : Fin 6)
    (herased : ErasedTieAt D d) (R : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit R.det)
    (hslack : (0 : ℝ) < 1 - D.weight d)
    (hcongr : Rᵀ * (1 - D.weight d • atomMatrix (D.atom d)) * R = 1) :
    IsTie (deflatedDesign D d R hslack hcongr) := by
  refine ⟨gtzWeighted_corank_two 3 (by norm_num) _, fun chosen hcard hstrict => ?_⟩
  have hembed : Function.Injective d.succAbove := Fin.succAbove_right_injective
  refine herased (chosen.image d.succAbove) ?_ ?_ ?_
  · rw [Finset.card_image_of_injective _ hembed, hcard]
  · intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact Fin.succAbove_ne d i hi
  · rw [weightedFourSetGap_eq_deflatedGap]
    refine (posDef_congr_right (deflatedGap_transpose D d _) hunit).mpr ?_
    rw [deflatedGap_congruence D d R hslack hcongr chosen]
    exact hstrict

/-- **DEFLATION PRESERVES PRIMITIVITY.**  The deflated atoms are the images of
the surviving atoms under one invertible linear map and one positive scalar. -/
theorem isPrimitiveDesign_deflatedDesign (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (d : Fin 6) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hunit : IsUnit R.det) (hslack : (0 : ℝ) < 1 - D.weight d)
    (hcongr : Rᵀ * (1 - D.weight d • atomMatrix (D.atom d)) * R = 1) :
    IsPrimitiveDesign (deflatedDesign D d R hslack hcongr) := by
  intro kept drop ratio hne hpar
  have hsqrt : Real.sqrt (1 - D.weight d) ≠ 0 := (Real.sqrt_pos.mpr hslack).ne'
  have hRT : IsUnit (Rᵀ).det := by rwa [Matrix.det_transpose]
  have hinj : Function.Injective (Rᵀ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hRT)
  change Real.sqrt (1 - D.weight d) • (Rᵀ *ᵥ D.atom (d.succAbove drop))
      = ratio • (Real.sqrt (1 - D.weight d) • (Rᵀ *ᵥ D.atom (d.succAbove kept))) at hpar
  have hswap : Real.sqrt (1 - D.weight d) • (Rᵀ *ᵥ D.atom (d.succAbove drop))
      = Real.sqrt (1 - D.weight d) • (ratio • (Rᵀ *ᵥ D.atom (d.succAbove kept))) := by
    rw [hpar, smul_comm]
  have hcancel : Rᵀ *ᵥ D.atom (d.succAbove drop) = ratio • (Rᵀ *ᵥ D.atom (d.succAbove kept)) :=
    smul_right_injective (Fin 3 → ℝ) hsqrt hswap
  have hlinear : Rᵀ *ᵥ D.atom (d.succAbove drop) = Rᵀ *ᵥ (ratio • D.atom (d.succAbove kept)) := by
    rw [hcancel, Matrix.mulVec_smul]
  exact hprim (d.succAbove kept) (d.succAbove drop) ratio
    (fun h => hne (Fin.succAbove_right_injective h)) (hinj hlinear)

/-- **BRANCH A: EVERY INDEPENDENT TRIPLE AWAY FROM `d` IS A WEIGHTED
DOMINATOR.**  The deflated design is a primitive `(5,3)` tie, the `(5,3)`
support law makes every independent triple dominate, and the congruence lifts
each verdict to the weighted four-set gap. -/
theorem weightedFourSetGap_posSemidef_of_erasedTieAt (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D) (d : Fin 6) (herased : ErasedTieAt D d)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxd : x ≠ d) (hyd : y ≠ d) (hzd : z ≠ d)
    (hbr : tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0) :
    (weightedFourSetGap D d ({x, y, z} : Finset (Fin 6))).PosSemidef := by
  have hslack := one_sub_weight_pos_sixThree D d
  obtain ⟨R, hunit, hcongr⟩ :=
    exists_congruence_to_one (posDef_parsevalComplement_of_isTie D htie d)
  have htieE := isTie_deflatedDesign_of_erasedTieAt D d herased R hunit hslack hcongr
  have hprimE := isPrimitiveDesign_deflatedDesign D hprim d R hunit hslack hcongr
  obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq hxd
  obtain ⟨y', hy'⟩ := Fin.exists_succAbove_eq hyd
  obtain ⟨z', hz'⟩ := Fin.exists_succAbove_eq hzd
  have hxy' : x' ≠ y' := fun h => hxy (by rw [← hx', ← hy', h])
  have hxz' : x' ≠ z' := fun h => hxz (by rw [← hx', ← hz', h])
  have hyz' : y' ≠ z' := fun h => hyz (by rw [← hy', ← hz', h])
  have hsqrt : Real.sqrt (1 - D.weight d) ≠ 0 := (Real.sqrt_pos.mpr hslack).ne'
  have hbrE : tripleBracket ((deflatedDesign D d R hslack hcongr).atom x')
      ((deflatedDesign D d R hslack hcongr).atom y')
      ((deflatedDesign D d R hslack hcongr).atom z') ≠ 0 := by
    change tripleBracket (Real.sqrt (1 - D.weight d) • (Rᵀ *ᵥ D.atom (d.succAbove x')))
      (Real.sqrt (1 - D.weight d) • (Rᵀ *ᵥ D.atom (d.succAbove y')))
      (Real.sqrt (1 - D.weight d) • (Rᵀ *ᵥ D.atom (d.succAbove z'))) ≠ 0
    rw [tripleBracket_smul_slots, tripleBracket_transpose_mulVec, hx', hy', hz']
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsqrt hsqrt) hsqrt)
      (mul_ne_zero hbr hunit.ne_zero)
  have hdomE := supportLawFiveThree_holds _ htieE hprimE x' y' z' hxy' hxz' hyz' hbrE
  have himage : ({x', y', z'} : Finset (Fin 5)).image d.succAbove
      = ({x, y, z} : Finset (Fin 6)) := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, hx', hy', hz']
  rw [← himage, weightedFourSetGap_eq_deflatedGap]
  refine (posSemidef_congr_right (deflatedGap_transpose D d _) hunit).mpr ?_
  rw [deflatedGap_congruence D d R hslack hcongr]
  exact hdomE

/-- **THE ERASED DICHOTOMY AT A PRIMITIVE TIE.**  Either every independent
triple away from `d` is a weighted dominator with `d`, or one triple away from
`d` is a strict weighted dominator with `d`. -/
theorem forall_weightedFourSet_or_exists_strict (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D) (d : Fin 6) :
    (∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → x ≠ d → y ≠ d → z ≠ d →
        tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        (weightedFourSetGap D d ({x, y, z} : Finset (Fin 6))).PosSemidef)
      ∨ ∃ C : Finset (Fin 6), C.card = 3 ∧ d ∉ C ∧ (weightedFourSetGap D d C).PosDef := by
  rcases erasedTieAt_or_exists_posDef D d with herased | hstrict
  · left
    intro x y z hxy hxz hyz hxd hyd hzd hbr
    exact weightedFourSetGap_posSemidef_of_erasedTieAt D htie hprim d herased
      hxy hxz hyz hxd hyd hzd hbr
  · exact Or.inr hstrict

/-! ## 3. The weight-free four-set law -/

/-- **THE FOUR-SET GAP DETERMINANT EXPANDED.**  A polynomial identity in the
twelve coordinates of four vectors. -/
theorem det_fourSetGap_eq (a b c e : Fin 3 → ℝ) :
    (atomMatrix a + atomMatrix b + atomMatrix c + atomMatrix e - 1).det
      = tripleGapDet a b c + pairMinorTotal a b c
          + (crossNormSq a e + crossNormSq b e + crossNormSq c e) - 2 * leverageOf e
          + (tripleGapDet a b e + tripleGapDet a c e + tripleGapDet b c e) := by
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    atomMatrix, Matrix.vecMulVec_apply, tripleGapDet, pairMinorTotal, pairGapMinor,
    crossNormSq_eq_leverage_mul_sub_sq, leverageOf, dotProduct, Fin.sum_univ_three,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  ring

/-- **THE FOUR-SET CAP.**  A singular dominator and three pair caps bound the
four-set gap determinant by the second invariant plus the cross norms minus
twice the leverage of the added atom. -/
theorem det_fourSetGap_le_of_caps (a b c e : Fin 3 → ℝ)
    (hdom : tripleGapDet a b c = 0) (hab : tripleGapDet a b e ≤ 0)
    (hac : tripleGapDet a c e ≤ 0) (hbc : tripleGapDet b c e ≤ 0) :
    (atomMatrix a + atomMatrix b + atomMatrix c + atomMatrix e - 1).det
      ≤ pairMinorTotal a b c + (crossNormSq a e + crossNormSq b e + crossNormSq c e)
          - 2 * leverageOf e := by
  rw [det_fourSetGap_eq, hdom]
  linarith

/-- **THE OVERSHOOT CAP AT A TIE.**  At a primitive tie with strict pair minors,
the adjugate reading of an atom `e` against a dominator `{x, y, z}` is at most
the second invariant of the dominator plus the three cross norms with `e` minus
twice the leverage of `e`.  The reading is the four-set gap determinant, and the
three completions of the dominator's pairs by `e` are capped by the tie. -/
theorem adjugateReading_le_of_isTie (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z e : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxe : x ≠ e) (hye : y ≠ e) (hze : z ≠ e)
    (hdom : Dominates D ({x, y, z} : Finset (Fin 6))) :
    D.atom e ⬝ᵥ ((subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).adjugate *ᵥ D.atom e)
      ≤ pairMinorTotal (D.atom x) (D.atom y) (D.atom z)
          + (crossNormSq (D.atom x) (D.atom e) + crossNormSq (D.atom y) (D.atom e)
              + crossNormSq (D.atom z) (D.atom e))
          - 2 * leverageOf (D.atom e) := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie
  have hzero : (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det = 0 :=
    gapDet_eq_zero_of_dominates_of_isTie D htie (card_triple_eq hxy hxz hyz) hdom
  have hdomPoly : tripleGapDet (D.atom x) (D.atom y) (D.atom z) = 0 := by
    rw [← subsetSum_gapDet_eq_tripleGapDet D x y z hxy hxz hyz]
    exact hzero
  have hxye : tripleGapDet (D.atom x) (D.atom y) (D.atom e) ≤ 0 := by
    rw [← subsetSum_gapDet_eq_tripleGapDet D x y e hxy hxe hye]
    exact gapDet_nonpos_of_pairGapMinor_pos D htie.2 hxy hxe hye (hstrict x y hxy)
      (hheavy x) (hheavy y)
  have hxze : tripleGapDet (D.atom x) (D.atom z) (D.atom e) ≤ 0 := by
    rw [← subsetSum_gapDet_eq_tripleGapDet D x z e hxz hxe hze]
    exact gapDet_nonpos_of_pairGapMinor_pos D htie.2 hxz hxe hze (hstrict x z hxz)
      (hheavy x) (hheavy z)
  have hyze : tripleGapDet (D.atom y) (D.atom z) (D.atom e) ≤ 0 := by
    rw [← subsetSum_gapDet_eq_tripleGapDet D y z e hyz hye hze]
    exact gapDet_nonpos_of_pairGapMinor_pos D htie.2 hyz hye hze (hstrict y z hyz)
      (hheavy y) (hheavy z)
  have hbound := det_fourSetGap_le_of_caps (D.atom x) (D.atom y) (D.atom z) (D.atom e)
    hdomPoly hxye hxze hyze
  have hexp : subsetSum D ({x, y, z} : Finset (Fin 6)) - 1 + atomMatrix (D.atom e)
      = atomMatrix (D.atom x) + atomMatrix (D.atom y) + atomMatrix (D.atom z)
          + atomMatrix (D.atom e) - 1 := by
    rw [subsetSum_triple_eq_add_atomMatrix D hxy hxz hyz]
    abel
  have hdet := det_add_atomMatrix_adjugate
    (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1) (D.atom e)
  rw [hexp, hzero, zero_add] at hdet
  rw [← hdet]
  exact hbound

end Gtz
