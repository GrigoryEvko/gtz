/-
# Every doubleton-class atom of a primitive five-three tie has share above half

The canonical projection formula has the same diagonal co-reading on both
doubleton sharp classes.  Its zero-member boundary value is

```
  8 b^2 g^2 / (16 b^2 g^2 - 1)
    = 1/2 + 1 / (2(16 b^2 g^2 - 1)).
```

The finite positive member weight adds another positive correction.  Thus all
four labels in the two doubleton classes have primal share strictly above one
half.  Only the singleton sharp class can lie at or below half.
-/
import Gtz.Wave.FiveThreeProductStationary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset

noncomputable section

noncomputable def fiveThreeDoubletonFiniteShare
    (a b g memberWeight : ℝ) : ℝ :=
  (selectionClassReadingScale a b g
      -(1-memberWeight)*selectionClassReadingBB a b g)
    / selectionClassReadingScale a b g

noncomputable def fiveThreeDoubletonBoundaryShare (b g : ℝ) : ℝ :=
  8*b^2*g^2/(16*b^2*g^2-1)

noncomputable def fiveThreeDoubletonShareSlope (b g : ℝ) : ℝ :=
  (8*b^2*g^2-1)/(16*b^2*g^2-1)

/-- The class surface forces both denominator factors strictly positive. -/
theorem fiveThreeDoubleton_factors_pos
    {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    0 < 8*b^2*g^2-1 ∧ 0 < 16*b^2*g^2-1 := by
  have ha2 : 0 < a^2 := sq_pos_of_pos ha
  have hidentity : a^2*(8*b^2*g^2-2) = 2*b^2+2*g^2+2 := by
    nlinarith [hclass]
  have hright : 0 < 2*b^2+2*g^2+2 := by positivity
  have hfirst : 0 < 8*b^2*g^2-2 := by
    by_contra hnot
    push Not at hnot
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos ha2.le hnot
    linarith
  constructor <;> linarith

/-- Exact positive gap above one half at a finite member weight. -/
theorem fiveThreeDoubletonFiniteShare_sub_half
    {a b g memberWeight : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    fiveThreeDoubletonFiniteShare a b g memberWeight-1/2
      = (1+2*memberWeight*(8*b^2*g^2-1))
          /(2*(16*b^2*g^2-1)) := by
  have hscale := selectionClassReadingScale_pos ha hb hg hclass
  have hden : 16*b^2*g^2-1 ≠ 0 :=
    (fiveThreeDoubleton_factors_pos ha hb hg hclass).2.ne'
  rw [fiveThreeDoubletonFiniteShare, selectionClassReadingScale,
    selectionClassReadingBB]
  field_simp [hscale.ne', hden]
  ring

theorem half_lt_fiveThreeDoubletonFiniteShare
    {a b g memberWeight : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hmember : 0 < memberWeight)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    1/2 < fiveThreeDoubletonFiniteShare a b g memberWeight := by
  obtain ⟨hfirst, hsecond⟩ :=
    fiveThreeDoubleton_factors_pos ha hb hg hclass
  have hnumerator : 0 < 1+2*memberWeight*(8*b^2*g^2-1) := by positivity
  have hdenominator : 0 < 2*(16*b^2*g^2-1) := by positivity
  rw [← sub_pos, fiveThreeDoubletonFiniteShare_sub_half ha hb hg hclass]
  exact div_pos hnumerator hdenominator

/-- **THE DOUBLETON SHARE IS AFFINE IN THE MEMBER WEIGHT.** -/
theorem fiveThreeDoubletonFiniteShare_eq_affine
    {a b g memberWeight : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    fiveThreeDoubletonFiniteShare a b g memberWeight
      = fiveThreeDoubletonBoundaryShare b g
        + memberWeight*fiveThreeDoubletonShareSlope b g := by
  have hscale := selectionClassReadingScale_pos ha hb hg hclass
  have hden : 16*b^2*g^2-1 ≠ 0 :=
    (fiveThreeDoubleton_factors_pos ha hb hg hclass).2.ne'
  rw [fiveThreeDoubletonFiniteShare, fiveThreeDoubletonBoundaryShare,
    fiveThreeDoubletonShareSlope, selectionClassReadingScale,
    selectionClassReadingBB]
  field_simp [hscale.ne', hden]
  ring

theorem fiveThreeDoubletonBoundaryShare_gt_half
    {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    1/2 < fiveThreeDoubletonBoundaryShare b g := by
  have hden := (fiveThreeDoubleton_factors_pos ha hb hg hclass).2
  rw [fiveThreeDoubletonBoundaryShare]
  rw [lt_div_iff₀ hden]
  nlinarith

theorem fiveThreeDoubletonShareSlope_mem_Ioo
    {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    fiveThreeDoubletonShareSlope b g ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hnum, hden⟩ := fiveThreeDoubleton_factors_pos ha hb hg hclass
  constructor
  · exact div_pos hnum hden
  · rw [fiveThreeDoubletonShareSlope, div_lt_one hden]
    nlinarith [sq_pos_of_pos hb, sq_pos_of_pos hg]

namespace FiveThreeOrientedCheckerboardData

/-- Canonical signed relabeling does not change a diagonal projection entry. -/
theorem canonicalProjection_diagonal
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (slot : Fin 5) :
    fiveThreeCanonicalProjection data.explicitRows slot slot
      = projectionOfDesign design (data.relabel slot) (data.relabel slot) := by
  rw [fiveThreeCanonicalProjection, signedRelabelMatrix]
  have hsign := selectionClassOrientationFactor_sq
    data.explicitRows.signBeta_sq data.explicitRows.signGamma_sq
    data.explicitRows.betaMemberSign_sq data.explicitRows.gammaMemberSign_sq slot
  have hsign' : fiveThreeOrientation data.explicitRows slot
      * fiveThreeOrientation data.explicitRows slot = 1 := by
    simpa only [fiveThreeOrientation, pow_two] using hsign
  change fiveThreeOrientation data.explicitRows slot
      * fiveThreeOrientation data.explicitRows slot
      * projectionOfDesign design (data.relabel slot) (data.relabel slot)
    = projectionOfDesign design (data.relabel slot) (data.relabel slot)
  rw [hsign', one_mul]

/-- **EVERY MEMBER OF EITHER SHARP DOUBLETON CLASS HAS SHARE ABOVE HALF.** -/
theorem doubletonMember_share_gt_half
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (slot : Fin 5) (hslot : slot ≠ 0) :
    1/2 < design.weight (data.relabel slot)
      * leverageOf (design.atom (data.relabel slot)) := by
  let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
  let scale := selectionClassReadingScale data.explicitRows.a
    data.explicitRows.b data.explicitRows.g
  let bb := selectionClassReadingBB data.explicitRows.a
    data.explicitRows.b data.explicitRows.g
  have hroot : coRoot sharp (data.relabel slot)^2
      = 1-design.weight (data.relabel slot) := by
    simpa only [sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (data.relabel slot)
  have hrootMul :
      coRoot (naimarkSharpDesign data.frame (by norm_num)) (data.relabel slot)
          * coRoot (naimarkSharpDesign data.frame (by norm_num)) (data.relabel slot)
        = 1-design.weight (data.relabel slot) := by
    simpa only [sharp, pow_two] using hroot
  have hgram : selectionClassClearedReadingGram data.explicitRows.a
      data.explicitRows.b data.explicitRows.g
      (selectionStratumClass slot) (selectionStratumClass slot) = bb := by
    fin_cases slot
    · exact (hslot rfl).elim
    · rfl
    · rfl
    · rfl
    · rfl
  have hone : (1 : Matrix (Fin 5) (Fin 5) ℝ) slot slot = 1 :=
    Matrix.one_apply_eq slot
  have hprojection := fiveThreeCanonicalProjection_apply
    data.explicitRows slot slot
  rw [hone, hrootMul, hgram] at hprojection
  have hcanonical := data.canonicalProjection_diagonal slot
  have hshare := projectionOfDesign_diagonal design (data.relabel slot)
  have hformula : design.weight (data.relabel slot)
        * leverageOf (design.atom (data.relabel slot))
      = fiveThreeDoubletonFiniteShare data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
          (design.weight (data.relabel slot)) := by
    calc
      design.weight (data.relabel slot)
            * leverageOf (design.atom (data.relabel slot))
          = projectionOfDesign design (data.relabel slot) (data.relabel slot) :=
              hshare.symm
      _ = fiveThreeCanonicalProjection data.explicitRows slot slot :=
            hcanonical.symm
      _ = (selectionClassReadingScale data.explicitRows.a
              data.explicitRows.b data.explicitRows.g
            -(1-design.weight (data.relabel slot))
              * selectionClassReadingBB data.explicitRows.a
                data.explicitRows.b data.explicitRows.g)
              / selectionClassReadingScale data.explicitRows.a
                data.explicitRows.b data.explicitRows.g := by
                  simpa only [scale, bb, one_mul, mul_one] using hprojection
      _ = fiveThreeDoubletonFiniteShare data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
          (design.weight (data.relabel slot)) := rfl
  rw [hformula]
  exact half_lt_fiveThreeDoubletonFiniteShare
    data.explicitRows.a_pos data.explicitRows.b_pos data.explicitRows.g_pos
    (design.weight_pos (data.relabel slot)) data.explicitRows.class_surface

/-- Exact affine share formula on all four doubleton slots. -/
theorem doubletonMember_share_eq_affine
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (slot : Fin 5) (hslot : slot ≠ 0) :
    design.weight (data.relabel slot)
        * leverageOf (design.atom (data.relabel slot))
      = fiveThreeDoubletonBoundaryShare data.explicitRows.b data.explicitRows.g
        + design.weight (data.relabel slot)
          * fiveThreeDoubletonShareSlope data.explicitRows.b data.explicitRows.g := by
  have hfinite : design.weight (data.relabel slot)
        * leverageOf (design.atom (data.relabel slot))
      = fiveThreeDoubletonFiniteShare data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
          (design.weight (data.relabel slot)) := by
    let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
    have hroot :
        coRoot (naimarkSharpDesign data.frame (by norm_num)) (data.relabel slot)
            * coRoot (naimarkSharpDesign data.frame (by norm_num)) (data.relabel slot)
          = 1-design.weight (data.relabel slot) := by
      have hsquare := coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5)
        (data.relabel slot)
      simpa only [sharp, naimarkSharpDesign_weight, pow_two] using hsquare
    have hgram : selectionClassClearedReadingGram data.explicitRows.a
        data.explicitRows.b data.explicitRows.g
        (selectionStratumClass slot) (selectionStratumClass slot)
          = selectionClassReadingBB data.explicitRows.a
              data.explicitRows.b data.explicitRows.g := by
      fin_cases slot
      · exact (hslot rfl).elim
      · rfl
      · rfl
      · rfl
      · rfl
    have hprojection := fiveThreeCanonicalProjection_apply
      data.explicitRows slot slot
    rw [Matrix.one_apply_eq, hroot, hgram] at hprojection
    calc
      design.weight (data.relabel slot)
            * leverageOf (design.atom (data.relabel slot))
          = projectionOfDesign design (data.relabel slot) (data.relabel slot) :=
              (projectionOfDesign_diagonal design (data.relabel slot)).symm
      _ = fiveThreeCanonicalProjection data.explicitRows slot slot :=
            (data.canonicalProjection_diagonal slot).symm
      _ = fiveThreeDoubletonFiniteShare data.explicitRows.a
          data.explicitRows.b data.explicitRows.g
          (design.weight (data.relabel slot)) := by
            simpa [fiveThreeDoubletonFiniteShare] using hprojection
  rw [hfinite, fiveThreeDoubletonFiniteShare_eq_affine
    data.explicitRows.a_pos data.explicitRows.b_pos data.explicitRows.g_pos
    data.explicitRows.class_surface]

/-- On the four doubleton slots, weight order and share order coincide. -/
theorem doubletonMember_share_lt_iff_weight_lt
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    {first second : Fin 5} (hfirst : first ≠ 0) (hsecond : second ≠ 0) :
    design.weight (data.relabel first)
          * leverageOf (design.atom (data.relabel first))
        < design.weight (data.relabel second)
          * leverageOf (design.atom (data.relabel second))
      ↔ design.weight (data.relabel first)
          < design.weight (data.relabel second) := by
  have hslope := (fiveThreeDoubletonShareSlope_mem_Ioo
    data.explicitRows.a_pos data.explicitRows.b_pos data.explicitRows.g_pos
    data.explicitRows.class_surface).1
  rw [data.doubletonMember_share_eq_affine first hfirst,
    data.doubletonMember_share_eq_affine second hsecond]
  constructor <;> intro h
  · have hmul : design.weight (data.relabel first)
        * fiveThreeDoubletonShareSlope data.explicitRows.b data.explicitRows.g
      < design.weight (data.relabel second)
        * fiveThreeDoubletonShareSlope data.explicitRows.b data.explicitRows.g := by
      linarith
    exact lt_of_mul_lt_mul_right hmul hslope.le
  · have hmul := mul_lt_mul_of_pos_right h hslope
    linarith

/-- Any atom with share at most one half is the sharp singleton. -/
theorem eq_singleton_of_share_le_half
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (label : Fin 5)
    (hshare : design.weight label * leverageOf (design.atom label) ≤ 1/2) :
    label = data.relabel 0 := by
  obtain ⟨slot, rfl⟩ := data.relabel.surjective label
  by_contra hne
  have hslot : slot ≠ 0 := fun hzero => hne (congrArg data.relabel hzero)
  have hgt := data.doubletonMember_share_gt_half slot hslot
  linarith

/-- There is at most one half-share atom. -/
theorem eq_of_both_share_le_half
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    {first second : Fin 5}
    (hfirst : design.weight first * leverageOf (design.atom first) ≤ 1/2)
    (hsecond : design.weight second * leverageOf (design.atom second) ≤ 1/2) :
    first = second := by
  rw [data.eq_singleton_of_share_le_half first hfirst,
    data.eq_singleton_of_share_le_half second hsecond]

end FiveThreeOrientedCheckerboardData

/-- **UNCONDITIONAL DOUBLETON SHARE FLOOR AT EVERY PRIMITIVE FIVE-THREE
TIE.** -/
theorem exists_fiveThree_doubleton_share_gt_half
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ relabel : Equiv.Perm (Fin 5),
      ∀ slot : Fin 5, slot ≠ 0 →
        1/2 < design.weight (relabel slot)
          * leverageOf (design.atom (relabel slot)) := by
  obtain ⟨data⟩ := exists_fiveThreeOrientedCheckerboardData
    design htie hprimitive
  exact ⟨data.relabel, data.doubletonMember_share_gt_half⟩

/-- **UNCONDITIONAL UNIQUENESS OF A HALF-SHARE ATOM.** -/
theorem fiveThreeTie_atMostOne_share_le_half
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∀ first second : Fin 5,
      design.weight first * leverageOf (design.atom first) ≤ 1/2 →
      design.weight second * leverageOf (design.atom second) ≤ 1/2 →
      first = second := by
  obtain ⟨data⟩ := exists_fiveThreeOrientedCheckerboardData
    design htie hprimitive
  exact fun first second => data.eq_of_both_share_le_half

end

end Gtz
