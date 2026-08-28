/-
# The blind shared-pair branch dies under the global strict pair target

`Gtz.PairMinorPositiveSixThree` applies not only to the current primitive tie
but also to its transported sharp tie.  The strict sharp pair bridge therefore
makes every complementary four-set determinant of the original design
positive.  Its weak half already makes every four-set gap positive semidefinite,
so every four-set gap is positive definite.

In a shared-pair coexistence, a blind enemy atom leaves the dominator's nonzero
null probe in the kernel after insertion.  That contradicts strict four-set
positivity.  Thus the shared-pair residual under the global strict pair target
has only the nonblind branch.
-/
import Gtz.Wave.SharedPairNullCurrency
import Gtz.Ties.FiveThreeRankTwoDescent
import Gtz.Wave.CapturedPlaneAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- The strict complementary-four-set family. -/
def FourSetComplGapPositiveSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ y z : Fin 6, y ≠ z →
      0 < (subsetSum D (({y, z} : Finset (Fin 6))ᶜ) - 1).det

/-- **THE GLOBAL STRICT PAIR TARGET GIVES STRICT FOUR-SET DETERMINANTS.**
This is the strict twin of
`Gtz.fourSetComplGapNonneg_of_pairMinorNonneg`. -/
theorem fourSetComplGapPositive_of_pairMinorPositive
    (hpositive : PairMinorPositiveSixThree) :
    FourSetComplGapPositiveSixThree := by
  intro D htie hprim y z hyz
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 3) := exists_naimarkDual D (by norm_num)
  obtain ⟨F⟩ : Nonempty (SharpFrame N) := exists_sharpFrame N (by norm_num)
  have hm : (2 : ℕ) ≤ 6 := by norm_num
  obtain ⟨congruence, hunit, hcongr⟩ :=
    exists_congruence_to_one (posDef_totalGap D hm)
  have htieSharp := isTie_naimarkSharpDesign_of_isTie F hm htie
  have hprimSharp := isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie
    D N F hm hprim htie
  have hminorSharp := hpositive (naimarkSharpDesign F hm) htieSharp hprimSharp y z hyz
  have hbridge := naimarkSharp_exchanged_complPair_gap_det N F hm congruence
    hunit hcongr hyz
  rw [pairGapForm_eq_pairGapMinor] at hbridge
  have hty := D.weight_pos y
  have htz := D.weight_pos z
  have h1y : (0 : ℝ) < 1 - D.weight y := by linarith [weight_lt_one D hm y]
  have h1z : (0 : ℝ) < 1 - D.weight z := by linarith [weight_lt_one D hm z]
  have hCne : (congruence⁻¹).det ≠ 0 :=
    (Matrix.isUnit_nonsing_inv_det congruence hunit).ne_zero
  have hCsq : (0 : ℝ) < (congruence⁻¹).det ^ 2 := by positivity
  have hright : 0 < (congruence⁻¹).det ^ 2 * (D.weight y * D.weight z)
      * pairGapMinor ((naimarkSharpDesign F hm).atom y)
        ((naimarkSharpDesign F hm).atom z) := by
    positivity
  have hleftFactor : 0 < (1 - D.weight y) * (1 - D.weight z) :=
    mul_pos h1y h1z
  nlinarith

/-- **EVERY FOUR-SET IS POSITIVE DEFINITE UNDER THE GLOBAL STRICT PAIR
TARGET.** -/
theorem posDef_fourSet_of_pairMinorPositive
    (hpositive : PairMinorPositiveSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (F : Finset (Fin 6)) (hcard : F.card = 4) :
    (subsetSum D F - 1).PosDef := by
  have hnonneg := pairMinorNonnegSixThree_of_positive hpositive
  have hpsd := dominates_fourSet_of_pairMinorNonneg hnonneg D htie hprim F hcard
  have hcompl : Fᶜ.card = 2 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  obtain ⟨y, z, hyz, hset⟩ := Finset.card_eq_two.mp hcompl
  have hF : F = ({y, z} : Finset (Fin 6))ᶜ := by
    rw [← hset, compl_compl]
  have hdet := fourSetComplGapPositive_of_pairMinorPositive hpositive
    D htie hprim y z hyz
  have hdetF : 0 < (subsetSum D F - 1).det := by
    rw [hF]
    exact hdet
  exact hpsd.posDef_iff_det_ne_zero.mpr (ne_of_gt hdetF)

/-- **THE BLIND BRANCH IS IMPOSSIBLE.**  Inserting a blind enemy preserves the
dominator's nonzero kernel vector, while the global strict pair target makes
that four-set positive definite. -/
theorem false_of_blind_sharedPair_of_pairMinorPositive
    (hpositive : PairMinorPositiveSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {a b e w : Fin 6}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w) (hew : e ≠ w)
    {probe : Fin 3 → ℝ} (hprobe : probe ≠ 0)
    (hnull : (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ probe = 0)
    (hblind : D.atom e ⬝ᵥ probe = 0) : False := by
  have heNot : e ∉ ({a, b, w} : Finset (Fin 6)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨Ne.symm hae, Ne.symm hbe, hew⟩
  have hcard : (insert e ({a, b, w} : Finset (Fin 6))).card = 4 := by
    rw [Finset.card_insert_of_notMem heNot, card_triple_eq hab haw hbw]
  have hpos := posDef_fourSet_of_pairMinorPositive hpositive D htie hprim
    (insert e ({a, b, w} : Finset (Fin 6))) hcard
  have hatomNull : atomMatrix (D.atom e) *ᵥ probe = 0 := by
    rw [atomMatrix_mulVec_eq_smul, hblind, zero_smul]
  have hfourNull :
      (subsetSum D (insert e ({a, b, w} : Finset (Fin 6))) - 1) *ᵥ probe = 0 := by
    rw [insertGap_eq_gap_add_atomMatrix D heNot, Matrix.add_mulVec,
      hnull, hatomNull, add_zero]
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hprobe
  rw [star_trivial, hfourNull, dotProduct_zero] at hquad
  exact lt_irrefl 0 hquad

/-- **ONLY THE NONBLIND SHARED-PAIR BRANCH REMAINS.**  A dominator at the tie
has a nonzero null probe; the preceding theorem forces the enemy to read it. -/
theorem exists_nonblind_nullProbe_of_sharedPair_of_pairMinorPositive
    (hpositive : PairMinorPositiveSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {a b e w : Fin 6}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (haw : a ≠ w) (hbw : b ≠ w) (hew : e ≠ w)
    (hdom : Dominates D ({a, b, w} : Finset (Fin 6))) :
    ∃ probe : Fin 3 → ℝ, probe ≠ 0
      ∧ (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ probe = 0
      ∧ D.atom e ⬝ᵥ probe ≠ 0 := by
  obtain ⟨probe, hprobe, hnull⟩ := exists_nullProbe_of_dominates_of_isTie
    D htie (card_triple_eq hab haw hbw) hdom
  refine ⟨probe, hprobe, hnull, ?_⟩
  intro hblind
  exact false_of_blind_sharedPair_of_pairMinorPositive hpositive D htie hprim
    hab hae hbe haw hbw hew hprobe hnull hblind

/-! ## The named residual after the blind branch -/

/-- **THE NONBLIND SHARED-PAIR RESIDUAL.**  This is the original shared-pair
coexistence with one explicit nonzero dominator probe that the enemy reads.
Unlike the original Prop, it excludes the branch just killed above. -/
def NonblindSharedPairCoexistenceEmptySixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    (∀ x y : Fin 6, x ≠ y → 0 < pairGapMinor (D.atom x) (D.atom y)) →
    ∀ a b e w : Fin 6, a ≠ b → a ≠ e → b ≠ e → a ≠ w → b ≠ w → e ≠ w →
      tripleBracket (D.atom a) (D.atom b) (D.atom e) ≠ 0 →
      (subsetSum D ({a, b, e} : Finset (Fin 6)) - 1).det < 0 →
      Dominates D ({a, b, w} : Finset (Fin 6)) →
      ∀ probe : Fin 3 → ℝ, probe ≠ 0 →
        (subsetSum D ({a, b, w} : Finset (Fin 6)) - 1) *ᵥ probe = 0 →
        D.atom e ⬝ᵥ probe ≠ 0 → False

/-- **THE GLOBAL STRICT PAIR TARGET REDUCES THE SHARED-PAIR PROP TO THE
NONBLIND RESIDUAL.** -/
theorem sharedPairCoexistenceEmpty_of_pairMinorPositive_of_nonblind
    (hpositive : PairMinorPositiveSixThree)
    (hnonblind : NonblindSharedPairCoexistenceEmptySixThree) :
    SharedPairCoexistenceEmptySixThree := by
  intro D htie hprim hstrict a b e w hab hae hbe haw hbw hew hbr hneg hdom
  obtain ⟨probe, hprobe, hnull, hread⟩ :=
    exists_nonblind_nullProbe_of_sharedPair_of_pairMinorPositive
      hpositive D htie hprim hab hae hbe haw hbw hew hdom
  exact hnonblind D htie hprim hstrict a b e w hab hae hbe haw hbw hew
    hbr hneg hdom probe hprobe hnull hread

/-- The nonblind residual plus the strict pair target gives the full co-minor
family. -/
theorem coMinorNonnegSixThree_of_pairMinorPositive_of_nonblind
    (hpositive : PairMinorPositiveSixThree)
    (hnonblind : NonblindSharedPairCoexistenceEmptySixThree) :
    CoMinorNonnegSixThree := by
  intro D htie hprim x y z hxy hxz hyz hbr
  have hshared := sharedPairCoexistenceEmpty_of_pairMinorPositive_of_nonblind
    hpositive hnonblind
  exact coMinorNonnegAt_of_sharedPairCoexistenceEmpty hshared D htie hprim
    (hpositive D htie hprim) x y z hxy hxz hyz hbr

/-- **THE CELL REDUCED TO THE STRICT PAIR TARGET AND THE NONBLIND SHARED-PAIR
RESIDUAL.** -/
theorem gtzWeighted_six_three_of_pairMinorPositive_of_nonblind
    (hpositive : PairMinorPositiveSixThree)
    (hnonblind : NonblindSharedPairCoexistenceEmptySixThree) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_pairMinorNonneg_of_coMinorNonneg
    (pairMinorNonnegSixThree_of_positive hpositive)
    (coMinorNonnegSixThree_of_pairMinorPositive_of_nonblind hpositive hnonblind)

end Gtz
