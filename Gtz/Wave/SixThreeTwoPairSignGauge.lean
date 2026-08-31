/-
# Making two parallel boundary pairs literally equal

At a `(6,3)` tie every parallel ratio has square one.  Given one equal pair
and a second surviving parallel pair, flip exactly one endpoint of the second
pair that is not used by the first pair.  Both pairs then become literal
equal-atom pairs, while the first pair remains untouched.
-/
import Gtz.Wave.FourThreeRecenteredTwoSplitKill
import Gtz.Quantitative.HingeRepeatedAtom

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **TWO PARALLEL RELATIONS ADMIT A SIMULTANEOUS EQUAL-ATOM SIGN GAUGE.** -/
theorem exists_signFlip_two_equalPairs_of_isTie_sixThree
    (design : WeightedDesign 6 3) (htie : IsTie design)
    {firstKept firstDrop secondLeft secondRight : Fin 6}
    (hfirstDistinct : firstKept ≠ firstDrop)
    (hfirstEqual : design.atom firstDrop = design.atom firstKept)
    (hsecondDistinct : secondLeft ≠ secondRight)
    (hleftSurvives : secondLeft ≠ firstDrop)
    (hrightSurvives : secondRight ≠ firstDrop)
    {ratio : ℝ}
    (hsecondParallel : design.atom secondRight = ratio • design.atom secondLeft) :
    ∃ sign : Fin 6 → ℝ, ∃ hsign : ∀ label, sign label^2 = 1,
      (signFlipDesign design sign hsign).atom firstDrop
          = (signFlipDesign design sign hsign).atom firstKept
      ∧ (signFlipDesign design sign hsign).atom secondRight
          = (signFlipDesign design sign hsign).atom secondLeft := by
  have hratio : ratio^2 = 1 :=
    sq_eq_one_of_parallel_of_isTie_sixThree
      design htie hsecondDistinct hsecondParallel
  by_cases hleftKept : secondLeft = firstKept
  · have hrightKept : secondRight ≠ firstKept := by
      intro h
      exact hsecondDistinct (hleftKept.trans h.symm)
    let sign : Fin 6 → ℝ := Function.update (fun _ => 1) secondRight ratio
    have hsign : ∀ label, sign label^2 = 1 := by
      intro label
      by_cases h : label = secondRight
      · subst label
        have hval : sign secondRight = ratio := by simp [sign]
        rw [hval]
        exact hratio
      · have hval : sign label = 1 := by simp [sign, h]
        rw [hval]
        norm_num
    refine ⟨sign, hsign, ?_, ?_⟩
    · change sign firstDrop • design.atom firstDrop
          = sign firstKept • design.atom firstKept
      have hrightDrop : secondRight ≠ firstDrop := hrightSurvives
      rw [show sign firstDrop = 1 by simp [sign, Ne.symm hrightDrop],
        show sign firstKept = 1 by simp [sign, Ne.symm hrightKept],
        one_smul, one_smul, hfirstEqual]
    · change sign secondRight • design.atom secondRight
          = sign secondLeft • design.atom secondLeft
      have hrightLeft : secondRight ≠ secondLeft := Ne.symm hsecondDistinct
      rw [show sign secondRight = ratio by simp [sign],
        show sign secondLeft = 1 by simp [sign, Ne.symm hrightLeft],
        one_smul, hsecondParallel, smul_smul]
      rw [show ratio*ratio = 1 by simpa only [pow_two] using hratio, one_smul]
  · have hleftDrop : secondLeft ≠ firstDrop := hleftSurvives
    let sign : Fin 6 → ℝ := Function.update (fun _ => 1) secondLeft ratio
    have hsign : ∀ label, sign label^2 = 1 := by
      intro label
      by_cases h : label = secondLeft
      · subst label
        have hval : sign secondLeft = ratio := by simp [sign]
        rw [hval]
        exact hratio
      · have hval : sign label = 1 := by simp [sign, h]
        rw [hval]
        norm_num
    refine ⟨sign, hsign, ?_, ?_⟩
    · change sign firstDrop • design.atom firstDrop
          = sign firstKept • design.atom firstKept
      rw [show sign firstDrop = 1 by simp [sign, Ne.symm hleftDrop],
        show sign firstKept = 1 by simp [sign, Ne.symm hleftKept],
        one_smul, one_smul, hfirstEqual]
    · change sign secondRight • design.atom secondRight
          = sign secondLeft • design.atom secondLeft
      have hleftRight : secondLeft ≠ secondRight := hsecondDistinct
      rw [show sign secondRight = 1 by simp [sign, Ne.symm hleftRight],
        show sign secondLeft = ratio by simp [sign], one_smul,
        hsecondParallel]

end Gtz
