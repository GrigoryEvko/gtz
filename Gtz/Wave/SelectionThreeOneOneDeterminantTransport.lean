/-
# Raw determinant transport on the `(3,1,1)` shadow face

The canonical square-one signs preserve every raw triple determinant.  Frame
polarization identifies the oriented full Gram with
`threeOneOneTripleDet`.  Reversing the defect axis sends `(k,value)` to
`(-k,-value)` and leaves this determinant, and the strict certificate,
unchanged; hence no artificial sign assumption on the extracted moment scale
is needed.
-/
import Gtz.Wave.SelectionThreeOneOneMomentData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

noncomputable def threeOneOneRawOrientedAtom
    (atom : Fin 5 → (Fin 3 → ℝ)) (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign : ℝ)
    (label : Fin 5) : Fin 3 → ℝ :=
  threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
      betaClassSign gammaClassSign label
    • atom (relabel label)

/-- The full leverage excess of an oriented raw atom is the semantic excess. -/
theorem threeOneOneRawOriented_fullExcess_eq
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k : ℝ)
    (value : Fin 3 → ℝ) (label : Fin 5)
    (hshadowGram : ∀ left right : Fin 5,
      threeOneOneRawOrientedShadow atom frame relabel alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign left
        ⬝ᵥ threeOneOneRawOrientedShadow atom frame relabel
          alphaOneSign alphaTwoSign betaClassSign gammaClassSign right
      = selectionStratumPlaneGram a b g
          (threeOneOneClass left) (threeOneOneClass right))
    (hreading : ∀ index : Fin 5,
      threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign index
        * (atom (relabel index) ⬝ᵥ frame.axis)
      = threeOneOneReading a b g k value index) :
    leverageOf (threeOneOneRawOrientedAtom atom relabel alphaOneSign alphaTwoSign
        betaClassSign gammaClassSign label) - 1
      = threeOneOneFullExcess a b g k value label := by
  rw [leverageOf_eq_dotProduct,
    frame.dotProduct_split
      (threeOneOneRawOrientedAtom atom relabel alphaOneSign alphaTwoSign
        betaClassSign gammaClassSign label)
      (threeOneOneRawOrientedAtom atom relabel alphaOneSign alphaTwoSign
        betaClassSign gammaClassSign label)]
  have hshadow := hshadowGram label label
  have hread := hreading label
  have hreadSq := congrArg (fun scalar : ℝ => scalar^2) hread
  have hplane :
      (threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign label
          * (atom (relabel label) ⬝ᵥ frame.pOne))^2
        + (threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign label
          * (atom (relabel label) ⬝ᵥ frame.pTwo))^2
      = selectionStratumPlaneGram a b g
          (threeOneOneClass label) (threeOneOneClass label) := by
    simpa [threeOneOneRawOrientedShadow, selectionRawShadow, dotProduct,
      Fin.sum_univ_two, pow_two] using hshadow
  rw [threeOneOneFullExcess]
  dsimp [threeOneOneRawOrientedAtom, threeOneOneRawOrientedShadow,
    selectionRawShadow]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [hplane, hreadSq]

/-- The full pairing of two oriented raw atoms is the semantic pairing. -/
theorem threeOneOneRawOriented_fullPairing_eq
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k : ℝ)
    (value : Fin 3 → ℝ) (left right : Fin 5)
    (hshadowGram : ∀ i j : Fin 5,
      threeOneOneRawOrientedShadow atom frame relabel alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign i
        ⬝ᵥ threeOneOneRawOrientedShadow atom frame relabel
          alphaOneSign alphaTwoSign betaClassSign gammaClassSign j
      = selectionStratumPlaneGram a b g
          (threeOneOneClass i) (threeOneOneClass j))
    (hreading : ∀ index : Fin 5,
      threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign index
        * (atom (relabel index) ⬝ᵥ frame.axis)
      = threeOneOneReading a b g k value index) :
    threeOneOneRawOrientedAtom atom relabel alphaOneSign alphaTwoSign
        betaClassSign gammaClassSign left
      ⬝ᵥ threeOneOneRawOrientedAtom atom relabel alphaOneSign alphaTwoSign
        betaClassSign gammaClassSign right
      = threeOneOneFullPairing a b g k value left right := by
  rw [frame.dotProduct_split]
  have hshadow := hshadowGram left right
  have hleft := hreading left
  have hright := hreading right
  have haxis := congrArg₂ (· * ·) hleft hright
  have hplane :
      (threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign left
          * (atom (relabel left) ⬝ᵥ frame.pOne))
        * (threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign right
          * (atom (relabel right) ⬝ᵥ frame.pOne))
      + (threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign left
          * (atom (relabel left) ⬝ᵥ frame.pTwo))
        * (threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign right
          * (atom (relabel right) ⬝ᵥ frame.pTwo))
      = selectionStratumPlaneGram a b g
          (threeOneOneClass left) (threeOneOneClass right) := by
    simpa [threeOneOneRawOrientedShadow, selectionRawShadow, dotProduct,
      Fin.sum_univ_two] using hshadow
  rw [threeOneOneFullPairing]
  dsimp [threeOneOneRawOrientedAtom, threeOneOneRawOrientedShadow,
    selectionRawShadow]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [hplane, haxis]

/-- Any raw triple determinant is the corresponding `(3,1,1)` chart value. -/
theorem tripleGapDet_eq_threeOneOneTripleDet
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k : ℝ)
    (value : Fin 3 → ℝ)
    (halphaOneSq : alphaOneSign^2 = 1)
    (halphaTwoSq : alphaTwoSign^2 = 1)
    (hbetaSq : betaClassSign^2 = 1)
    (hgammaSq : gammaClassSign^2 = 1)
    (hshadowGram : ∀ i j : Fin 5,
      threeOneOneRawOrientedShadow atom frame relabel alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign i
        ⬝ᵥ threeOneOneRawOrientedShadow atom frame relabel
          alphaOneSign alphaTwoSign betaClassSign gammaClassSign j
      = selectionStratumPlaneGram a b g
          (threeOneOneClass i) (threeOneOneClass j))
    (hreading : ∀ index : Fin 5,
      threeOneOneRawOrientationSign alphaOneSign alphaTwoSign
          betaClassSign gammaClassSign index
        * (atom (relabel index) ⬝ᵥ frame.axis)
      = threeOneOneReading a b g k value index)
    (first second third : Fin 5) :
    tripleGapDet (atom (relabel first)) (atom (relabel second))
        (atom (relabel third))
      = threeOneOneTripleDet a b g k value first second third := by
  have hsignFirst := threeOneOneRawOrientationSign_sq
    halphaOneSq halphaTwoSq hbetaSq hgammaSq first
  have hsignSecond := threeOneOneRawOrientationSign_sq
    halphaOneSq halphaTwoSq hbetaSq hgammaSq second
  have hsignThird := threeOneOneRawOrientationSign_sq
    halphaOneSq halphaTwoSq hbetaSq hgammaSq third
  rw [← tripleGapDet_smul_sq_one hsignFirst hsignSecond hsignThird]
  rw [tripleGapDet_eq_tripleDetForm]
  have heFirst := threeOneOneRawOriented_fullExcess_eq atom frame relabel
    alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k value
    first hshadowGram hreading
  have heSecond := threeOneOneRawOriented_fullExcess_eq atom frame relabel
    alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k value
    second hshadowGram hreading
  have heThird := threeOneOneRawOriented_fullExcess_eq atom frame relabel
    alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k value
    third hshadowGram hreading
  have hpFirstSecond := threeOneOneRawOriented_fullPairing_eq atom frame relabel
    alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k value
    first second hshadowGram hreading
  have hpFirstThird := threeOneOneRawOriented_fullPairing_eq atom frame relabel
    alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k value
    first third hshadowGram hreading
  have hpSecondThird := threeOneOneRawOriented_fullPairing_eq atom frame relabel
    alphaOneSign alphaTwoSign betaClassSign gammaClassSign a b g k value
    second third hshadowGram hreading
  simp only [threeOneOneRawOrientedAtom]
    at heFirst heSecond heThird hpFirstSecond hpFirstThird hpSecondThird
  rw [heFirst, heSecond, heThird, hpFirstSecond, hpFirstThird, hpSecondThird]
  rfl

/-- Simultaneous axis reversal negates all five semantic readings. -/
theorem threeOneOneReading_neg_axis
    (a b g k : ℝ) (value : Fin 3 → ℝ) (label : Fin 5) :
    threeOneOneReading a b g (-k) (fun index => -value index) label
      = -threeOneOneReading a b g k value label := by
  fin_cases label <;>
    simp [threeOneOneReading] <;> ring

theorem threeOneOneFullExcess_neg_axis
    (a b g k : ℝ) (value : Fin 3 → ℝ) (label : Fin 5) :
    threeOneOneFullExcess a b g (-k) (fun index => -value index) label
      = threeOneOneFullExcess a b g k value label := by
  rw [threeOneOneFullExcess, threeOneOneFullExcess,
    threeOneOneReading_neg_axis]
  ring

theorem threeOneOneFullPairing_neg_axis
    (a b g k : ℝ) (value : Fin 3 → ℝ) (left right : Fin 5) :
    threeOneOneFullPairing a b g (-k) (fun index => -value index) left right
      = threeOneOneFullPairing a b g k value left right := by
  rw [threeOneOneFullPairing, threeOneOneFullPairing,
    threeOneOneReading_neg_axis, threeOneOneReading_neg_axis]
  ring

theorem threeOneOneTripleDet_neg_axis
    (a b g k : ℝ) (value : Fin 3 → ℝ) (first second third : Fin 5) :
    threeOneOneTripleDet a b g (-k) (fun index => -value index)
        first second third
      = threeOneOneTripleDet a b g k value first second third := by
  rw [threeOneOneTripleDet, threeOneOneTripleDet,
    threeOneOneFullExcess_neg_axis, threeOneOneFullExcess_neg_axis,
    threeOneOneFullExcess_neg_axis, threeOneOneFullPairing_neg_axis,
    threeOneOneFullPairing_neg_axis, threeOneOneFullPairing_neg_axis]

/-- The semantic `(3,1,1)` jaw holds for either sign of the moment scale. -/
theorem threeOneOne_semantic_certificate_lt_one_all_k
    {a b g k : ℝ} (weight value : Fin 3 → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hweightPos : ∀ index, 0 < weight index)
    (hweightSum : ∑ index, weight index = 1)
    (hmean : ∑ index, weight index*value index = 2*a*k)
    (hdistinct : ∀ first second, first ≠ second → value first ≠ value second)
    (hdoubledRefusal : ∀ first second, first ≠ second →
      threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel first) (threeOneOneAlphaLabel second) 3 ≤ 0)
    (honeEachRefusal : ∀ index,
      threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel index) 3 4 ≤ 0) :
    3*k^2
        + 2*(∑ index, weight index*(value index-2*a*k)^2)/(2*a^2+1) < 1 := by
  by_cases hk : 0 ≤ k
  · exact threeOneOne_semantic_certificate_lt_one weight value ha hb hg hk
      hweightPos hweightSum hmean hdistinct hdoubledRefusal honeEachRefusal
  · have hkneg : k < 0 := lt_of_not_ge hk
    let negValue : Fin 3 → ℝ := fun index => -value index
    have hmeanNeg : ∑ index, weight index*negValue index = 2*a*(-k) := by
      calc
        _ = -(∑ index, weight index*value index) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro index _
          dsimp [negValue]
          ring
        _ = -(2*a*k) := by rw [hmean]
        _ = 2*a*(-k) := by ring
    have hdistinctNeg : ∀ first second, first ≠ second →
        negValue first ≠ negValue second := by
      intro first second hne heq
      apply hdistinct first second hne
      dsimp [negValue] at heq
      linarith
    have hdoubledNeg : ∀ first second, first ≠ second →
        threeOneOneTripleDet a b g (-k) negValue
          (threeOneOneAlphaLabel first) (threeOneOneAlphaLabel second) 3 ≤ 0 := by
      intro first second hne
      rw [threeOneOneTripleDet_neg_axis]
      exact hdoubledRefusal first second hne
    have honeEachNeg : ∀ index,
        threeOneOneTripleDet a b g (-k) negValue
          (threeOneOneAlphaLabel index) 3 4 ≤ 0 := by
      intro index
      rw [threeOneOneTripleDet_neg_axis]
      exact honeEachRefusal index
    have hcertificate := threeOneOne_semantic_certificate_lt_one
      weight negValue ha hb hg (by linarith : 0 ≤ -k)
      hweightPos hweightSum hmeanNeg hdistinctNeg hdoubledNeg honeEachNeg
    have hvariance :
        ∑ index, weight index*(negValue index-2*a*(-k))^2
          = ∑ index, weight index*(value index-2*a*k)^2 := by
      apply Finset.sum_congr rfl
      intro index _
      dsimp [negValue]
      ring
    rw [hvariance] at hcertificate
    simpa only [neg_sq] using hcertificate

end Gtz
