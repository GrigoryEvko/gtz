/-
# Transporting raw boundary determinants into the fixed selection chart

The canonical extraction orients each raw atom by a square-one sign.  Frame
polarization splits every full pairing into its oriented plane-shadow pairing
plus the product of oriented axis readings.  Therefore canonical shadow Gram
and reading data identify every full excess/pairing with
`SelectionStratumSemantic`, and `tripleGapDet` is unchanged by the signs.

The capstone theorem transports ANY raw triple to the corresponding
`selectionStratumTripleDet`.  The six refusal signs are then merely six
specializations.
-/
import Gtz.Wave.SelectionDefectMomentData
import Gtz.Wave.SelectionSixJawStrict

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-- Polarization of the orthonormal frame split. -/
theorem AxisFrame.dotProduct_split (frame : AxisFrame) (first second : Fin 3 → ℝ) :
    first ⬝ᵥ second
      = (first ⬝ᵥ frame.pOne)*(second ⬝ᵥ frame.pOne)
        + (first ⬝ᵥ frame.pTwo)*(second ⬝ᵥ frame.pTwo)
        + (first ⬝ᵥ frame.axis)*(second ⬝ᵥ frame.axis) := by
  have hresolve := orthonormalFrame_resolution frame.oneOne frame.twoTwo frame.axisAxis
    frame.oneTwo frame.oneAxis frame.twoAxis first
  conv_lhs => rw [hresolve]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm frame.pOne second, dotProduct_comm frame.pTwo second,
    dotProduct_comm frame.axis second]

/-- A triple gap determinant is invariant under independent square-one signs. -/
theorem tripleGapDet_smul_sq_one
    {first second third : Fin 3 → ℝ} {firstSign secondSign thirdSign : ℝ}
    (hfirst : firstSign^2 = 1) (hsecond : secondSign^2 = 1)
    (hthird : thirdSign^2 = 1) :
    tripleGapDet (firstSign • first) (secondSign • second) (thirdSign • third)
      = tripleGapDet first second third := by
  rw [tripleGapDet_eq_tripleDetForm, tripleGapDet_eq_tripleDetForm]
  simp only [leverageOf_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [tripleDetForm, tripleDetForm]
  ring_nf
  simp only [hfirst, hsecond, hthird]
  ring

/-- The five orientation signs: singleton, two beta members, two gamma members. -/
def selectionRawOrientationSign
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign : ℝ) :
    Fin 5 → ℝ :=
  ![1, betaClassSign, betaClassSign*betaMemberSign,
    gammaClassSign, gammaClassSign*gammaMemberSign]

noncomputable def selectionRawOrientedShadow
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign : ℝ)
    (label : Fin 5) : Fin 2 → ℝ :=
  selectionRawOrientationSign betaMemberSign gammaMemberSign
      betaClassSign gammaClassSign label
    • selectionRawShadow atom frame (relabel label)

noncomputable def selectionRawOrientedAtom
    (atom : Fin 5 → (Fin 3 → ℝ)) (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign : ℝ)
    (label : Fin 5) : Fin 3 → ℝ :=
  selectionRawOrientationSign betaMemberSign gammaMemberSign
      betaClassSign gammaClassSign label
    • atom (relabel label)

/-- Every one of the five assembled orientation signs still squares to one. -/
theorem selectionRawOrientationSign_sq
    {betaMemberSign gammaMemberSign betaClassSign gammaClassSign : ℝ}
    (hbetaMember : betaMemberSign^2 = 1)
    (hgammaMember : gammaMemberSign^2 = 1)
    (hbetaClass : betaClassSign^2 = 1)
    (hgammaClass : gammaClassSign^2 = 1)
    (label : Fin 5) :
    selectionRawOrientationSign betaMemberSign gammaMemberSign
      betaClassSign gammaClassSign label ^ 2 = 1 := by
  fin_cases label <;>
    simp [selectionRawOrientationSign, mul_pow, hbetaMember, hgammaMember,
      hbetaClass, hgammaClass]

/-- The full leverage excess of an oriented raw atom is the semantic chart
excess once its shadow norm and reading are identified. -/
theorem selectionRawOriented_fullExcess_eq
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign a b g k dl et r1 r3 : ℝ)
    (label : Fin 5)
    (hshadowGram : ∀ left right : Fin 5,
      selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign left
        ⬝ᵥ selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign right
      = selectionStratumPlaneGram a b g
          (selectionStratumClass left) (selectionStratumClass right))
    (hreading : ∀ index : Fin 5,
      selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign index
        * (atom (relabel index) ⬝ᵥ frame.axis)
      = selectionStratumReading a b g k dl et r1 r3 index) :
    leverageOf (selectionRawOrientedAtom atom relabel betaMemberSign gammaMemberSign
        betaClassSign gammaClassSign label) - 1
      = selectionStratumFullExcess a b g k dl et r1 r3 label := by
  rw [leverageOf_eq_dotProduct,
    frame.dotProduct_split
      (selectionRawOrientedAtom atom relabel betaMemberSign gammaMemberSign
        betaClassSign gammaClassSign label)
      (selectionRawOrientedAtom atom relabel betaMemberSign gammaMemberSign
        betaClassSign gammaClassSign label)]
  have hshadow := hshadowGram label label
  have hread := hreading label
  have hreadSq := congrArg (fun value : ℝ => value^2) hread
  have hplane :
      (selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign label
          * (atom (relabel label) ⬝ᵥ frame.pOne))^2
        + (selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign label
          * (atom (relabel label) ⬝ᵥ frame.pTwo))^2
      = selectionStratumPlaneGram a b g
          (selectionStratumClass label) (selectionStratumClass label) := by
    simpa [selectionRawOrientedShadow, selectionRawShadow, dotProduct,
      Fin.sum_univ_two, pow_two] using hshadow
  rw [selectionStratumFullExcess]
  dsimp [selectionRawOrientedAtom, selectionRawOrientedShadow,
    selectionRawShadow]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [hplane, hreadSq]

/-- The full pairing of two oriented raw atoms is the semantic chart pairing. -/
theorem selectionRawOriented_fullPairing_eq
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign a b g k dl et r1 r3 : ℝ)
    (left right : Fin 5)
    (hshadowGram : ∀ i j : Fin 5,
      selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign i
        ⬝ᵥ selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign j
      = selectionStratumPlaneGram a b g
          (selectionStratumClass i) (selectionStratumClass j))
    (hreading : ∀ index : Fin 5,
      selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign index
        * (atom (relabel index) ⬝ᵥ frame.axis)
      = selectionStratumReading a b g k dl et r1 r3 index) :
    selectionRawOrientedAtom atom relabel betaMemberSign gammaMemberSign
        betaClassSign gammaClassSign left
      ⬝ᵥ selectionRawOrientedAtom atom relabel betaMemberSign gammaMemberSign
        betaClassSign gammaClassSign right
      = selectionStratumFullPairing a b g k dl et r1 r3 left right := by
  rw [frame.dotProduct_split]
  have hshadow := hshadowGram left right
  have hleft := hreading left
  have hright := hreading right
  have haxis := congrArg₂ (· * ·) hleft hright
  have hplane :
      (selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign left
          * (atom (relabel left) ⬝ᵥ frame.pOne))
        * (selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign right
          * (atom (relabel right) ⬝ᵥ frame.pOne))
      + (selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign left
          * (atom (relabel left) ⬝ᵥ frame.pTwo))
        * (selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign right
          * (atom (relabel right) ⬝ᵥ frame.pTwo))
      = selectionStratumPlaneGram a b g
          (selectionStratumClass left) (selectionStratumClass right) := by
    simpa [selectionRawOrientedShadow, selectionRawShadow, dotProduct,
      Fin.sum_univ_two] using hshadow
  rw [selectionStratumFullPairing]
  dsimp [selectionRawOrientedAtom, selectionRawOrientedShadow,
    selectionRawShadow]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [hplane, haxis]

/-- **ANY RAW TRIPLE DETERMINANT IS THE CORRESPONDING SELECTION-CHART
DETERMINANT.** -/
theorem tripleGapDet_eq_selectionStratumTripleDet
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign a b g k dl et r1 r3 : ℝ)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (hbetaClassSq : betaClassSign^2 = 1)
    (hgammaClassSq : gammaClassSign^2 = 1)
    (hshadowGram : ∀ i j : Fin 5,
      selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign i
        ⬝ᵥ selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign j
      = selectionStratumPlaneGram a b g
          (selectionStratumClass i) (selectionStratumClass j))
    (hreading : ∀ index : Fin 5,
      selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign index
        * (atom (relabel index) ⬝ᵥ frame.axis)
      = selectionStratumReading a b g k dl et r1 r3 index)
    (first second third : Fin 5) :
    tripleGapDet (atom (relabel first)) (atom (relabel second)) (atom (relabel third))
      = selectionStratumTripleDet a b g k dl et r1 r3 first second third := by
  have hsignFirst := selectionRawOrientationSign_sq
    hbetaMemberSq hgammaMemberSq hbetaClassSq hgammaClassSq first
  have hsignSecond := selectionRawOrientationSign_sq
    hbetaMemberSq hgammaMemberSq hbetaClassSq hgammaClassSq second
  have hsignThird := selectionRawOrientationSign_sq
    hbetaMemberSq hgammaMemberSq hbetaClassSq hgammaClassSq third
  rw [← tripleGapDet_smul_sq_one hsignFirst hsignSecond hsignThird]
  rw [tripleGapDet_eq_tripleDetForm]
  have heFirst := selectionRawOriented_fullExcess_eq atom frame relabel
    betaMemberSign gammaMemberSign betaClassSign gammaClassSign
    a b g k dl et r1 r3 first hshadowGram hreading
  have heSecond := selectionRawOriented_fullExcess_eq atom frame relabel
    betaMemberSign gammaMemberSign betaClassSign gammaClassSign
    a b g k dl et r1 r3 second hshadowGram hreading
  have heThird := selectionRawOriented_fullExcess_eq atom frame relabel
    betaMemberSign gammaMemberSign betaClassSign gammaClassSign
    a b g k dl et r1 r3 third hshadowGram hreading
  have hpFirstSecond := selectionRawOriented_fullPairing_eq atom frame relabel
    betaMemberSign gammaMemberSign betaClassSign gammaClassSign
    a b g k dl et r1 r3 first second hshadowGram hreading
  have hpFirstThird := selectionRawOriented_fullPairing_eq atom frame relabel
    betaMemberSign gammaMemberSign betaClassSign gammaClassSign
    a b g k dl et r1 r3 first third hshadowGram hreading
  have hpSecondThird := selectionRawOriented_fullPairing_eq atom frame relabel
    betaMemberSign gammaMemberSign betaClassSign gammaClassSign
    a b g k dl et r1 r3 second third hshadowGram hreading
  simp only [selectionRawOrientedAtom]
    at heFirst heSecond heThird hpFirstSecond hpFirstThird hpSecondThird
  rw [heFirst, heSecond, heThird, hpFirstSecond, hpFirstThird, hpSecondThird]
  rfl

/-- **THE SIX RAW REFUSALS CLOSE THE STRICT SELECTION JAW.**

This is the design-facing determinant consumer.  Once the raw five atoms have
been put in the canonical shadow/readings gauge, the six actual nonpositive
gap determinants imply the strict six-jaw certificate.  No scalar refusal
hypothesis remains to be supplied separately. -/
theorem selectionRaw_sixJaw_certificate_lt_one
    (atom : Fin 5 → (Fin 3 → ℝ)) (frame : AxisFrame)
    (relabel : Equiv.Perm (Fin 5))
    (betaMemberSign gammaMemberSign betaClassSign gammaClassSign : ℝ)
    {a b g k dl et r1 r3 : ℝ}
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (hbetaClassSq : betaClassSign^2 = 1)
    (hgammaClassSq : gammaClassSign^2 = 1)
    (hshadowGram : ∀ i j : Fin 5,
      selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign i
        ⬝ᵥ selectionRawOrientedShadow atom frame relabel betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign j
      = selectionStratumPlaneGram a b g
          (selectionStratumClass i) (selectionStratumClass j))
    (hreading : ∀ index : Fin 5,
      selectionRawOrientationSign betaMemberSign gammaMemberSign
          betaClassSign gammaClassSign index
        * (atom (relabel index) ⬝ᵥ frame.axis)
      = selectionStratumReading a b g k dl et r1 r3 index)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hdl : dl ≠ 0) (het : et ≠ 0)
    (hr1zero : 0 < r1) (hr1one : r1 < 1)
    (hr3zero : 0 < r3) (hr3one : r3 < 1)
    (hexcess : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hbeta : tripleGapDet (atom (relabel 0)) (atom (relabel 1))
      (atom (relabel 2)) ≤ 0)
    (hgamma : tripleGapDet (atom (relabel 0)) (atom (relabel 3))
      (atom (relabel 4)) ≤ 0)
    (h11 : tripleGapDet (atom (relabel 0)) (atom (relabel 1))
      (atom (relabel 3)) ≤ 0)
    (h12 : tripleGapDet (atom (relabel 0)) (atom (relabel 1))
      (atom (relabel 4)) ≤ 0)
    (h21 : tripleGapDet (atom (relabel 0)) (atom (relabel 2))
      (atom (relabel 3)) ≤ 0)
    (h22 : tripleGapDet (atom (relabel 0)) (atom (relabel 2))
      (atom (relabel 4)) ≤ 0) :
    3*k^2 + 2*((r1*(1-r1)*dl^2)/(2*b^2+1))
        + 2*((r3*(1-r3)*et^2)/(2*g^2+1)) < 1 := by
  have htransport := tripleGapDet_eq_selectionStratumTripleDet atom frame relabel
    betaMemberSign gammaMemberSign betaClassSign gammaClassSign
    a b g k dl et r1 r3 hbetaMemberSq hgammaMemberSq hbetaClassSq hgammaClassSq
    hshadowGram hreading
  have hbetaChart : selectionStratumTripleDet a b g k dl et r1 r3 0 1 2 ≤ 0 := by
    rw [← htransport 0 1 2]
    exact hbeta
  have hgammaChart : selectionStratumTripleDet a b g k dl et r1 r3 0 3 4 ≤ 0 := by
    rw [← htransport 0 3 4]
    exact hgamma
  have h11Chart : selectionStratumTripleDet a b g k dl et r1 r3 0 1 3 ≤ 0 := by
    rw [← htransport 0 1 3]
    exact h11
  have h12Chart : selectionStratumTripleDet a b g k dl et r1 r3 0 1 4 ≤ 0 := by
    rw [← htransport 0 1 4]
    exact h12
  have h21Chart : selectionStratumTripleDet a b g k dl et r1 r3 0 2 3 ≤ 0 := by
    rw [← htransport 0 2 3]
    exact h21
  have h22Chart : selectionStratumTripleDet a b g k dl et r1 r3 0 2 4 ≤ 0 := by
    rw [← htransport 0 2 4]
    exact h22
  exact selectionStratum_sixJaw_certificate_lt_one ha hb hg hk hdl het
    hr1zero hr1one hr3zero hr3one hexcess
    hbetaChart hgammaChart h11Chart h12Chart h21Chart h22Chart

end Gtz
