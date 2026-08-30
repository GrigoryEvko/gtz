/-
# Semantic class readings and null rows for the primitive five-three tie

The hat formulas already contain the six inverse-total-gap pairings, multiplied
by two positive co-roots.  Cancelling those roots recovers the raw canonical
coPairings.  Square-one member signs then extend the three representative
rows to all five labels.
-/
import Gtz.Wave.FiveThreeClassNullRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- Cancel the positive co-root product from a cleared hat entry. -/
theorem scale_mul_coPairing_of_scale_mul_totalGapHat_eq
    {size rank : ℕ} (design : WeightedDesign size rank) (hm : 2 ≤ size)
    (left right : Fin size) (scale rhs : ℝ)
    (hhat : scale * totalGapHat design left right
      = coRoot design left * coRoot design right * rhs) :
    scale * coPairing design left right = rhs := by
  have hleft : coRoot design left ≠ 0 :=
    ne_of_gt (coRoot_pos design hm left)
  have hright : coRoot design right ≠ 0 :=
    ne_of_gt (coRoot_pos design hm right)
  have hhat' : scale * (coRoot design left * coRoot design right
        * coPairing design left right)
      = coRoot design left * coRoot design right * rhs := by
    simpa only [totalGapHat_apply, coPairing] using hhat
  apply mul_left_cancel₀ (mul_ne_zero hleft hright)
  calc
    (coRoot design left * coRoot design right)
          * (scale * coPairing design left right)
        = scale * (coRoot design left * coRoot design right
            * coPairing design left right) := by ring
    _ = coRoot design left * coRoot design right * rhs := hhat'

/-- **THE SIX RAW CANONICAL CO-READINGS OF THE ACTUAL SHARP DESIGN.** -/
theorem coPairing_classRepresentative_readings
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4})
    (a b g signBeta signGamma : ℝ)
    (ha2 : a^2 = selectionAlphaClassExcess design relabel)
    (hb2 : b^2 = selectionBetaClassExcess design relabel)
    (hg2 : g^2 = selectionGammaClassExcess design relabel)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hAB : signBeta * selectionAlphaBetaPairing design relabel = a*b)
    (hAG : signGamma * selectionAlphaGammaPairing design relabel = a*g)
    (hBG : signBeta*signGamma*selectionBetaGammaPairing design relabel = -(b*g)) :
    let alpha := relabel 0
    let beta := relabel 1
    let gamma := relabel 3
    let scale := selectionClassReadingScale a b g
    scale * coPairing design alpha alpha = selectionClassReadingAA a b g
      ∧ scale * coPairing design alpha beta
        = signBeta * selectionClassReadingAB a b g
      ∧ scale * coPairing design alpha gamma
        = signGamma * selectionClassReadingAG a b g
      ∧ scale * coPairing design beta beta = selectionClassReadingBB a b g
      ∧ scale * coPairing design beta gamma
        = signBeta*signGamma*selectionClassReadingBG a b g
      ∧ scale * coPairing design gamma gamma = selectionClassReadingBB a b g := by
  dsimp only
  obtain ⟨haa, hab, hag, hbb, hbg, hgg⟩ :=
    totalGapHat_classRepresentative_readings design htie relabel hbeta hgamma
      a b g signBeta signGamma ha2 hb2 hg2 hsBeta hsGamma hAB hAG hBG
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply scale_mul_coPairing_of_scale_mul_totalGapHat_eq
      design (by norm_num) (relabel 0) (relabel 0)
    simpa [selectionClassReadingScale, selectionClassReadingAA] using haa
  · apply scale_mul_coPairing_of_scale_mul_totalGapHat_eq
      design (by norm_num) (relabel 0) (relabel 1)
    calc
      selectionClassReadingScale a b g
            * totalGapHat design (relabel 0) (relabel 1)
          = coRoot design (relabel 0) * coRoot design (relabel 1)
              * (a*(signBeta*b)*(4*g^2+1)) := by
                simpa [selectionClassReadingScale] using hab
      _ = coRoot design (relabel 0) * coRoot design (relabel 1)
          * (signBeta * selectionClassReadingAB a b g) := by
            simp only [selectionClassReadingAB]
            ring
  · apply scale_mul_coPairing_of_scale_mul_totalGapHat_eq
      design (by norm_num) (relabel 0) (relabel 3)
    calc
      selectionClassReadingScale a b g
            * totalGapHat design (relabel 0) (relabel 3)
          = coRoot design (relabel 0) * coRoot design (relabel 3)
              * (a*(signGamma*g)*(4*b^2+1)) := by
                simpa [selectionClassReadingScale] using hag
      _ = coRoot design (relabel 0) * coRoot design (relabel 3)
          * (signGamma * selectionClassReadingAG a b g) := by
            simp only [selectionClassReadingAG]
            ring
  · apply scale_mul_coPairing_of_scale_mul_totalGapHat_eq
      design (by norm_num) (relabel 1) (relabel 1)
    simpa [selectionClassReadingScale, selectionClassReadingBB] using hbb
  · apply scale_mul_coPairing_of_scale_mul_totalGapHat_eq
      design (by norm_num) (relabel 1) (relabel 3)
    calc
      selectionClassReadingScale a b g
            * totalGapHat design (relabel 1) (relabel 3)
          = coRoot design (relabel 1) * coRoot design (relabel 3)
              * (-(2*a^2*(signBeta*b)*(signGamma*g))) := by
                simpa [selectionClassReadingScale] using hbg
      _ = coRoot design (relabel 1) * coRoot design (relabel 3)
          * (signBeta*signGamma*selectionClassReadingBG a b g) := by
            simp only [selectionClassReadingBG]
            ring
  · apply scale_mul_coPairing_of_scale_mul_totalGapHat_eq
      design (by norm_num) (relabel 3) (relabel 3)
    simpa [selectionClassReadingScale, selectionClassReadingBB] using hgg

/-- The representative slot of each label in the `(0)(12)(34)` pattern. -/
def selectionClassRepresentativeSlot : Fin 5 → Fin 5 := ![0, 1, 1, 3, 3]

/-- The within-class member sign: representatives carry sign one. -/
def selectionClassMemberFactor (betaMemberSign gammaMemberSign : ℝ) : Fin 5 → ℝ :=
  ![1, 1, betaMemberSign, 1, gammaMemberSign]

/-- The global orientation sign of each canonical class. -/
def selectionClassGlobalFactor (signBeta signGamma : ℝ) : Fin 5 → ℝ :=
  ![1, signBeta, signBeta, signGamma, signGamma]

/-- The full sign carrying an actual label to the canonical class gauge. -/
def selectionClassOrientationFactor
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ) : Fin 5 → ℝ :=
  fun label => selectionClassMemberFactor betaMemberSign gammaMemberSign label
    * selectionClassGlobalFactor signBeta signGamma label

/-- The six cleared readings as one symmetric class Gram. -/
noncomputable def selectionClassClearedReadingGram (a b g : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![selectionClassReadingAA a b g, selectionClassReadingAB a b g,
      selectionClassReadingAG a b g],
    ![selectionClassReadingAB a b g, selectionClassReadingBB a b g,
      selectionClassReadingBG a b g],
    ![selectionClassReadingAG a b g, selectionClassReadingBG a b g,
      selectionClassReadingBB a b g]]

/-- Scaling the two atoms scales their coPairing by the product. -/
theorem coPairing_eq_mul_of_atoms_eq_smul
    {size rank : ℕ} (design : WeightedDesign size rank)
    (first second firstRep secondRep : Fin size)
    (firstScale secondScale : ℝ)
    (hfirst : design.atom first = firstScale • design.atom firstRep)
    (hsecond : design.atom second = secondScale • design.atom secondRep) :
    coPairing design first second
      = firstScale*secondScale*coPairing design firstRep secondRep := by
  rw [coPairing, hfirst, hsecond, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
  simp only [coPairing]
  ring

/-- **THE FULL FIVE-LABEL CLEARED CO-READING TABLE.** -/
theorem coPairing_allClass_readings
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4})
    (a b g signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (ha2 : a^2 = selectionAlphaClassExcess design relabel)
    (hb2 : b^2 = selectionBetaClassExcess design relabel)
    (hg2 : g^2 = selectionGammaClassExcess design relabel)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hAB : signBeta * selectionAlphaBetaPairing design relabel = a*b)
    (hAG : signGamma * selectionAlphaGammaPairing design relabel = a*g)
    (hBG : signBeta*signGamma*selectionBetaGammaPairing design relabel = -(b*g))
    (hbetaMember : design.atom (relabel 2)
      = betaMemberSign • design.atom (relabel 1))
    (hgammaMember : design.atom (relabel 4)
      = gammaMemberSign • design.atom (relabel 3)) :
    ∀ first second : Fin 5,
      selectionClassReadingScale a b g
          * coPairing design (relabel first) (relabel second)
        = selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign first
          * selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign second
          * selectionClassClearedReadingGram a b g
              (selectionStratumClass first) (selectionStratumClass second) := by
  obtain ⟨haa, hab, hag, hbb, hbg, hgg⟩ :=
    coPairing_classRepresentative_readings design htie relabel hbeta hgamma
      a b g signBeta signGamma ha2 hb2 hg2 hsBeta hsGamma hAB hAG hBG
  have hrepresentative : ∀ label : Fin 5,
      design.atom (relabel label)
        = selectionClassMemberFactor betaMemberSign gammaMemberSign label
          • design.atom (relabel (selectionClassRepresentativeSlot label)) := by
    intro label
    fin_cases label <;>
      simp [selectionClassMemberFactor, selectionClassRepresentativeSlot,
        hbetaMember, hgammaMember]
  have hba : selectionClassReadingScale a b g
        * coPairing design (relabel 1) (relabel 0)
      = signBeta * selectionClassReadingAB a b g := by
    rw [coPairing_comm]
    exact hab
  have hga : selectionClassReadingScale a b g
        * coPairing design (relabel 3) (relabel 0)
      = signGamma * selectionClassReadingAG a b g := by
    rw [coPairing_comm]
    exact hag
  have hgb : selectionClassReadingScale a b g
        * coPairing design (relabel 3) (relabel 1)
      = signBeta*signGamma*selectionClassReadingBG a b g := by
    rw [coPairing_comm]
    exact hbg
  have hsBetaMul : signBeta*signBeta = 1 := by
    simpa only [pow_two] using hsBeta
  have hsGammaMul : signGamma*signGamma = 1 := by
    simpa only [pow_two] using hsGamma
  have hgbFlip : selectionClassReadingScale a b g
        * coPairing design (relabel 3) (relabel 1)
      = signGamma*signBeta*selectionClassReadingBG a b g := by
    calc
      _ = signBeta*signGamma*selectionClassReadingBG a b g := hgb
      _ = _ := by ring
  have hrepresentativeReading : ∀ first second : Fin 5,
      selectionClassReadingScale a b g
          * coPairing design
              (relabel (selectionClassRepresentativeSlot first))
              (relabel (selectionClassRepresentativeSlot second))
        = selectionClassGlobalFactor signBeta signGamma first
          * selectionClassGlobalFactor signBeta signGamma second
          * selectionClassClearedReadingGram a b g
              (selectionStratumClass first) (selectionStratumClass second) := by
    intro first second
    fin_cases first <;> fin_cases second <;>
      simp [selectionClassGlobalFactor, selectionClassRepresentativeSlot,
        selectionClassClearedReadingGram, selectionStratumClass,
        hsBetaMul, hsGammaMul] <;> assumption
  intro first second
  rw [coPairing_eq_mul_of_atoms_eq_smul design
    (relabel first) (relabel second)
    (relabel (selectionClassRepresentativeSlot first))
    (relabel (selectionClassRepresentativeSlot second))
    (selectionClassMemberFactor betaMemberSign gammaMemberSign first)
    (selectionClassMemberFactor betaMemberSign gammaMemberSign second)
    (hrepresentative first) (hrepresentative second)]
  calc
    selectionClassReadingScale a b g
          * (selectionClassMemberFactor betaMemberSign gammaMemberSign first
            * selectionClassMemberFactor betaMemberSign gammaMemberSign second
            * coPairing design
                (relabel (selectionClassRepresentativeSlot first))
                (relabel (selectionClassRepresentativeSlot second)))
        = selectionClassMemberFactor betaMemberSign gammaMemberSign first
            * selectionClassMemberFactor betaMemberSign gammaMemberSign second
            * (selectionClassReadingScale a b g
              * coPairing design
                  (relabel (selectionClassRepresentativeSlot first))
                  (relabel (selectionClassRepresentativeSlot second))) := by ring
    _ = selectionClassMemberFactor betaMemberSign gammaMemberSign first
          * selectionClassMemberFactor betaMemberSign gammaMemberSign second
          * (selectionClassGlobalFactor signBeta signGamma first
            * selectionClassGlobalFactor signBeta signGamma second
            * selectionClassClearedReadingGram a b g
                (selectionStratumClass first) (selectionStratumClass second)) := by
          rw [hrepresentativeReading first second]
    _ = selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign first
          * selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign second
          * selectionClassClearedReadingGram a b g
              (selectionStratumClass first) (selectionStratumClass second) := by
          simp only [selectionClassOrientationFactor]
          ring

/-- Every classified `(1,2,2)` rank-two tie admits the full signed class
co-reading table, including the two member signs. -/
theorem exists_coPairing_allClass_readings
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass design (relabel 0) = {relabel 0})
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    ∃ a b g signBeta signGamma betaMemberSign gammaMemberSign : ℝ,
      0 < a ∧ 0 < b ∧ 0 < g
        ∧ a^2 = selectionAlphaClassExcess design relabel
        ∧ b^2 = selectionBetaClassExcess design relabel
        ∧ g^2 = selectionGammaClassExcess design relabel
        ∧ a^2+b^2+g^2+1 = 4*a^2*b^2*g^2
        ∧ signBeta^2 = 1 ∧ signGamma^2 = 1
        ∧ betaMemberSign^2 = 1 ∧ gammaMemberSign^2 = 1
        ∧ ∀ first second : Fin 5,
          selectionClassReadingScale a b g
              * coPairing design (relabel first) (relabel second)
            = selectionClassOrientationFactor signBeta signGamma
                  betaMemberSign gammaMemberSign first
              * selectionClassOrientationFactor signBeta signGamma
                  betaMemberSign gammaMemberSign second
              * selectionClassClearedReadingGram a b g
                  (selectionStratumClass first) (selectionStratumClass second) := by
  obtain ⟨a, b, g, signBeta, signGamma, ha, hb, hg, ha2, hb2, hg2,
      hchart, hsBeta, hsGamma, hAB, hAG, hBG⟩ :=
    exists_selectionCanonicalClass_orientation
      design htie relabel halpha hbeta hgamma
  obtain ⟨betaMemberSign, gammaMemberSign, hbetaMemberSq, hgammaMemberSq,
      hbetaMember, hgammaMember⟩ :=
    exists_selectionPairClass_memberSigns design htie relabel hbeta hgamma
  refine ⟨a, b, g, signBeta, signGamma, betaMemberSign, gammaMemberSign,
    ha, hb, hg, ha2, hb2, hg2, hchart, hsBeta, hsGamma,
    hbetaMemberSq, hgammaMemberSq, ?_⟩
  exact coPairing_allClass_readings design htie relabel hbeta hgamma
    a b g signBeta signGamma betaMemberSign gammaMemberSign
    ha2 hb2 hg2 hsBeta hsGamma hAB hAG hBG hbetaMember hgammaMember

/-- The canonical cleared reading gap on all five labels.  Unlike the class
Gram, its identity term distinguishes the two labels inside a doubleton
class. -/
noncomputable def selectionClassClearedLabelGap (a b g : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun first second => selectionClassReadingScale a b g
      * (1 : Matrix (Fin 5) (Fin 5) ℝ) first second
    - selectionClassClearedReadingGram a b g
        (selectionStratumClass first) (selectionStratumClass second)

/-- Every full orientation factor is square one. -/
theorem selectionClassOrientationFactor_sq
    {signBeta signGamma betaMemberSign gammaMemberSign : ℝ}
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMember : betaMemberSign^2 = 1)
    (hgammaMember : gammaMemberSign^2 = 1) (label : Fin 5) :
    selectionClassOrientationFactor signBeta signGamma
        betaMemberSign gammaMemberSign label ^ 2 = 1 := by
  fin_cases label <;>
    simp [selectionClassOrientationFactor, selectionClassMemberFactor,
      selectionClassGlobalFactor, mul_pow, hsBeta, hsGamma,
      hbetaMember, hgammaMember]

/-- **THE ACTUAL CLEARED GAP IS A SIGN CONJUGATE OF THE LABEL GAP.** -/
theorem scale_mul_coPairingGap_eq_orientation_mul_labelGap
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (a b g signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (htable : ∀ first second : Fin 5,
      selectionClassReadingScale a b g
          * coPairing design (relabel first) (relabel second)
        = selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign first
          * selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign second
          * selectionClassClearedReadingGram a b g
              (selectionStratumClass first) (selectionStratumClass second))
    (first second : Fin 5) :
    selectionClassReadingScale a b g
        * coPairingGap design (relabel first) (relabel second)
      = selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign first
        * selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign second
        * selectionClassClearedLabelGap a b g first second := by
  have hfirstSq := selectionClassOrientationFactor_sq
    hsBeta hsGamma hbetaMemberSq hgammaMemberSq first
  have hfirstMul : selectionClassOrientationFactor signBeta signGamma
        betaMemberSign gammaMemberSign first
      * selectionClassOrientationFactor signBeta signGamma
        betaMemberSign gammaMemberSign first = 1 := by
    simpa only [pow_two] using hfirstSq
  rcases eq_or_ne first second with rfl | hne
  · simp only [coPairingGap, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.of_apply, selectionClassClearedLabelGap]
    calc
      selectionClassReadingScale a b g
            * (1 - coPairing design (relabel first) (relabel first))
          = selectionClassReadingScale a b g
            - selectionClassReadingScale a b g
              * coPairing design (relabel first) (relabel first) := by ring
      _ = selectionClassReadingScale a b g
          - selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign first
            * selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign first
            * selectionClassClearedReadingGram a b g
                (selectionStratumClass first) (selectionStratumClass first) := by
          rw [htable first first]
      _ = selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign first
            * selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign first
            * (selectionClassReadingScale a b g * 1
              - selectionClassClearedReadingGram a b g
                  (selectionStratumClass first) (selectionStratumClass first)) := by
          rw [hfirstMul]
          ring
  · have hrelabelNe : relabel first ≠ relabel second := relabel.injective.ne hne
    simp only [coPairingGap, Matrix.sub_apply, Matrix.one_apply_ne hrelabelNe,
      Matrix.of_apply, selectionClassClearedLabelGap,
      Matrix.one_apply_ne hne, zero_sub]
    linear_combination -(htable first second)

/-- **SIGNING THE VECTOR CONJUGATES THE TWO CLEARED GAP ACTIONS.** -/
theorem scale_mul_coPairingGap_orientedVector
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (a b g signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (htable : ∀ first second : Fin 5,
      selectionClassReadingScale a b g
          * coPairing design (relabel first) (relabel second)
        = selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign first
          * selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign second
          * selectionClassClearedReadingGram a b g
              (selectionStratumClass first) (selectionStratumClass second))
    (vector : Fin 5 → ℝ) (first : Fin 5) :
    selectionClassReadingScale a b g
        * ∑ second : Fin 5, coPairingGap design (relabel first) (relabel second)
          * (selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign second * vector second)
      = selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign first
          * (selectionClassClearedLabelGap a b g *ᵥ vector) first := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun second _ => ?_
  have hentry := scale_mul_coPairingGap_eq_orientation_mul_labelGap
    design relabel a b g signBeta signGamma betaMemberSign gammaMemberSign
    hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable first second
  have hsecondSq := selectionClassOrientationFactor_sq
    hsBeta hsGamma hbetaMemberSq hgammaMemberSq second
  have hsecondMul : selectionClassOrientationFactor signBeta signGamma
        betaMemberSign gammaMemberSign second
      * selectionClassOrientationFactor signBeta signGamma
        betaMemberSign gammaMemberSign second = 1 := by
    simpa only [pow_two] using hsecondSq
  calc
    selectionClassReadingScale a b g
          * (coPairingGap design (relabel first) (relabel second)
            * (selectionClassOrientationFactor signBeta signGamma
                betaMemberSign gammaMemberSign second * vector second))
        = (selectionClassReadingScale a b g
            * coPairingGap design (relabel first) (relabel second))
          * (selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign second * vector second) := by ring
    _ = (selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign first
          * selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign second
          * selectionClassClearedLabelGap a b g first second)
          * (selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign second * vector second) := by rw [hentry]
    _ = selectionClassOrientationFactor signBeta signGamma
          betaMemberSign gammaMemberSign first
        * (selectionClassClearedLabelGap a b g first second * vector second) := by
          calc
            (selectionClassOrientationFactor signBeta signGamma
                betaMemberSign gammaMemberSign first
              * selectionClassOrientationFactor signBeta signGamma
                betaMemberSign gammaMemberSign second
              * selectionClassClearedLabelGap a b g first second)
                * (selectionClassOrientationFactor signBeta signGamma
                    betaMemberSign gammaMemberSign second * vector second)
              = selectionClassOrientationFactor signBeta signGamma
                  betaMemberSign gammaMemberSign first
                * (selectionClassOrientationFactor signBeta signGamma
                    betaMemberSign gammaMemberSign second
                  * selectionClassOrientationFactor signBeta signGamma
                    betaMemberSign gammaMemberSign second)
                * (selectionClassClearedLabelGap a b g first second
                  * vector second) := by ring
            _ = _ := by rw [hsecondMul, mul_one]

/-- The common reading scale is strictly positive on the classified open
class surface. -/
theorem selectionClassReadingScale_pos
    {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hchart : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2) :
    0 < selectionClassReadingScale a b g := by
  have hscale : selectionClassReadingScale a b g
      = 3*a^2+4*b^2+4*g^2+4 := by
    dsimp only [selectionClassReadingScale]
    nlinarith
  rw [hscale]
  positivity

noncomputable def selectionNull013 (a b g : ℝ) : Fin 5 → ℝ :=
  ![2*a*b*g, g, 0, b, 0]

noncomputable def selectionNull014 (a b g : ℝ) : Fin 5 → ℝ :=
  ![2*a*b*g, g, 0, 0, b]

noncomputable def selectionNull023 (a b g : ℝ) : Fin 5 → ℝ :=
  ![2*a*b*g, 0, g, b, 0]

noncomputable def selectionNull024 (a b g : ℝ) : Fin 5 → ℝ :=
  ![2*a*b*g, 0, g, 0, b]

noncomputable def selectionNull123 (_a b g : ℝ) : Fin 5 → ℝ :=
  ![0, -(2*b*g), -(2*b*g), 1, 0]

noncomputable def selectionNull124 (_a b g : ℝ) : Fin 5 → ℝ :=
  ![0, -(2*b*g), -(2*b*g), 0, 1]

noncomputable def selectionNull134 (_a b g : ℝ) : Fin 5 → ℝ :=
  ![0, 1, 0, -(2*b*g), -(2*b*g)]

noncomputable def selectionNull234 (_a b g : ℝ) : Fin 5 → ℝ :=
  ![0, 0, 1, -(2*b*g), -(2*b*g)]

/-- The canonical `013` row is locally killed on its selected triple. -/
theorem selectionClassClearedLabelGap_localKernel_013 (a b g : ℝ) :
    ∀ label ∈ ({0, 1, 3} : Finset (Fin 5)),
      (selectionClassClearedLabelGap a b g *ᵥ selectionNull013 a b g) label = 0 := by
  intro label hlabel
  fin_cases label <;>
    simp [selectionClassClearedLabelGap, selectionClassClearedReadingGram,
      selectionStratumClass, selectionNull013, selectionClassReadingScale,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five] at hlabel ⊢ <;> ring

theorem selectionClassClearedLabelGap_localKernel_014 (a b g : ℝ) :
    ∀ label ∈ ({0, 1, 4} : Finset (Fin 5)),
      (selectionClassClearedLabelGap a b g *ᵥ selectionNull014 a b g) label = 0 := by
  intro label hlabel
  fin_cases label <;>
    simp [selectionClassClearedLabelGap, selectionClassClearedReadingGram,
      selectionStratumClass, selectionNull014, selectionClassReadingScale,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five] at hlabel ⊢ <;> ring

theorem selectionClassClearedLabelGap_localKernel_023 (a b g : ℝ) :
    ∀ label ∈ ({0, 2, 3} : Finset (Fin 5)),
      (selectionClassClearedLabelGap a b g *ᵥ selectionNull023 a b g) label = 0 := by
  intro label hlabel
  fin_cases label <;>
    simp [selectionClassClearedLabelGap, selectionClassClearedReadingGram,
      selectionStratumClass, selectionNull023, selectionClassReadingScale,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five] at hlabel ⊢ <;> ring

theorem selectionClassClearedLabelGap_localKernel_024 (a b g : ℝ) :
    ∀ label ∈ ({0, 2, 4} : Finset (Fin 5)),
      (selectionClassClearedLabelGap a b g *ᵥ selectionNull024 a b g) label = 0 := by
  intro label hlabel
  fin_cases label <;>
    simp [selectionClassClearedLabelGap, selectionClassClearedReadingGram,
      selectionStratumClass, selectionNull024, selectionClassReadingScale,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five] at hlabel ⊢ <;> ring

theorem selectionClassClearedLabelGap_localKernel_123 (a b g : ℝ) :
    ∀ label ∈ ({1, 2, 3} : Finset (Fin 5)),
      (selectionClassClearedLabelGap a b g *ᵥ selectionNull123 a b g) label = 0 := by
  intro label hlabel
  fin_cases label <;>
    simp [selectionClassClearedLabelGap, selectionClassClearedReadingGram,
      selectionStratumClass, selectionNull123, selectionClassReadingScale,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five] at hlabel ⊢ <;> ring

theorem selectionClassClearedLabelGap_localKernel_124 (a b g : ℝ) :
    ∀ label ∈ ({1, 2, 4} : Finset (Fin 5)),
      (selectionClassClearedLabelGap a b g *ᵥ selectionNull124 a b g) label = 0 := by
  intro label hlabel
  fin_cases label <;>
    simp [selectionClassClearedLabelGap, selectionClassClearedReadingGram,
      selectionStratumClass, selectionNull124, selectionClassReadingScale,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five] at hlabel ⊢ <;> ring

theorem selectionClassClearedLabelGap_localKernel_134 (a b g : ℝ) :
    ∀ label ∈ ({1, 3, 4} : Finset (Fin 5)),
      (selectionClassClearedLabelGap a b g *ᵥ selectionNull134 a b g) label = 0 := by
  intro label hlabel
  fin_cases label <;>
    simp [selectionClassClearedLabelGap, selectionClassClearedReadingGram,
      selectionStratumClass, selectionNull134, selectionClassReadingScale,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five] at hlabel ⊢ <;> ring

theorem selectionClassClearedLabelGap_localKernel_234 (a b g : ℝ) :
    ∀ label ∈ ({2, 3, 4} : Finset (Fin 5)),
      (selectionClassClearedLabelGap a b g *ᵥ selectionNull234 a b g) label = 0 := by
  intro label hlabel
  fin_cases label <;>
    simp [selectionClassClearedLabelGap, selectionClassClearedReadingGram,
      selectionStratumClass, selectionNull234, selectionClassReadingScale,
      selectionClassReadingAA, selectionClassReadingAB,
      selectionClassReadingAG, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.one_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five] at hlabel ⊢ <;> ring

/-- Pull a signed canonical vector to the actual label order. -/
noncomputable def selectionRelabeledOrientedVector
    (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (vector : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun label => selectionClassOrientationFactor signBeta signGamma
      betaMemberSign gammaMemberSign (relabel.symm label)
    * vector (relabel.symm label)

/-- Reindexing the actual co-reading action gives the canonical signed sum. -/
theorem coPairingGap_mulVec_selectionRelabeledOrientedVector
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (vector : Fin 5 → ℝ) (first : Fin 5) :
    (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
      signBeta signGamma betaMemberSign gammaMemberSign vector) (relabel first)
      = ∑ second : Fin 5, coPairingGap design (relabel first) (relabel second)
          * (selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign second * vector second) := by
  simp only [Matrix.mulVec, dotProduct, selectionRelabeledOrientedVector]
  rw [← Equiv.sum_comp relabel]
  simp

/-- **A CANONICAL LOCAL NULL ROW BECOMES AN ACTUAL SHARP LOCAL NULL ROW.** -/
theorem coPairingGap_relabeledOriented_localKernel
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (a b g signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hchart : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (htable : ∀ first second : Fin 5,
      selectionClassReadingScale a b g
          * coPairing design (relabel first) (relabel second)
        = selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign first
          * selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign second
          * selectionClassClearedReadingGram a b g
              (selectionStratumClass first) (selectionStratumClass second))
    (selected : Finset (Fin 5)) (vector : Fin 5 → ℝ)
    (hcanonical : ∀ label ∈ selected,
      (selectionClassClearedLabelGap a b g *ᵥ vector) label = 0) :
    ∀ label ∈ selected,
      (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign vector)
          (relabel label) = 0 := by
  intro label hlabel
  have hscaled := scale_mul_coPairingGap_orientedVector
    design relabel a b g signBeta signGamma betaMemberSign gammaMemberSign
    hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable vector label
  rw [hcanonical label hlabel, mul_zero] at hscaled
  have hscaleNe : selectionClassReadingScale a b g ≠ 0 :=
    (selectionClassReadingScale_pos ha hb hg hchart).ne'
  have hsum : ∑ second : Fin 5,
      coPairingGap design (relabel label) (relabel second)
        * (selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign second * vector second) = 0 :=
    (mul_eq_zero.mp hscaled).resolve_left hscaleNe
  rw [coPairingGap_mulVec_selectionRelabeledOrientedVector]
  exact hsum

/-- **ALL EIGHT ACTUAL SHARP LOCAL NULL ROWS.** -/
theorem coPairingGap_eight_relabeledOriented_localKernels
    (design : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (a b g signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hchart : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (htable : ∀ first second : Fin 5,
      selectionClassReadingScale a b g
          * coPairing design (relabel first) (relabel second)
        = selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign first
          * selectionClassOrientationFactor signBeta signGamma
              betaMemberSign gammaMemberSign second
          * selectionClassClearedReadingGram a b g
              (selectionStratumClass first) (selectionStratumClass second)) :
    (∀ label ∈ ({0, 1, 3} : Finset (Fin 5)),
      (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign
          (selectionNull013 a b g)) (relabel label) = 0)
    ∧ (∀ label ∈ ({0, 1, 4} : Finset (Fin 5)),
      (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign
          (selectionNull014 a b g)) (relabel label) = 0)
    ∧ (∀ label ∈ ({0, 2, 3} : Finset (Fin 5)),
      (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign
          (selectionNull023 a b g)) (relabel label) = 0)
    ∧ (∀ label ∈ ({0, 2, 4} : Finset (Fin 5)),
      (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign
          (selectionNull024 a b g)) (relabel label) = 0)
    ∧ (∀ label ∈ ({1, 2, 3} : Finset (Fin 5)),
      (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign
          (selectionNull123 a b g)) (relabel label) = 0)
    ∧ (∀ label ∈ ({1, 2, 4} : Finset (Fin 5)),
      (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign
          (selectionNull124 a b g)) (relabel label) = 0)
    ∧ (∀ label ∈ ({1, 3, 4} : Finset (Fin 5)),
      (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign
          (selectionNull134 a b g)) (relabel label) = 0)
    ∧ (∀ label ∈ ({2, 3, 4} : Finset (Fin 5)),
      (coPairingGap design *ᵥ selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign
          (selectionNull234 a b g)) (relabel label) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact coPairingGap_relabeledOriented_localKernel design relabel
      a b g signBeta signGamma betaMemberSign gammaMemberSign
      ha hb hg hchart hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable
      {0, 1, 3} (selectionNull013 a b g)
      (selectionClassClearedLabelGap_localKernel_013 a b g)
  · exact coPairingGap_relabeledOriented_localKernel design relabel
      a b g signBeta signGamma betaMemberSign gammaMemberSign
      ha hb hg hchart hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable
      {0, 1, 4} (selectionNull014 a b g)
      (selectionClassClearedLabelGap_localKernel_014 a b g)
  · exact coPairingGap_relabeledOriented_localKernel design relabel
      a b g signBeta signGamma betaMemberSign gammaMemberSign
      ha hb hg hchart hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable
      {0, 2, 3} (selectionNull023 a b g)
      (selectionClassClearedLabelGap_localKernel_023 a b g)
  · exact coPairingGap_relabeledOriented_localKernel design relabel
      a b g signBeta signGamma betaMemberSign gammaMemberSign
      ha hb hg hchart hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable
      {0, 2, 4} (selectionNull024 a b g)
      (selectionClassClearedLabelGap_localKernel_024 a b g)
  · exact coPairingGap_relabeledOriented_localKernel design relabel
      a b g signBeta signGamma betaMemberSign gammaMemberSign
      ha hb hg hchart hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable
      {1, 2, 3} (selectionNull123 a b g)
      (selectionClassClearedLabelGap_localKernel_123 a b g)
  · exact coPairingGap_relabeledOriented_localKernel design relabel
      a b g signBeta signGamma betaMemberSign gammaMemberSign
      ha hb hg hchart hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable
      {1, 2, 4} (selectionNull124 a b g)
      (selectionClassClearedLabelGap_localKernel_124 a b g)
  · exact coPairingGap_relabeledOriented_localKernel design relabel
      a b g signBeta signGamma betaMemberSign gammaMemberSign
      ha hb hg hchart hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable
      {1, 3, 4} (selectionNull134 a b g)
      (selectionClassClearedLabelGap_localKernel_134 a b g)
  · exact coPairingGap_relabeledOriented_localKernel design relabel
      a b g signBeta signGamma betaMemberSign gammaMemberSign
      ha hb hg hchart hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable
      {2, 3, 4} (selectionNull234 a b g)
      (selectionClassClearedLabelGap_localKernel_234 a b g)

end Gtz
