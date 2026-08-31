/-
# Semantic bridge for the classified active-null span

Profile silence is defined by a physical adjugate line-pair coefficient.  The
classified scalar systems use explicit chart-tight rows.  This module first
proves, uniformly on every active triple containing the target, that a zero
profile forces the corresponding chart row to annihilate the inserted scaled
atom vector.
-/
import Gtz.Wave.FiveThreeTargetOneNullSpan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset Filter Topology

/-- **PROFILE ZERO IMPLIES THE CHART-TIGHT READING IS ZERO.** -/
theorem tightRow_dot_scaledAtomRows_eq_zero_of_fullSplitProfile_eq_zero
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (tightRow : Fin 8 → Fin 5 → ℝ)
    (htight : ∀ active, IsChartTightDirection (projectionOfDesign design)
      design.weight 0 (relabeledFiveThreeActiveTriple relabel active)
        (tightRow active))
    (target : Fin 5) (velocity : Fin 3 → ℝ) (active : Fin 8)
    (hmem : target ∈ relabeledFiveThreeActiveTriple relabel active)
    (hprofile : fiveThreeFullSplitDetProfile
      design relabel target velocity active = 0) :
    tightRow active ⬝ᵥ (scaledAtomRows design *ᵥ velocity) = 0 := by
  let selected := relabeledFiveThreeActiveTriple relabel active
  let hcard := relabeledFiveThreeActiveTriple_card_three relabel active
  have hdominates : Dominates design selected :=
    dominates_relabeledFiveThreeActiveTriple
      design htie hprimitive relabel pattern active
  obtain ⟨nullProbe, _floor, hunit, hnull, hkernelLine, _hfloorPos, _hfloor⟩ :=
    exists_unitNull_transverseFloor_of_dominates_fiveThree
      design htie selected hcard hdominates
  let rest := selected.erase target
  have hrestCard : rest.card = 2 := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem hmem, hcard]
  let first := rest.orderEmbOfFin hrestCard 0
  let second := rest.orderEmbOfFin hrestCard 1
  have hfirstRest : first ∈ rest := rest.orderEmbOfFin_mem hrestCard 0
  have hsecondRest : second ∈ rest := rest.orderEmbOfFin_mem hrestCard 1
  have htargetFirst : target ≠ first :=
    Ne.symm (Finset.mem_erase.mp hfirstRest).1
  have htargetSecond : target ≠ second :=
    Ne.symm (Finset.mem_erase.mp hsecondRest).1
  have hfirstSecond : first ≠ second :=
    (rest.orderEmbOfFin hrestCard).injective.ne (by decide)
  have hfirst : first ∈ selected := (Finset.mem_erase.mp hfirstRest).2
  have hsecond : second ∈ selected := (Finset.mem_erase.mp hsecondRest).2
  have htripleSubset : ({target, first, second} : Finset (Fin 5)) ⊆ selected := by
    intro label hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl
    · exact hmem
    · exact hfirst
    · exact hsecond
  have htripleCard : ({target, first, second} : Finset (Fin 5)).card = 3 :=
    card_triple_eq htargetFirst htargetSecond hfirstSecond
  have hselected : ({target, first, second} : Finset (Fin 5)) = selected :=
    Finset.eq_of_subset_of_card_le htripleSubset (by rw [hcard, htripleCard])
  have hfix : subsetSum design ({target, first, second} : Finset (Fin 5))
      *ᵥ nullProbe = nullProbe := by
    rw [hselected]
    change (subsetSum design selected - 1) *ᵥ nullProbe = 0 at hnull
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hnull
    exact hnull
  have hpairLaw := pairGapMinor_eq_pairMinorTotal_mul_reading_design
    design htargetFirst htargetSecond hfirstSecond hfix hunit
  have htargetRead : design.atom target ⬝ᵥ nullProbe ≠ 0 := by
    intro hzero
    have hpairZero : pairGapMinor (design.atom first) (design.atom second) = 0 := by
      rw [hpairLaw.1, hzero, zero_pow (by norm_num), mul_zero]
    exact (pairGapMinor_pos_of_isTie_fiveThree
      design htie hprimitive hfirstSecond).ne' hpairZero
  have he2 : 0 < secondInvariantOfThree
      (subsetSum design selected - 1) := by
    rw [← hselected,
      secondInvariantOfThree_gap_eq_pairMinorTotal
        design htargetFirst htargetSecond hfirstSecond,
      pairMinorTotal]
    have hTF := pairGapMinor_pos_of_isTie_fiveThree
      design htie hprimitive htargetFirst
    have hTS := pairGapMinor_pos_of_isTie_fiveThree
      design htie hprimitive htargetSecond
    have hFS := pairGapMinor_pos_of_isTie_fiveThree
      design htie hprimitive hfirstSecond
    linarith
  have hnumerator : Matrix.trace
      ((subsetSum design selected - 1).adjugate
        * linePairForm (design.atom target) velocity) = 0 := by
    rw [fiveThreeFullSplitDetProfile, if_pos hmem] at hprofile
    field_simp [(fiveThreeActiveDeterminantScale_pos
      design htie hprimitive relabel pattern active).ne'] at hprofile
    simpa only [selected, mul_zero] using hprofile
  have htrace := trace_adjugate_mul_linePairForm_eq
    (subsetSum_sub_one_transpose design selected) hnull hunit
      (design.atom target) velocity
  rw [hnumerator] at htrace
  have hvelocityRead : velocity ⬝ᵥ nullProbe = 0 := by
    have hproduct : (design.atom target ⬝ᵥ nullProbe)
        * (velocity ⬝ᵥ nullProbe) = 0 := by
      nlinarith
    exact (mul_eq_zero.mp hproduct).resolve_left htargetRead
  let rawNull := chartTightDesignRawNull design selected hcard (tightRow active)
  have hrawNull : (subsetSum design selected - 1) *ᵥ rawNull = 0 :=
    chartTightDesignRawNull_isNull design selected hcard
      (tightRow active) (htight active)
  have hrawNe : rawNull ≠ 0 :=
    chartTightDesignRawNull_ne_zero design selected hcard
      (tightRow active) (htight active)
  obtain ⟨coefficient, hrawEq⟩ := hkernelLine rawNull hrawNull
  have hcoefficient : coefficient ≠ 0 := by
    intro hzero
    apply hrawNe
    rw [hrawEq, hzero, zero_smul]
  have hrawRead : velocity ⬝ᵥ rawNull = 0 := by
    rw [hrawEq, dotProduct_smul, hvelocityRead, smul_eq_mul, mul_zero]
  rw [dot_chartTightDesignRawNull_eq_dot_tightRow_scaledAtomRows
    design selected hcard (tightRow active) velocity (htight active)] at hrawRead
  exact hrawRead

/-- The canonical bracket pattern carried by oriented checkerboard data. -/
theorem FiveThreeOrientedCheckerboardData.canonicalPattern
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    CanonicalFiveThreeBracketPattern design data.relabel := by
  let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie data.frame (by norm_num) data.isTie
  have hheavy := heavy_of_isTie sharp htieSharp
  have hnostrict := noStrictPair_of_isTie sharp htieSharp
  have hmember : data.relabel 2 ∈ tieClass sharp (data.relabel 1) := by
    rw [data.betaClass]
    simp
  have hbetaSecond : tieClass sharp (data.relabel 2)
      = {data.relabel 1, data.relabel 2} := by
    rw [tieClass_eq_of_mem sharp hheavy hnostrict hmember,
      data.betaClass]
  exact canonicalFiveThreeBracketPattern_of_sharpClasses
    design data.isTie data.dual data.frame (by norm_num) data.relabel
      data.alphaClass data.betaClass hbetaSecond data.gammaClass

/-- **PROFILE SILENCE BECOMES THE EXPLICIT CANONICAL ROW EQUATION.** -/
theorem FiveThreeOrientedCheckerboardData.canonicalRow_dot_reading_eq_zero_of_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (target : Fin 5) (velocity : Fin 3 → ℝ) (active : Fin 8)
    (hmem : target ∈ relabeledFiveThreeActiveTriple data.relabel active)
    (hprofile : fiveThreeFullSplitDetProfile
      design data.relabel target velocity active = 0) :
    fiveThreeCanonicalProductRow data.explicitRows.a
        data.explicitRows.b data.explicitRows.g active
      ⬝ᵥ data.canonicalInsertedReading velocity = 0 := by
  have htight : ∀ active,
      IsChartTightDirection (projectionOfDesign design) design.weight 0
        (relabeledFiveThreeActiveTriple data.relabel active)
        (data.tightRow active) := by
    intro index
    exact { isUnit := data.stationary.tightDir_unit index (Finset.mem_univ _)
            hasSupport := data.stationary.tightDir_support index (Finset.mem_univ _)
            isTight := data.stationary.tightDir_isTight index (Finset.mem_univ _) }
  have hnormalized :=
    tightRow_dot_scaledAtomRows_eq_zero_of_fullSplitProfile_eq_zero
      design data.isTie data.isPrimitive data.relabel data.canonicalPattern
      data.tightRow htight target velocity active hmem hprofile
  rw [data.tightRow_eq_explicit, fiveThreeExplicitTightRow] at hnormalized
  let z := scaledAtomRows design *ᵥ velocity
  have hraw : fiveThreeExplicitRawRow data.explicitRows active ⬝ᵥ z = 0 := by
    have hnormalized' : z ⬝ᵥ
        normalizedDirection (fiveThreeExplicitRawRow data.explicitRows active) = 0 := by
      rw [dotProduct_comm]
      exact hnormalized
    have hraw' := (dotProduct_normalizedDirection_eq_zero_iff z
      (fiveThreeExplicitRawRow data.explicitRows active)
      (fiveThreeExplicitRawRow_ne_zero data.explicitRows active)).mp hnormalized'
    rw [dotProduct_comm] at hraw'
    exact hraw'
  have hcanonical := data.rawRow_dot_scaledAtomRows_eq_canonical velocity active
  change fiveThreeExplicitRawRow data.explicitRows active ⬝ᵥ z
      = fiveThreeCanonicalProductRow data.explicitRows.a
          data.explicitRows.b data.explicitRows.g active
        ⬝ᵥ data.canonicalInsertedReading velocity at hcanonical
  rw [hraw] at hcanonical
  exact hcanonical.symm

/-- The signed/relabelled scaled-atom vector before co-root descaling. -/
  noncomputable def FiveThreeOrientedCheckerboardData.canonicalScaledVector
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) : Fin 5 → ℝ :=
  fun slot => fiveThreeOrientation data.explicitRows slot
    * (scaledAtomRows design *ᵥ inserted) (data.relabel slot)

/-- Canonical scaling is co-root times canonical inserted reading. -/
theorem FiveThreeOrientedCheckerboardData.canonicalScaledVector_eq
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) (slot : Fin 5) :
    data.canonicalScaledVector inserted slot
      = coRoot (naimarkSharpDesign data.frame (by norm_num)) (data.relabel slot)
          * data.canonicalInsertedReading inserted slot := by
  have hroot : coRoot (naimarkSharpDesign data.frame (by norm_num))
      (data.relabel slot) ≠ 0 :=
    (coRoot_pos (naimarkSharpDesign data.frame (by norm_num))
      (by norm_num) (data.relabel slot)).ne'
  rw [canonicalScaledVector, canonicalInsertedReading, fiveThreeOrientation]
  field_simp [hroot]

/-- The canonical signed/relabelled scaled-atom vector lies in the canonical
projection range. -/
theorem FiveThreeOrientedCheckerboardData.canonicalProjection_mulVec_scaled_eq
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) :
    fiveThreeCanonicalProjection data.explicitRows *ᵥ data.canonicalScaledVector inserted
      = data.canonicalScaledVector inserted := by
  let z := scaledAtomRows design *ᵥ inserted
  have hfixed : projectionOfDesign design *ᵥ z = z :=
    projectionOfDesign_mulVec_scaledAtomRows_mulVec design inserted
  funext slot
  have hcoord := congrFun hfixed (data.relabel slot)
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp data.relabel] at hcoord
  rw [Matrix.mulVec, dotProduct]
  change ∑ other : Fin 5,
      (fiveThreeOrientation data.explicitRows slot
          * fiveThreeOrientation data.explicitRows other
          * projectionOfDesign design (data.relabel slot) (data.relabel other))
        * (fiveThreeOrientation data.explicitRows other
          * z (data.relabel other))
    = fiveThreeOrientation data.explicitRows slot * z (data.relabel slot)
  calc
    ∑ other : Fin 5,
        (fiveThreeOrientation data.explicitRows slot
            * fiveThreeOrientation data.explicitRows other
            * projectionOfDesign design (data.relabel slot) (data.relabel other))
          * (fiveThreeOrientation data.explicitRows other
            * z (data.relabel other))
        = fiveThreeOrientation data.explicitRows slot
            * ∑ other : Fin 5,
              projectionOfDesign design (data.relabel slot) (data.relabel other)
                * z (data.relabel other) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro other _
          have hsign : fiveThreeOrientation data.explicitRows other
              * fiveThreeOrientation data.explicitRows other = 1 := by
            simpa only [fiveThreeOrientation, pow_two] using
              selectionClassOrientationFactor_sq
              data.explicitRows.signBeta_sq data.explicitRows.signGamma_sq
              data.explicitRows.betaMemberSign_sq
              data.explicitRows.gammaMemberSign_sq other
          calc
            fiveThreeOrientation data.explicitRows slot
                  * fiveThreeOrientation data.explicitRows other
                  * projectionOfDesign design (data.relabel slot) (data.relabel other)
                  * (fiveThreeOrientation data.explicitRows other
                    * z (data.relabel other))
                = fiveThreeOrientation data.explicitRows slot
                    * (projectionOfDesign design (data.relabel slot) (data.relabel other)
                      * z (data.relabel other))
                    * (fiveThreeOrientation data.explicitRows other
                      * fiveThreeOrientation data.explicitRows other) := by ring
            _ = fiveThreeOrientation data.explicitRows slot
                * (projectionOfDesign design (data.relabel slot) (data.relabel other)
                  * z (data.relabel other)) := by rw [hsign, mul_one]
    _ = fiveThreeOrientation data.explicitRows slot * z (data.relabel slot) := by
          rw [hcoord]

/-- **THE CANONICAL PROJECTION-RANGE EQUATION.** -/
theorem FiveThreeOrientedCheckerboardData.canonicalRangeEquation
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) (slot : Fin 5) :
    ∑ other : Fin 5,
      coRoot (naimarkSharpDesign data.frame (by norm_num)) (data.relabel other)^2
        * selectionClassClearedReadingGram data.explicitRows.a
            data.explicitRows.b data.explicitRows.g
            (selectionStratumClass slot) (selectionStratumClass other)
        * data.canonicalInsertedReading inserted other = 0 := by
  let scale := selectionClassReadingScale data.explicitRows.a
    data.explicitRows.b data.explicitRows.g
  let root : Fin 5 → ℝ := fun index =>
    coRoot (naimarkSharpDesign data.frame (by norm_num)) (data.relabel index)
  let reading := data.canonicalInsertedReading inserted
  let scaled := data.canonicalScaledVector inserted
  have hfixed := congrFun (data.canonicalProjection_mulVec_scaled_eq inserted) slot
  rw [Matrix.mulVec, dotProduct] at hfixed
  have hscaled (index : Fin 5) : scaled index = root index * reading index := by
    exact data.canonicalScaledVector_eq inserted index
  have hsum : scale * ∑ other : Fin 5,
      fiveThreeCanonicalProjection data.explicitRows slot other * scaled other
      = scale * scaled slot - root slot *
          ∑ other : Fin 5, root other^2
            * selectionClassClearedReadingGram data.explicitRows.a
                data.explicitRows.b data.explicitRows.g
                (selectionStratumClass slot) (selectionStratumClass other)
            * reading other := by
    rw [Finset.mul_sum]
    calc
      ∑ other : Fin 5,
          scale * (fiveThreeCanonicalProjection data.explicitRows slot other * scaled other)
          = ∑ other : Fin 5,
              (scale * (1 : Matrix (Fin 5) (Fin 5) ℝ) slot other
                  * (root other * reading other)
                - root slot * root other^2
                    * selectionClassClearedReadingGram data.explicitRows.a
                        data.explicitRows.b data.explicitRows.g
                        (selectionStratumClass slot) (selectionStratumClass other)
                    * reading other) := by
            apply Finset.sum_congr rfl
            intro other _
            have hentry := fiveThreeCanonicalProjection_cleared_apply
              data.explicitRows slot other
            dsimp only [scale, root]
            rw [hscaled]
            linear_combination (root other * reading other) * hentry
      _ = scale * scaled slot - root slot *
          ∑ other : Fin 5, root other^2
            * selectionClassClearedReadingGram data.explicitRows.a
                data.explicitRows.b data.explicitRows.g
                (selectionStratumClass slot) (selectionStratumClass other)
            * reading other := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              · rw [Finset.sum_eq_single slot]
                · rw [Matrix.one_apply_eq, hscaled]
                  ring
                · intro other _ hother
                  rw [Matrix.one_apply, if_neg (Ne.symm hother)]
                  ring
                · simp
              · apply Finset.sum_congr rfl
                intro other _
                ring
  rw [hfixed] at hsum
  have hrootPos : 0 < root slot :=
    coRoot_pos (naimarkSharpDesign data.frame (by norm_num))
      (by norm_num) (data.relabel slot)
  have hproduct : root slot *
      ∑ other : Fin 5, root other^2
        * selectionClassClearedReadingGram data.explicitRows.a
            data.explicitRows.b data.explicitRows.g
            (selectionStratumClass slot) (selectionStratumClass other)
        * reading other = 0 := by
    linarith
  exact (mul_eq_zero.mp hproduct).resolve_left hrootPos.ne'

/-- Exact canonical class-weight formulas. -/
theorem FiveThreeOrientedCheckerboardData.classWeight_eqs
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    design.weight (data.relabel 0) = 1/(2*data.explicitRows.a^2+1)
      ∧ design.weight (data.relabel 1) + design.weight (data.relabel 2)
          = 1/(2*data.explicitRows.b^2+1)
      ∧ design.weight (data.relabel 3) + design.weight (data.relabel 4)
          = 1/(2*data.explicitRows.g^2+1) := by
  let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie data.frame (by norm_num) data.isTie
  obtain ⟨hA, hB, hG⟩ := selectionClass_leverage_laws
    sharp htieSharp data.relabel data.alphaClass data.betaClass data.gammaClass
  have hA' : (2*data.explicitRows.a^2+1)
      * design.weight (data.relabel 0) = 1 := by
    rw [data.explicitRows.a_sq]
    simpa only [selectionAlphaClassWeight, sharp, naimarkSharpDesign_weight]
      using hA
  have hB' : (2*data.explicitRows.b^2+1)
      * (design.weight (data.relabel 1)+design.weight (data.relabel 2)) = 1 := by
    rw [data.explicitRows.b_sq]
    simpa only [selectionBetaClassWeight, sharp, naimarkSharpDesign_weight]
      using hB
  have hG' : (2*data.explicitRows.g^2+1)
      * (design.weight (data.relabel 3)+design.weight (data.relabel 4)) = 1 := by
    rw [data.explicitRows.g_sq]
    simpa only [selectionGammaClassWeight, sharp, naimarkSharpDesign_weight]
      using hG
  have hda : 2*data.explicitRows.a^2+1 ≠ 0 := by
    positivity
  have hdb : 2*data.explicitRows.b^2+1 ≠ 0 := by
    positivity
  have hdg : 2*data.explicitRows.g^2+1 ≠ 0 := by
    positivity
  constructor
  · rw [eq_div_iff hda]
    nlinarith
  constructor
  · rw [eq_div_iff hdb]
    nlinarith
  · rw [eq_div_iff hdg]
    nlinarith

/-- Co-root squares in canonical order. -/
theorem FiveThreeOrientedCheckerboardData.coRoot_sq_eq
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (slot : Fin 5) :
    coRoot (naimarkSharpDesign data.frame (by norm_num)) (data.relabel slot)^2
      = 1-design.weight (data.relabel slot) := by
  change coRoot (naimarkSharpDesign data.frame (by norm_num))
      (data.relabel slot)^2
    = 1-(naimarkSharpDesign data.frame (by norm_num)).weight (data.relabel slot)
  exact coRoot_sq (naimarkSharpDesign data.frame (by norm_num))
    (by norm_num : (2 : ℕ) ≤ 5) (data.relabel slot)

/-- The beta class row of the canonical range equation. -/
theorem FiveThreeOrientedCheckerboardData.canonicalRangeEquation_beta
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) :
    selectionClassReadingAB data.explicitRows.a data.explicitRows.b data.explicitRows.g
        * (1-design.weight (data.relabel 0))
        * data.canonicalInsertedReading inserted 0
      + selectionClassReadingBB data.explicitRows.a data.explicitRows.b data.explicitRows.g
        * ((1-design.weight (data.relabel 1))*data.canonicalInsertedReading inserted 1
          +(1-design.weight (data.relabel 2))*data.canonicalInsertedReading inserted 2)
      + selectionClassReadingBG data.explicitRows.a data.explicitRows.b data.explicitRows.g
        * ((1-design.weight (data.relabel 3))*data.canonicalInsertedReading inserted 3
          +(1-design.weight (data.relabel 4))*data.canonicalInsertedReading inserted 4) = 0 := by
  have hraw := data.canonicalRangeEquation inserted 1
  simp_rw [data.coRoot_sq_eq] at hraw
  simp [Fin.sum_univ_five, selectionStratumClass,
    selectionClassClearedReadingGram] at hraw
  linear_combination hraw

/-- The gamma class row. -/
theorem FiveThreeOrientedCheckerboardData.canonicalRangeEquation_gamma
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) :
    selectionClassReadingAG data.explicitRows.a data.explicitRows.b data.explicitRows.g
        * (1-design.weight (data.relabel 0))
        * data.canonicalInsertedReading inserted 0
      + selectionClassReadingBG data.explicitRows.a data.explicitRows.b data.explicitRows.g
        * ((1-design.weight (data.relabel 1))*data.canonicalInsertedReading inserted 1
          +(1-design.weight (data.relabel 2))*data.canonicalInsertedReading inserted 2)
      + selectionClassReadingBB data.explicitRows.a data.explicitRows.b data.explicitRows.g
        * ((1-design.weight (data.relabel 3))*data.canonicalInsertedReading inserted 3
          +(1-design.weight (data.relabel 4))*data.canonicalInsertedReading inserted 4) = 0 := by
  have hraw := data.canonicalRangeEquation inserted 3
  simp_rw [data.coRoot_sq_eq] at hraw
  simp [Fin.sum_univ_five, selectionStratumClass,
    selectionClassClearedReadingGram] at hraw
  linear_combination hraw

/-- **THE ACTUAL SINGLETON TARGET HAS NO NONZERO PROFILE-SILENT
VELOCITY READING.** -/
theorem FiveThreeOrientedCheckerboardData.canonicalReading_eq_zero_of_targetZero_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 0)
        velocity active = 0) :
    data.canonicalInsertedReading velocity = 0 := by
  let y := data.canonicalInsertedReading velocity
  let a := data.explicitRows.a
  let b := data.explicitRows.b
  let g := data.explicitRows.g
  have h013raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 0) velocity 0
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 0)
  have h023raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 0) velocity 2
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 2)
  have h024raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 0) velocity 3
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 3)
  have h013 : 2*a*b*g*y 0 + g*y 1 + b*y 3 = 0 := by
    simpa [fiveThreeCanonicalProductRow, selectionNull013, dotProduct,
      Fin.sum_univ_five, a, b, g, y] using h013raw
  have h023 : 2*a*b*g*y 0 + g*y 2 + b*y 3 = 0 := by
    simpa [fiveThreeCanonicalProductRow, selectionNull023, dotProduct,
      Fin.sum_univ_five, a, b, g, y] using h023raw
  have h024 : 2*a*b*g*y 0 + g*y 2 + b*y 4 = 0 := by
    simpa [fiveThreeCanonicalProductRow, selectionNull024, dotProduct,
      Fin.sum_univ_five, a, b, g, y] using h024raw
  have hy12 : y 1 = y 2 := by nlinarith [data.explicitRows.g_pos]
  have hy34 : y 3 = y 4 := by nlinarith [data.explicitRows.b_pos]
  obtain ⟨ht0, hbetaWeight, hgammaWeight⟩ := data.classWeight_eqs
  have ht2 : design.weight (data.relabel 2)
      = 1/(2*b^2+1) - design.weight (data.relabel 1) := by
    dsimp only [b] at hbetaWeight ⊢
    linarith
  have ht4 : design.weight (data.relabel 4)
      = 1/(2*g^2+1) - design.weight (data.relabel 3) := by
    dsimp only [g] at hgammaWeight ⊢
    linarith
  have hbetaRaw := data.canonicalRangeEquation_beta velocity
  have hgammaRaw := data.canonicalRangeEquation_gamma velocity
  change selectionClassReadingAB a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hbetaRaw
  change selectionClassReadingAG a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hgammaRaw
  have hbeta : selectionClassReadingAB a b g * (1-1/(2*a^2+1))*y 0
      + selectionClassReadingBB a b g * (2-1/(2*b^2+1))*y 1
      + selectionClassReadingBG a b g * (2-1/(2*g^2+1))*y 3 = 0 := by
    rw [← hy12, ← hy34, ht0, ht2, ht4] at hbetaRaw
    change _ = 0 at hbetaRaw
    dsimp only [a, b, g, y] at hbetaRaw ⊢
    linear_combination hbetaRaw
  have hgamma : selectionClassReadingAG a b g * (1-1/(2*a^2+1))*y 0
      + selectionClassReadingBG a b g * (2-1/(2*b^2+1))*y 1
      + selectionClassReadingBB a b g * (2-1/(2*g^2+1))*y 3 = 0 := by
    rw [← hy12, ← hy34, ht0, ht2, ht4] at hgammaRaw
    change _ = 0 at hgammaRaw
    dsimp only [a, b, g, y] at hgammaRaw ⊢
    linear_combination hgammaRaw
  obtain ⟨hy0, hy1, hy2, hy3, hy4⟩ :=
    eq_zero_of_targetZero_activeRows_and_range
      data.explicitRows.a_pos data.explicitRows.b_pos data.explicitRows.g_pos
      data.explicitRows.class_surface h013 h023 h024 hbeta hgamma
  funext slot
  fin_cases slot
  · exact hy0
  · exact hy1
  · exact hy2
  · exact hy3
  · exact hy4

/-- **THE ACTUAL FIRST BETA-DOUBLET TARGET HAS NO NONZERO
PROFILE-SILENT VELOCITY READING.**  Unlike the singleton target, the final
`2 × 2` determinant is a positive multiple of the target atom's weight. -/
theorem FiveThreeOrientedCheckerboardData.canonicalReading_eq_zero_of_targetOne_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 1)
        velocity active = 0) :
    data.canonicalInsertedReading velocity = 0 := by
  let y := data.canonicalInsertedReading velocity
  let a := data.explicitRows.a
  let b := data.explicitRows.b
  let g := data.explicitRows.g
  have h123raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 1) velocity 4
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 4)
  have h124raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 1) velocity 5
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 5)
  have h134raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 1) velocity 6
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 6)
  have h123 : -(2*b*g)*y 1 -(2*b*g)*y 2 + y 3 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull123, dotProduct,
      Fin.sum_univ_five, a, b, g, y] at h123raw
    linarith
  have h124 : -(2*b*g)*y 1 -(2*b*g)*y 2 + y 4 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull124, dotProduct,
      Fin.sum_univ_five, a, b, g, y] at h124raw
    linarith
  have h134 : y 1 -(2*b*g)*y 3 -(2*b*g)*y 4 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull134, dotProduct,
      Fin.sum_univ_five, a, b, g, y] at h134raw
    linarith
  let classSum := y 1 + y 2
  have hy3 : y 3 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy4 : y 4 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy1 : y 1 = 8*b^2*g^2*classSum := by
    dsimp only [classSum]
    rw [hy3, hy4] at h134
    nlinarith
  have hy2 : y 2 = (1-8*b^2*g^2)*classSum := by
    dsimp only [classSum]
    linarith
  obtain ⟨ht0, hbetaWeight, hgammaWeight⟩ := data.classWeight_eqs
  let targetWeight := design.weight (data.relabel 1)
  have htargetWeight : 0 < targetWeight := by
    dsimp only [targetWeight]
    exact design.weight_pos _
  have ht2 : design.weight (data.relabel 2)
      = 1/(2*b^2+1) - targetWeight := by
    dsimp only [b, targetWeight] at hbetaWeight ⊢
    linarith
  have ht4 : design.weight (data.relabel 4)
      = 1/(2*g^2+1) - design.weight (data.relabel 3) := by
    dsimp only [g] at hgammaWeight ⊢
    linarith
  have hbetaRaw := data.canonicalRangeEquation_beta velocity
  have hgammaRaw := data.canonicalRangeEquation_gamma velocity
  change selectionClassReadingAB a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hbetaRaw
  change selectionClassReadingAG a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hgammaRaw
  have hbeta : selectionClassReadingAB a b g*(1-1/(2*a^2+1))*y 0
      + (selectionClassReadingBB a b g
            * targetOneBetaCoefficient b g targetWeight
          + selectionClassReadingBG a b g
            * targetOneGammaCoefficient b g) * classSum = 0 := by
    rw [ht0, ht2, ht4, hy1, hy2, hy3, hy4] at hbetaRaw
    dsimp only [a, b, g, y, classSum, targetWeight] at hbetaRaw ⊢
    simp only [targetOneBetaCoefficient, targetOneGammaCoefficient]
    linear_combination hbetaRaw
  have hgamma : selectionClassReadingAG a b g*(1-1/(2*a^2+1))*y 0
      + (selectionClassReadingBG a b g
            * targetOneBetaCoefficient b g targetWeight
          + selectionClassReadingBB a b g
            * targetOneGammaCoefficient b g) * classSum = 0 := by
    rw [ht0, ht2, ht4, hy1, hy2, hy3, hy4] at hgammaRaw
    dsimp only [a, b, g, y, classSum, targetWeight] at hgammaRaw ⊢
    simp only [targetOneBetaCoefficient, targetOneGammaCoefficient]
    linear_combination hgammaRaw
  obtain ⟨hy0, hy1zero, hy2zero, hy3zero, hy4zero⟩ :=
    eq_zero_of_targetOne_activeRows_and_range
      data.explicitRows.a_pos data.explicitRows.b_pos data.explicitRows.g_pos
      htargetWeight data.explicitRows.class_surface h123 h124 h134 hbeta hgamma
  funext slot
  fin_cases slot
  · exact hy0
  · exact hy1zero
  · exact hy2zero
  · exact hy3zero
  · exact hy4zero

/-- **THE ACTUAL SECOND BETA-DOUBLET TARGET HAS NO NONZERO
PROFILE-SILENT VELOCITY READING.** -/
theorem FiveThreeOrientedCheckerboardData.canonicalReading_eq_zero_of_targetTwo_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 2)
        velocity active = 0) :
    data.canonicalInsertedReading velocity = 0 := by
  let y := data.canonicalInsertedReading velocity
  let a := data.explicitRows.a
  let b := data.explicitRows.b
  let g := data.explicitRows.g
  have h123raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 2) velocity 4
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 4)
  have h124raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 2) velocity 5
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 5)
  have h234raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 2) velocity 7
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 7)
  have h123 : -(2*b*g)*y 1 -(2*b*g)*y 2 + y 3 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull123, dotProduct,
      Fin.sum_univ_five] at h123raw
    linarith
  have h124 : -(2*b*g)*y 1 -(2*b*g)*y 2 + y 4 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull124, dotProduct,
      Fin.sum_univ_five] at h124raw
    linarith
  have h234 : y 2 -(2*b*g)*y 3 -(2*b*g)*y 4 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull234, dotProduct,
      Fin.sum_univ_five] at h234raw
    linarith
  let classSum := y 2 + y 1
  have hy3 : y 3 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy4 : y 4 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy2 : y 2 = 8*b^2*g^2*classSum := by
    dsimp only [classSum]
    rw [hy3, hy4] at h234
    nlinarith
  have hy1 : y 1 = (1-8*b^2*g^2)*classSum := by
    dsimp only [classSum]
    linarith
  obtain ⟨ht0, hbetaWeight, hgammaWeight⟩ := data.classWeight_eqs
  let targetWeight := design.weight (data.relabel 2)
  have htargetWeight : 0 < targetWeight := by
    dsimp only [targetWeight]
    exact design.weight_pos _
  have ht1 : design.weight (data.relabel 1)
      = 1/(2*b^2+1) - targetWeight := by
    dsimp only [b, targetWeight] at hbetaWeight ⊢
    linarith
  have ht4 : design.weight (data.relabel 4)
      = 1/(2*g^2+1) - design.weight (data.relabel 3) := by
    dsimp only [g] at hgammaWeight ⊢
    linarith
  have hbetaRaw := data.canonicalRangeEquation_beta velocity
  have hgammaRaw := data.canonicalRangeEquation_gamma velocity
  change selectionClassReadingAB a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hbetaRaw
  change selectionClassReadingAG a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hgammaRaw
  have hbeta : selectionClassReadingAB a b g*(1-1/(2*a^2+1))*y 0
      + (selectionClassReadingBB a b g
            * targetOneBetaCoefficient b g targetWeight
          + selectionClassReadingBG a b g
            * targetOneGammaCoefficient b g) * classSum = 0 := by
    rw [ht0, ht1, ht4, hy1, hy2, hy3, hy4] at hbetaRaw
    dsimp only [a, b, g, y, classSum, targetWeight] at hbetaRaw ⊢
    simp only [targetOneBetaCoefficient, targetOneGammaCoefficient]
    linear_combination hbetaRaw
  have hgamma : selectionClassReadingAG a b g*(1-1/(2*a^2+1))*y 0
      + (selectionClassReadingBG a b g
            * targetOneBetaCoefficient b g targetWeight
          + selectionClassReadingBB a b g
            * targetOneGammaCoefficient b g) * classSum = 0 := by
    rw [ht0, ht1, ht4, hy1, hy2, hy3, hy4] at hgammaRaw
    dsimp only [a, b, g, y, classSum, targetWeight] at hgammaRaw ⊢
    simp only [targetOneBetaCoefficient, targetOneGammaCoefficient]
    linear_combination hgammaRaw
  obtain ⟨hy0, hy1zero, hy2zero, hy3zero, hy4zero⟩ :=
    eq_zero_of_targetTwo_activeRows_and_range
      data.explicitRows.a_pos data.explicitRows.b_pos data.explicitRows.g_pos
      htargetWeight data.explicitRows.class_surface h123 h124 h234 hbeta hgamma
  funext slot
  fin_cases slot
  · exact hy0
  · exact hy1zero
  · exact hy2zero
  · exact hy3zero
  · exact hy4zero

/-- **THE ACTUAL FIRST GAMMA-DOUBLET TARGET HAS NO NONZERO
PROFILE-SILENT VELOCITY READING.**  This is the beta calculation after the
two doubleton classes, and hence the two canonical range rows, are exchanged. -/
theorem FiveThreeOrientedCheckerboardData.canonicalReading_eq_zero_of_targetThree_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 3)
        velocity active = 0) :
    data.canonicalInsertedReading velocity = 0 := by
  let y := data.canonicalInsertedReading velocity
  let a := data.explicitRows.a
  let b := data.explicitRows.b
  let g := data.explicitRows.g
  have h123raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 3) velocity 4
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 4)
  have h134raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 3) velocity 6
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 6)
  have h234raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 3) velocity 7
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 7)
  have h123 : -(2*b*g)*y 1 -(2*b*g)*y 2 + y 3 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull123, dotProduct,
      Fin.sum_univ_five] at h123raw
    linarith
  have h134 : y 1 -(2*b*g)*y 3 -(2*b*g)*y 4 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull134, dotProduct,
      Fin.sum_univ_five] at h134raw
    linarith
  have h234 : y 2 -(2*b*g)*y 3 -(2*b*g)*y 4 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull234, dotProduct,
      Fin.sum_univ_five] at h234raw
    linarith
  let classSum := y 3 + y 4
  have hy1 : y 1 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy2 : y 2 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy3 : y 3 = 8*b^2*g^2*classSum := by
    dsimp only [classSum]
    rw [hy1, hy2] at h123
    nlinarith
  have hy4 : y 4 = (1-8*b^2*g^2)*classSum := by
    dsimp only [classSum]
    linarith
  obtain ⟨ht0, hbetaWeight, hgammaWeight⟩ := data.classWeight_eqs
  let targetWeight := design.weight (data.relabel 3)
  have htargetWeight : 0 < targetWeight := by
    dsimp only [targetWeight]
    exact design.weight_pos _
  have ht2 : design.weight (data.relabel 2)
      = 1/(2*b^2+1) - design.weight (data.relabel 1) := by
    dsimp only [b] at hbetaWeight ⊢
    linarith
  have ht4 : design.weight (data.relabel 4)
      = 1/(2*g^2+1) - targetWeight := by
    dsimp only [g, targetWeight] at hgammaWeight ⊢
    linarith
  have hbetaRaw := data.canonicalRangeEquation_beta velocity
  have hgammaRaw := data.canonicalRangeEquation_gamma velocity
  change selectionClassReadingAB a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hbetaRaw
  change selectionClassReadingAG a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hgammaRaw
  have hgammaClass : selectionClassReadingAB a g b*(1-1/(2*a^2+1))*y 0
      + (selectionClassReadingBB a g b
            * targetOneBetaCoefficient g b targetWeight
          + selectionClassReadingBG a g b
            * targetOneGammaCoefficient g b) * classSum = 0 := by
    rw [ht0, ht2, ht4, hy1, hy2, hy3, hy4] at hgammaRaw
    dsimp only [a, b, g, y, classSum, targetWeight] at hgammaRaw ⊢
    simp only [targetOneBetaCoefficient, targetOneGammaCoefficient,
      selectionClassReadingAB, selectionClassReadingAG,
      selectionClassReadingBB, selectionClassReadingBG] at hgammaRaw ⊢
    linear_combination hgammaRaw
  have hbetaClass : selectionClassReadingAG a g b*(1-1/(2*a^2+1))*y 0
      + (selectionClassReadingBG a g b
            * targetOneBetaCoefficient g b targetWeight
          + selectionClassReadingBB a g b
            * targetOneGammaCoefficient g b) * classSum = 0 := by
    rw [ht0, ht2, ht4, hy1, hy2, hy3, hy4] at hbetaRaw
    dsimp only [a, b, g, y, classSum, targetWeight] at hbetaRaw ⊢
    simp only [targetOneBetaCoefficient, targetOneGammaCoefficient,
      selectionClassReadingAB, selectionClassReadingAG,
      selectionClassReadingBB, selectionClassReadingBG] at hbetaRaw ⊢
    linear_combination hbetaRaw
  obtain ⟨hy0, hy1zero, hy2zero, hy3zero, hy4zero⟩ :=
    eq_zero_of_targetThree_activeRows_and_range
      data.explicitRows.a_pos data.explicitRows.b_pos data.explicitRows.g_pos
      htargetWeight data.explicitRows.class_surface h123 h134 h234
      hgammaClass hbetaClass
  funext slot
  fin_cases slot
  · exact hy0
  · exact hy1zero
  · exact hy2zero
  · exact hy3zero
  · exact hy4zero

/-- **THE ACTUAL SECOND GAMMA-DOUBLET TARGET HAS NO NONZERO
PROFILE-SILENT VELOCITY READING.** -/
theorem FiveThreeOrientedCheckerboardData.canonicalReading_eq_zero_of_targetFour_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 4)
        velocity active = 0) :
    data.canonicalInsertedReading velocity = 0 := by
  let y := data.canonicalInsertedReading velocity
  let a := data.explicitRows.a
  let b := data.explicitRows.b
  let g := data.explicitRows.g
  have h124raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 4) velocity 5
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 5)
  have h134raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 4) velocity 6
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 6)
  have h234raw := data.canonicalRow_dot_reading_eq_zero_of_profile
    (data.relabel 4) velocity 7
      (by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple])
      (hprofile 7)
  have h124 : -(2*b*g)*y 1 -(2*b*g)*y 2 + y 4 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull124, dotProduct,
      Fin.sum_univ_five] at h124raw
    linarith
  have h134 : y 1 -(2*b*g)*y 3 -(2*b*g)*y 4 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull134, dotProduct,
      Fin.sum_univ_five] at h134raw
    linarith
  have h234 : y 2 -(2*b*g)*y 3 -(2*b*g)*y 4 = 0 := by
    simp [fiveThreeCanonicalProductRow, selectionNull234, dotProduct,
      Fin.sum_univ_five] at h234raw
    linarith
  let classSum := y 4 + y 3
  have hy1 : y 1 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy2 : y 2 = 2*b*g*classSum := by
    dsimp only [classSum]
    linarith
  have hy4 : y 4 = 8*b^2*g^2*classSum := by
    dsimp only [classSum]
    rw [hy1, hy2] at h124
    nlinarith
  have hy3 : y 3 = (1-8*b^2*g^2)*classSum := by
    dsimp only [classSum]
    linarith
  obtain ⟨ht0, hbetaWeight, hgammaWeight⟩ := data.classWeight_eqs
  let targetWeight := design.weight (data.relabel 4)
  have htargetWeight : 0 < targetWeight := by
    dsimp only [targetWeight]
    exact design.weight_pos _
  have ht2 : design.weight (data.relabel 2)
      = 1/(2*b^2+1) - design.weight (data.relabel 1) := by
    dsimp only [b] at hbetaWeight ⊢
    linarith
  have ht3 : design.weight (data.relabel 3)
      = 1/(2*g^2+1) - targetWeight := by
    dsimp only [g, targetWeight] at hgammaWeight ⊢
    linarith
  have hbetaRaw := data.canonicalRangeEquation_beta velocity
  have hgammaRaw := data.canonicalRangeEquation_gamma velocity
  change selectionClassReadingAB a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hbetaRaw
  change selectionClassReadingAG a b g*(1-design.weight (data.relabel 0))*y 0
      + selectionClassReadingBG a b g
        *((1-design.weight (data.relabel 1))*y 1
          +(1-design.weight (data.relabel 2))*y 2)
      + selectionClassReadingBB a b g
        *((1-design.weight (data.relabel 3))*y 3
          +(1-design.weight (data.relabel 4))*y 4) = 0 at hgammaRaw
  have hgammaClass : selectionClassReadingAB a g b*(1-1/(2*a^2+1))*y 0
      + (selectionClassReadingBB a g b
            * targetOneBetaCoefficient g b targetWeight
          + selectionClassReadingBG a g b
            * targetOneGammaCoefficient g b) * classSum = 0 := by
    rw [ht0, ht2, ht3, hy1, hy2, hy3, hy4] at hgammaRaw
    dsimp only [a, b, g, y, classSum, targetWeight] at hgammaRaw ⊢
    simp only [targetOneBetaCoefficient, targetOneGammaCoefficient,
      selectionClassReadingAB, selectionClassReadingAG,
      selectionClassReadingBB, selectionClassReadingBG] at hgammaRaw ⊢
    linear_combination hgammaRaw
  have hbetaClass : selectionClassReadingAG a g b*(1-1/(2*a^2+1))*y 0
      + (selectionClassReadingBG a g b
            * targetOneBetaCoefficient g b targetWeight
          + selectionClassReadingBB a g b
            * targetOneGammaCoefficient g b) * classSum = 0 := by
    rw [ht0, ht2, ht3, hy1, hy2, hy3, hy4] at hbetaRaw
    dsimp only [a, b, g, y, classSum, targetWeight] at hbetaRaw ⊢
    simp only [targetOneBetaCoefficient, targetOneGammaCoefficient,
      selectionClassReadingAB, selectionClassReadingAG,
      selectionClassReadingBB, selectionClassReadingBG] at hbetaRaw ⊢
    linear_combination hbetaRaw
  obtain ⟨hy0, hy1zero, hy2zero, hy3zero, hy4zero⟩ :=
    eq_zero_of_targetFour_activeRows_and_range
      data.explicitRows.a_pos data.explicitRows.b_pos data.explicitRows.g_pos
      htargetWeight data.explicitRows.class_surface h124 h134 h234
      hgammaClass hbetaClass
  funext slot
  fin_cases slot
  · exact hy0
  · exact hy1zero
  · exact hy2zero
  · exact hy3zero
  · exact hy4zero

/-- Zero canonical inserted readings force the inserted physical vector to
vanish. -/
theorem FiveThreeOrientedCheckerboardData.inserted_eq_zero_of_canonicalReading_eq_zero
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ)
    (hreading : data.canonicalInsertedReading inserted = 0) :
    inserted = 0 := by
  let z := scaledAtomRows design *ᵥ inserted
  have hscaled : data.canonicalScaledVector inserted = 0 := by
    funext slot
    rw [data.canonicalScaledVector_eq inserted slot, hreading]
    simp
  have hz : z = 0 := by
    funext label
    let slot := data.relabel.symm label
    have hcoord := congrFun hscaled slot
    have hsign : fiveThreeOrientation data.explicitRows slot ≠ 0 := by
      have hsquare := selectionClassOrientationFactor_sq
        data.explicitRows.signBeta_sq data.explicitRows.signGamma_sq
        data.explicitRows.betaMemberSign_sq data.explicitRows.gammaMemberSign_sq slot
      have hsquare' : (fiveThreeOrientation data.explicitRows slot)^2 = 1 := by
        simpa only [fiveThreeOrientation] using hsquare
      intro hzero
      rw [hzero, zero_pow (by norm_num)] at hsquare'
      norm_num at hsquare'
    change fiveThreeOrientation data.explicitRows slot
        * z (data.relabel slot) = 0 at hcoord
    rw [Equiv.apply_symm_apply] at hcoord
    exact (mul_eq_zero.mp hcoord).resolve_left hsign
  have hpull := congrArg
    (fun vector => (scaledAtomRows design)ᵀ *ᵥ vector) hz
  rw [Matrix.mulVec_mulVec, transpose_mul_scaledAtomRows,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hpull
  exact hpull

/-- The actual singleton target admits no nonzero profile-silent velocity. -/
theorem FiveThreeOrientedCheckerboardData.velocity_eq_zero_of_targetZero_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 0)
        velocity active = 0) :
    velocity = 0 :=
  data.inserted_eq_zero_of_canonicalReading_eq_zero velocity
    (data.canonicalReading_eq_zero_of_targetZero_profile velocity hprofile)

/-- The first beta-class target admits no nonzero profile-silent velocity. -/
theorem FiveThreeOrientedCheckerboardData.velocity_eq_zero_of_targetOne_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 1)
        velocity active = 0) :
    velocity = 0 :=
  data.inserted_eq_zero_of_canonicalReading_eq_zero velocity
    (data.canonicalReading_eq_zero_of_targetOne_profile velocity hprofile)

/-- The second beta-class target admits no nonzero profile-silent velocity. -/
theorem FiveThreeOrientedCheckerboardData.velocity_eq_zero_of_targetTwo_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 2)
        velocity active = 0) :
    velocity = 0 :=
  data.inserted_eq_zero_of_canonicalReading_eq_zero velocity
    (data.canonicalReading_eq_zero_of_targetTwo_profile velocity hprofile)

/-- The first gamma-class target admits no nonzero profile-silent velocity. -/
theorem FiveThreeOrientedCheckerboardData.velocity_eq_zero_of_targetThree_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 3)
        velocity active = 0) :
    velocity = 0 :=
  data.inserted_eq_zero_of_canonicalReading_eq_zero velocity
    (data.canonicalReading_eq_zero_of_targetThree_profile velocity hprofile)

/-- The second gamma-class target admits no nonzero profile-silent velocity. -/
theorem FiveThreeOrientedCheckerboardData.velocity_eq_zero_of_targetFour_profile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel (data.relabel 4)
        velocity active = 0) :
    velocity = 0 :=
  data.inserted_eq_zero_of_canonicalReading_eq_zero velocity
    (data.canonicalReading_eq_zero_of_targetFour_profile velocity hprofile)

/-- **NO CLASSIFIED PRIMITIVE `(5,3)` TIE HAS A NONZERO PROFILE-SILENT
SPLIT VELOCITY, AT ANY TARGET ATOM.**  This invariant capstone eliminates
the five canonical target cases behind the checkerboard relabelling. -/
theorem FiveThreeOrientedCheckerboardData.velocity_eq_zero_of_fullSplitProfile
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (target : Fin 5) (velocity : Fin 3 → ℝ)
    (hprofile : ∀ active : Fin 8,
      fiveThreeFullSplitDetProfile design data.relabel target velocity active = 0) :
    velocity = 0 := by
  have hcanonical : ∀ slot : Fin 5,
      (∀ active : Fin 8,
        fiveThreeFullSplitDetProfile design data.relabel (data.relabel slot)
          velocity active = 0) → velocity = 0 := by
    intro slot hslot
    fin_cases slot
    · exact data.velocity_eq_zero_of_targetZero_profile velocity hslot
    · exact data.velocity_eq_zero_of_targetOne_profile velocity hslot
    · exact data.velocity_eq_zero_of_targetTwo_profile velocity hslot
    · exact data.velocity_eq_zero_of_targetThree_profile velocity hslot
    · exact data.velocity_eq_zero_of_targetFour_profile velocity hslot
  apply hcanonical (data.relabel.symm target)
  simpa only [Equiv.apply_symm_apply] using hprofile

/-- **NO BASE CHART TANGENT CAN HIDE A NONZERO FULL SPLIT ON BOTH SIGNS.**

For the actual stationary rows of a classified primitive `(5,3)` tie, if
both unequal signed split systems are nonpositive on all eight active
triples, then the physical split velocity is zero.  This combines stationary
balance with the all-target null-span theorem above. -/
theorem FiveThreeOrientedCheckerboardData.velocity_eq_zero_of_twoSided_nonpos
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (directionWeight : Fin 5 → ℝ)
    (htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix directionWeight)
    (target : Fin 5) (velocity : Fin 3 → ℝ)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor)
    (hplusNonpos : ∀ active,
      fiveThreeActiveDeterminantScale design data.relabel active
        * (chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight
          + plusFactor * fiveThreeFullSplitDetProfile
              design data.relabel target velocity active) ≤ 0)
    (hminusNonpos : ∀ active,
      fiveThreeActiveDeterminantScale design data.relabel active
        * (chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight
          - minusFactor * fiveThreeFullSplitDetProfile
              design data.relabel target velocity active) ≤ 0) :
    velocity = 0 := by
  have hprofile := fiveThreeFullSplitDetProfile_eq_zero_of_twoSided_nonpos
    design data.isTie data.isPrimitive data.relabel data.canonicalPattern
      data.multiplier data.tightRow data.stationary data.multiplier_pos
      directionMatrix directionWeight htangent target velocity
      hplusFactor hminusFactor hplusNonpos hminusNonpos
  exact data.velocity_eq_zero_of_fullSplitProfile target velocity hprofile

/-- **ONE-SIDED SATURATION IS THE COMMON ZERO-SLOPE TANGENT SPACE.**
If every active determinant slope of a chart tangent is nonpositive, the
strictly positive stationary balance forces every one of the eight slopes to
vanish.  This is the exact tangent condition left after the transverse split
share has been shown to be zero. -/
theorem FiveThreeOrientedCheckerboardData.chartTangentSlope_eq_zero_of_nonpos
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (directionWeight : Fin 5 → ℝ)
    (htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix directionWeight)
    (hnonpos : ∀ active,
      fiveThreeActiveDeterminantScale design data.relabel active
        * chartTangentSlope (data.tightRow active)
            directionMatrix directionWeight ≤ 0) :
    ∀ active, chartTangentSlope (data.tightRow active)
      directionMatrix directionWeight = 0 := by
  have hslopeNonpos : ∀ active,
      chartTangentSlope (data.tightRow active)
        directionMatrix directionWeight ≤ 0 := by
    intro active
    have hscale := fiveThreeActiveDeterminantScale_pos
      design data.isTie data.isPrimitive data.relabel data.canonicalPattern active
    nlinarith [hnonpos active]
  have hbalanced : IsChartBalancedMultiplier (projectionOfDesign design)
      (Finset.univ : Finset (Fin 8)) data.multiplier data.tightRow :=
    (isChartBalancedMultiplier_iff data.stationary.isSymmetric
      data.stationary.isIdempotent
      (size_pos_of_isChartStationaryData data.stationary)
      data.stationary.activeWeight_nonneg
      data.stationary.activeWeight_sum_one
      data.stationary.tightDir_unit).mpr
        ⟨data.stationary.assembly_diagonal,
          data.stationary.assembly_commutes⟩
  have hsum : ∑ active : Fin 8,
      data.multiplier active
        * chartTangentSlope (data.tightRow active)
            directionMatrix directionWeight = 0 := by
    simpa using hbalanced.2.2 directionMatrix directionWeight htangent
  have hnegNonneg : ∀ active ∈ (Finset.univ : Finset (Fin 8)),
      0 ≤ -(data.multiplier active
        * chartTangentSlope (data.tightRow active)
            directionMatrix directionWeight) := by
    intro active _
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (data.multiplier_pos active).le (hslopeNonpos active))
  have hnegSum : ∑ active ∈ (Finset.univ : Finset (Fin 8)),
      -(data.multiplier active
        * chartTangentSlope (data.tightRow active)
            directionMatrix directionWeight) = 0 := by
    rw [Finset.sum_neg_distrib]
    simpa using congrArg Neg.neg hsum
  intro active
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnegNonneg).mp
    hnegSum active (Finset.mem_univ active)
  have hproduct : data.multiplier active
      * chartTangentSlope (data.tightRow active)
          directionMatrix directionWeight = 0 := by
    linarith
  exact (mul_eq_zero.mp hproduct).resolve_left
    (data.multiplier_pos active).ne'

/-- **TWO ACTUAL NONPOSITIVE DETERMINANT LIMITS FORCE ZERO SPLIT
VELOCITY.**  This is the common-subsequence interface: once the kept and
dropped determinant quotients have the two signed stationary limits, no
nonzero limiting split direction can survive. -/
theorem FiveThreeOrientedCheckerboardData.velocity_eq_zero_of_tendsto_twoSidedDet
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (directionWeight : Fin 5 → ℝ)
    (htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix directionWeight)
    (target : Fin 5) (velocity : Fin 3 → ℝ)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (keptDet droppedDet : Fin 8 → ℕ → ℝ)
    (hkeptLimit : ∀ active, Tendsto
      (fun n => keptDet active n / scale n) atTop
      (nhds (fiveThreeActiveDeterminantScale design data.relabel active
        * (chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight
          + plusFactor * fiveThreeFullSplitDetProfile
              design data.relabel target velocity active))))
    (hdroppedLimit : ∀ active, Tendsto
      (fun n => droppedDet active n / scale n) atTop
      (nhds (fiveThreeActiveDeterminantScale design data.relabel active
        * (chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight
          - minusFactor * fiveThreeFullSplitDetProfile
              design data.relabel target velocity active))))
    (hkeptNonpos : ∀ active, ∀ᶠ n in atTop, keptDet active n ≤ 0)
    (hdroppedNonpos : ∀ active, ∀ᶠ n in atTop, droppedDet active n ≤ 0) :
    velocity = 0 := by
  have hprofile := fiveThreeFullSplitDetProfile_eq_zero_of_tendsto_twoSidedDet
    design data.isTie data.isPrimitive data.relabel data.canonicalPattern
      data.multiplier data.tightRow data.stationary data.multiplier_pos
      directionMatrix directionWeight htangent target velocity
      hplusFactor hminusFactor hscalePos keptDet droppedDet
      hkeptLimit hdroppedLimit hkeptNonpos hdroppedNonpos
  exact data.velocity_eq_zero_of_fullSplitProfile target velocity hprofile

/-- If the normalized difference in the preceding determinant limits is a
scalar multiple of a unit split direction, then its scalar split share is
zero.  Thus every surviving near-parallel tie sequence is tangent, to first
order, to the five-point tie family rather than transverse to the merge face. -/
theorem FiveThreeOrientedCheckerboardData.splitRatio_eq_zero_of_tendsto_twoSidedDet
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (directionMatrix : Matrix (Fin 5) (Fin 5) ℝ)
    (directionWeight : Fin 5 → ℝ)
    (htangent : IsChartTangent (projectionOfDesign design)
      directionMatrix directionWeight)
    (target : Fin 5) (velocity : Fin 3 → ℝ)
    (hvelocityUnit : velocity ⬝ᵥ velocity = 1)
    (splitRatio : ℝ)
    {plusFactor minusFactor : ℝ}
    (hplusFactor : 0 < plusFactor) (hminusFactor : 0 < minusFactor)
    {scale : ℕ → ℝ} (hscalePos : ∀ n, 0 < scale n)
    (keptDet droppedDet : Fin 8 → ℕ → ℝ)
    (hkeptLimit : ∀ active, Tendsto
      (fun n => keptDet active n / scale n) atTop
      (nhds (fiveThreeActiveDeterminantScale design data.relabel active
        * (chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight
          + plusFactor * fiveThreeFullSplitDetProfile
              design data.relabel target (splitRatio • velocity) active))))
    (hdroppedLimit : ∀ active, Tendsto
      (fun n => droppedDet active n / scale n) atTop
      (nhds (fiveThreeActiveDeterminantScale design data.relabel active
        * (chartTangentSlope (data.tightRow active)
              directionMatrix directionWeight
          - minusFactor * fiveThreeFullSplitDetProfile
              design data.relabel target (splitRatio • velocity) active))))
    (hkeptNonpos : ∀ active, ∀ᶠ n in atTop, keptDet active n ≤ 0)
    (hdroppedNonpos : ∀ active, ∀ᶠ n in atTop, droppedDet active n ≤ 0) :
    splitRatio = 0 := by
  have hscaled := data.velocity_eq_zero_of_tendsto_twoSidedDet
    directionMatrix directionWeight htangent target (splitRatio • velocity)
      hplusFactor hminusFactor hscalePos keptDet droppedDet
      hkeptLimit hdroppedLimit hkeptNonpos hdroppedNonpos
  have hvelocity : velocity ≠ 0 := by
    intro hzero
    rw [hzero, dotProduct_zero] at hvelocityUnit
    norm_num at hvelocityUnit
  exact (smul_eq_zero.mp hscaled).resolve_right hvelocity

end Gtz
