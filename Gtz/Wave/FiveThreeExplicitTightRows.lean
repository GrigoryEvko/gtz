/-
# Normalize the explicit sharp null rows into primal chart-tight directions

Strong stationarity quantifies over every tight selection.  We may therefore
choose the explicit class-null rows rather than compare them with an arbitrary
eigenvector.  This module supplies the generic support, nonzero, local-kernel,
and normalization bridges needed for that choice.
-/
import Gtz.Wave.FiveThreeClassNullSemantic
import Gtz.Design.TightAntecedentMining

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- Any nonzero supported local zero-eigenvector normalizes to a chart-tight
direction at value zero. -/
theorem isChartTightDirection_normalizedDirection_of_localKernel
    {size : ℕ} {projection : Matrix (Fin size) (Fin size) ℝ}
    {weight : Fin size → ℝ} {selected : Finset (Fin size)}
    {raw : Fin size → ℝ} (hrawNe : raw ≠ 0)
    (hsupport : ∀ label, label ∉ selected → raw label = 0)
    (hlocal : ∀ label ∈ selected,
      (chartStationaryGap projection weight *ᵥ raw) label = 0) :
    IsChartTightDirection projection weight 0 selected
      (normalizedDirection raw) := by
  refine ⟨normalizedDirection_isUnit raw hrawNe, ?_, ?_⟩
  · intro label houtside
    rw [normalizedDirection, Pi.smul_apply, smul_eq_mul,
      hsupport label houtside, mul_zero]
  · intro label hlabel
    rw [normalizedDirection, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, hlocal label hlabel, mul_zero, zero_mul]

/-- Relabeling preserves the support of a signed canonical vector. -/
theorem selectionRelabeledOrientedVector_support
    (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (selected : Finset (Fin 5)) (vector : Fin 5 → ℝ)
    (hsupport : ∀ label, label ∉ selected → vector label = 0) :
    ∀ label, label ∉ selected.map relabel.toEmbedding →
      selectionRelabeledOrientedVector relabel signBeta signGamma
        betaMemberSign gammaMemberSign vector label = 0 := by
  classical
  intro label houtside
  have hslot : relabel.symm label ∉ selected := by
    intro hmem
    apply houtside
    rw [Finset.mem_map]
    exact ⟨relabel.symm label, hmem, by simp⟩
  rw [selectionRelabeledOrientedVector, hsupport _ hslot, mul_zero]

/-- Co-root descaling preserves that relabeled support. -/
theorem coRootDescale_selectionRelabeledOrientedVector_support
    (sharp : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (selected : Finset (Fin 5)) (vector : Fin 5 → ℝ)
    (hsupport : ∀ label, label ∉ selected → vector label = 0) :
    ∀ label, label ∉ selected.map relabel.toEmbedding →
      coRootDescale sharp (selectionRelabeledOrientedVector relabel
        signBeta signGamma betaMemberSign gammaMemberSign vector) label = 0 := by
  intro label houtside
  rw [coRootDescale,
    selectionRelabeledOrientedVector_support relabel signBeta signGamma
      betaMemberSign gammaMemberSign selected vector hsupport label houtside,
    zero_div]

/-- A nonzero canonical slot remains nonzero after signing, relabeling, and
co-root descaling. -/
theorem coRootDescale_selectionRelabeledOrientedVector_ne_zero
    (sharp : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (vector : Fin 5 → ℝ) (slot : Fin 5) (hslot : vector slot ≠ 0) :
    coRootDescale sharp (selectionRelabeledOrientedVector relabel
      signBeta signGamma betaMemberSign gammaMemberSign vector) ≠ 0 := by
  have hfactorSq := selectionClassOrientationFactor_sq
    hsBeta hsGamma hbetaMemberSq hgammaMemberSq slot
  have hfactorNe : selectionClassOrientationFactor signBeta signGamma
      betaMemberSign gammaMemberSign slot ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hfactorSq
    norm_num at hfactorSq
  have horientedNe : selectionClassOrientationFactor signBeta signGamma
      betaMemberSign gammaMemberSign slot * vector slot ≠ 0 :=
    mul_ne_zero hfactorNe hslot
  have hrootNe : coRoot sharp (relabel slot) ≠ 0 :=
    ne_of_gt (coRoot_pos sharp (by norm_num) (relabel slot))
  intro hzero
  have hat := congrFun hzero (relabel slot)
  rw [coRootDescale, selectionRelabeledOrientedVector] at hat
  simp only [Equiv.symm_apply_apply] at hat
  exact (div_ne_zero horientedNe hrootNe) hat

/-- A local sharp co-reading kernel becomes a local primal chart kernel after
co-root descaling. -/
theorem chartStationaryGap_coRootDescale_localKernel_of_sharp
    (design : WeightedDesign 5 3) (dual : NaimarkDual design 2)
    (frame : SharpFrame dual) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (selected : Finset (Fin 5)) (vector : Fin 5 → ℝ)
    (hlocal : ∀ label ∈ selected,
      (coPairingGap (naimarkSharpDesign frame (by norm_num)) *ᵥ
        selectionRelabeledOrientedVector relabel signBeta signGamma
          betaMemberSign gammaMemberSign vector) (relabel label) = 0) :
    ∀ label ∈ selected,
      (chartStationaryGap (projectionOfDesign design) design.weight *ᵥ
        coRootDescale (naimarkSharpDesign frame (by norm_num))
          (selectionRelabeledOrientedVector relabel signBeta signGamma
            betaMemberSign gammaMemberSign vector)) (relabel label) = 0 := by
  intro label hlabel
  have happly := congrFun
    (chartStationaryGap_mulVec_coRootDescale
      design dual frame (by norm_num)
        (selectionRelabeledOrientedVector relabel signBeta signGamma
          betaMemberSign gammaMemberSign vector)) (relabel label)
  rw [hlocal label hlabel, mul_zero] at happly
  exact happly

/-- **THE GENERIC EXPLICIT SHARP NULL ROW GIVES A PRIMAL TIGHT DIRECTION.** -/
theorem isChartTightDirection_of_explicitSharpNull
    (design : WeightedDesign 5 3) (dual : NaimarkDual design 2)
    (frame : SharpFrame dual) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (hsBeta : signBeta^2 = 1) (hsGamma : signGamma^2 = 1)
    (hbetaMemberSq : betaMemberSign^2 = 1)
    (hgammaMemberSq : gammaMemberSign^2 = 1)
    (selected : Finset (Fin 5)) (vector : Fin 5 → ℝ)
    (hsupport : ∀ label, label ∉ selected → vector label = 0)
    (slot : Fin 5) (hslot : vector slot ≠ 0)
    (hlocal : ∀ label ∈ selected,
      (coPairingGap (naimarkSharpDesign frame (by norm_num)) *ᵥ
        selectionRelabeledOrientedVector relabel signBeta signGamma
          betaMemberSign gammaMemberSign vector) (relabel label) = 0) :
    IsChartTightDirection (projectionOfDesign design) design.weight 0
      (selected.map relabel.toEmbedding)
      (normalizedDirection
        (coRootDescale (naimarkSharpDesign frame (by norm_num))
          (selectionRelabeledOrientedVector relabel signBeta signGamma
            betaMemberSign gammaMemberSign vector))) := by
  let raw := coRootDescale (naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5))
    (selectionRelabeledOrientedVector relabel signBeta signGamma
      betaMemberSign gammaMemberSign vector)
  have hrawNe : raw ≠ 0 :=
    coRootDescale_selectionRelabeledOrientedVector_ne_zero
      (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign
      hsBeta hsGamma hbetaMemberSq hgammaMemberSq vector slot hslot
  have hrawSupport : ∀ label, label ∉ selected.map relabel.toEmbedding →
      raw label = 0 :=
    coRootDescale_selectionRelabeledOrientedVector_support
      (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign
      selected vector hsupport
  have hrawLocal : ∀ label ∈ selected.map relabel.toEmbedding,
      (chartStationaryGap (projectionOfDesign design) design.weight *ᵥ raw) label = 0 := by
    intro actualLabel hactual
    rw [Finset.mem_map] at hactual
    obtain ⟨label, hlabel, rfl⟩ := hactual
    exact chartStationaryGap_coRootDescale_localKernel_of_sharp
      design dual frame relabel signBeta signGamma betaMemberSign gammaMemberSign
      selected vector hlocal label hlabel
  exact isChartTightDirection_normalizedDirection_of_localKernel
    hrawNe hrawSupport hrawLocal

/-- The normalized primal tight row attached to one canonical class-null row. -/
noncomputable def selectionExplicitTightRow
    (sharp : WeightedDesign 5 2) (relabel : Equiv.Perm (Fin 5))
    (signBeta signGamma betaMemberSign gammaMemberSign : ℝ)
    (vector : Fin 5 → ℝ) : Fin 5 → ℝ :=
  normalizedDirection (coRootDescale sharp
    (selectionRelabeledOrientedVector relabel signBeta signGamma
      betaMemberSign gammaMemberSign vector))

/-- The complete explicit tight selection attached to a classified sharp tie. -/
structure FiveThreeExplicitTightRowsData
    (design : WeightedDesign 5 3) (dual : NaimarkDual design 2)
    (frame : SharpFrame dual) (relabel : Equiv.Perm (Fin 5)) where
  a : ℝ
  b : ℝ
  g : ℝ
  signBeta : ℝ
  signGamma : ℝ
  betaMemberSign : ℝ
  gammaMemberSign : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  g_pos : 0 < g
  a_sq : a^2 = selectionAlphaClassExcess
    (naimarkSharpDesign frame (by norm_num)) relabel
  b_sq : b^2 = selectionBetaClassExcess
    (naimarkSharpDesign frame (by norm_num)) relabel
  g_sq : g^2 = selectionGammaClassExcess
    (naimarkSharpDesign frame (by norm_num)) relabel
  class_surface : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2
  signBeta_sq : signBeta^2 = 1
  signGamma_sq : signGamma^2 = 1
  betaMemberSign_sq : betaMemberSign^2 = 1
  gammaMemberSign_sq : gammaMemberSign^2 = 1
  coPairing_table : ∀ first second : Fin 5,
    selectionClassReadingScale a b g
        * coPairing (naimarkSharpDesign frame (by norm_num))
          (relabel first) (relabel second)
      = selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign first
        * selectionClassOrientationFactor signBeta signGamma
            betaMemberSign gammaMemberSign second
        * selectionClassClearedReadingGram a b g
            (selectionStratumClass first) (selectionStratumClass second)
  tight013 : IsChartTightDirection (projectionOfDesign design) design.weight 0
    (({0, 1, 3} : Finset (Fin 5)).map relabel.toEmbedding)
    (selectionExplicitTightRow (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign (selectionNull013 a b g))
  tight014 : IsChartTightDirection (projectionOfDesign design) design.weight 0
    (({0, 1, 4} : Finset (Fin 5)).map relabel.toEmbedding)
    (selectionExplicitTightRow (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign (selectionNull014 a b g))
  tight023 : IsChartTightDirection (projectionOfDesign design) design.weight 0
    (({0, 2, 3} : Finset (Fin 5)).map relabel.toEmbedding)
    (selectionExplicitTightRow (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign (selectionNull023 a b g))
  tight024 : IsChartTightDirection (projectionOfDesign design) design.weight 0
    (({0, 2, 4} : Finset (Fin 5)).map relabel.toEmbedding)
    (selectionExplicitTightRow (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign (selectionNull024 a b g))
  tight123 : IsChartTightDirection (projectionOfDesign design) design.weight 0
    (({1, 2, 3} : Finset (Fin 5)).map relabel.toEmbedding)
    (selectionExplicitTightRow (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign (selectionNull123 a b g))
  tight124 : IsChartTightDirection (projectionOfDesign design) design.weight 0
    (({1, 2, 4} : Finset (Fin 5)).map relabel.toEmbedding)
    (selectionExplicitTightRow (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign (selectionNull124 a b g))
  tight134 : IsChartTightDirection (projectionOfDesign design) design.weight 0
    (({1, 3, 4} : Finset (Fin 5)).map relabel.toEmbedding)
    (selectionExplicitTightRow (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign (selectionNull134 a b g))
  tight234 : IsChartTightDirection (projectionOfDesign design) design.weight 0
    (({2, 3, 4} : Finset (Fin 5)).map relabel.toEmbedding)
    (selectionExplicitTightRow (naimarkSharpDesign frame (by norm_num)) relabel
      signBeta signGamma betaMemberSign gammaMemberSign (selectionNull234 a b g))

/-- **EVERY CLASSIFIED SHARP TIE SUPPLIES ALL EIGHT EXPLICIT PRIMAL TIGHT ROWS.** -/
theorem exists_fiveThreeExplicitTightRowsData
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4}) :
    Nonempty (FiveThreeExplicitTightRowsData design dual frame relabel) := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie frame (by norm_num) htie
  obtain ⟨a, b, g, signBeta, signGamma, betaMemberSign, gammaMemberSign,
      ha, hb, hg, ha2, hb2, hg2, hchart, hsBeta, hsGamma,
      hbetaMemberSq, hgammaMemberSq, htable⟩ :=
    exists_coPairing_allClass_readings
      sharp htieSharp relabel halpha hbeta hgamma
  obtain ⟨hlocal013, hlocal014, hlocal023, hlocal024,
      hlocal123, hlocal124, hlocal134, hlocal234⟩ :=
    coPairingGap_eight_relabeledOriented_localKernels
      sharp relabel a b g signBeta signGamma betaMemberSign gammaMemberSign
      ha hb hg hchart hsBeta hsGamma hbetaMemberSq hgammaMemberSq htable
  have hs013 : ∀ label, label ∉ ({0, 1, 3} : Finset (Fin 5)) →
      selectionNull013 a b g label = 0 := by
    intro label hlabel
    fin_cases label <;> simp [selectionNull013] at hlabel ⊢
  have hs014 : ∀ label, label ∉ ({0, 1, 4} : Finset (Fin 5)) →
      selectionNull014 a b g label = 0 := by
    intro label hlabel
    fin_cases label <;> simp [selectionNull014] at hlabel ⊢
  have hs023 : ∀ label, label ∉ ({0, 2, 3} : Finset (Fin 5)) →
      selectionNull023 a b g label = 0 := by
    intro label hlabel
    fin_cases label <;> simp [selectionNull023] at hlabel ⊢
  have hs024 : ∀ label, label ∉ ({0, 2, 4} : Finset (Fin 5)) →
      selectionNull024 a b g label = 0 := by
    intro label hlabel
    fin_cases label <;> simp [selectionNull024] at hlabel ⊢
  have hs123 : ∀ label, label ∉ ({1, 2, 3} : Finset (Fin 5)) →
      selectionNull123 a b g label = 0 := by
    intro label hlabel
    fin_cases label <;> simp [selectionNull123] at hlabel ⊢
  have hs124 : ∀ label, label ∉ ({1, 2, 4} : Finset (Fin 5)) →
      selectionNull124 a b g label = 0 := by
    intro label hlabel
    fin_cases label <;> simp [selectionNull124] at hlabel ⊢
  have hs134 : ∀ label, label ∉ ({1, 3, 4} : Finset (Fin 5)) →
      selectionNull134 a b g label = 0 := by
    intro label hlabel
    fin_cases label <;> simp [selectionNull134] at hlabel ⊢
  have hs234 : ∀ label, label ∉ ({2, 3, 4} : Finset (Fin 5)) →
      selectionNull234 a b g label = 0 := by
    intro label hlabel
    fin_cases label <;> simp [selectionNull234] at hlabel ⊢
  have hzeroNe : selectionNull013 a b g 0 ≠ 0 := by
    simp only [selectionNull013]
    exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by positivity)
  have hone123 : selectionNull123 a b g 3 ≠ 0 := by simp [selectionNull123]
  have hone124 : selectionNull124 a b g 4 ≠ 0 := by simp [selectionNull124]
  have hone134 : selectionNull134 a b g 1 ≠ 0 := by simp [selectionNull134]
  have hone234 : selectionNull234 a b g 2 ≠ 0 := by simp [selectionNull234]
  refine ⟨{
    a := a, b := b, g := g,
    signBeta := signBeta, signGamma := signGamma,
    betaMemberSign := betaMemberSign, gammaMemberSign := gammaMemberSign,
    a_pos := ha, b_pos := hb, g_pos := hg,
    a_sq := ha2, b_sq := hb2, g_sq := hg2, class_surface := hchart,
    signBeta_sq := hsBeta, signGamma_sq := hsGamma,
    betaMemberSign_sq := hbetaMemberSq,
    gammaMemberSign_sq := hgammaMemberSq,
    coPairing_table := htable,
    tight013 := ?_, tight014 := ?_, tight023 := ?_, tight024 := ?_,
    tight123 := ?_, tight124 := ?_, tight134 := ?_, tight234 := ?_ }⟩
  · simpa only [selectionExplicitTightRow, sharp] using
      isChartTightDirection_of_explicitSharpNull design dual frame relabel
        signBeta signGamma betaMemberSign gammaMemberSign
        hsBeta hsGamma hbetaMemberSq hgammaMemberSq
        {0, 1, 3} (selectionNull013 a b g) hs013 0 hzeroNe hlocal013
  · simpa only [selectionExplicitTightRow, sharp] using
      isChartTightDirection_of_explicitSharpNull design dual frame relabel
        signBeta signGamma betaMemberSign gammaMemberSign
        hsBeta hsGamma hbetaMemberSq hgammaMemberSq
        {0, 1, 4} (selectionNull014 a b g) hs014 0 hzeroNe hlocal014
  · simpa only [selectionExplicitTightRow, sharp] using
      isChartTightDirection_of_explicitSharpNull design dual frame relabel
        signBeta signGamma betaMemberSign gammaMemberSign
        hsBeta hsGamma hbetaMemberSq hgammaMemberSq
        {0, 2, 3} (selectionNull023 a b g) hs023 0 hzeroNe hlocal023
  · simpa only [selectionExplicitTightRow, sharp] using
      isChartTightDirection_of_explicitSharpNull design dual frame relabel
        signBeta signGamma betaMemberSign gammaMemberSign
        hsBeta hsGamma hbetaMemberSq hgammaMemberSq
        {0, 2, 4} (selectionNull024 a b g) hs024 0 hzeroNe hlocal024
  · simpa only [selectionExplicitTightRow, sharp] using
      isChartTightDirection_of_explicitSharpNull design dual frame relabel
        signBeta signGamma betaMemberSign gammaMemberSign
        hsBeta hsGamma hbetaMemberSq hgammaMemberSq
        {1, 2, 3} (selectionNull123 a b g) hs123 3 hone123 hlocal123
  · simpa only [selectionExplicitTightRow, sharp] using
      isChartTightDirection_of_explicitSharpNull design dual frame relabel
        signBeta signGamma betaMemberSign gammaMemberSign
        hsBeta hsGamma hbetaMemberSq hgammaMemberSq
        {1, 2, 4} (selectionNull124 a b g) hs124 4 hone124 hlocal124
  · simpa only [selectionExplicitTightRow, sharp] using
      isChartTightDirection_of_explicitSharpNull design dual frame relabel
        signBeta signGamma betaMemberSign gammaMemberSign
        hsBeta hsGamma hbetaMemberSq hgammaMemberSq
        {1, 3, 4} (selectionNull134 a b g) hs134 1 hone134 hlocal134
  · simpa only [selectionExplicitTightRow, sharp] using
      isChartTightDirection_of_explicitSharpNull design dual frame relabel
        signBeta signGamma betaMemberSign gammaMemberSign
        hsBeta hsGamma hbetaMemberSq hgammaMemberSq
        {2, 3, 4} (selectionNull234 a b g) hs234 2 hone234 hlocal234

end Gtz
