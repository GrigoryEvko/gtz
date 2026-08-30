/-
# The two class-swapped fixed five-three multipliers

Interchanging the beta and gamma doubleton classes turns the canonical
`(0,1)` and `(0,2)` commutators into the fixed-elimination row.  This gives
the remaining exact formulas for `nu6` and `nu7`.
-/
import Gtz.Wave.FiveThreeFixedSemantic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 30000

namespace Gtz

open Matrix

/-- The `(0,1)` commutator is the class-swapped fixed aggregate row. -/
theorem fiveThreeCanonicalRawCommutator_zero_one_fixed_factor
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    let c0 := coRoot sharp (relabel 0)
    let c1 := coRoot sharp (relabel 1)
    let nu := stationary.rawMultiplier
    data.a*c0*c1*fiveThreeCanonicalRawCommutator stationary 0 1
      = data.b
        *(-2*data.a^2*data.g^2*c0^2*(nu 0+nu 1)
          +2*data.a^2*data.g^2*c1^2*(nu 0+nu 1+nu 2+nu 3)
          -2*data.g^2*c0^2*(nu 4+nu 5)+c0^2*nu 6) := by
  dsimp only
  have hscaleNe : selectionClassReadingScale data.a data.b data.g ≠ 0 :=
    (selectionClassReadingScale_pos
      data.a_pos data.b_pos data.g_pos data.class_surface).ne'
  have hrootNe : ∀ slot : Fin 5,
      coRoot (naimarkSharpDesign frame (by norm_num)) (relabel slot) ≠ 0 :=
    fun slot => ne_of_gt (coRoot_pos (naimarkSharpDesign frame (by norm_num))
      (by norm_num) (relabel slot))
  have haNe : data.a ≠ 0 := data.a_pos.ne'
  have hDNe : 16*data.b^2*data.g^2-1 ≠ 0 := by
    intro hzero
    apply hscaleNe
    rw [selectionClassReadingScale, hzero, mul_zero]
  rw [fiveThreeCanonicalRawCommutator, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_five]
  simp_rw [fiveThreeCanonicalProjection_apply data]
  simp_rw [fiveThreeCanonicalRawAssembly_apply stationary]
  simp [Fin.sum_univ_five, Fin.sum_univ_eight, fiveThreeCanonicalNullRow,
    selectionNull013, selectionNull014, selectionNull023, selectionNull024,
    selectionNull123, selectionNull124, selectionNull134, selectionNull234,
    selectionClassClearedReadingGram, selectionClassReadingScale,
    selectionClassReadingAA, selectionClassReadingAB, selectionClassReadingAG,
    selectionClassReadingBB, selectionClassReadingBG, selectionStratumClass,
    Matrix.one_apply]
  field_simp [hscaleNe, hrootNe, haNe, hDNe]
  ring

theorem fiveThreeRawStationary_comm_zero_one_fixed_aggregate
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    let c0 := coRoot sharp (relabel 0)
    let c1 := coRoot sharp (relabel 1)
    let nu := stationary.rawMultiplier
    (-2*data.a^2*data.g^2*c0^2*(nu 0+nu 1)
      +2*data.a^2*data.g^2*c1^2*(nu 0+nu 1+nu 2+nu 3)
      -2*data.g^2*c0^2*(nu 4+nu 5)+c0^2*nu 6 = 0) := by
  dsimp only
  have hfactor := fiveThreeCanonicalRawCommutator_zero_one_fixed_factor stationary
  have hzero : fiveThreeCanonicalRawCommutator stationary 0 1 = 0 := by
    rw [fiveThreeCanonicalRawCommutator_eq_zero stationary]
    rfl
  rw [hzero] at hfactor
  dsimp only at hfactor
  have hproduct : data.b
      *(-2*data.a^2*data.g^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *(stationary.rawMultiplier 0+stationary.rawMultiplier 1)
        +2*data.a^2*data.g^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 1)^2
          *(stationary.rawMultiplier 0+stationary.rawMultiplier 1
            +stationary.rawMultiplier 2+stationary.rawMultiplier 3)
        -2*data.g^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *(stationary.rawMultiplier 4+stationary.rawMultiplier 5)
        +coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *stationary.rawMultiplier 6) = 0 := by
    ring_nf at hfactor ⊢
    exact hfactor.symm
  exact (mul_eq_zero.mp hproduct).resolve_left data.b_pos.ne'

/-- Exact formula for the first fixed gamma-pair triple. -/
theorem fiveThreeRawStationary_fixed_six_formula
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4})
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    stationary.rawMultiplier 6
      = design.weight (relabel 2)
          *(design.weight (relabel 3)+design.weight (relabel 4))
        /(5*(design.weight (relabel 0)+design.weight (relabel 3)
          +design.weight (relabel 4))) := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  let c0 := coRoot sharp (relabel 0)
  let c1 := coRoot sharp (relabel 3)
  let c2 := coRoot sharp (relabel 4)
  let c3 := coRoot sharp (relabel 1)
  let c4 := coRoot sharp (relabel 2)
  let nu := stationary.rawMultiplier
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie frame (by norm_num) htie
  obtain ⟨hclassA, hclassB, hclassG⟩ :=
    selectionClass_leverage_laws sharp htieSharp relabel halpha hbeta hgamma
  have hA : (2*data.a^2+1)*design.weight (relabel 0) = 1 := by
    rw [data.a_sq]
    simpa only [selectionAlphaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassA
  have hB : (2*data.g^2+1)
      *(design.weight (relabel 3)+design.weight (relabel 4)) = 1 := by
    rw [data.g_sq]
    simpa only [selectionGammaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassG
  have hG : (2*data.b^2+1)
      *(design.weight (relabel 1)+design.weight (relabel 2)) = 1 := by
    rw [data.b_sq]
    simpa only [selectionBetaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassB
  have hsumRelabel : ∑ slot : Fin 5, design.weight (relabel slot) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact design.weight_sum_one
  have hsum : design.weight (relabel 0)+design.weight (relabel 3)
      +design.weight (relabel 4)+design.weight (relabel 1)
      +design.weight (relabel 2) = 1 := by
    rw [Fin.sum_univ_five] at hsumRelabel
    linarith
  have hc (slot : Fin 5) :
      coRoot sharp (relabel slot)^2 = 1-design.weight (relabel slot) := by
    simpa only [sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel slot)
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ :=
    fiveThreeRawStationary_cleared_diagonals stationary
  have h0' : 20*data.a^2*data.g^2*data.b^2
      *(nu 0+nu 1+nu 2+nu 3) = c0^2 := by
    dsimp only [nu, c0]
    ring_nf at hd0 ⊢
    exact hd0
  have h1' : 5*data.b^2*(nu 0+nu 2)
      +20*data.g^2*data.b^2*(nu 6+nu 7)+5*nu 4 = c1^2 := by
    dsimp only [nu, c1]
    ring_nf at hd3 ⊢
    exact hd3
  have h2' : 5*data.b^2*((nu 0+nu 1+nu 2+nu 3)-(nu 0+nu 2))
      +20*data.g^2*data.b^2*(nu 6+nu 7)+5*nu 5 = c2^2 := by
    dsimp only [nu, c2]
    ring_nf at hd4 ⊢
    exact hd4
  have h3' : 5*data.g^2*(nu 0+nu 1)+5*nu 6
      +20*data.g^2*data.b^2*(nu 4+nu 5) = c3^2 := by
    dsimp only [nu, c3]
    ring_nf at hd1 ⊢
    exact hd1
  have h4' : 5*data.g^2*((nu 0+nu 1+nu 2+nu 3)-(nu 0+nu 1))+5*nu 7
      +20*data.g^2*data.b^2*(nu 4+nu 5) = c4^2 := by
    dsimp only [nu, c4]
    ring_nf at hd2 ⊢
    exact hd2
  have hclassSwap : data.a^2+data.g^2+data.b^2+1
      = 4*data.a^2*data.g^2*data.b^2 := by
    nlinarith [data.class_surface]
  exact fiveThreeFixed_eq_weight_of_system
    (sq_pos_of_pos data.a_pos) (sq_pos_of_pos data.g_pos)
    (sq_pos_of_pos data.b_pos)
    (sq_pos_of_pos (coRoot_pos sharp (by norm_num) (relabel 0))) hclassSwap
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 3))
    (design.weight_pos (relabel 4)) (design.weight_pos (relabel 1))
    (design.weight_pos (relabel 2)) hsum hA hB hG
    (hc 0) (hc 3) (hc 4) (hc 1) (hc 2)
    h0' h1' h2' h3' h4'
    (fiveThreeRawStationary_comm_zero_one_fixed_aggregate stationary)

theorem fiveThreeRawStationary_fixed_six_pos
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4})
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    0 < stationary.rawMultiplier 6 := by
  rw [fiveThreeRawStationary_fixed_six_formula
    design htie dual frame relabel halpha hbeta hgamma data stationary]
  exact fiveThreeFixed_weight_formula_pos
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 3))
    (design.weight_pos (relabel 4)) (design.weight_pos (relabel 2))

/-- The `(0,2)` commutator is the member-swapped class-exchange row. -/
theorem fiveThreeCanonicalRawCommutator_zero_two_fixed_factor
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    let c0 := coRoot sharp (relabel 0)
    let c2 := coRoot sharp (relabel 2)
    let nu := stationary.rawMultiplier
    data.a*c0*c2*fiveThreeCanonicalRawCommutator stationary 0 2
      = data.b
        *(-2*data.a^2*data.g^2*c0^2*(nu 2+nu 3)
          +2*data.a^2*data.g^2*c2^2*(nu 0+nu 1+nu 2+nu 3)
          -2*data.g^2*c0^2*(nu 4+nu 5)+c0^2*nu 7) := by
  dsimp only
  have hscaleNe : selectionClassReadingScale data.a data.b data.g ≠ 0 :=
    (selectionClassReadingScale_pos
      data.a_pos data.b_pos data.g_pos data.class_surface).ne'
  have hrootNe : ∀ slot : Fin 5,
      coRoot (naimarkSharpDesign frame (by norm_num)) (relabel slot) ≠ 0 :=
    fun slot => ne_of_gt (coRoot_pos (naimarkSharpDesign frame (by norm_num))
      (by norm_num) (relabel slot))
  have haNe : data.a ≠ 0 := data.a_pos.ne'
  have hDNe : 16*data.b^2*data.g^2-1 ≠ 0 := by
    intro hzero
    apply hscaleNe
    rw [selectionClassReadingScale, hzero, mul_zero]
  rw [fiveThreeCanonicalRawCommutator, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_five]
  simp_rw [fiveThreeCanonicalProjection_apply data]
  simp_rw [fiveThreeCanonicalRawAssembly_apply stationary]
  simp [Fin.sum_univ_five, Fin.sum_univ_eight, fiveThreeCanonicalNullRow,
    selectionNull013, selectionNull014, selectionNull023, selectionNull024,
    selectionNull123, selectionNull124, selectionNull134, selectionNull234,
    selectionClassClearedReadingGram, selectionClassReadingScale,
    selectionClassReadingAA, selectionClassReadingAB, selectionClassReadingAG,
    selectionClassReadingBB, selectionClassReadingBG, selectionStratumClass,
    Matrix.one_apply]
  field_simp [hscaleNe, hrootNe, haNe, hDNe]
  ring

theorem fiveThreeRawStationary_comm_zero_two_fixed_aggregate
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    let c0 := coRoot sharp (relabel 0)
    let c2 := coRoot sharp (relabel 2)
    let nu := stationary.rawMultiplier
    (-2*data.a^2*data.g^2*c0^2*(nu 2+nu 3)
      +2*data.a^2*data.g^2*c2^2*(nu 0+nu 1+nu 2+nu 3)
      -2*data.g^2*c0^2*(nu 4+nu 5)+c0^2*nu 7 = 0) := by
  dsimp only
  have hfactor := fiveThreeCanonicalRawCommutator_zero_two_fixed_factor stationary
  have hzero : fiveThreeCanonicalRawCommutator stationary 0 2 = 0 := by
    rw [fiveThreeCanonicalRawCommutator_eq_zero stationary]
    rfl
  rw [hzero] at hfactor
  dsimp only at hfactor
  have hproduct : data.b
      *(-2*data.a^2*data.g^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *(stationary.rawMultiplier 2+stationary.rawMultiplier 3)
        +2*data.a^2*data.g^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 2)^2
          *(stationary.rawMultiplier 0+stationary.rawMultiplier 1
            +stationary.rawMultiplier 2+stationary.rawMultiplier 3)
        -2*data.g^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *(stationary.rawMultiplier 4+stationary.rawMultiplier 5)
        +coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *stationary.rawMultiplier 7) = 0 := by
    ring_nf at hfactor ⊢
    exact hfactor.symm
  exact (mul_eq_zero.mp hproduct).resolve_left data.b_pos.ne'

theorem fiveThreeRawStationary_fixed_seven_formula
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4})
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    stationary.rawMultiplier 7
      = design.weight (relabel 1)
          *(design.weight (relabel 3)+design.weight (relabel 4))
        /(5*(design.weight (relabel 0)+design.weight (relabel 3)
          +design.weight (relabel 4))) := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  let c0 := coRoot sharp (relabel 0)
  let c1 := coRoot sharp (relabel 3)
  let c2 := coRoot sharp (relabel 4)
  let c3 := coRoot sharp (relabel 2)
  let c4 := coRoot sharp (relabel 1)
  let nu := stationary.rawMultiplier
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie frame (by norm_num) htie
  obtain ⟨hclassA, hclassB, hclassG⟩ :=
    selectionClass_leverage_laws sharp htieSharp relabel halpha hbeta hgamma
  have hA : (2*data.a^2+1)*design.weight (relabel 0) = 1 := by
    rw [data.a_sq]
    simpa only [selectionAlphaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassA
  have hB : (2*data.g^2+1)
      *(design.weight (relabel 3)+design.weight (relabel 4)) = 1 := by
    rw [data.g_sq]
    simpa only [selectionGammaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassG
  have hG : (2*data.b^2+1)
      *(design.weight (relabel 2)+design.weight (relabel 1)) = 1 := by
    rw [data.b_sq]
    simpa only [selectionBetaClassWeight, sharp, naimarkSharpDesign_weight,
      add_comm] using hclassB
  have hsumRelabel : ∑ slot : Fin 5, design.weight (relabel slot) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact design.weight_sum_one
  have hsum : design.weight (relabel 0)+design.weight (relabel 3)
      +design.weight (relabel 4)+design.weight (relabel 2)
      +design.weight (relabel 1) = 1 := by
    rw [Fin.sum_univ_five] at hsumRelabel
    linarith
  have hc (slot : Fin 5) :
      coRoot sharp (relabel slot)^2 = 1-design.weight (relabel slot) := by
    simpa only [sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel slot)
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ :=
    fiveThreeRawStationary_cleared_diagonals stationary
  have h0' : 20*data.a^2*data.g^2*data.b^2
      *(nu 0+nu 1+nu 2+nu 3) = c0^2 := by
    dsimp only [nu, c0]
    ring_nf at hd0 ⊢
    exact hd0
  have h1' : 5*data.b^2*(nu 0+nu 2)
      +20*data.g^2*data.b^2*(nu 7+nu 6)+5*nu 4 = c1^2 := by
    dsimp only [nu, c1]
    ring_nf at hd3 ⊢
    exact hd3
  have h2' : 5*data.b^2*((nu 0+nu 1+nu 2+nu 3)-(nu 0+nu 2))
      +20*data.g^2*data.b^2*(nu 7+nu 6)+5*nu 5 = c2^2 := by
    dsimp only [nu, c2]
    ring_nf at hd4 ⊢
    exact hd4
  have h3' : 5*data.g^2*(nu 2+nu 3)+5*nu 7
      +20*data.g^2*data.b^2*(nu 4+nu 5) = c3^2 := by
    dsimp only [nu, c3]
    ring_nf at hd2 ⊢
    exact hd2
  have h4' : 5*data.g^2*((nu 0+nu 1+nu 2+nu 3)-(nu 2+nu 3))+5*nu 6
      +20*data.g^2*data.b^2*(nu 4+nu 5) = c4^2 := by
    dsimp only [nu, c4]
    ring_nf at hd1 ⊢
    exact hd1
  have hclassSwap : data.a^2+data.g^2+data.b^2+1
      = 4*data.a^2*data.g^2*data.b^2 := by
    nlinarith [data.class_surface]
  exact fiveThreeFixed_eq_weight_of_system
    (sq_pos_of_pos data.a_pos) (sq_pos_of_pos data.g_pos)
    (sq_pos_of_pos data.b_pos)
    (sq_pos_of_pos (coRoot_pos sharp (by norm_num) (relabel 0))) hclassSwap
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 3))
    (design.weight_pos (relabel 4)) (design.weight_pos (relabel 2))
    (design.weight_pos (relabel 1)) hsum hA hB hG
    (hc 0) (hc 3) (hc 4) (hc 2) (hc 1)
    h0' h1' h2' h3' h4'
    (fiveThreeRawStationary_comm_zero_two_fixed_aggregate stationary)

theorem fiveThreeRawStationary_fixed_seven_pos
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4})
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    0 < stationary.rawMultiplier 7 := by
  rw [fiveThreeRawStationary_fixed_seven_formula
    design htie dual frame relabel halpha hbeta hgamma data stationary]
  exact fiveThreeFixed_weight_formula_pos
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 3))
    (design.weight_pos (relabel 4)) (design.weight_pos (relabel 1))

/-- **ALL FOUR FIXED RAW MULTIPLIERS ARE STRICTLY POSITIVE.** -/
theorem fiveThreeRawStationary_fixed_all_pos
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4})
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    0 < stationary.rawMultiplier 4 ∧ 0 < stationary.rawMultiplier 5
      ∧ 0 < stationary.rawMultiplier 6 ∧ 0 < stationary.rawMultiplier 7 := by
  exact ⟨fiveThreeRawStationary_fixed_four_pos
      design htie dual frame relabel halpha hbeta hgamma data stationary,
    fiveThreeRawStationary_fixed_five_pos
      design htie dual frame relabel halpha hbeta hgamma data stationary,
    fiveThreeRawStationary_fixed_six_pos
      design htie dual frame relabel halpha hbeta hgamma data stationary,
    fiveThreeRawStationary_fixed_seven_pos
      design htie dual frame relabel halpha hbeta hgamma data stationary⟩

/-- Positivity survives the raw-to-unit multiplier rescaling. -/
theorem fiveThreeUnitMultiplier_pos_of_raw_pos
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (active : Fin 8) (hraw : 0 < stationary.rawMultiplier active) :
    0 < stationary.unitMultiplier active := by
  have hnonneg := stationary.unitStationary.activeWeight_nonneg active
    (Finset.mem_univ active)
  have hne : stationary.unitMultiplier active ≠ 0 := by
    intro hzero
    exact hraw.ne' ((stationary.raw_zero_iff active).mpr hzero)
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- **THE NORMALIZED STATIONARY MULTIPLIER HAS LIVE MOVING MARGINALS AND
STRICTLY POSITIVE FIXED COEFFICIENTS.** -/
theorem fiveThreeUnitStationary_full_liveness
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4})
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    (0 < stationary.unitMultiplier 0 ∨ 0 < stationary.unitMultiplier 1)
      ∧ (0 < stationary.unitMultiplier 2 ∨ 0 < stationary.unitMultiplier 3)
      ∧ (0 < stationary.unitMultiplier 0 ∨ 0 < stationary.unitMultiplier 2)
      ∧ (0 < stationary.unitMultiplier 1 ∨ 0 < stationary.unitMultiplier 3)
      ∧ 0 < stationary.unitMultiplier 4 ∧ 0 < stationary.unitMultiplier 5
      ∧ 0 < stationary.unitMultiplier 6 ∧ 0 < stationary.unitMultiplier 7 := by
  obtain ⟨hrow1, hrow2, hcol1, hcol2⟩ :=
    fiveThreeRawStationary_moving_marginals_pos
      design htie dual frame relabel halpha hbeta hgamma data stationary
  obtain ⟨h4, h5, h6, h7⟩ := fiveThreeRawStationary_fixed_all_pos
    design htie dual frame relabel halpha hbeta hgamma data stationary
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hrow1.elim
      (fun h => Or.inl (fiveThreeUnitMultiplier_pos_of_raw_pos stationary 0 h))
      (fun h => Or.inr (fiveThreeUnitMultiplier_pos_of_raw_pos stationary 1 h))
  · exact hrow2.elim
      (fun h => Or.inl (fiveThreeUnitMultiplier_pos_of_raw_pos stationary 2 h))
      (fun h => Or.inr (fiveThreeUnitMultiplier_pos_of_raw_pos stationary 3 h))
  · exact hcol1.elim
      (fun h => Or.inl (fiveThreeUnitMultiplier_pos_of_raw_pos stationary 0 h))
      (fun h => Or.inr (fiveThreeUnitMultiplier_pos_of_raw_pos stationary 2 h))
  · exact hcol2.elim
      (fun h => Or.inl (fiveThreeUnitMultiplier_pos_of_raw_pos stationary 1 h))
      (fun h => Or.inr (fiveThreeUnitMultiplier_pos_of_raw_pos stationary 3 h))
  · exact fiveThreeUnitMultiplier_pos_of_raw_pos stationary 4 h4
  · exact fiveThreeUnitMultiplier_pos_of_raw_pos stationary 5 h5
  · exact fiveThreeUnitMultiplier_pos_of_raw_pos stationary 6 h6
  · exact fiveThreeUnitMultiplier_pos_of_raw_pos stationary 7 h7

end Gtz
