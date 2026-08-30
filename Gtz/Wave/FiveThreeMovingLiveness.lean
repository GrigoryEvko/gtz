/-
# All four moving marginals of the five-three stationary table are live

The first adjacent dead face is excluded in
`FiveThreeDeadRowSemanticBridge`.  This module transports the same exact
commutator calculation across the two member swaps and the interchange of the
two doubleton sharp classes.  The four entries `0,1,2,3` form the canonical
`2 x 2` table of one-from-each triples.
-/
import Gtz.Wave.FiveThreeDeadRowSemanticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 30000

namespace Gtz

open Matrix

/-- **THE FIVE STATIONARY DIAGONALS WITH ALL EIGHT MULTIPLIERS PRESENT.**
This denominator-free form is symmetric under both doubleton-member swaps and
is the common input to all four dead-face eliminations. -/
theorem fiveThreeRawStationary_cleared_diagonals
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let nu := stationary.rawMultiplier
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    20*data.a^2*data.b^2*data.g^2*(nu 0+nu 1+nu 2+nu 3)
          = coRoot sharp (relabel 0)^2
      ∧ 5*data.g^2*(nu 0+nu 1)
          +20*data.b^2*data.g^2*(nu 4+nu 5)+5*nu 6
          = coRoot sharp (relabel 1)^2
      ∧ 5*data.g^2*(nu 2+nu 3)
          +20*data.b^2*data.g^2*(nu 4+nu 5)+5*nu 7
          = coRoot sharp (relabel 2)^2
      ∧ 5*data.b^2*(nu 0+nu 2)+5*nu 4
          +20*data.b^2*data.g^2*(nu 6+nu 7)
          = coRoot sharp (relabel 3)^2
      ∧ 5*data.b^2*(nu 1+nu 3)+5*nu 5
          +20*data.b^2*data.g^2*(nu 6+nu 7)
          = coRoot sharp (relabel 4)^2 := by
  dsimp only
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    fiveThreeRawStationary_diagonal_equations stationary
  have hden : ∀ slot : Fin 5, 1-design.weight (relabel slot) ≠ 0 := by
    intro slot
    linarith [weight_lt_one design (by norm_num : (2 : ℕ) ≤ 5) (relabel slot)]
  have hroot : ∀ slot : Fin 5,
      coRoot (naimarkSharpDesign frame (by norm_num)) (relabel slot)^2
        = 1-design.weight (relabel slot) := by
    intro slot
    have hsquare := coRoot_sq (naimarkSharpDesign frame (by norm_num))
      (by norm_num : (2 : ℕ) ≤ 5) (relabel slot)
    change coRoot (naimarkSharpDesign frame (by norm_num)) (relabel slot)^2
      = 1-design.weight (relabel slot) at hsquare
    exact hsquare
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hroot]
    field_simp [hden] at h0
    ring_nf at h0 ⊢
    exact h0
  · rw [hroot]
    field_simp [hden] at h1
    ring_nf at h1 ⊢
    exact h1
  · rw [hroot]
    field_simp [hden] at h2
    ring_nf at h2 ⊢
    exact h2
  · rw [hroot]
    field_simp [hden] at h3
    ring_nf at h3 ⊢
    exact h3
  · rw [hroot]
    field_simp [hden] at h4
    ring_nf at h4 ⊢
    exact h4

/-- Common scalar endgame for every moving dead face. -/
theorem false_of_fiveThreeDeadRow_scalarSystem
    {a b g c0 c1 c2 c3 c4 : ℝ}
    {nu2 nu3 nu4 nu5 nu6 nu7 : ℝ}
    {t0 t1 t2 t3 t4 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hc0 : 0 < c0) (hc1 : 0 < c1)
    (hclass : a^2+b^2+g^2+1 = 4*a^2*b^2*g^2)
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4)
    (hsum : t0+t1+t2+t3+t4 = 1)
    (hA : (2*a^2+1)*t0 = 1)
    (hB : (2*b^2+1)*(t1+t2) = 1)
    (hG : (2*g^2+1)*(t3+t4) = 1)
    (hC0 : c0^2 = 1-t0) (hC1 : c1^2 = 1-t1)
    (hC2 : c2^2 = 1-t2) (hC3 : c3^2 = 1-t3)
    (hC4 : c4^2 = 1-t4)
    (h0 : 20*a^2*b^2*g^2*(nu2+nu3) = c0^2)
    (h1 : 20*b^2*g^2*(nu4+nu5)+5*nu6 = c1^2)
    (h2 : 20*b^2*g^2*(nu4+nu5)+5*g^2*(nu2+nu3)+5*nu7 = c2^2)
    (h3 : 20*b^2*g^2*(nu6+nu7)+5*b^2*nu2+5*nu4 = c3^2)
    (h4 : 20*b^2*g^2*(nu6+nu7)+5*b^2*nu3+5*nu5 = c4^2)
    (hcomm : fiveThreeDeadRowLinearComm a b g c0 c1
      nu2 nu3 nu4 nu5 nu6 = 0) : False := by
  have hscalePos := fiveThreeDeadRowEliminationScale_pos
    ha hb hg hc0 hc1 hclass
  have hlinear := fiveThreeDeadRowLinearComm_eq_eliminated
    hc0.ne' hc1.ne' hscalePos.ne' h0 h1 h2 h3 h4
  have helimSquare := fiveThreeDeadRowEliminatedComm_sq
    a b g c0 c1 c2 c3 c4
  have hweightSquare := fiveThreeDeadRowEliminatedCommSq_eq_weight
    ht0 ht1 ht2 ht3 ht4 hsum hA hB hG hC0 hC1 hC2 hC3 hC4
  have hsquare : fiveThreeDeadRowLinearComm a b g c0 c1
        nu2 nu3 nu4 nu5 nu6 ^ 2
      = fiveThreeDeadRowCommSquare t0 t1 t2 := by
    rw [hlinear, helimSquare, hweightSquare]
  have hsumGrouped : t0+t1+t2+(t3+t4) = 1 := by linarith [hsum]
  exact false_of_comm_eq_zero_of_sq_eq_fiveThreeDeadRowCommSquare
    ht0 ht1 ht2 (add_pos ht3 ht4) hsumGrouped hcomm hsquare

/-- The second beta-member row is the first dead-row expression after swapping
the two beta members. -/
theorem fiveThreeCanonicalRawCommutator_zero_two_of_dead_two_three
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (hdead2 : stationary.rawMultiplier 2 = 0)
    (hdead3 : stationary.rawMultiplier 3 = 0) :
    fiveThreeCanonicalRawCommutator stationary 0 2
      = fiveThreeDeadRowLinearComm data.a data.b data.g
          (coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0))
          (coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 2))
          (stationary.rawMultiplier 0) (stationary.rawMultiplier 1)
          (stationary.rawMultiplier 4) (stationary.rawMultiplier 5)
          (stationary.rawMultiplier 7) := by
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
  have haDNe : data.a*(16*data.b^2*data.g^2-1) ≠ 0 :=
    mul_ne_zero haNe hDNe
  have hDNe' : -1+data.b^2*data.g^2*16 ≠ 0 := by
    intro hzero
    apply hDNe
    nlinarith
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
    Matrix.one_apply, hdead2, hdead3, fiveThreeDeadRowLinearComm]
  field_simp [hscaleNe, hrootNe, haNe, hDNe, hDNe', haDNe]
  let d := -1+data.b^2*data.g^2*16
  let rhs := -(data.b
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * data.g^2 * stationary.rawMultiplier 4 * 2)
      - data.b * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * data.g^2 * stationary.rawMultiplier 5 * 2
      + data.b * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * stationary.rawMultiplier 7
      + data.b * data.g^2
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 2)^2
          * data.a^2 * stationary.rawMultiplier 0 * 2
      + data.b * data.g^2
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 2)^2
          * data.a^2 * stationary.rawMultiplier 1 * 2
  have hdinv : d*d⁻¹ = 1 := by
    exact mul_inv_cancel₀ hDNe'
  linear_combination rhs*hdinv

/-- The second row of the moving table cannot be identically zero. -/
theorem false_of_fiveThreeRawStationary_dead_two_three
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
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (hdead2 : stationary.rawMultiplier 2 = 0)
    (hdead3 : stationary.rawMultiplier 3 = 0) : False := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  let c0 := coRoot sharp (relabel 0)
  let c1 := coRoot sharp (relabel 2)
  let c2 := coRoot sharp (relabel 1)
  let c3 := coRoot sharp (relabel 3)
  let c4 := coRoot sharp (relabel 4)
  let nu := stationary.rawMultiplier
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie frame (by norm_num) htie
  obtain ⟨hclassA, hclassB, hclassG⟩ :=
    selectionClass_leverage_laws sharp htieSharp relabel halpha hbeta hgamma
  have hA : (2*data.a^2+1)*design.weight (relabel 0) = 1 := by
    rw [data.a_sq]
    simpa only [selectionAlphaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassA
  have hB : (2*data.b^2+1)
        *(design.weight (relabel 2)+design.weight (relabel 1)) = 1 := by
    rw [data.b_sq]
    simpa only [selectionBetaClassWeight, sharp, naimarkSharpDesign_weight,
      add_comm] using hclassB
  have hG : (2*data.g^2+1)
        *(design.weight (relabel 3)+design.weight (relabel 4)) = 1 := by
    rw [data.g_sq]
    simpa only [selectionGammaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassG
  have hsumRelabel : ∑ slot : Fin 5, design.weight (relabel slot) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact design.weight_sum_one
  have hsum : design.weight (relabel 0)+design.weight (relabel 2)
        +design.weight (relabel 1)+design.weight (relabel 3)
        +design.weight (relabel 4) = 1 := by
    rw [Fin.sum_univ_five] at hsumRelabel
    linarith
  have hc0 : c0^2 = 1-design.weight (relabel 0) := by
    simpa only [c0, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 0)
  have hc1 : c1^2 = 1-design.weight (relabel 2) := by
    simpa only [c1, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 2)
  have hc2 : c2^2 = 1-design.weight (relabel 1) := by
    simpa only [c2, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 1)
  have hc3 : c3^2 = 1-design.weight (relabel 3) := by
    simpa only [c3, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 3)
  have hc4 : c4^2 = 1-design.weight (relabel 4) := by
    simpa only [c4, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 4)
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ :=
    fiveThreeRawStationary_cleared_diagonals stationary
  simp only [hdead2, hdead3, zero_add, add_zero, mul_zero] at hd0 hd1 hd2 hd3 hd4
  have h0 : 20*data.a^2*data.b^2*data.g^2*(nu 0+nu 1) = c0^2 := by
    ring_nf at hd0 ⊢
    exact hd0
  have h1 : 20*data.b^2*data.g^2*(nu 4+nu 5)+5*nu 7 = c1^2 := by
    ring_nf at hd2 ⊢
    exact hd2
  have h2 : 20*data.b^2*data.g^2*(nu 4+nu 5)
      +5*data.g^2*(nu 0+nu 1)+5*nu 6 = c2^2 := by
    dsimp only [nu, c2]
    ring_nf at hd1 ⊢
    exact hd1
  have h3 : 20*data.b^2*data.g^2*(nu 7+nu 6)
      +5*data.b^2*(nu 0)+5*nu 4 = c3^2 := by
    dsimp only [nu, c3]
    ring_nf at hd3 ⊢
    exact hd3
  have h4 : 20*data.b^2*data.g^2*(nu 7+nu 6)
      +5*data.b^2*(nu 1)+5*nu 5 = c4^2 := by
    dsimp only [nu, c4]
    ring_nf at hd4 ⊢
    exact hd4
  have hcomm : fiveThreeDeadRowLinearComm data.a data.b data.g c0 c1
      (nu 0) (nu 1) (nu 4) (nu 5) (nu 7) = 0 := by
    have hentry : fiveThreeCanonicalRawCommutator stationary 0 2 = 0 := by
      rw [fiveThreeCanonicalRawCommutator_eq_zero stationary]
      rfl
    rw [fiveThreeCanonicalRawCommutator_zero_two_of_dead_two_three
      stationary hdead2 hdead3] at hentry
    exact hentry
  exact false_of_fiveThreeDeadRow_scalarSystem
    data.a_pos data.b_pos data.g_pos
    (coRoot_pos sharp (by norm_num) (relabel 0))
    (coRoot_pos sharp (by norm_num) (relabel 2)) data.class_surface
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 2))
    (design.weight_pos (relabel 1)) (design.weight_pos (relabel 3))
    (design.weight_pos (relabel 4)) hsum hA hB hG hc0 hc1 hc2 hc3 hc4
    h0 h1 h2 h3 h4 hcomm

/-- The first gamma-member column is the canonical dead row after
interchanging the beta and gamma doubleton classes. -/
theorem fiveThreeCanonicalRawCommutator_zero_three_of_dead_zero_two
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (hdead0 : stationary.rawMultiplier 0 = 0)
    (hdead2 : stationary.rawMultiplier 2 = 0) :
    fiveThreeCanonicalRawCommutator stationary 0 3
      = fiveThreeDeadRowLinearComm data.a data.g data.b
          (coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0))
          (coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 3))
          (stationary.rawMultiplier 1) (stationary.rawMultiplier 3)
          (stationary.rawMultiplier 6) (stationary.rawMultiplier 7)
          (stationary.rawMultiplier 4) := by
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
  have haDNe : data.a*(16*data.b^2*data.g^2-1) ≠ 0 :=
    mul_ne_zero haNe hDNe
  have hDNe' : -1+data.b^2*data.g^2*16 ≠ 0 := by
    intro hzero
    apply hDNe
    nlinarith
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
    Matrix.one_apply, hdead0, hdead2, fiveThreeDeadRowLinearComm]
  field_simp [hscaleNe, hrootNe, haNe, hDNe, hDNe', haDNe]
  let d := -1+data.b^2*data.g^2*16
  let rhs := -(data.g
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * data.b^2 * stationary.rawMultiplier 6 * 2)
      - data.g * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * data.b^2 * stationary.rawMultiplier 7 * 2
      + data.g * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * stationary.rawMultiplier 4
      + data.g * data.b^2
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 3)^2
          * data.a^2 * stationary.rawMultiplier 1 * 2
      + data.g * data.b^2
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 3)^2
          * data.a^2 * stationary.rawMultiplier 3 * 2
  have hdinv : d*d⁻¹ = 1 := mul_inv_cancel₀ hDNe'
  linear_combination rhs*hdinv

/-- The first column of the moving table cannot be identically zero. -/
theorem false_of_fiveThreeRawStationary_dead_zero_two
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
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (hdead0 : stationary.rawMultiplier 0 = 0)
    (hdead2 : stationary.rawMultiplier 2 = 0) : False := by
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
  have hc0 : c0^2 = 1-design.weight (relabel 0) := by
    simpa only [c0, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 0)
  have hc1 : c1^2 = 1-design.weight (relabel 3) := by
    simpa only [c1, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 3)
  have hc2 : c2^2 = 1-design.weight (relabel 4) := by
    simpa only [c2, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 4)
  have hc3 : c3^2 = 1-design.weight (relabel 1) := by
    simpa only [c3, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 1)
  have hc4 : c4^2 = 1-design.weight (relabel 2) := by
    simpa only [c4, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 2)
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ :=
    fiveThreeRawStationary_cleared_diagonals stationary
  simp only [hdead0, hdead2, zero_add, add_zero, mul_zero] at hd0 hd1 hd2 hd3 hd4
  have h0 : 20*data.a^2*data.g^2*data.b^2*(nu 1+nu 3) = c0^2 := by
    dsimp only [nu, c0]
    ring_nf at hd0 ⊢
    exact hd0
  have h1 : 20*data.g^2*data.b^2*(nu 6+nu 7)+5*nu 4 = c1^2 := by
    dsimp only [nu, c1]
    ring_nf at hd3 ⊢
    exact hd3
  have h2 : 20*data.g^2*data.b^2*(nu 6+nu 7)
      +5*data.b^2*(nu 1+nu 3)+5*nu 5 = c2^2 := by
    dsimp only [nu, c2]
    ring_nf at hd4 ⊢
    exact hd4
  have h3 : 20*data.g^2*data.b^2*(nu 4+nu 5)
      +5*data.g^2*(nu 1)+5*nu 6 = c3^2 := by
    dsimp only [nu, c3]
    ring_nf at hd1 ⊢
    exact hd1
  have h4 : 20*data.g^2*data.b^2*(nu 4+nu 5)
      +5*data.g^2*(nu 3)+5*nu 7 = c4^2 := by
    dsimp only [nu, c4]
    ring_nf at hd2 ⊢
    exact hd2
  have hcomm : fiveThreeDeadRowLinearComm data.a data.g data.b c0 c1
      (nu 1) (nu 3) (nu 6) (nu 7) (nu 4) = 0 := by
    have hentry : fiveThreeCanonicalRawCommutator stationary 0 3 = 0 := by
      rw [fiveThreeCanonicalRawCommutator_eq_zero stationary]
      rfl
    rw [fiveThreeCanonicalRawCommutator_zero_three_of_dead_zero_two
      stationary hdead0 hdead2] at hentry
    exact hentry
  have hclassSwap : data.a^2+data.g^2+data.b^2+1
      = 4*data.a^2*data.g^2*data.b^2 := by
    nlinarith [data.class_surface]
  exact false_of_fiveThreeDeadRow_scalarSystem
    data.a_pos data.g_pos data.b_pos
    (coRoot_pos sharp (by norm_num) (relabel 0))
    (coRoot_pos sharp (by norm_num) (relabel 3)) hclassSwap
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 3))
    (design.weight_pos (relabel 4)) (design.weight_pos (relabel 1))
    (design.weight_pos (relabel 2)) hsum hA hB hG hc0 hc1 hc2 hc3 hc4
    h0 h1 h2 h3 h4 hcomm

/-- The second gamma-member column is the canonical dead row after the class
interchange and the gamma-member swap. -/
theorem fiveThreeCanonicalRawCommutator_zero_four_of_dead_one_three
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (hdead1 : stationary.rawMultiplier 1 = 0)
    (hdead3 : stationary.rawMultiplier 3 = 0) :
    fiveThreeCanonicalRawCommutator stationary 0 4
      = fiveThreeDeadRowLinearComm data.a data.g data.b
          (coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0))
          (coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 4))
          (stationary.rawMultiplier 0) (stationary.rawMultiplier 2)
          (stationary.rawMultiplier 6) (stationary.rawMultiplier 7)
          (stationary.rawMultiplier 5) := by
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
  have haDNe : data.a*(16*data.b^2*data.g^2-1) ≠ 0 :=
    mul_ne_zero haNe hDNe
  have hDNe' : -1+data.b^2*data.g^2*16 ≠ 0 := by
    intro hzero
    apply hDNe
    nlinarith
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
    Matrix.one_apply, hdead1, hdead3, fiveThreeDeadRowLinearComm]
  field_simp [hscaleNe, hrootNe, haNe, hDNe, hDNe', haDNe]
  let d := -1+data.b^2*data.g^2*16
  let rhs := -(data.g
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * data.b^2 * stationary.rawMultiplier 6 * 2)
      - data.g * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * data.b^2 * stationary.rawMultiplier 7 * 2
      + data.g * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * stationary.rawMultiplier 5
      + data.g * data.b^2
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 4)^2
          * data.a^2 * stationary.rawMultiplier 0 * 2
      + data.g * data.b^2
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 4)^2
          * data.a^2 * stationary.rawMultiplier 2 * 2
  have hdinv : d*d⁻¹ = 1 := mul_inv_cancel₀ hDNe'
  linear_combination rhs*hdinv

/-- The second column of the moving table cannot be identically zero. -/
theorem false_of_fiveThreeRawStationary_dead_one_three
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
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (hdead1 : stationary.rawMultiplier 1 = 0)
    (hdead3 : stationary.rawMultiplier 3 = 0) : False := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  let c0 := coRoot sharp (relabel 0)
  let c1 := coRoot sharp (relabel 4)
  let c2 := coRoot sharp (relabel 3)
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
        *(design.weight (relabel 4)+design.weight (relabel 3)) = 1 := by
    rw [data.g_sq]
    simpa only [selectionGammaClassWeight, sharp, naimarkSharpDesign_weight,
      add_comm] using hclassG
  have hG : (2*data.b^2+1)
        *(design.weight (relabel 1)+design.weight (relabel 2)) = 1 := by
    rw [data.b_sq]
    simpa only [selectionBetaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassB
  have hsumRelabel : ∑ slot : Fin 5, design.weight (relabel slot) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact design.weight_sum_one
  have hsum : design.weight (relabel 0)+design.weight (relabel 4)
        +design.weight (relabel 3)+design.weight (relabel 1)
        +design.weight (relabel 2) = 1 := by
    rw [Fin.sum_univ_five] at hsumRelabel
    linarith
  have hc0 : c0^2 = 1-design.weight (relabel 0) := by
    simpa only [c0, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 0)
  have hc1 : c1^2 = 1-design.weight (relabel 4) := by
    simpa only [c1, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 4)
  have hc2 : c2^2 = 1-design.weight (relabel 3) := by
    simpa only [c2, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 3)
  have hc3 : c3^2 = 1-design.weight (relabel 1) := by
    simpa only [c3, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 1)
  have hc4 : c4^2 = 1-design.weight (relabel 2) := by
    simpa only [c4, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 2)
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ :=
    fiveThreeRawStationary_cleared_diagonals stationary
  simp only [hdead1, hdead3, zero_add, add_zero, mul_zero] at hd0 hd1 hd2 hd3 hd4
  have h0 : 20*data.a^2*data.g^2*data.b^2*(nu 0+nu 2) = c0^2 := by
    dsimp only [nu, c0]
    ring_nf at hd0 ⊢
    exact hd0
  have h1 : 20*data.g^2*data.b^2*(nu 6+nu 7)+5*nu 5 = c1^2 := by
    dsimp only [nu, c1]
    ring_nf at hd4 ⊢
    exact hd4
  have h2 : 20*data.g^2*data.b^2*(nu 6+nu 7)
      +5*data.b^2*(nu 0+nu 2)+5*nu 4 = c2^2 := by
    dsimp only [nu, c2]
    ring_nf at hd3 ⊢
    exact hd3
  have h3 : 20*data.g^2*data.b^2*(nu 5+nu 4)
      +5*data.g^2*(nu 0)+5*nu 6 = c3^2 := by
    dsimp only [nu, c3]
    ring_nf at hd1 ⊢
    exact hd1
  have h4 : 20*data.g^2*data.b^2*(nu 5+nu 4)
      +5*data.g^2*(nu 2)+5*nu 7 = c4^2 := by
    dsimp only [nu, c4]
    ring_nf at hd2 ⊢
    exact hd2
  have hcomm : fiveThreeDeadRowLinearComm data.a data.g data.b c0 c1
      (nu 0) (nu 2) (nu 6) (nu 7) (nu 5) = 0 := by
    have hentry : fiveThreeCanonicalRawCommutator stationary 0 4 = 0 := by
      rw [fiveThreeCanonicalRawCommutator_eq_zero stationary]
      rfl
    rw [fiveThreeCanonicalRawCommutator_zero_four_of_dead_one_three
      stationary hdead1 hdead3] at hentry
    exact hentry
  have hclassSwap : data.a^2+data.g^2+data.b^2+1
      = 4*data.a^2*data.g^2*data.b^2 := by
    nlinarith [data.class_surface]
  exact false_of_fiveThreeDeadRow_scalarSystem
    data.a_pos data.g_pos data.b_pos
    (coRoot_pos sharp (by norm_num) (relabel 0))
    (coRoot_pos sharp (by norm_num) (relabel 4)) hclassSwap
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 4))
    (design.weight_pos (relabel 3)) (design.weight_pos (relabel 1))
    (design.weight_pos (relabel 2)) hsum hA hB hG hc0 hc1 hc2 hc3 hc4
    h0 h1 h2 h3 h4 hcomm

/-- Two nonnegative scalars, not both zero, contain a positive scalar. -/
theorem pos_or_pos_of_nonneg_of_not_both_zero
    {first second : ℝ} (hfirst : 0 ≤ first) (hsecond : 0 ≤ second)
    (hnot : ¬ (first = 0 ∧ second = 0)) : 0 < first ∨ 0 < second := by
  rcases hfirst.eq_or_lt with hfirstZero | hfirstPos
  · exact Or.inr (lt_of_le_of_ne hsecond (Ne.symm fun hsecondZero =>
      hnot ⟨hfirstZero.symm, hsecondZero⟩))
  · exact Or.inl hfirstPos

/-- **ALL FOUR ROW/COLUMN MARGINALS OF THE MOVING `2 x 2` TABLE ARE LIVE.** -/
theorem fiveThreeRawStationary_moving_marginals_pos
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
    (0 < stationary.rawMultiplier 0 ∨ 0 < stationary.rawMultiplier 1)
      ∧ (0 < stationary.rawMultiplier 2 ∨ 0 < stationary.rawMultiplier 3)
      ∧ (0 < stationary.rawMultiplier 0 ∨ 0 < stationary.rawMultiplier 2)
      ∧ (0 < stationary.rawMultiplier 1 ∨ 0 < stationary.rawMultiplier 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply pos_or_pos_of_nonneg_of_not_both_zero
      (stationary.raw_nonneg 0) (stationary.raw_nonneg 1)
    rintro ⟨h0, h1⟩
    exact false_of_fiveThreeRawStationary_dead_zero_one
      design htie dual frame relabel halpha hbeta hgamma data stationary h0 h1
  · apply pos_or_pos_of_nonneg_of_not_both_zero
      (stationary.raw_nonneg 2) (stationary.raw_nonneg 3)
    rintro ⟨h2, h3⟩
    exact false_of_fiveThreeRawStationary_dead_two_three
      design htie dual frame relabel halpha hbeta hgamma data stationary h2 h3
  · apply pos_or_pos_of_nonneg_of_not_both_zero
      (stationary.raw_nonneg 0) (stationary.raw_nonneg 2)
    rintro ⟨h0, h2⟩
    exact false_of_fiveThreeRawStationary_dead_zero_two
      design htie dual frame relabel halpha hbeta hgamma data stationary h0 h2
  · apply pos_or_pos_of_nonneg_of_not_both_zero
      (stationary.raw_nonneg 1) (stationary.raw_nonneg 3)
    rintro ⟨h1, h3⟩
    exact false_of_fiveThreeRawStationary_dead_one_three
      design htie dual frame relabel halpha hbeta hgamma data stationary h1 h3

end Gtz
