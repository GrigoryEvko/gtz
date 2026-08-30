/-
# The first fixed five-three multiplier is strictly positive

The diagonal-only claim is false.  The missing Grassmann information is one
canonical commutator entry.  Together with the five cleared diagonal rows it
determines `nu4` exactly as

```
  nu4 = t4 * (t1+t2) / (5 * (t0+t1+t2)),
```

which is strictly positive at every interior design.
-/
import Gtz.Wave.FiveThreeFixedScalarElimination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 30000

namespace Gtz

open Matrix

/-- **THE CANONICAL `(0,3)` COMMUTATOR IS THE FIRST FIXED AGGREGATE ROW.** -/
theorem fiveThreeCanonicalRawCommutator_zero_three_factor
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    let c0 := coRoot sharp (relabel 0)
    let c3 := coRoot sharp (relabel 3)
    let nu := stationary.rawMultiplier
    data.a*c0*c3*fiveThreeCanonicalRawCommutator stationary 0 3
      = data.g
        *(-2*data.a^2*data.b^2*c0^2*(nu 0+nu 2)
          +2*data.a^2*data.b^2*c3^2*(nu 0+nu 1+nu 2+nu 3)
          -2*data.b^2*c0^2*(nu 6+nu 7)+c0^2*nu 4) := by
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

/-- The zero commutator supplies the scalar aggregate equation used by the
fixed elimination. -/
theorem fiveThreeRawStationary_comm_zero_three_aggregate
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    let c0 := coRoot sharp (relabel 0)
    let c3 := coRoot sharp (relabel 3)
    let nu := stationary.rawMultiplier
    (-2*data.a^2*data.b^2*c0^2*(nu 0+nu 2)
      +2*data.a^2*data.b^2*c3^2*(nu 0+nu 1+nu 2+nu 3)
      -2*data.b^2*c0^2*(nu 6+nu 7)+c0^2*nu 4 = 0) := by
  dsimp only
  have hfactor := fiveThreeCanonicalRawCommutator_zero_three_factor stationary
  have hzero : fiveThreeCanonicalRawCommutator stationary 0 3 = 0 := by
    rw [fiveThreeCanonicalRawCommutator_eq_zero stationary]
    rfl
  rw [hzero] at hfactor
  dsimp only at hfactor
  ring_nf at hfactor
  have hproduct : data.g
      *(-2*data.a^2*data.b^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *(stationary.rawMultiplier 0+stationary.rawMultiplier 2)
        +2*data.a^2*data.b^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 3)^2
          *(stationary.rawMultiplier 0+stationary.rawMultiplier 1
            +stationary.rawMultiplier 2+stationary.rawMultiplier 3)
        -2*data.b^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *(stationary.rawMultiplier 6+stationary.rawMultiplier 7)
        +coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *stationary.rawMultiplier 4) = 0 := by
    ring_nf at hfactor ⊢
    exact hfactor.symm
  exact (mul_eq_zero.mp hproduct).resolve_left data.g_pos.ne'

/-- **THE FIRST FIXED RAW MULTIPLIER HAS AN EXACT POSITIVE WEIGHT FORMULA.** -/
theorem fiveThreeRawStationary_fixed_four_formula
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
    stationary.rawMultiplier 4
      = design.weight (relabel 4)
          *(design.weight (relabel 1)+design.weight (relabel 2))
        /(5*(design.weight (relabel 0)+design.weight (relabel 1)
          +design.weight (relabel 2))) := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  let c0 := coRoot sharp (relabel 0)
  let c1 := coRoot sharp (relabel 1)
  let c2 := coRoot sharp (relabel 2)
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
      *(design.weight (relabel 1)+design.weight (relabel 2)) = 1 := by
    rw [data.b_sq]
    simpa only [selectionBetaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassB
  have hG : (2*data.g^2+1)
      *(design.weight (relabel 3)+design.weight (relabel 4)) = 1 := by
    rw [data.g_sq]
    simpa only [selectionGammaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassG
  have hsumRelabel : ∑ slot : Fin 5, design.weight (relabel slot) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact design.weight_sum_one
  have hsum : design.weight (relabel 0)+design.weight (relabel 1)
      +design.weight (relabel 2)+design.weight (relabel 3)
      +design.weight (relabel 4) = 1 := by
    simpa only [Fin.sum_univ_five] using hsumRelabel
  have hc (slot : Fin 5) :
      coRoot sharp (relabel slot)^2 = 1-design.weight (relabel slot) := by
    simpa only [sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel slot)
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    fiveThreeRawStationary_cleared_diagonals stationary
  have h03 := fiveThreeRawStationary_comm_zero_three_aggregate stationary
  have h2' : 5*data.g^2*((nu 0+nu 1+nu 2+nu 3)-(nu 0+nu 1))
        +20*data.b^2*data.g^2*(nu 4+nu 5)+5*nu 7 = c2^2 := by
    dsimp only [nu, c2]
    ring_nf at h2 ⊢
    exact h2
  have h4' : 5*data.b^2*((nu 0+nu 1+nu 2+nu 3)-(nu 0+nu 2))
        +5*nu 5+20*data.b^2*data.g^2*(nu 6+nu 7) = c4^2 := by
    dsimp only [nu, c4]
    ring_nf at h4 ⊢
    exact h4
  have hscalePos := fiveThreeFixedEliminationScale_pos
    (sq_pos_of_pos data.a_pos) (sq_pos_of_pos data.b_pos)
    (sq_pos_of_pos data.g_pos)
    (sq_pos_of_pos (coRoot_pos sharp (by norm_num) (relabel 0)))
    data.class_surface
  have helim := fiveThreeFixed_eq_eliminated hscalePos.ne'
    h0 h1 h2' h3 h4' h03
  have hweight := fiveThreeFixedEliminated_eq_weight
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 1))
    (design.weight_pos (relabel 2)) (design.weight_pos (relabel 3))
    (design.weight_pos (relabel 4)) hsum hA hB hG
    (hc 0) (hc 1) (hc 2) (hc 3) (hc 4)
  exact helim.trans hweight

/-- In particular the first fixed coefficient is strictly positive. -/
theorem fiveThreeRawStationary_fixed_four_pos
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
    0 < stationary.rawMultiplier 4 := by
  rw [fiveThreeRawStationary_fixed_four_formula
    design htie dual frame relabel halpha hbeta hgamma data stationary]
  exact fiveThreeFixed_weight_formula_pos
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 1))
    (design.weight_pos (relabel 2)) (design.weight_pos (relabel 4))

/-- The `(0,4)` commutator is the member-swapped fixed aggregate row. -/
theorem fiveThreeCanonicalRawCommutator_zero_four_factor
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    let c0 := coRoot sharp (relabel 0)
    let c4 := coRoot sharp (relabel 4)
    let nu := stationary.rawMultiplier
    data.a*c0*c4*fiveThreeCanonicalRawCommutator stationary 0 4
      = data.g
        *(-2*data.a^2*data.b^2*c0^2*(nu 1+nu 3)
          +2*data.a^2*data.b^2*c4^2*(nu 0+nu 1+nu 2+nu 3)
          -2*data.b^2*c0^2*(nu 6+nu 7)+c0^2*nu 5) := by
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

theorem fiveThreeRawStationary_comm_zero_four_aggregate
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    let c0 := coRoot sharp (relabel 0)
    let c4 := coRoot sharp (relabel 4)
    let nu := stationary.rawMultiplier
    (-2*data.a^2*data.b^2*c0^2*(nu 1+nu 3)
      +2*data.a^2*data.b^2*c4^2*(nu 0+nu 1+nu 2+nu 3)
      -2*data.b^2*c0^2*(nu 6+nu 7)+c0^2*nu 5 = 0) := by
  dsimp only
  have hfactor := fiveThreeCanonicalRawCommutator_zero_four_factor stationary
  have hzero : fiveThreeCanonicalRawCommutator stationary 0 4 = 0 := by
    rw [fiveThreeCanonicalRawCommutator_eq_zero stationary]
    rfl
  rw [hzero] at hfactor
  dsimp only at hfactor
  have hproduct : data.g
      *(-2*data.a^2*data.b^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *(stationary.rawMultiplier 1+stationary.rawMultiplier 3)
        +2*data.a^2*data.b^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 4)^2
          *(stationary.rawMultiplier 0+stationary.rawMultiplier 1
            +stationary.rawMultiplier 2+stationary.rawMultiplier 3)
        -2*data.b^2
          *coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *(stationary.rawMultiplier 6+stationary.rawMultiplier 7)
        +coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          *stationary.rawMultiplier 5) = 0 := by
    ring_nf at hfactor ⊢
    exact hfactor.symm
  exact (mul_eq_zero.mp hproduct).resolve_left data.g_pos.ne'

/-- Exact formula for the second fixed beta-pair triple. -/
theorem fiveThreeRawStationary_fixed_five_formula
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
    stationary.rawMultiplier 5
      = design.weight (relabel 3)
          *(design.weight (relabel 1)+design.weight (relabel 2))
        /(5*(design.weight (relabel 0)+design.weight (relabel 1)
          +design.weight (relabel 2))) := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  let c0 := coRoot sharp (relabel 0)
  let c1 := coRoot sharp (relabel 1)
  let c2 := coRoot sharp (relabel 2)
  let c3 := coRoot sharp (relabel 4)
  let c4 := coRoot sharp (relabel 3)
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
      *(design.weight (relabel 1)+design.weight (relabel 2)) = 1 := by
    rw [data.b_sq]
    simpa only [selectionBetaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassB
  have hG : (2*data.g^2+1)
      *(design.weight (relabel 4)+design.weight (relabel 3)) = 1 := by
    rw [data.g_sq]
    simpa only [selectionGammaClassWeight, sharp, naimarkSharpDesign_weight,
      add_comm] using hclassG
  have hsumRelabel : ∑ slot : Fin 5, design.weight (relabel slot) = 1 := by
    rw [Equiv.sum_comp relabel]
    exact design.weight_sum_one
  have hsum : design.weight (relabel 0)+design.weight (relabel 1)
      +design.weight (relabel 2)+design.weight (relabel 4)
      +design.weight (relabel 3) = 1 := by
    rw [Fin.sum_univ_five] at hsumRelabel
    linarith
  have hc (slot : Fin 5) :
      coRoot sharp (relabel slot)^2 = 1-design.weight (relabel slot) := by
    simpa only [sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel slot)
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ :=
    fiveThreeRawStationary_cleared_diagonals stationary
  have h1' : 5*data.g^2*(nu 0+nu 1)
        +20*data.b^2*data.g^2*(nu 5+nu 4)+5*nu 6 = c1^2 := by
    dsimp only [nu, c1]
    ring_nf at hd1 ⊢
    exact hd1
  have h2' : 5*data.g^2*((nu 0+nu 1+nu 2+nu 3)-(nu 0+nu 1))
        +20*data.b^2*data.g^2*(nu 5+nu 4)+5*nu 7 = c2^2 := by
    dsimp only [nu, c2]
    ring_nf at hd2 ⊢
    exact hd2
  have h4' : 5*data.b^2*((nu 0+nu 1+nu 2+nu 3)-(nu 1+nu 3))
        +5*nu 4+20*data.b^2*data.g^2*(nu 6+nu 7) = c4^2 := by
    dsimp only [nu, c4]
    ring_nf at hd3 ⊢
    exact hd3
  have h3' : 5*data.b^2*(nu 1+nu 3)+5*nu 5
        +20*data.b^2*data.g^2*(nu 6+nu 7) = c3^2 := by
    dsimp only [nu, c3]
    ring_nf at hd4 ⊢
    exact hd4
  exact fiveThreeFixed_eq_weight_of_system
    (sq_pos_of_pos data.a_pos) (sq_pos_of_pos data.b_pos)
    (sq_pos_of_pos data.g_pos)
    (sq_pos_of_pos (coRoot_pos sharp (by norm_num) (relabel 0)))
    data.class_surface
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 1))
    (design.weight_pos (relabel 2)) (design.weight_pos (relabel 4))
    (design.weight_pos (relabel 3)) hsum hA hB hG
    (hc 0) (hc 1) (hc 2) (hc 4) (hc 3)
    hd0 h1' h2' h3' h4'
    (fiveThreeRawStationary_comm_zero_four_aggregate stationary)

theorem fiveThreeRawStationary_fixed_five_pos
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
    0 < stationary.rawMultiplier 5 := by
  rw [fiveThreeRawStationary_fixed_five_formula
    design htie dual frame relabel halpha hbeta hgamma data stationary]
  exact fiveThreeFixed_weight_formula_pos
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 1))
    (design.weight_pos (relabel 2)) (design.weight_pos (relabel 3))

end Gtz
