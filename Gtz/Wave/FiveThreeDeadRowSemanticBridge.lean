/-
# Semantic bridge from the raw stationary assembly to the dead-row scalar

Pull the primal projection and raw assembly back through the canonical label
permutation and conjugate both by the square-one orientation diagonal.  This
removes every sign from their entries while preserving multiplication and
commutation.  The canonical `(0,1)` commutator can then be expanded into the
scalar expression eliminated in `FiveThreeDeadRowScalarElimination`.
-/
import Gtz.Wave.FiveThreeDeadRowScalarElimination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 30000

namespace Gtz

open Matrix

/-- Pull a matrix back through a label permutation and conjugate it by a
diagonal sign function. -/
noncomputable def signedRelabelMatrix
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (matrix : Matrix (Fin size) (Fin size) ℝ) : Matrix (Fin size) (Fin size) ℝ :=
  fun first second => sign first * sign second * matrix (relabel first) (relabel second)

/-- **SQUARE-ONE SIGNED RELABELING PRESERVES MATRIX MULTIPLICATION.** -/
theorem signedRelabelMatrix_mul
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1)
    (left right : Matrix (Fin size) (Fin size) ℝ) :
    signedRelabelMatrix relabel sign (left*right)
      = signedRelabelMatrix relabel sign left
          * signedRelabelMatrix relabel sign right := by
  ext first second
  rw [signedRelabelMatrix, Matrix.mul_apply, Matrix.mul_apply,
    Finset.mul_sum, ← Equiv.sum_comp relabel]
  refine Finset.sum_congr rfl fun middle _ => ?_
  have hmiddle : sign middle * sign middle = 1 := by
    simpa only [pow_two] using hsign middle
  rw [signedRelabelMatrix, signedRelabelMatrix]
  calc
    sign first * sign second *
          (left (relabel first) (relabel middle)
            * right (relabel middle) (relabel second))
        = (sign middle * sign middle)
          * (sign first * sign second
            * (left (relabel first) (relabel middle)
              * right (relabel middle) (relabel second))) := by rw [hmiddle, one_mul]
    _ = sign first * sign middle * left (relabel first) (relabel middle)
          * (sign middle * sign second
            * right (relabel middle) (relabel second)) := by ring

/-- Consequently a commuting pair remains commuting after signed relabeling. -/
theorem signedRelabelMatrix_commutes
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1)
    (left right : Matrix (Fin size) (Fin size) ℝ)
    (hcommutes : left*right = right*left) :
    signedRelabelMatrix relabel sign left
        * signedRelabelMatrix relabel sign right
      = signedRelabelMatrix relabel sign right
        * signedRelabelMatrix relabel sign left := by
  rw [← signedRelabelMatrix_mul relabel sign hsign,
    hcommutes, signedRelabelMatrix_mul relabel sign hsign]

/-- The orientation function carried by the explicit tight-row data. -/
def fiveThreeOrientation
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) : Fin 5 → ℝ :=
  selectionClassOrientationFactor data.signBeta data.signGamma
    data.betaMemberSign data.gammaMemberSign

noncomputable def fiveThreeCanonicalProjection
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  signedRelabelMatrix relabel (fiveThreeOrientation data)
    (projectionOfDesign design)

noncomputable def fiveThreeCanonicalRawAssembly
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  signedRelabelMatrix relabel (fiveThreeOrientation data)
    (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      stationary.rawMultiplier (fiveThreeExplicitRawRow data))

/-- The canonical pulled-back projection and raw assembly commute. -/
theorem fiveThreeCanonicalProjection_commutes_rawAssembly
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    fiveThreeCanonicalProjection data * fiveThreeCanonicalRawAssembly stationary
      = fiveThreeCanonicalRawAssembly stationary * fiveThreeCanonicalProjection data := by
  apply signedRelabelMatrix_commutes relabel (fiveThreeOrientation data)
  · intro label
    exact selectionClassOrientationFactor_sq data.signBeta_sq data.signGamma_sq
      data.betaMemberSign_sq data.gammaMemberSign_sq label
  · exact stationary.raw_commutes

/-- **THE CANONICAL PROJECTION ENTRY, WITH THE CLASS SCALE CLEARED.** -/
theorem fiveThreeCanonicalProjection_cleared_apply
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (first second : Fin 5) :
    selectionClassReadingScale data.a data.b data.g
        * fiveThreeCanonicalProjection data first second
      = selectionClassReadingScale data.a data.b data.g
          * (1 : Matrix (Fin 5) (Fin 5) ℝ) first second
        - coRoot (naimarkSharpDesign frame (by norm_num)) (relabel first)
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel second)
          * selectionClassClearedReadingGram data.a data.b data.g
              (selectionStratumClass first) (selectionStratumClass second) := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  have hprojection : projectionOfDesign design = 1 - totalGapHat sharp :=
    projectionOfDesign_eq_one_sub_totalGapHat_naimarkSharpDesign frame (by norm_num)
  have htable := data.coPairing_table first second
  have hfirstSq := selectionClassOrientationFactor_sq
    data.signBeta_sq data.signGamma_sq data.betaMemberSign_sq
    data.gammaMemberSign_sq first
  rcases eq_or_ne first second with rfl | hne
  · rw [fiveThreeCanonicalProjection, signedRelabelMatrix, hprojection,
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_eq,
      totalGapHat_apply]
    change selectionClassReadingScale data.a data.b data.g
          * (fiveThreeOrientation data first * fiveThreeOrientation data first
            * (1 - coRoot sharp (relabel first) * coRoot sharp (relabel first)
              * coPairing sharp (relabel first) (relabel first)))
        = _
    have hfactor : fiveThreeOrientation data first * fiveThreeOrientation data first = 1 := by
      simpa only [fiveThreeOrientation, pow_two] using hfirstSq
    change selectionClassReadingScale data.a data.b data.g
        * coPairing sharp (relabel first) (relabel first)
      = fiveThreeOrientation data first * fiveThreeOrientation data first
        * selectionClassClearedReadingGram data.a data.b data.g
          (selectionStratumClass first) (selectionStratumClass first) at htable
    rw [hfactor, one_mul] at htable
    rw [hfactor, one_mul]
    linear_combination -(coRoot sharp (relabel first) * coRoot sharp (relabel first)) * htable
  · have hrelabelNe : relabel first ≠ relabel second := relabel.injective.ne hne
    have hsecondSq := selectionClassOrientationFactor_sq
      data.signBeta_sq data.signGamma_sq data.betaMemberSign_sq
      data.gammaMemberSign_sq second
    have hpair : (fiveThreeOrientation data first * fiveThreeOrientation data second)
          * (fiveThreeOrientation data first * fiveThreeOrientation data second) = 1 := by
      have hfirst : fiveThreeOrientation data first * fiveThreeOrientation data first = 1 := by
        simpa only [fiveThreeOrientation, pow_two] using hfirstSq
      have hsecond : fiveThreeOrientation data second * fiveThreeOrientation data second = 1 := by
        simpa only [fiveThreeOrientation, pow_two] using hsecondSq
      calc
        (fiveThreeOrientation data first * fiveThreeOrientation data second)
            * (fiveThreeOrientation data first * fiveThreeOrientation data second)
          = (fiveThreeOrientation data first * fiveThreeOrientation data first)
            * (fiveThreeOrientation data second * fiveThreeOrientation data second) := by ring
        _ = 1 := by rw [hfirst, hsecond, one_mul]
    rw [fiveThreeCanonicalProjection, signedRelabelMatrix, hprojection,
      Matrix.sub_apply, Matrix.one_apply_ne hrelabelNe,
      Matrix.one_apply_ne hne, totalGapHat_apply]
    simp only [zero_sub]
    change selectionClassReadingScale data.a data.b data.g
          * (fiveThreeOrientation data first * fiveThreeOrientation data second
            * (-(coRoot sharp (relabel first) * coRoot sharp (relabel second)
              * coPairing sharp (relabel first) (relabel second)))) = _
    change selectionClassReadingScale data.a data.b data.g
        * coPairing sharp (relabel first) (relabel second)
      = fiveThreeOrientation data first * fiveThreeOrientation data second
        * selectionClassClearedReadingGram data.a data.b data.g
          (selectionStratumClass first) (selectionStratumClass second) at htable
    calc
      selectionClassReadingScale data.a data.b data.g
            * (fiveThreeOrientation data first * fiveThreeOrientation data second
              * (-(coRoot sharp (relabel first) * coRoot sharp (relabel second)
                * coPairing sharp (relabel first) (relabel second))))
          = -(coRoot sharp (relabel first) * coRoot sharp (relabel second))
            * (fiveThreeOrientation data first * fiveThreeOrientation data second)
            * (selectionClassReadingScale data.a data.b data.g
              * coPairing sharp (relabel first) (relabel second)) := by ring
      _ = -(coRoot sharp (relabel first) * coRoot sharp (relabel second))
            * (fiveThreeOrientation data first * fiveThreeOrientation data second)
            * ((fiveThreeOrientation data first * fiveThreeOrientation data second)
              * selectionClassClearedReadingGram data.a data.b data.g
                (selectionStratumClass first) (selectionStratumClass second)) := by rw [htable]
      _ = -(coRoot sharp (relabel first) * coRoot sharp (relabel second)
            * selectionClassClearedReadingGram data.a data.b data.g
              (selectionStratumClass first) (selectionStratumClass second)) := by
          calc
            _ = -(coRoot sharp (relabel first) * coRoot sharp (relabel second))
                * ((fiveThreeOrientation data first * fiveThreeOrientation data second)
                  * (fiveThreeOrientation data first * fiveThreeOrientation data second))
                * selectionClassClearedReadingGram data.a data.b data.g
                    (selectionStratumClass first) (selectionStratumClass second) := by ring
            _ = _ := by rw [hpair, mul_one]; ring
      _ = selectionClassReadingScale data.a data.b data.g * 0
            - coRoot sharp (relabel first) * coRoot sharp (relabel second)
              * selectionClassClearedReadingGram data.a data.b data.g
                (selectionStratumClass first) (selectionStratumClass second) := by ring

/-- **THE CANONICAL RAW ASSEMBLY ENTRY IS THE UNSIGNED POLYNOMIAL ROW SUM.** -/
theorem fiveThreeCanonicalRawAssembly_apply
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (first second : Fin 5) :
    fiveThreeCanonicalRawAssembly stationary first second
      = ∑ active : Fin 8, stationary.rawMultiplier active
          * ((fiveThreeCanonicalNullRow data active first
              / coRoot (naimarkSharpDesign frame (by norm_num)) (relabel first))
            * (fiveThreeCanonicalNullRow data active second
              / coRoot (naimarkSharpDesign frame (by norm_num)) (relabel second))) := by
  rw [fiveThreeCanonicalRawAssembly, signedRelabelMatrix,
    chartMultiplierAssembly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun active _ => ?_
  have hfirstSq := selectionClassOrientationFactor_sq
    data.signBeta_sq data.signGamma_sq data.betaMemberSign_sq
    data.gammaMemberSign_sq first
  have hsecondSq := selectionClassOrientationFactor_sq
    data.signBeta_sq data.signGamma_sq data.betaMemberSign_sq
    data.gammaMemberSign_sq second
  change fiveThreeOrientation data first * fiveThreeOrientation data second
        * (stationary.rawMultiplier active
          * (fiveThreeExplicitRawRow data active (relabel first)
            * fiveThreeExplicitRawRow data active (relabel second))) = _
  have hrawFirst : fiveThreeExplicitRawRow data active (relabel first)
      = fiveThreeOrientation data first * fiveThreeCanonicalNullRow data active first
          / coRoot (naimarkSharpDesign frame (by norm_num)) (relabel first) := by
    simp [fiveThreeExplicitRawRow, selectionRawTightRow, coRootDescale,
      selectionRelabeledOrientedVector, fiveThreeOrientation]
  have hrawSecond : fiveThreeExplicitRawRow data active (relabel second)
      = fiveThreeOrientation data second * fiveThreeCanonicalNullRow data active second
          / coRoot (naimarkSharpDesign frame (by norm_num)) (relabel second) := by
    simp [fiveThreeExplicitRawRow, selectionRawTightRow, coRootDescale,
      selectionRelabeledOrientedVector, fiveThreeOrientation]
  rw [hrawFirst, hrawSecond]
  have hfirst : fiveThreeOrientation data first * fiveThreeOrientation data first = 1 := by
    simpa only [fiveThreeOrientation, pow_two] using hfirstSq
  have hsecond : fiveThreeOrientation data second * fiveThreeOrientation data second = 1 := by
    simpa only [fiveThreeOrientation, pow_two] using hsecondSq
  calc
    _ = (fiveThreeOrientation data first * fiveThreeOrientation data first)
        * (fiveThreeOrientation data second * fiveThreeOrientation data second)
        * (stationary.rawMultiplier active
          * ((fiveThreeCanonicalNullRow data active first
              / coRoot (naimarkSharpDesign frame (by norm_num)) (relabel first))
            * (fiveThreeCanonicalNullRow data active second
              / coRoot (naimarkSharpDesign frame (by norm_num)) (relabel second)))) := by ring
    _ = _ := by rw [hfirst, hsecond, one_mul]; ring

/-- The canonical projection entry with the positive class scale divided out. -/
theorem fiveThreeCanonicalProjection_apply
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (first second : Fin 5) :
    fiveThreeCanonicalProjection data first second
      = (selectionClassReadingScale data.a data.b data.g
            * (1 : Matrix (Fin 5) (Fin 5) ℝ) first second
          - coRoot (naimarkSharpDesign frame (by norm_num)) (relabel first)
            * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel second)
            * selectionClassClearedReadingGram data.a data.b data.g
                (selectionStratumClass first) (selectionStratumClass second))
        / selectionClassReadingScale data.a data.b data.g := by
  rw [eq_div_iff (selectionClassReadingScale_pos
    data.a_pos data.b_pos data.g_pos data.class_surface).ne']
  simpa only [mul_comm] using
    fiveThreeCanonicalProjection_cleared_apply data first second

noncomputable def fiveThreeCanonicalRawCommutator
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fiveThreeCanonicalProjection data * fiveThreeCanonicalRawAssembly stationary
    - fiveThreeCanonicalRawAssembly stationary * fiveThreeCanonicalProjection data

theorem fiveThreeCanonicalRawCommutator_eq_zero
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    fiveThreeCanonicalRawCommutator stationary = 0 := by
  rw [fiveThreeCanonicalRawCommutator,
    fiveThreeCanonicalProjection_commutes_rawAssembly stationary, sub_self]

/-- **THE FIRST DEAD CANONICAL COMMUTATOR IS THE ELIMINATION'S LINEAR
EXPRESSION.** -/
theorem fiveThreeCanonicalRawCommutator_zero_one_of_dead
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (hdead0 : stationary.rawMultiplier 0 = 0)
    (hdead1 : stationary.rawMultiplier 1 = 0) :
    fiveThreeCanonicalRawCommutator stationary 0 1
      = fiveThreeDeadRowLinearComm data.a data.b data.g
          (coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0))
          (coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 1))
          (stationary.rawMultiplier 2) (stationary.rawMultiplier 3)
          (stationary.rawMultiplier 4) (stationary.rawMultiplier 5)
          (stationary.rawMultiplier 6) := by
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
    Matrix.one_apply, hdead0, hdead1, fiveThreeDeadRowLinearComm]
  field_simp [hscaleNe, hrootNe, haNe, hDNe, hDNe', haDNe]
  let d := -1+data.b^2*data.g^2*16
  let rhs := -(data.b
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * data.g^2 * stationary.rawMultiplier 4 * 2)
      - data.b * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * data.g^2 * stationary.rawMultiplier 5 * 2
      + data.b * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 0)^2
          * stationary.rawMultiplier 6
      + data.b * data.g^2
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 1)^2
          * data.a^2 * stationary.rawMultiplier 2 * 2
      + data.b * data.g^2
          * coRoot (naimarkSharpDesign frame (by norm_num)) (relabel 1)^2
          * data.a^2 * stationary.rawMultiplier 3 * 2
  have hdinv : d*d⁻¹ = 1 := by
    exact mul_inv_cancel₀ hDNe'
  linear_combination rhs*hdinv

/-- **A DEAD FIRST ADJACENT PAIR CLEARS THE FIVE STATIONARY DIAGONALS TO
THE SCALAR ELIMINATION SYSTEM.**  This is the last denominator-clearing
bridge between the design-valued stationary datum and the polynomial rows. -/
theorem fiveThreeRawStationary_cleared_diagonals_of_dead_zero_one
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (hdead0 : stationary.rawMultiplier 0 = 0)
    (hdead1 : stationary.rawMultiplier 1 = 0) :
    let nu := stationary.rawMultiplier
    let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
    20*data.a^2*data.b^2*data.g^2*(nu 2+nu 3)
          = coRoot sharp (relabel 0)^2
      ∧ 20*data.b^2*data.g^2*(nu 4+nu 5)+5*nu 6
          = coRoot sharp (relabel 1)^2
      ∧ 20*data.b^2*data.g^2*(nu 4+nu 5)
          + 5*data.g^2*(nu 2+nu 3)+5*nu 7
          = coRoot sharp (relabel 2)^2
      ∧ 20*data.b^2*data.g^2*(nu 6+nu 7)
          + 5*data.b^2*nu 2+5*nu 4
          = coRoot sharp (relabel 3)^2
      ∧ 20*data.b^2*data.g^2*(nu 6+nu 7)
          + 5*data.b^2*nu 3+5*nu 5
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
  simp only [hdead0, hdead1, zero_mul, zero_add] at h0 h1 h3 h4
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

/-- **THE FIRST ADJACENT RAW MULTIPLIER PAIR CANNOT BOTH DIE.**

The proof is now entirely compositional: the actual signed/relabelled
commutator is zero, its `(0,1)` entry is the scalar linear functional, the
five stationary diagonals eliminate that functional, and the classified
rank-two class laws make its square strictly positive. -/
theorem false_of_fiveThreeRawStationary_dead_zero_one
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
    (hdead1 : stationary.rawMultiplier 1 = 0) : False := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  let c0 := coRoot sharp (relabel 0)
  let c1 := coRoot sharp (relabel 1)
  let c2 := coRoot sharp (relabel 2)
  let c3 := coRoot sharp (relabel 3)
  let c4 := coRoot sharp (relabel 4)
  let nu := stationary.rawMultiplier
  have htieSharp : IsTie sharp := by
    exact isTie_naimarkSharpDesign_of_isTie frame (by norm_num) htie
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
  have hc0 : c0^2 = 1-design.weight (relabel 0) := by
    simpa only [c0, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 0)
  have hc1 : c1^2 = 1-design.weight (relabel 1) := by
    simpa only [c1, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 1)
  have hc2 : c2^2 = 1-design.weight (relabel 2) := by
    simpa only [c2, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 2)
  have hc3 : c3^2 = 1-design.weight (relabel 3) := by
    simpa only [c3, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 3)
  have hc4 : c4^2 = 1-design.weight (relabel 4) := by
    simpa only [c4, sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (relabel 4)
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    fiveThreeRawStationary_cleared_diagonals_of_dead_zero_one
      stationary hdead0 hdead1
  have hscalePos := fiveThreeDeadRowEliminationScale_pos
    data.a_pos data.b_pos data.g_pos
    (coRoot_pos sharp (by norm_num) (relabel 0))
    (coRoot_pos sharp (by norm_num) (relabel 1)) data.class_surface
  have hlinear := fiveThreeDeadRowLinearComm_eq_eliminated
    (coRoot_pos sharp (by norm_num) (relabel 0)).ne'
    (coRoot_pos sharp (by norm_num) (relabel 1)).ne'
    hscalePos.ne' h0 h1 h2 h3 h4
  have hcommEntry : fiveThreeCanonicalRawCommutator stationary 0 1 = 0 := by
    rw [fiveThreeCanonicalRawCommutator_eq_zero stationary]
    rfl
  rw [fiveThreeCanonicalRawCommutator_zero_one_of_dead
    stationary hdead0 hdead1] at hcommEntry
  have helimSquare := fiveThreeDeadRowEliminatedComm_sq
    data.a data.b data.g c0 c1 c2 c3 c4
  have hweightSquare := fiveThreeDeadRowEliminatedCommSq_eq_weight
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 1))
    (design.weight_pos (relabel 2)) (design.weight_pos (relabel 3))
    (design.weight_pos (relabel 4)) hsum hA hB hG hc0 hc1 hc2 hc3 hc4
  have hsquare :
      fiveThreeDeadRowLinearComm data.a data.b data.g c0 c1
          (nu 2) (nu 3) (nu 4) (nu 5) (nu 6) ^ 2
        = fiveThreeDeadRowCommSquare
            (design.weight (relabel 0)) (design.weight (relabel 1))
              (design.weight (relabel 2)) := by
    rw [hlinear, helimSquare, hweightSquare]
  have hsumGrouped : design.weight (relabel 0)+design.weight (relabel 1)
      +design.weight (relabel 2)
      +(design.weight (relabel 3)+design.weight (relabel 4)) = 1 := by
    linarith [hsum]
  exact false_of_comm_eq_zero_of_sq_eq_fiveThreeDeadRowCommSquare
    (design.weight_pos (relabel 0)) (design.weight_pos (relabel 1))
    (design.weight_pos (relabel 2))
    (add_pos (design.weight_pos (relabel 3)) (design.weight_pos (relabel 4)))
    hsumGrouped hcommEntry hsquare

end Gtz
