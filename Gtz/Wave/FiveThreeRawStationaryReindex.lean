/-
# The explicit five-three stationary datum on unnormalized polynomial rows

The active family is now indexed by `Fin 8`, and the explicit tight rows are
normalized versions of known polynomial rows.  Absorb each squared norm into
its multiplier.  The resulting raw assembly has the same constant diagonal
and commutes with the primal projection, while zero multiplier support is
preserved exactly.
-/
import Gtz.Wave.FiveThreeActiveFamilyReindex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The normalization-free stationary data consumed by the scalar
elimination. -/
structure FiveThreeRawStationaryData
    (design : WeightedDesign 5 3) (dual : NaimarkDual design 2)
    (frame : SharpFrame dual) (relabel : Equiv.Perm (Fin 5))
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) where
  unitMultiplier : Fin 8 → ℝ
  rawMultiplier : Fin 8 → ℝ
  unitStationary : IsChartStationaryData 3 (projectionOfDesign design)
    design.weight 0 (Finset.univ : Finset (Fin 8))
    (relabeledFiveThreeActiveTriple relabel) unitMultiplier
    (fiveThreeExplicitTightRow data)
  rawMultiplier_def : rawMultiplier =
    rescaledTightMultiplier unitMultiplier (fiveThreeExplicitRawRow data)
  raw_nonneg : ∀ active : Fin 8, 0 ≤ rawMultiplier active
  raw_zero_iff : ∀ active : Fin 8,
    rawMultiplier active = 0 ↔ unitMultiplier active = 0
  raw_diagonal : ∀ label : Fin 5,
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) rawMultiplier
      (fiveThreeExplicitRawRow data) label label = ((5 : ℕ) : ℝ)⁻¹
  raw_commutes : projectionOfDesign design
      * chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) rawMultiplier
          (fiveThreeExplicitRawRow data)
    = chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) rawMultiplier
        (fiveThreeExplicitRawRow data) * projectionOfDesign design

/-- Every indexed raw row is nonzero. -/
theorem fiveThreeExplicitRawRow_ne_zero
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (active : Fin 8) : fiveThreeExplicitRawRow data active ≠ 0 := by
  have hunit := (fiveThreeExplicitTightRow_isTight data active).isUnit
  intro hzero
  rw [fiveThreeExplicitTightRow, hzero] at hunit
  simp [normalizedDirection, dotProduct] at hunit

/-- **EVERY PRIMITIVE FIVE-THREE TIE HAS THE RAW `Fin 8` STATIONARY DATA.** -/
theorem exists_fiveThreeRawStationaryData
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    Nonempty (FiveThreeRawStationaryData design dual frame relabel data) := by
  obtain ⟨unitMultiplier, hstationary⟩ :=
    exists_finEight_stationary_explicitFiveThreeRows
      design htie hprimitive dual frame relabel pattern data
  let rawMultiplier :=
    rescaledTightMultiplier unitMultiplier (fiveThreeExplicitRawRow data)
  have hrawNe : ∀ active ∈ (Finset.univ : Finset (Fin 8)),
      fiveThreeExplicitRawRow data active ≠ 0 :=
    fun active _ => fiveThreeExplicitRawRow_ne_zero data active
  have htightEq : (fun active => normalizedDirection
      (fiveThreeExplicitRawRow data active)) = fiveThreeExplicitTightRow data := rfl
  have hdiag : ∀ label,
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) rawMultiplier
        (fiveThreeExplicitRawRow data) label label = ((5 : ℕ) : ℝ)⁻¹ := by
    have h := rawAssembly_diagonal_of_normalized
      (Finset.univ : Finset (Fin 8)) unitMultiplier
      (fiveThreeExplicitRawRow data) hrawNe ?_
    · simpa only [rawMultiplier] using h
    · intro label
      rw [htightEq]
      exact hstationary.assembly_diagonal label
  have hcommutes : projectionOfDesign design
        * chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) rawMultiplier
            (fiveThreeExplicitRawRow data)
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) rawMultiplier
          (fiveThreeExplicitRawRow data) * projectionOfDesign design := by
    have h := rawAssembly_commutes_of_normalized
      (projectionOfDesign design) (Finset.univ : Finset (Fin 8))
      unitMultiplier (fiveThreeExplicitRawRow data) hrawNe ?_
    · simpa only [rawMultiplier] using h
    · rw [htightEq]
      exact hstationary.assembly_commutes
  refine ⟨{
    unitMultiplier := unitMultiplier
    rawMultiplier := rawMultiplier
    unitStationary := hstationary
    rawMultiplier_def := rfl
    raw_nonneg := ?_
    raw_zero_iff := ?_
    raw_diagonal := hdiag
    raw_commutes := hcommutes }⟩
  · intro active
    exact rescaledTightMultiplier_nonneg unitMultiplier
      (fiveThreeExplicitRawRow data)
      (hstationary.activeWeight_nonneg active (Finset.mem_univ _))
      (fiveThreeExplicitRawRow_ne_zero data active)
  · intro active
    exact rescaledTightMultiplier_eq_zero_iff unitMultiplier
      (fiveThreeExplicitRawRow data)
      (fiveThreeExplicitRawRow_ne_zero data active)

/-- Every raw indexed coordinate square is the corresponding canonical
polynomial divided by its co-weight. -/
theorem fiveThreeExplicitRawRow_apply_sq
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (active : Fin 8) (slot : Fin 5) :
    fiveThreeExplicitRawRow data active (relabel slot)^2
      = fiveThreeCanonicalNullRow data active slot^2
          / (1-design.weight (relabel slot)) := by
  have h := selectionRawTightRow_apply_sq
    (naimarkSharpDesign frame (by norm_num)) relabel
    data.signBeta data.signGamma data.betaMemberSign data.gammaMemberSign
    data.signBeta_sq data.signGamma_sq data.betaMemberSign_sq
    data.gammaMemberSign_sq (fiveThreeCanonicalNullRow data active) slot
  simpa only [fiveThreeExplicitRawRow, naimarkSharpDesign_weight] using h

/-- **THE FIVE RAW DIAGONAL EQUATIONS, IN COMPACT INDEXED FORM.** -/
theorem fiveThreeRawStationary_diagonal_sum
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data)
    (slot : Fin 5) :
    ∑ active : Fin 8, stationary.rawMultiplier active
        * (fiveThreeCanonicalNullRow data active slot^2
          / (1-design.weight (relabel slot))) = ((5 : ℕ) : ℝ)⁻¹ := by
  have hdiag := stationary.raw_diagonal (relabel slot)
  rw [chartMultiplierAssembly_diagonal] at hdiag
  simpa only [fiveThreeExplicitRawRow_apply_sq data] using hdiag

/-- **THE FIVE RAW DIAGONAL EQUATIONS, FULLY EXPANDED.** -/
theorem fiveThreeRawStationary_diagonal_equations
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    {data : FiveThreeExplicitTightRowsData design dual frame relabel}
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    let nu := stationary.rawMultiplier
    let a := data.a
    let b := data.b
    let g := data.g
    nu 0 * ((2*a*b*g)^2 / (1-design.weight (relabel 0)))
        + nu 1 * ((2*a*b*g)^2 / (1-design.weight (relabel 0)))
        + nu 2 * ((2*a*b*g)^2 / (1-design.weight (relabel 0)))
        + nu 3 * ((2*a*b*g)^2 / (1-design.weight (relabel 0))) = ((5 : ℕ) : ℝ)⁻¹
      ∧ nu 0 * (g^2 / (1-design.weight (relabel 1)))
        + nu 1 * (g^2 / (1-design.weight (relabel 1)))
        + nu 4 * ((2*b*g)^2 / (1-design.weight (relabel 1)))
        + nu 5 * ((2*b*g)^2 / (1-design.weight (relabel 1)))
        + nu 6 * (1 / (1-design.weight (relabel 1))) = ((5 : ℕ) : ℝ)⁻¹
      ∧ nu 2 * (g^2 / (1-design.weight (relabel 2)))
        + nu 3 * (g^2 / (1-design.weight (relabel 2)))
        + nu 4 * ((2*b*g)^2 / (1-design.weight (relabel 2)))
        + nu 5 * ((2*b*g)^2 / (1-design.weight (relabel 2)))
        + nu 7 * (1 / (1-design.weight (relabel 2))) = ((5 : ℕ) : ℝ)⁻¹
      ∧ nu 0 * (b^2 / (1-design.weight (relabel 3)))
        + nu 2 * (b^2 / (1-design.weight (relabel 3)))
        + nu 4 * (1 / (1-design.weight (relabel 3)))
        + nu 6 * ((2*b*g)^2 / (1-design.weight (relabel 3)))
        + nu 7 * ((2*b*g)^2 / (1-design.weight (relabel 3))) = ((5 : ℕ) : ℝ)⁻¹
      ∧ nu 1 * (b^2 / (1-design.weight (relabel 4)))
        + nu 3 * (b^2 / (1-design.weight (relabel 4)))
        + nu 5 * (1 / (1-design.weight (relabel 4)))
        + nu 6 * ((2*b*g)^2 / (1-design.weight (relabel 4)))
        + nu 7 * ((2*b*g)^2 / (1-design.weight (relabel 4))) = ((5 : ℕ) : ℝ)⁻¹ := by
  dsimp only
  have h0 := fiveThreeRawStationary_diagonal_sum stationary (0 : Fin 5)
  have h1 := fiveThreeRawStationary_diagonal_sum stationary (1 : Fin 5)
  have h2 := fiveThreeRawStationary_diagonal_sum stationary (2 : Fin 5)
  have h3 := fiveThreeRawStationary_diagonal_sum stationary (3 : Fin 5)
  have h4 := fiveThreeRawStationary_diagonal_sum stationary (4 : Fin 5)
  simp [Fin.sum_univ_eight, fiveThreeCanonicalNullRow,
    selectionNull013, selectionNull014, selectionNull023, selectionNull024,
    selectionNull123, selectionNull124, selectionNull134, selectionNull234]
    at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [div_eq_mul_inv] using h0
  · simpa [div_eq_mul_inv] using h1
  · simpa [div_eq_mul_inv] using h2
  · simpa [div_eq_mul_inv] using h3
  · simpa [div_eq_mul_inv] using h4

end Gtz
