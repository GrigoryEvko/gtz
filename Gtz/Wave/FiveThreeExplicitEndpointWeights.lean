/-
# Explicit weight formulas for the two five-three checkerboard endpoints

The balanced multiplier cone at a primitive `(5,3)` tie is a line.  Its four
moving coordinates form the table `013,014 / 023,024`.  This module removes
the last implicit linear algebra from that line: after rescaling from unit
rows to the canonical polynomial rows, all four row/column marginals and all
four fixed coordinates are rational functions of the five design weights.

Consequently each endpoint is one of four completely explicit vectors.  The
four cases are selected by the signs of the two cross-products of the two
within-class weight splits.
-/
import Gtz.Wave.FiveThreeCheckerboardEndpointData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 30000

namespace Gtz

open Matrix Finset

noncomputable section

/-- The common scale of the four moving raw endpoint coefficients. -/
noncomputable def fiveThreeRawEndpointScale
    (t0 betaTotal gammaTotal : ℝ) : ℝ :=
  2*t0/(5*(t0+betaTotal)*(t0+gammaTotal))

theorem fiveThreeRawEndpointScale_pos
    {t0 betaTotal gammaTotal : ℝ}
    (ht0 : 0 < t0) (hbeta : 0 < betaTotal) (hgamma : 0 < gammaTotal) :
    0 < fiveThreeRawEndpointScale t0 betaTotal gammaTotal := by
  rw [fiveThreeRawEndpointScale]
  positivity

/-- The four moving row/column marginals forced by the class weights. -/
theorem fiveThreeRawMovingMarginals_eq_weight
    {B G t0 t1 t2 t3 t4 : ℝ} {nu : Fin 8 → ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4)
    (hsum : t0+t1+t2+t3+t4 = 1)
    (hB : (2*B+1)*(t1+t2) = 1)
    (hG : (2*G+1)*(t3+t4) = 1)
    (h4 : nu 4 = t4*(t1+t2)/(5*(t0+t1+t2)))
    (h5 : nu 5 = t3*(t1+t2)/(5*(t0+t1+t2)))
    (h6 : nu 6 = t2*(t3+t4)/(5*(t0+t3+t4)))
    (h7 : nu 7 = t1*(t3+t4)/(5*(t0+t3+t4)))
    (hd1 : 5*G*(nu 0+nu 1)+20*B*G*(nu 4+nu 5)+5*nu 6 = 1-t1)
    (hd2 : 5*G*(nu 2+nu 3)+20*B*G*(nu 4+nu 5)+5*nu 7 = 1-t2)
    (hd3 : 5*B*(nu 0+nu 2)+5*nu 4+20*B*G*(nu 6+nu 7) = 1-t3)
    (hd4 : 5*B*(nu 1+nu 3)+5*nu 5+20*B*G*(nu 6+nu 7) = 1-t4) :
    let scale := fiveThreeRawEndpointScale t0 (t1+t2) (t3+t4)
    nu 0+nu 1 = scale*t2*(t3+t4)
      ∧ nu 2+nu 3 = scale*t1*(t3+t4)
      ∧ nu 0+nu 2 = scale*(t1+t2)*t4
      ∧ nu 1+nu 3 = scale*(t1+t2)*t3 := by
  dsimp only
  have ht12 : 0 < t1+t2 := add_pos ht1 ht2
  have ht34 : 0 < t3+t4 := add_pos ht3 ht4
  have ht012 : 0 < t0+t1+t2 := by positivity
  have ht034 : 0 < t0+t3+t4 := by positivity
  have hB' : B = (1-(t1+t2))/(2*(t1+t2)) := by
    rw [eq_div_iff (by positivity : 2*(t1+t2) ≠ 0)]
    nlinarith [hB]
  have hG' : G = (1-(t3+t4))/(2*(t3+t4)) := by
    rw [eq_div_iff (by positivity : 2*(t3+t4) ≠ 0)]
    nlinarith [hG]
  have hB'' : B = (t0+t3+t4)/(2*(t1+t2)) := by
    rw [eq_div_iff (by positivity : 2*(t1+t2) ≠ 0)]
    nlinarith [hB, hsum]
  have hG'' : G = (t0+t1+t2)/(2*(t3+t4)) := by
    rw [eq_div_iff (by positivity : 2*(t3+t4) ≠ 0)]
    nlinarith [hG, hsum]
  have hone1 : 1-t1 = t0+t2+t3+t4 := by linarith
  have hone2 : 1-t2 = t0+t1+t3+t4 := by linarith
  have hone3 : 1-t3 = t0+t1+t2+t4 := by linarith
  have hone4 : 1-t4 = t0+t1+t2+t3 := by linarith
  have hbetaSlack : 0 < 1-(t1+t2) := by linarith
  have hgammaSlack : 0 < 1-(t3+t4) := by linarith
  have hBpos : 0 < B := by rw [hB']; exact div_pos hbetaSlack (by positivity)
  have hGpos : 0 < G := by rw [hG']; exact div_pos hgammaSlack (by positivity)
  have hrow0 : nu 0+nu 1
      = ((1-t1)-20*B*G*(nu 4+nu 5)-5*nu 6)/(5*G) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hGpos.ne')]
    linarith [hd1]
  have hrow1 : nu 2+nu 3
      = ((1-t2)-20*B*G*(nu 4+nu 5)-5*nu 7)/(5*G) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hGpos.ne')]
    linarith [hd2]
  have hcol0 : nu 0+nu 2
      = ((1-t3)-5*nu 4-20*B*G*(nu 6+nu 7))/(5*B) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hBpos.ne')]
    linarith [hd3]
  have hcol1 : nu 1+nu 3
      = ((1-t4)-5*nu 5-20*B*G*(nu 6+nu 7))/(5*B) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hBpos.ne')]
    linarith [hd4]
  constructor
  · rw [hrow0, hone1, hB'', hG'']
    simp only [h4, h5, h6]
    rw [fiveThreeRawEndpointScale]
    field_simp [ht12.ne', ht34.ne', ht012.ne', ht034.ne']
    ring
  constructor
  · rw [hrow1, hone2, hB'', hG'']
    simp only [h4, h5, h7]
    rw [fiveThreeRawEndpointScale]
    field_simp [ht12.ne', ht34.ne', ht012.ne', ht034.ne']
    ring
  constructor
  · rw [hcol0, hone3, hB'', hG'']
    simp only [h4, h6, h7]
    rw [fiveThreeRawEndpointScale]
    field_simp [ht12.ne', ht34.ne', ht012.ne', ht034.ne']
    ring
  · rw [hcol1, hone4, hB'', hG'']
    simp only [h5, h6, h7]
    rw [fiveThreeRawEndpointScale]
    field_simp [ht12.ne', ht34.ne', ht012.ne', ht034.ne']
    ring

/-- Endpoint with moving coordinate `013` equal to zero. -/
noncomputable def fiveThreeRawEndpointZero0
    (t0 t1 t2 t3 t4 : ℝ) : Fin 8 → ℝ :=
  let scale := fiveThreeRawEndpointScale t0 (t1+t2) (t3+t4)
  ![0,
    scale*t2*(t3+t4),
    scale*(t1+t2)*t4,
    scale*(t1*t3-t2*t4),
    t4*(t1+t2)/(5*(t0+t1+t2)),
    t3*(t1+t2)/(5*(t0+t1+t2)),
    t2*(t3+t4)/(5*(t0+t3+t4)),
    t1*(t3+t4)/(5*(t0+t3+t4))]

/-- Endpoint with moving coordinate `024` equal to zero. -/
noncomputable def fiveThreeRawEndpointZero3
    (t0 t1 t2 t3 t4 : ℝ) : Fin 8 → ℝ :=
  let scale := fiveThreeRawEndpointScale t0 (t1+t2) (t3+t4)
  ![scale*(t2*t4-t1*t3),
    scale*(t1+t2)*t3,
    scale*t1*(t3+t4),
    0,
    t4*(t1+t2)/(5*(t0+t1+t2)),
    t3*(t1+t2)/(5*(t0+t1+t2)),
    t2*(t3+t4)/(5*(t0+t3+t4)),
    t1*(t3+t4)/(5*(t0+t3+t4))]

/-- Endpoint with moving coordinate `014` equal to zero. -/
noncomputable def fiveThreeRawEndpointZero1
    (t0 t1 t2 t3 t4 : ℝ) : Fin 8 → ℝ :=
  let scale := fiveThreeRawEndpointScale t0 (t1+t2) (t3+t4)
  ![scale*t2*(t3+t4),
    0,
    scale*(t1*t4-t2*t3),
    scale*(t1+t2)*t3,
    t4*(t1+t2)/(5*(t0+t1+t2)),
    t3*(t1+t2)/(5*(t0+t1+t2)),
    t2*(t3+t4)/(5*(t0+t3+t4)),
    t1*(t3+t4)/(5*(t0+t3+t4))]

/-- Endpoint with moving coordinate `023` equal to zero. -/
noncomputable def fiveThreeRawEndpointZero2
    (t0 t1 t2 t3 t4 : ℝ) : Fin 8 → ℝ :=
  let scale := fiveThreeRawEndpointScale t0 (t1+t2) (t3+t4)
  ![scale*(t1+t2)*t4,
    scale*(t2*t3-t1*t4),
    0,
    scale*t1*(t3+t4),
    t4*(t1+t2)/(5*(t0+t1+t2)),
    t3*(t1+t2)/(5*(t0+t1+t2)),
    t2*(t3+t4)/(5*(t0+t3+t4)),
    t1*(t3+t4)/(5*(t0+t3+t4))]

/-- **THE FOUR TRANSPORTATION VERTICES ARE THE ONLY POSSIBLE RAW
ENDPOINTS.**  This is denominator-free in the moving block; the only divisions
are the already-forced fixed coefficients and their common scale. -/
theorem fiveThreeRawEndpoint_eq_of_marginals
    {t0 t1 t2 t3 t4 : ℝ} {nu : Fin 8 → ℝ}
    (hmarginals :
      let scale := fiveThreeRawEndpointScale t0 (t1+t2) (t3+t4)
      nu 0+nu 1 = scale*t2*(t3+t4)
        ∧ nu 2+nu 3 = scale*t1*(t3+t4)
        ∧ nu 0+nu 2 = scale*(t1+t2)*t4
        ∧ nu 1+nu 3 = scale*(t1+t2)*t3)
    (hfixed :
      nu 4 = t4*(t1+t2)/(5*(t0+t1+t2))
        ∧ nu 5 = t3*(t1+t2)/(5*(t0+t1+t2))
        ∧ nu 6 = t2*(t3+t4)/(5*(t0+t3+t4))
        ∧ nu 7 = t1*(t3+t4)/(5*(t0+t3+t4))) :
    (nu 0 = 0 → nu = fiveThreeRawEndpointZero0 t0 t1 t2 t3 t4)
      ∧ (nu 3 = 0 → nu = fiveThreeRawEndpointZero3 t0 t1 t2 t3 t4)
      ∧ (nu 1 = 0 → nu = fiveThreeRawEndpointZero1 t0 t1 t2 t3 t4)
      ∧ (nu 2 = 0 → nu = fiveThreeRawEndpointZero2 t0 t1 t2 t3 t4) := by
  let scale := fiveThreeRawEndpointScale t0 (t1+t2) (t3+t4)
  change nu 0+nu 1 = scale*t2*(t3+t4)
      ∧ nu 2+nu 3 = scale*t1*(t3+t4)
      ∧ nu 0+nu 2 = scale*(t1+t2)*t4
      ∧ nu 1+nu 3 = scale*(t1+t2)*t3 at hmarginals
  obtain ⟨hrow0, hrow1, hcol0, hcol1⟩ := hmarginals
  obtain ⟨h4, h5, h6, h7⟩ := hfixed
  constructor
  · intro h0
    have h1 : nu 1 = scale*t2*(t3+t4) := by linarith
    have h2 : nu 2 = scale*(t1+t2)*t4 := by linarith
    have h3 : nu 3 = scale*(t1*t3-t2*t4) := by
      calc
        nu 3 = scale*t1*(t3+t4)-scale*(t1+t2)*t4 := by linarith
        _ = scale*(t1*t3-t2*t4) := by ring
    funext active
    fin_cases active <;>
      simp [fiveThreeRawEndpointZero0, scale, h0, h1, h2, h3, h4, h5, h6, h7]
  constructor
  · intro h3zero
    have h2 : nu 2 = scale*t1*(t3+t4) := by linarith
    have h1 : nu 1 = scale*(t1+t2)*t3 := by linarith
    have h0 : nu 0 = scale*(t2*t4-t1*t3) := by
      calc
        nu 0 = scale*(t1+t2)*t4-scale*t1*(t3+t4) := by linarith
        _ = scale*(t2*t4-t1*t3) := by ring
    funext active
    fin_cases active <;>
      simp [fiveThreeRawEndpointZero3, scale, h0, h1, h2, h3zero,
        h4, h5, h6, h7]
  constructor
  · intro h1zero
    have h0 : nu 0 = scale*t2*(t3+t4) := by linarith
    have h3 : nu 3 = scale*(t1+t2)*t3 := by linarith
    have h2 : nu 2 = scale*(t1*t4-t2*t3) := by
      calc
        nu 2 = scale*(t1+t2)*t4-scale*t2*(t3+t4) := by linarith
        _ = scale*(t1*t4-t2*t3) := by ring
    funext active
    fin_cases active <;>
      simp [fiveThreeRawEndpointZero1, scale, h0, h1zero, h2, h3,
        h4, h5, h6, h7]
  · intro h2zero
    have h0 : nu 0 = scale*(t1+t2)*t4 := by linarith
    have h3 : nu 3 = scale*t1*(t3+t4) := by linarith
    have h1 : nu 1 = scale*(t2*t3-t1*t4) := by
      calc
        nu 1 = scale*t2*(t3+t4)-scale*(t1+t2)*t4 := by linarith
        _ = scale*(t2*t3-t1*t4) := by ring
    funext active
    fin_cases active <;>
      simp [fiveThreeRawEndpointZero2, scale, h0, h1, h2zero, h3,
        h4, h5, h6, h7]

/-- A nonnegative zero-`013` endpoint chooses its exact cross-product chamber. -/
theorem cross_le_of_fiveThreeRawEndpointZero0_nonneg
    {t0 t1 t2 t3 t4 : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4)
    (hnonneg : ∀ active : Fin 8,
      0 ≤ fiveThreeRawEndpointZero0 t0 t1 t2 t3 t4 active) :
    t2*t4 ≤ t1*t3 := by
  have hscale := fiveThreeRawEndpointScale_pos ht0 (add_pos ht1 ht2)
    (add_pos ht3 ht4)
  have hentry := hnonneg 3
  norm_num [fiveThreeRawEndpointZero0] at hentry
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (by simpa [mul_comm] using hentry) hscale)

/-- A nonnegative zero-`024` endpoint chooses the opposite chamber. -/
theorem cross_le_of_fiveThreeRawEndpointZero3_nonneg
    {t0 t1 t2 t3 t4 : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4)
    (hnonneg : ∀ active : Fin 8,
      0 ≤ fiveThreeRawEndpointZero3 t0 t1 t2 t3 t4 active) :
    t1*t3 ≤ t2*t4 := by
  have hscale := fiveThreeRawEndpointScale_pos ht0 (add_pos ht1 ht2)
    (add_pos ht3 ht4)
  have hentry := hnonneg 0
  norm_num [fiveThreeRawEndpointZero3] at hentry
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (by simpa [mul_comm] using hentry) hscale)

/-- A nonnegative zero-`014` endpoint chooses its second cross-product chamber. -/
theorem cross_le_of_fiveThreeRawEndpointZero1_nonneg
    {t0 t1 t2 t3 t4 : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4)
    (hnonneg : ∀ active : Fin 8,
      0 ≤ fiveThreeRawEndpointZero1 t0 t1 t2 t3 t4 active) :
    t2*t3 ≤ t1*t4 := by
  have hscale := fiveThreeRawEndpointScale_pos ht0 (add_pos ht1 ht2)
    (add_pos ht3 ht4)
  have hentry := hnonneg 2
  norm_num [fiveThreeRawEndpointZero1] at hentry
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (by simpa [mul_comm] using hentry) hscale)

/-- A nonnegative zero-`023` endpoint chooses the opposite second chamber. -/
theorem cross_le_of_fiveThreeRawEndpointZero2_nonneg
    {t0 t1 t2 t3 t4 : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (ht3 : 0 < t3) (ht4 : 0 < t4)
    (hnonneg : ∀ active : Fin 8,
      0 ≤ fiveThreeRawEndpointZero2 t0 t1 t2 t3 t4 active) :
    t1*t4 ≤ t2*t3 := by
  have hscale := fiveThreeRawEndpointScale_pos ht0 (add_pos ht1 ht2)
    (add_pos ht3 ht4)
  have hentry := hnonneg 1
  norm_num [fiveThreeRawEndpointZero2] at hentry
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (by simpa [mul_comm] using hentry) hscale)

/-- On the `t4=0` member boundary, the controlling zero-`013` and zero-`023`
vertices coalesce exactly. -/
theorem fiveThreeRawEndpointZero0_eq_zero2_of_t4_eq_zero
    {t0 t1 t2 t3 t4 : ℝ} (ht4 : t4 = 0) :
    fiveThreeRawEndpointZero0 t0 t1 t2 t3 t4
      = fiveThreeRawEndpointZero2 t0 t1 t2 t3 t4 := by
  funext active
  fin_cases active <;>
    simp [fiveThreeRawEndpointZero0, fiveThreeRawEndpointZero2, ht4] <;> ring

/-- On the opposite `t3=0` member boundary, the other two vertices coalesce. -/
theorem fiveThreeRawEndpointZero1_eq_zero3_of_t3_eq_zero
    {t0 t1 t2 t3 t4 : ℝ} (ht3 : t3 = 0) :
    fiveThreeRawEndpointZero1 t0 t1 t2 t3 t4
      = fiveThreeRawEndpointZero3 t0 t1 t2 t3 t4 := by
  funext active
  fin_cases active <;>
    simp [fiveThreeRawEndpointZero1, fiveThreeRawEndpointZero3, ht3] <;> ring

namespace FiveThreeOrientedCheckerboardData

/-- The explicit raw row underlying the datum's normalized tight row. -/
noncomputable def rawRow {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 8 → Fin 5 → ℝ :=
  fiveThreeExplicitRawRow data.explicitRows

theorem rawRow_ne {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (active : Fin 8) :
    data.rawRow active ≠ 0 :=
  fiveThreeExplicitRawRow_ne_zero data.explicitRows active

/-- Rescale any unit-row multiplier on this datum to its raw polynomial-row
multiplier. -/
noncomputable def rawMultiplierOf {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (unitMultiplier : Fin 8 → ℝ) : Fin 8 → ℝ :=
  rescaledTightMultiplier unitMultiplier data.rawRow

/-- Any stationary multiplier on the datum's normalized rows induces the
normalization-free stationary package consumed by the exact class formulas. -/
noncomputable def rawStationaryOf {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (unitMultiplier : Fin 8 → ℝ)
    (stationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple data.relabel)
      unitMultiplier data.tightRow) :
    FiveThreeRawStationaryData design data.dual data.frame data.relabel
      data.explicitRows := by
  have hunit : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple data.relabel) unitMultiplier
      (fiveThreeExplicitTightRow data.explicitRows) := by
    simpa only [data.tightRow_eq_explicit] using stationary
  let rawMultiplier := data.rawMultiplierOf unitMultiplier
  have hrawNe : ∀ active ∈ (Finset.univ : Finset (Fin 8)),
      data.rawRow active ≠ 0 := fun active _ => data.rawRow_ne active
  have hdiag : ∀ label,
      chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) rawMultiplier
        data.rawRow label label = ((5 : ℕ) : ℝ)⁻¹ := by
    exact rawAssembly_diagonal_of_normalized
      (Finset.univ : Finset (Fin 8)) unitMultiplier data.rawRow hrawNe
      hunit.assembly_diagonal
  have hcommutes : projectionOfDesign design
        * chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
            rawMultiplier data.rawRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          rawMultiplier data.rawRow * projectionOfDesign design := by
    exact rawAssembly_commutes_of_normalized (projectionOfDesign design)
      (Finset.univ : Finset (Fin 8)) unitMultiplier data.rawRow hrawNe
      hunit.assembly_commutes
  exact
    { unitMultiplier := unitMultiplier
      rawMultiplier := rawMultiplier
      unitStationary := hunit
      rawMultiplier_def := rfl
      raw_nonneg := fun active =>
        rescaledTightMultiplier_nonneg unitMultiplier data.rawRow
          (hunit.activeWeight_nonneg active (Finset.mem_univ _))
          (data.rawRow_ne active)
      raw_zero_iff := fun active =>
        rescaledTightMultiplier_eq_zero_iff unitMultiplier data.rawRow
          (data.rawRow_ne active)
      raw_diagonal := hdiag
      raw_commutes := hcommutes }

/-- The lower endpoint in normalization-free coordinates. -/
noncomputable def lowerRawStationary {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    FiveThreeRawStationaryData design data.dual data.frame data.relabel
      data.explicitRows :=
  data.rawStationaryOf data.lowerMultiplier data.stationary_lowerMultiplier

/-- The upper endpoint in normalization-free coordinates. -/
noncomputable def upperRawStationary {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    FiveThreeRawStationaryData design data.dual data.frame data.relabel
      data.explicitRows :=
  data.rawStationaryOf data.upperMultiplier data.stationary_upperMultiplier

/-- The four fixed raw coefficients of any stationary multiplier have their
closed positive weight formulas. -/
theorem rawStationary_fixed_formulas {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (stationary : FiveThreeRawStationaryData design data.dual data.frame
      data.relabel data.explicitRows) :
    stationary.rawMultiplier 4
        = design.weight (data.relabel 4)
            *(design.weight (data.relabel 1)+design.weight (data.relabel 2))
          /(5*(design.weight (data.relabel 0)+design.weight (data.relabel 1)
            +design.weight (data.relabel 2)))
      ∧ stationary.rawMultiplier 5
        = design.weight (data.relabel 3)
            *(design.weight (data.relabel 1)+design.weight (data.relabel 2))
          /(5*(design.weight (data.relabel 0)+design.weight (data.relabel 1)
            +design.weight (data.relabel 2)))
      ∧ stationary.rawMultiplier 6
        = design.weight (data.relabel 2)
            *(design.weight (data.relabel 3)+design.weight (data.relabel 4))
          /(5*(design.weight (data.relabel 0)+design.weight (data.relabel 3)
            +design.weight (data.relabel 4)))
      ∧ stationary.rawMultiplier 7
        = design.weight (data.relabel 1)
            *(design.weight (data.relabel 3)+design.weight (data.relabel 4))
          /(5*(design.weight (data.relabel 0)+design.weight (data.relabel 3)
            +design.weight (data.relabel 4))) := by
  exact ⟨
    fiveThreeRawStationary_fixed_four_formula design data.isTie data.dual
      data.frame data.relabel data.alphaClass data.betaClass data.gammaClass
      data.explicitRows stationary,
    fiveThreeRawStationary_fixed_five_formula design data.isTie data.dual
      data.frame data.relabel data.alphaClass data.betaClass data.gammaClass
      data.explicitRows stationary,
    fiveThreeRawStationary_fixed_six_formula design data.isTie data.dual
      data.frame data.relabel data.alphaClass data.betaClass data.gammaClass
      data.explicitRows stationary,
    fiveThreeRawStationary_fixed_seven_formula design data.isTie data.dual
      data.frame data.relabel data.alphaClass data.betaClass data.gammaClass
      data.explicitRows stationary⟩

/-- **THE RAW MOVING TABLE HAS WEIGHT-PRODUCT MARGINALS.** -/
theorem rawStationary_moving_marginals {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (stationary : FiveThreeRawStationaryData design data.dual data.frame
      data.relabel data.explicitRows) :
    let t0 := design.weight (data.relabel 0)
    let t1 := design.weight (data.relabel 1)
    let t2 := design.weight (data.relabel 2)
    let t3 := design.weight (data.relabel 3)
    let t4 := design.weight (data.relabel 4)
    let scale := fiveThreeRawEndpointScale t0 (t1+t2) (t3+t4)
    stationary.rawMultiplier 0+stationary.rawMultiplier 1
        = scale*t2*(t3+t4)
      ∧ stationary.rawMultiplier 2+stationary.rawMultiplier 3
        = scale*t1*(t3+t4)
      ∧ stationary.rawMultiplier 0+stationary.rawMultiplier 2
        = scale*(t1+t2)*t4
      ∧ stationary.rawMultiplier 1+stationary.rawMultiplier 3
        = scale*(t1+t2)*t3 := by
  dsimp only
  let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie data.frame (by norm_num) data.isTie
  obtain ⟨hclassA, hclassB, hclassG⟩ :=
    selectionClass_leverage_laws sharp htieSharp data.relabel
      data.alphaClass data.betaClass data.gammaClass
  have hB : (2*data.explicitRows.b^2+1)
      *(design.weight (data.relabel 1)+design.weight (data.relabel 2)) = 1 := by
    rw [data.explicitRows.b_sq]
    simpa only [selectionBetaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassB
  have hG : (2*data.explicitRows.g^2+1)
      *(design.weight (data.relabel 3)+design.weight (data.relabel 4)) = 1 := by
    rw [data.explicitRows.g_sq]
    simpa only [selectionGammaClassWeight, sharp, naimarkSharpDesign_weight]
      using hclassG
  have hsumRelabel : ∑ slot : Fin 5, design.weight (data.relabel slot) = 1 := by
    rw [Equiv.sum_comp data.relabel]
    exact design.weight_sum_one
  have hsum : design.weight (data.relabel 0)+design.weight (data.relabel 1)
      +design.weight (data.relabel 2)+design.weight (data.relabel 3)
      +design.weight (data.relabel 4) = 1 := by
    simpa only [Fin.sum_univ_five] using hsumRelabel
  obtain ⟨h4, h5, h6, h7⟩ := data.rawStationary_fixed_formulas stationary
  obtain ⟨_hd0, hd1, hd2, hd3, hd4⟩ :=
    fiveThreeRawStationary_cleared_diagonals stationary
  have hc (slot : Fin 5) :
      coRoot sharp (data.relabel slot)^2
        = 1-design.weight (data.relabel slot) := by
    simpa only [sharp, naimarkSharpDesign_weight] using
      coRoot_sq sharp (by norm_num : (2 : ℕ) ≤ 5) (data.relabel slot)
  rw [hc 1] at hd1
  rw [hc 2] at hd2
  rw [hc 3] at hd3
  rw [hc 4] at hd4
  exact fiveThreeRawMovingMarginals_eq_weight
    (design.weight_pos (data.relabel 0))
    (design.weight_pos (data.relabel 1))
    (design.weight_pos (data.relabel 2))
    (design.weight_pos (data.relabel 3))
    (design.weight_pos (data.relabel 4)) hsum hB hG h4 h5 h6 h7
    hd1 hd2 hd3 hd4

/-- The lower raw endpoint kills `013` or `024`. -/
theorem lowerRawStationary_zero {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.lowerRawStationary.rawMultiplier 0 = 0
      ∨ data.lowerRawStationary.rawMultiplier 3 = 0 := by
  rcases (data.endpointMultipliers_zero).1 with hzero | hzero
  · exact Or.inl ((data.lowerRawStationary.raw_zero_iff 0).2 hzero)
  · exact Or.inr ((data.lowerRawStationary.raw_zero_iff 3).2 hzero)

/-- The upper raw endpoint kills `014` or `023`. -/
theorem upperRawStationary_zero {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.upperRawStationary.rawMultiplier 1 = 0
      ∨ data.upperRawStationary.rawMultiplier 2 = 0 := by
  rcases (data.endpointMultipliers_zero).2 with hzero | hzero
  · exact Or.inl ((data.upperRawStationary.raw_zero_iff 1).2 hzero)
  · exact Or.inr ((data.upperRawStationary.raw_zero_iff 2).2 hzero)

/-- **THE LOWER ENDPOINT IS ONE OF TWO EXPLICIT WEIGHT VECTORS.** -/
theorem lowerRawStationary_eq_explicit {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.lowerRawStationary.rawMultiplier =
        fiveThreeRawEndpointZero0
          (design.weight (data.relabel 0))
          (design.weight (data.relabel 1))
          (design.weight (data.relabel 2))
          (design.weight (data.relabel 3))
          (design.weight (data.relabel 4))
      ∨ data.lowerRawStationary.rawMultiplier =
        fiveThreeRawEndpointZero3
          (design.weight (data.relabel 0))
          (design.weight (data.relabel 1))
          (design.weight (data.relabel 2))
          (design.weight (data.relabel 3))
          (design.weight (data.relabel 4)) := by
  have hclass := fiveThreeRawEndpoint_eq_of_marginals
    (data.rawStationary_moving_marginals data.lowerRawStationary)
    (data.rawStationary_fixed_formulas data.lowerRawStationary)
  rcases data.lowerRawStationary_zero with hzero | hzero
  · exact Or.inl (hclass.1 hzero)
  · exact Or.inr (hclass.2.1 hzero)

/-- **THE UPPER ENDPOINT IS ONE OF TWO EXPLICIT WEIGHT VECTORS.** -/
theorem upperRawStationary_eq_explicit {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.upperRawStationary.rawMultiplier =
        fiveThreeRawEndpointZero1
          (design.weight (data.relabel 0))
          (design.weight (data.relabel 1))
          (design.weight (data.relabel 2))
          (design.weight (data.relabel 3))
          (design.weight (data.relabel 4))
      ∨ data.upperRawStationary.rawMultiplier =
        fiveThreeRawEndpointZero2
          (design.weight (data.relabel 0))
          (design.weight (data.relabel 1))
          (design.weight (data.relabel 2))
          (design.weight (data.relabel 3))
          (design.weight (data.relabel 4)) := by
  have hclass := fiveThreeRawEndpoint_eq_of_marginals
    (data.rawStationary_moving_marginals data.upperRawStationary)
    (data.rawStationary_fixed_formulas data.upperRawStationary)
  rcases data.upperRawStationary_zero with hzero | hzero
  · exact Or.inl (hclass.2.2.1 hzero)
  · exact Or.inr (hclass.2.2.2 hzero)

/-- The physical cost of any stationary multiplier on the datum is the same
quadratic form assembled from its normalization-free raw multiplier and raw
polynomial rows. -/
theorem physicalCost_eq_five_mul_rawAssemblyForm
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (unitMultiplier : Fin 8 → ℝ)
    (stationary : IsChartStationaryData 3 (projectionOfDesign design)
      design.weight 0 (Finset.univ : Finset (Fin 8))
      (relabeledFiveThreeActiveTriple data.relabel)
      unitMultiplier data.tightRow)
    (inserted : Fin 3 → ℝ) :
    fiveThreePhysicalCost design data.relabel unitMultiplier data.tightRow inserted
      = 5*((scaledAtomRows design *ᵥ inserted) ⬝ᵥ
        (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (data.rawStationaryOf unitMultiplier stationary).rawMultiplier
          data.rawRow *ᵥ (scaledAtomRows design *ᵥ inserted))) := by
  have hcost := fiveThreePhysicalCost_eq_five_mul_assemblyForm
    design data.relabel unitMultiplier data.tightRow inserted stationary
  have hrawNe : ∀ active ∈ (Finset.univ : Finset (Fin 8)),
      data.rawRow active ≠ 0 := fun active _ => data.rawRow_ne active
  have hassembly : chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        unitMultiplier data.tightRow
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (data.rawStationaryOf unitMultiplier stationary).rawMultiplier
          data.rawRow := by
    rw [data.tightRow_eq_explicit]
    change chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        unitMultiplier (fun active => normalizedDirection (data.rawRow active))
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (rescaledTightMultiplier unitMultiplier data.rawRow) data.rawRow
    exact chartMultiplierAssembly_normalized_eq_rescaled_raw
      (Finset.univ : Finset (Fin 8)) unitMultiplier data.rawRow hrawNe
  rwa [hassembly] at hcost

/-- **THE LOWER PHYSICAL COST IS ONE OF TWO EXPLICIT QUADRATIC FORMS.** -/
theorem lowerPhysicalCost_eq_explicitAssembly
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) :
    let z := scaledAtomRows design *ᵥ inserted
    fiveThreePhysicalCost design data.relabel data.lowerMultiplier
        data.tightRow inserted
        = 5*(z ⬝ᵥ (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (fiveThreeRawEndpointZero0
            (design.weight (data.relabel 0))
            (design.weight (data.relabel 1))
            (design.weight (data.relabel 2))
            (design.weight (data.relabel 3))
            (design.weight (data.relabel 4))) data.rawRow *ᵥ z))
      ∨ fiveThreePhysicalCost design data.relabel data.lowerMultiplier
        data.tightRow inserted
        = 5*(z ⬝ᵥ (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (fiveThreeRawEndpointZero3
            (design.weight (data.relabel 0))
            (design.weight (data.relabel 1))
            (design.weight (data.relabel 2))
            (design.weight (data.relabel 3))
            (design.weight (data.relabel 4))) data.rawRow *ᵥ z)) := by
  dsimp only
  have hcost := data.physicalCost_eq_five_mul_rawAssemblyForm
    data.lowerMultiplier data.stationary_lowerMultiplier inserted
  rcases data.lowerRawStationary_eq_explicit with hzero0 | hzero3
  · have hzero0' :
        (data.rawStationaryOf data.lowerMultiplier
          data.stationary_lowerMultiplier).rawMultiplier =
            fiveThreeRawEndpointZero0
              (design.weight (data.relabel 0))
              (design.weight (data.relabel 1))
              (design.weight (data.relabel 2))
              (design.weight (data.relabel 3))
              (design.weight (data.relabel 4)) := by
      simpa only [lowerRawStationary] using hzero0
    exact Or.inl (hcost.trans (by rw [hzero0']))
  · have hzero3' :
        (data.rawStationaryOf data.lowerMultiplier
          data.stationary_lowerMultiplier).rawMultiplier =
            fiveThreeRawEndpointZero3
              (design.weight (data.relabel 0))
              (design.weight (data.relabel 1))
              (design.weight (data.relabel 2))
              (design.weight (data.relabel 3))
              (design.weight (data.relabel 4)) := by
      simpa only [lowerRawStationary] using hzero3
    exact Or.inr (hcost.trans (by rw [hzero3']))

/-- **THE UPPER PHYSICAL COST IS ONE OF TWO EXPLICIT QUADRATIC FORMS.** -/
theorem upperPhysicalCost_eq_explicitAssembly
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (inserted : Fin 3 → ℝ) :
    let z := scaledAtomRows design *ᵥ inserted
    fiveThreePhysicalCost design data.relabel data.upperMultiplier
        data.tightRow inserted
        = 5*(z ⬝ᵥ (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (fiveThreeRawEndpointZero1
            (design.weight (data.relabel 0))
            (design.weight (data.relabel 1))
            (design.weight (data.relabel 2))
            (design.weight (data.relabel 3))
            (design.weight (data.relabel 4))) data.rawRow *ᵥ z))
      ∨ fiveThreePhysicalCost design data.relabel data.upperMultiplier
        data.tightRow inserted
        = 5*(z ⬝ᵥ (chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          (fiveThreeRawEndpointZero2
            (design.weight (data.relabel 0))
            (design.weight (data.relabel 1))
            (design.weight (data.relabel 2))
            (design.weight (data.relabel 3))
            (design.weight (data.relabel 4))) data.rawRow *ᵥ z)) := by
  dsimp only
  have hcost := data.physicalCost_eq_five_mul_rawAssemblyForm
    data.upperMultiplier data.stationary_upperMultiplier inserted
  rcases data.upperRawStationary_eq_explicit with hzero1 | hzero2
  · have hzero1' :
        (data.rawStationaryOf data.upperMultiplier
          data.stationary_upperMultiplier).rawMultiplier =
            fiveThreeRawEndpointZero1
              (design.weight (data.relabel 0))
              (design.weight (data.relabel 1))
              (design.weight (data.relabel 2))
              (design.weight (data.relabel 3))
              (design.weight (data.relabel 4)) := by
      simpa only [upperRawStationary] using hzero1
    exact Or.inl (hcost.trans (by rw [hzero1']))
  · have hzero2' :
        (data.rawStationaryOf data.upperMultiplier
          data.stationary_upperMultiplier).rawMultiplier =
            fiveThreeRawEndpointZero2
              (design.weight (data.relabel 0))
              (design.weight (data.relabel 1))
              (design.weight (data.relabel 2))
              (design.weight (data.relabel 3))
              (design.weight (data.relabel 4)) := by
      simpa only [upperRawStationary] using hzero2
    exact Or.inr (hcost.trans (by rw [hzero2']))

end FiveThreeOrientedCheckerboardData

/-- **UNCONDITIONAL EXPLICIT ENDPOINT CAPSTONE.**  Every primitive `(5,3)` tie
has actual lower and upper stationary endpoints, and their raw multipliers are
exactly two of the four weight-product vectors above. -/
theorem exists_fiveThreeExplicitRawEndpoints
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ data : FiveThreeOrientedCheckerboardData design,
      (data.lowerRawStationary.rawMultiplier =
          fiveThreeRawEndpointZero0
            (design.weight (data.relabel 0))
            (design.weight (data.relabel 1))
            (design.weight (data.relabel 2))
            (design.weight (data.relabel 3))
            (design.weight (data.relabel 4))
        ∨ data.lowerRawStationary.rawMultiplier =
          fiveThreeRawEndpointZero3
            (design.weight (data.relabel 0))
            (design.weight (data.relabel 1))
            (design.weight (data.relabel 2))
            (design.weight (data.relabel 3))
            (design.weight (data.relabel 4)))
      ∧ (data.upperRawStationary.rawMultiplier =
          fiveThreeRawEndpointZero1
            (design.weight (data.relabel 0))
            (design.weight (data.relabel 1))
            (design.weight (data.relabel 2))
            (design.weight (data.relabel 3))
            (design.weight (data.relabel 4))
        ∨ data.upperRawStationary.rawMultiplier =
          fiveThreeRawEndpointZero2
            (design.weight (data.relabel 0))
            (design.weight (data.relabel 1))
            (design.weight (data.relabel 2))
            (design.weight (data.relabel 3))
            (design.weight (data.relabel 4))) := by
  obtain ⟨data⟩ := exists_fiveThreeOrientedCheckerboardData
    design htie hprimitive
  exact ⟨data, data.lowerRawStationary_eq_explicit,
    data.upperRawStationary_eq_explicit⟩

end

end Gtz
