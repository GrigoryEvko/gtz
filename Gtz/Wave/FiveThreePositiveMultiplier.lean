/-
# A strictly positive stationary multiplier at every primitive five-three tie

The previous modules close liveness for the explicit eight-row selection.
This module performs the last convex splice: transport the common-quadric
checkerboard relation to those same rows, shift the live moving `2 x 2` table
into its strict interior, and preserve the four already-positive fixed
coefficients.
-/
import Gtz.Wave.FiveThreeFixedSemanticSwap
import Gtz.Wave.CheckerboardPositiveShift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

namespace Gtz

open Matrix Finset

/-- Pulling a rank-one projector through a label permutation is the projector
of the pulled vector. -/
theorem atomMatrix_comp_equiv
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (vector : Fin size → ℝ) :
    atomMatrix (fun slot => vector (relabel slot))
      = (atomMatrix vector).submatrix relabel relabel := by
  ext first second
  simp [atomMatrix, Matrix.vecMulVec_apply, Matrix.submatrix_apply]

/-- Tight directions transport to canonical coordinates under a label
permutation. -/
theorem isChartTightDirection_submatrix_equiv
    {size : ℕ} {projection : Matrix (Fin size) (Fin size) ℝ}
    {weight : Fin size → ℝ} {value : ℝ}
    (relabel : Equiv.Perm (Fin size)) {selected : Finset (Fin size)}
    {vector : Fin size → ℝ}
    (htight : IsChartTightDirection projection weight value
      (selected.map relabel.toEmbedding) vector) :
    IsChartTightDirection (projection.submatrix relabel relabel)
      (fun slot => weight (relabel slot)) value selected
      (fun slot => vector (relabel slot)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hunit := htight.isUnit
    rw [dotProduct] at hunit ⊢
    exact (Equiv.sum_comp relabel (fun index => vector index * vector index)).trans
      hunit
  · intro slot hslot
    apply htight.hasSupport (relabel slot)
    simpa using hslot
  · intro slot hslot
    have hsource := htight.isTight (relabel slot) (by simpa using hslot)
    simp only [chartStationaryGap, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply] at hsource ⊢
    let summand := fun index =>
      (projection (relabel slot) index
        - if relabel slot = index then weight (relabel slot) else 0) * vector index
    calc
      (∑ i, (projection (relabel slot) (relabel i)
            - if slot = i then weight (relabel slot) else 0) * vector (relabel i))
          = ∑ i, summand (relabel i) := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [summand]
              by_cases hsi : slot = i
              · subst i
                simp
              · have hne : relabel slot ≠ relabel i := relabel.injective.ne hsi
                simp [hsi, hne]
      _ = ∑ i, summand i := Equiv.sum_comp relabel summand
      _ = value * vector (relabel slot) := hsource

/-- A chart pair minor pulls back entrywise under a label permutation. -/
theorem chartGapPairMinor_submatrix_equiv
    {size : ℕ} (projection : Matrix (Fin size) (Fin size) ℝ)
    (weight : Fin size → ℝ) (relabel : Equiv.Perm (Fin size))
    (first second : Fin size) :
    chartGapPairMinor (projection.submatrix relabel relabel)
        (fun slot => weight (relabel slot)) first second
      = chartGapPairMinor projection weight (relabel first) (relabel second) := by
  simp [chartGapPairMinor, Matrix.submatrix_apply]

/-- At a design chart, the chart pair minor is the positive weight product
times the physical pair gap minor. -/
theorem chartGapPairMinor_projectionOfDesign
    {size : ℕ} (design : WeightedDesign size 3)
    (first second : Fin size) :
    chartGapPairMinor (projectionOfDesign design) design.weight first second
      = design.weight first * design.weight second
          * pairGapMinor (design.atom first) (design.atom second) := by
  rw [chartGapPairMinor, projectionOfDesign_diagonal,
    projectionOfDesign_diagonal, sq_projectionOfDesign_apply]
  simp only [pairGapMinor]
  ring

/-- **A GIVEN CANONICAL BRACKET PATTERN HAS ITS PURE CROSS-BLOCK QUADRIC
DIRECTION.**  This is the fixed-relabel form of
`exists_canonical_crossBlock_chartBalanceDirection_fiveThree`. -/
theorem exists_crossBlock_chartBalanceDirection_of_pattern
    (design : WeightedDesign 5 3) (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel) :
    ∃ direction : Matrix (Fin 5) (Fin 5) ℝ,
      direction ≠ 0 ∧ directionᵀ = direction
        ∧ (∀ label, direction label label = 0)
        ∧ (∀ label, direction (relabel 0) label = 0)
        ∧ direction (relabel 1) (relabel 2) = 0
        ∧ direction (relabel 3) (relabel 4) = 0
        ∧ projectionOfDesign design * direction = direction
        ∧ direction * projectionOfDesign design = direction := by
  obtain ⟨form, hformNe, hsymm, hquadric⟩ :=
    exists_commonQuadric_of_design_five design
  have hplaneOne := quadric_polar_zero_of_primitive_dependent_triple
    design hprimitive
      (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 1))
      (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 2))
      (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 2))
      hsymm hquadric pattern.dep012
  have hplaneTwo := quadric_polar_zero_of_primitive_dependent_triple
    design hprimitive
      (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 3))
      (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 4))
      (relabel.injective.ne (by decide : (3 : Fin 5) ≠ 4))
      hsymm hquadric pattern.dep034
  let direction := chartQuadricLift design form
  have hdirectionNe : direction ≠ 0 :=
    (chartQuadricLift_eq_zero_iff design form).not.mpr hformNe
  have hdirectionSymm : directionᵀ = direction :=
    chartQuadricLift_transpose design hsymm
  have hdiag : ∀ label, direction label label = 0 :=
    chartQuadricLift_diagonal_eq_zero_of_commonQuadric design hquadric
  have hshared : ∀ label, direction (relabel 0) label = 0 := by
    intro label
    obtain ⟨slot, rfl⟩ := relabel.surjective label
    dsimp only [direction]
    rw [chartQuadricLift_apply]
    fin_cases slot
    · change Real.sqrt (design.weight (relabel 0))
          * Real.sqrt (design.weight (relabel 0))
          * (design.atom (relabel 0) ⬝ᵥ
            (form *ᵥ design.atom (relabel 0))) = 0
      rw [hquadric, mul_zero]
    · change Real.sqrt (design.weight (relabel 0))
          * Real.sqrt (design.weight (relabel 1))
          * (design.atom (relabel 0) ⬝ᵥ
            (form *ᵥ design.atom (relabel 1))) = 0
      rw [hplaneOne.1, mul_zero]
    · change Real.sqrt (design.weight (relabel 0))
          * Real.sqrt (design.weight (relabel 2))
          * (design.atom (relabel 0) ⬝ᵥ
            (form *ᵥ design.atom (relabel 2))) = 0
      rw [hplaneOne.2.1, mul_zero]
    · change Real.sqrt (design.weight (relabel 0))
          * Real.sqrt (design.weight (relabel 3))
          * (design.atom (relabel 0) ⬝ᵥ
            (form *ᵥ design.atom (relabel 3))) = 0
      rw [hplaneTwo.1, mul_zero]
    · change Real.sqrt (design.weight (relabel 0))
          * Real.sqrt (design.weight (relabel 4))
          * (design.atom (relabel 0) ⬝ᵥ
            (form *ᵥ design.atom (relabel 4))) = 0
      rw [hplaneTwo.2.1, mul_zero]
  have hbeta : direction (relabel 1) (relabel 2) = 0 := by
    dsimp only [direction]
    rw [chartQuadricLift_apply, hplaneOne.2.2, mul_zero]
  have hgamma : direction (relabel 3) (relabel 4) = 0 := by
    dsimp only [direction]
    rw [chartQuadricLift_apply, hplaneTwo.2.2, mul_zero]
  exact ⟨direction, hdirectionNe, hdirectionSymm, hdiag, hshared,
    hbeta, hgamma, projection_mul_chartQuadricLift design form,
    chartQuadricLift_mul_projection design form⟩

/-- The semantic four-projector theorem with the four tight directions supplied
explicitly, rather than chosen through strong stationarity. -/
theorem exists_strict_checkerboard_relation_of_tightDirections
    {projection : Matrix (Fin 5) (Fin 5) ℝ} {weight : Fin 5 → ℝ}
    (hprojectionSymm : projectionᵀ = projection)
    (direction : Matrix (Fin 5) (Fin 5) ℝ)
    (hdirectionNe : direction ≠ 0) (hdirectionSymm : directionᵀ = direction)
    (hdiag : ∀ label, direction label label = 0)
    (hshared : ∀ label, direction 0 label = 0)
    (hpair12 : direction 1 2 = 0) (hpair34 : direction 3 4 = 0)
    (hrange : projection * direction = direction)
    (hminor1 : 0 < chartGapPairMinor projection weight 0 1)
    (hminor2 : 0 < chartGapPairMinor projection weight 0 2)
    (hminor3 : 0 < chartGapPairMinor projection weight 0 3)
    (hminor4 : 0 < chartGapPairMinor projection weight 0 4)
    {tight013 tight014 tight023 tight024 : Fin 5 → ℝ}
    (htight013 : IsChartTightDirection projection weight 0 {0,1,3} tight013)
    (htight014 : IsChartTightDirection projection weight 0 {0,1,4} tight014)
    (htight023 : IsChartTightDirection projection weight 0 {0,2,3} tight023)
    (htight024 : IsChartTightDirection projection weight 0 {0,2,4} tight024) :
    ∃ coeff013 coeff014 coeff023 coeff024 : ℝ,
      direction = coeff013 • atomMatrix tight013
        + coeff014 • atomMatrix tight014
        + coeff023 • atomMatrix tight023
        + coeff024 • atomMatrix tight024
      ∧ coeff013 + coeff014 + coeff023 + coeff024 = 0
      ∧ coeff013*coeff014 < 0 ∧ coeff013*coeff023 < 0
      ∧ 0 < coeff013*coeff024 := by
  obtain ⟨h013_2, h013_4, h013unit, h013_0, h013_1, h013_3⟩ :=
    zeroTight013_rows htight013
  obtain ⟨h014_2, h014_3, h014unit, h014_0, h014_1, h014_4⟩ :=
    zeroTight014_rows htight014
  obtain ⟨h023_1, h023_4, h023unit, h023_0, h023_2, h023_3⟩ :=
    zeroTight023_rows htight023
  obtain ⟨h024_1, h024_3, h024unit, h024_0, h024_2, h024_4⟩ :=
    zeroTight024_rows htight024
  have hprojectionEntry : ∀ first second,
      projection first second = projection second first := by
    intro first second
    have hentry := congrFun (congrFun hprojectionSymm second) first
    simpa only [Matrix.transpose_apply] using hentry
  have hm1 : 0 < (projection 0 0-weight 0)*(projection 1 1-weight 1)
      -projection 0 1^2 := by simpa only [chartGapPairMinor] using hminor1
  have hm2 : 0 < (projection 0 0-weight 0)*(projection 2 2-weight 2)
      -projection 0 2^2 := by simpa only [chartGapPairMinor] using hminor2
  have hm3 : 0 < (projection 0 0-weight 0)*(projection 3 3-weight 3)
      -projection 0 3^2 := by simpa only [chartGapPairMinor] using hminor3
  have hm4 : 0 < (projection 0 0-weight 0)*(projection 4 4-weight 4)
      -projection 0 4^2 := by simpa only [chartGapPairMinor] using hminor4
  have hu013 : tight013 0^2+tight013 1^2+tight013 3^2=1 := by
    simpa [dotProduct, Fin.sum_univ_five, h013_2, h013_4, pow_two] using h013unit
  have hu014 : tight014 0^2+tight014 1^2+tight014 4^2=1 := by
    simpa [dotProduct, Fin.sum_univ_five, h014_2, h014_3, pow_two] using h014unit
  have hu023 : tight023 0^2+tight023 2^2+tight023 3^2=1 := by
    simpa [dotProduct, Fin.sum_univ_five, h023_1, h023_4, pow_two] using h023unit
  have hu024 : tight024 0^2+tight024 2^2+tight024 4^2=1 := by
    simpa [dotProduct, Fin.sum_univ_five, h024_1, h024_3, pow_two] using h024unit
  have h013read1 : tight013 1 ≠ 0 := by
    have hrow := h013_3
    rw [hprojectionEntry 3 0] at hrow
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0-weight 0) (b := projection 0 3)
      (d := projection 3 3-weight 3) (c := projection 0 1)
      (e := projection 3 1) (x := tight013 0) (y := tight013 3)
      (target := tight013 1) hm3
      (by linarith [h013_0]) (by linarith [hrow]) (by linarith [hu013])
  have h013read3 : tight013 3 ≠ 0 := by
    have hrow := h013_1
    rw [hprojectionEntry 1 0] at hrow
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0-weight 0) (b := projection 0 1)
      (d := projection 1 1-weight 1) (c := projection 0 3)
      (e := projection 1 3) (x := tight013 0) (y := tight013 1)
      (target := tight013 3) hm1
      (by linarith [h013_0]) (by linarith [hrow]) hu013
  have h014read1 : tight014 1 ≠ 0 := by
    have hrow := h014_4
    rw [hprojectionEntry 4 0] at hrow
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0-weight 0) (b := projection 0 4)
      (d := projection 4 4-weight 4) (c := projection 0 1)
      (e := projection 4 1) (x := tight014 0) (y := tight014 4)
      (target := tight014 1) hm4
      (by linarith [h014_0]) (by linarith [hrow]) (by linarith [hu014])
  have h014read4 : tight014 4 ≠ 0 := by
    have hrow := h014_1
    rw [hprojectionEntry 1 0] at hrow
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0-weight 0) (b := projection 0 1)
      (d := projection 1 1-weight 1) (c := projection 0 4)
      (e := projection 1 4) (x := tight014 0) (y := tight014 1)
      (target := tight014 4) hm1
      (by linarith [h014_0]) (by linarith [hrow]) hu014
  have h023read2 : tight023 2 ≠ 0 := by
    have hrow := h023_3
    rw [hprojectionEntry 3 0] at hrow
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0-weight 0) (b := projection 0 3)
      (d := projection 3 3-weight 3) (c := projection 0 2)
      (e := projection 3 2) (x := tight023 0) (y := tight023 3)
      (target := tight023 2) hm3
      (by linarith [h023_0]) (by linarith [hrow]) (by linarith [hu023])
  have h023read3 : tight023 3 ≠ 0 := by
    have hrow := h023_2
    rw [hprojectionEntry 2 0] at hrow
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0-weight 0) (b := projection 0 2)
      (d := projection 2 2-weight 2) (c := projection 0 3)
      (e := projection 2 3) (x := tight023 0) (y := tight023 2)
      (target := tight023 3) hm2
      (by linarith [h023_0]) (by linarith [hrow]) hu023
  have h024read2 : tight024 2 ≠ 0 := by
    have hrow := h024_4
    rw [hprojectionEntry 4 0] at hrow
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0-weight 0) (b := projection 0 4)
      (d := projection 4 4-weight 4) (c := projection 0 2)
      (e := projection 4 2) (x := tight024 0) (y := tight024 4)
      (target := tight024 2) hm4
      (by linarith [h024_0]) (by linarith [hrow]) (by linarith [hu024])
  have h024read4 : tight024 4 ≠ 0 := by
    have hrow := h024_2
    rw [hprojectionEntry 2 0] at hrow
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0-weight 0) (b := projection 0 2)
      (d := projection 2 2-weight 2) (c := projection 0 4)
      (e := projection 2 4) (x := tight024 0) (y := tight024 2)
      (target := tight024 4) hm2
      (by linarith [h024_0]) (by linarith [hrow]) hu024
  exact exists_strict_checkerboard_fourProjector_relation
    projection weight direction tight013 tight014 tight023 tight024
    hprojectionSymm hdirectionNe hdirectionSymm hdiag hshared hpair12 hpair34
    hrange hminor1 hminor2 hminor3 hminor4
    h013_2 h013_4 h014_2 h014_3 h023_1 h023_4 h024_1 h024_3
    h013_0 h013_1 h013_3 h014_0 h014_1 h014_4
    h023_0 h023_2 h023_3 h024_0 h024_2 h024_4
    h013unit h014unit h023unit h024unit
    h013read1 h013read3 h014read1 h014read4
    h023read2 h023read3 h024read2 h024read4

/-- **THE COMMON QUADRIC GIVES A STRICT CHECKERBOARD RELATION ON THE SAME
FOUR EXPLICIT TIGHT ROWS USED BY THE LIVE STATIONARY DATUM.** -/
theorem exists_strict_checkerboard_relation_explicitFiveThreeRows
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    ∃ (direction : Matrix (Fin 5) (Fin 5) ℝ)
      (coeff0 coeff1 coeff2 coeff3 : ℝ),
      direction ≠ 0
        ∧ (∀ label, direction label label = 0)
        ∧ projectionOfDesign design * direction = direction
        ∧ direction * projectionOfDesign design = direction
        ∧ direction = coeff0 • atomMatrix (fiveThreeExplicitTightRow data 0)
          + coeff1 • atomMatrix (fiveThreeExplicitTightRow data 1)
          + coeff2 • atomMatrix (fiveThreeExplicitTightRow data 2)
          + coeff3 • atomMatrix (fiveThreeExplicitTightRow data 3)
        ∧ coeff0+coeff1+coeff2+coeff3 = 0
        ∧ coeff0*coeff1 < 0 ∧ coeff0*coeff2 < 0
        ∧ 0 < coeff0*coeff3 := by
  obtain ⟨direction, hdirectionNe, hdirectionSymm, hdiag, hshared,
      hpair12, hpair34, hrange, hrangeRight⟩ :=
    exists_crossBlock_chartBalanceDirection_of_pattern
      design hprimitive relabel pattern
  let projection := (projectionOfDesign design).submatrix relabel relabel
  let weight := fun slot => design.weight (relabel slot)
  let pulledDirection := direction.submatrix relabel relabel
  let pulledRow := fun active : Fin 8 => fun slot : Fin 5 =>
    fiveThreeExplicitTightRow data active (relabel slot)
  have hprojectionSymm : projectionᵀ = projection := by
    dsimp only [projection]
    rw [Matrix.transpose_submatrix, projectionOfDesign_transpose]
  have hpulledNe : pulledDirection ≠ 0 := by
    intro hzero
    apply hdirectionNe
    ext first second
    obtain ⟨firstSlot, rfl⟩ := relabel.surjective first
    obtain ⟨secondSlot, rfl⟩ := relabel.surjective second
    have hentry := congrFun (congrFun hzero firstSlot) secondSlot
    simpa [pulledDirection, Matrix.submatrix_apply] using hentry
  have hpulledSymm : pulledDirectionᵀ = pulledDirection := by
    dsimp only [pulledDirection]
    rw [Matrix.transpose_submatrix, hdirectionSymm]
  have hpulledDiag : ∀ label, pulledDirection label label = 0 := by
    intro label
    simpa [pulledDirection, Matrix.submatrix_apply] using hdiag (relabel label)
  have hpulledShared : ∀ label, pulledDirection 0 label = 0 := by
    intro label
    simpa [pulledDirection, Matrix.submatrix_apply] using hshared (relabel label)
  have hpulled12 : pulledDirection 1 2 = 0 := by
    simpa [pulledDirection, Matrix.submatrix_apply] using hpair12
  have hpulled34 : pulledDirection 3 4 = 0 := by
    simpa [pulledDirection, Matrix.submatrix_apply] using hpair34
  have hpulledRange : projection * pulledDirection = pulledDirection := by
    dsimp only [projection, pulledDirection]
    rw [Matrix.submatrix_mul_equiv, hrange]
  have hminor (slot : Fin 5) (hslot : (0 : Fin 5) ≠ slot) :
      0 < chartGapPairMinor projection weight 0 slot := by
    dsimp only [projection, weight]
    rw [chartGapPairMinor_submatrix_equiv,
      chartGapPairMinor_projectionOfDesign]
    exact mul_pos
      (mul_pos (design.weight_pos (relabel 0)) (design.weight_pos (relabel slot)))
      (pairGapMinor_pos_of_isTie_fiveThree design htie hprimitive
        (relabel.injective.ne hslot))
  have htight (active : Fin 8) :
      IsChartTightDirection projection weight 0 (fiveThreeActiveTriple active)
        (pulledRow active) := by
    have hsource := isChartTightDirection_submatrix_equiv relabel
      (fiveThreeExplicitTightRow_isTight data active)
    simpa [projection, weight, pulledRow, relabeledFiveThreeActiveTriple] using hsource
  obtain ⟨coeff0, coeff1, coeff2, coeff3, hrelation, hsum,
      hrow, hcol, hfar⟩ :=
    exists_strict_checkerboard_relation_of_tightDirections
      hprojectionSymm pulledDirection hpulledNe hpulledSymm hpulledDiag
      hpulledShared hpulled12 hpulled34 hpulledRange
      (hminor 1 (by decide)) (hminor 2 (by decide))
      (hminor 3 (by decide)) (hminor 4 (by decide))
      (by simpa [fiveThreeActiveTriple] using htight 0)
      (by simpa [fiveThreeActiveTriple] using htight 1)
      (by simpa [fiveThreeActiveTriple] using htight 2)
      (by simpa [fiveThreeActiveTriple] using htight 3)
  let assembly := coeff0 • atomMatrix (fiveThreeExplicitTightRow data 0)
      + coeff1 • atomMatrix (fiveThreeExplicitTightRow data 1)
      + coeff2 • atomMatrix (fiveThreeExplicitTightRow data 2)
      + coeff3 • atomMatrix (fiveThreeExplicitTightRow data 3)
  have hpulledAssembly : pulledDirection = assembly.submatrix relabel relabel := by
    rw [hrelation]
    simp only [assembly, Matrix.submatrix_add, Matrix.submatrix_smul]
    rfl
  have hassembly : direction = assembly := by
    ext first second
    obtain ⟨firstSlot, rfl⟩ := relabel.surjective first
    obtain ⟨secondSlot, rfl⟩ := relabel.surjective second
    have hentry := congrFun (congrFun hpulledAssembly firstSlot) secondSlot
    simpa [pulledDirection, Matrix.submatrix_apply] using hentry
  exact ⟨direction, coeff0, coeff1, coeff2, coeff3, hdirectionNe,
    hdiag, hrange, hrangeRight, hassembly, hsum, hrow, hcol, hfar⟩

/-- Extend four checkerboard coefficients by zero on the four fixed blocks. -/
def fiveThreeCheckerboardCoeff (c0 c1 c2 c3 : ℝ) : Fin 8 → ℝ :=
  ![c0,c1,c2,c3,0,0,0,0]

/-- Shifting multipliers shifts their assembly by the corresponding
homogeneous projector relation. -/
theorem chartMultiplierAssembly_checkerboardShift
    {size : ℕ} (base : Fin 8 → ℝ) (rows : Fin 8 → Fin size → ℝ)
    (c0 c1 c2 c3 shift : ℝ) :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        (fun active => base active
          + shift*fiveThreeCheckerboardCoeff c0 c1 c2 c3 active) rows
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8)) base rows
        + shift • chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
            (fiveThreeCheckerboardCoeff c0 c1 c2 c3) rows := by
  ext first second
  simp only [chartMultiplierAssembly_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro active _
  ring

/-- The checkerboard coefficient assembly is exactly its four-projector sum. -/
theorem chartMultiplierAssembly_fiveThreeCheckerboardCoeff
    {size : ℕ} (rows : Fin 8 → Fin size → ℝ) (c0 c1 c2 c3 : ℝ) :
    chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      (fiveThreeCheckerboardCoeff c0 c1 c2 c3) rows
      = c0 • atomMatrix (rows 0)+c1 • atomMatrix (rows 1)
        +c2 • atomMatrix (rows 2)+c3 • atomMatrix (rows 3) := by
  rw [chartMultiplierAssembly]
  simp [Fin.sum_univ_eight, fiveThreeCheckerboardCoeff]

/-- **A LIVE EXPLICIT STATIONARY DATUM SHIFTS TO A STRICTLY POSITIVE ONE.** -/
theorem exists_positive_fiveThreeStationary_of_rawStationary
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4})
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (stationary : FiveThreeRawStationaryData design dual frame relabel data) :
    ∃ multiplier : Fin 8 → ℝ,
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier
        (fiveThreeExplicitTightRow data)
      ∧ ∀ active : Fin 8, 0 < multiplier active := by
  obtain ⟨hrow0, hrow1, hcol0, hcol1, h4, h5, h6, h7⟩ :=
    fiveThreeUnitStationary_full_liveness
      design htie dual frame relabel halpha hbeta hgamma data stationary
  obtain ⟨direction, c0, c1, c2, c3, _hdirectionNe, hdiag,
      hrange, hrangeRight, hrelation, hcoeffSum, hcoeffRow,
      hcoeffCol, hcoeffFar⟩ :=
    exists_strict_checkerboard_relation_explicitFiveThreeRows
      design htie hprimitive dual frame relabel pattern data
  obtain ⟨shift, hp0, hp1, hp2, hp3⟩ :=
    exists_strictlyPositive_shift_of_checkerboard
      (stationary.unitStationary.activeWeight_nonneg 0 (Finset.mem_univ _))
      (stationary.unitStationary.activeWeight_nonneg 1 (Finset.mem_univ _))
      (stationary.unitStationary.activeWeight_nonneg 2 (Finset.mem_univ _))
      (stationary.unitStationary.activeWeight_nonneg 3 (Finset.mem_univ _))
      hrow0 hrow1 hcol0 hcol1 hcoeffRow hcoeffCol hcoeffFar
  let delta := fiveThreeCheckerboardCoeff c0 c1 c2 c3
  let multiplier := fun active => stationary.unitMultiplier active+shift*delta active
  have hdeltaSum : ∑ active : Fin 8, delta active = 0 := by
    simp [delta, fiveThreeCheckerboardCoeff, Fin.sum_univ_eight]
    linarith
  have hpositive : ∀ active : Fin 8, 0 < multiplier active := by
    intro active
    fin_cases active
    · simpa [multiplier, delta, fiveThreeCheckerboardCoeff] using hp0
    · simpa [multiplier, delta, fiveThreeCheckerboardCoeff] using hp1
    · simpa [multiplier, delta, fiveThreeCheckerboardCoeff] using hp2
    · simpa [multiplier, delta, fiveThreeCheckerboardCoeff] using hp3
    · simpa [multiplier, delta, fiveThreeCheckerboardCoeff] using h4
    · simpa [multiplier, delta, fiveThreeCheckerboardCoeff] using h5
    · simpa [multiplier, delta, fiveThreeCheckerboardCoeff] using h6
    · simpa [multiplier, delta, fiveThreeCheckerboardCoeff] using h7
  have hdeltaAssembly : chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
      delta (fiveThreeExplicitTightRow data) = direction := by
    rw [chartMultiplierAssembly_fiveThreeCheckerboardCoeff]
    exact hrelation.symm
  have hassembly : chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        multiplier (fiveThreeExplicitTightRow data)
      = chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
          stationary.unitMultiplier (fiveThreeExplicitTightRow data)
        + shift • direction := by
    dsimp only [multiplier]
    rw [chartMultiplierAssembly_checkerboardShift]
    have hdeltaAssembly' : chartMultiplierAssembly (Finset.univ : Finset (Fin 8))
        (fiveThreeCheckerboardCoeff c0 c1 c2 c3)
        (fiveThreeExplicitTightRow data) = direction := by
      simpa only [delta] using hdeltaAssembly
    rw [hdeltaAssembly']
  refine ⟨multiplier, ?_, hpositive⟩
  exact
    { isSymmetric := stationary.unitStationary.isSymmetric
      isIdempotent := stationary.unitStationary.isIdempotent
      hasTraceRank := stationary.unitStationary.hasTraceRank
      weight_pos := stationary.unitStationary.weight_pos
      weight_sum_one := stationary.unitStationary.weight_sum_one
      activeWeight_nonneg := fun active _ => (hpositive active).le
      activeWeight_sum_one := by
        have hbase := stationary.unitStationary.activeWeight_sum_one
        have hbase' : ∑ active : Fin 8, stationary.unitMultiplier active = 1 := by
          simpa using hbase
        change ∑ active : Fin 8, multiplier active = 1
        dsimp only [multiplier]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdeltaSum,
          mul_zero, add_zero]
        exact hbase'
      activeSubset_card := stationary.unitStationary.activeSubset_card
      tightDir_unit := stationary.unitStationary.tightDir_unit
      tightDir_support := stationary.unitStationary.tightDir_support
      tightDir_isTight := stationary.unitStationary.tightDir_isTight
      assembly_diagonal := by
        intro label
        rw [hassembly, Matrix.add_apply, Matrix.smul_apply, hdiag label,
          smul_eq_mul, mul_zero, add_zero]
        exact stationary.unitStationary.assembly_diagonal label
      assembly_commutes := by
        rw [hassembly, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, stationary.unitStationary.assembly_commutes,
          hrange, hrangeRight] }

/-- **EVERY PRIMITIVE `(5,3)` TIE HAS A STRICTLY POSITIVE STATIONARY
MULTIPLIER ON ALL EIGHT ACTIVE TRIPLES.** -/
theorem exists_positive_finEight_stationary_fiveThree
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design) :
    ∃ (relabel : Equiv.Perm (Fin 5)) (multiplier : Fin 8 → ℝ)
      (tightRow : Fin 8 → Fin 5 → ℝ),
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier tightRow
      ∧ ∀ active : Fin 8, 0 < multiplier active := by
  obtain ⟨dual⟩ : Nonempty (NaimarkDual design 2) :=
    exists_naimarkDual design (by norm_num)
  obtain ⟨frame⟩ := exists_sharpFrame dual (by norm_num)
  obtain ⟨relabel, halpha, hbeta1, hbeta2, hgamma3, _hgamma4⟩ :=
    exists_two_two_one_tieClassPermutation_naimarkSharp
      design htie hprimitive dual frame (by norm_num)
  let pattern := canonicalFiveThreeBracketPattern_of_sharpClasses
    design htie dual frame (by norm_num) relabel
      halpha hbeta1 hbeta2 hgamma3
  obtain ⟨data⟩ := exists_fiveThreeExplicitTightRowsData
    design htie dual frame relabel halpha hbeta1 hgamma3
  obtain ⟨stationary⟩ := exists_fiveThreeRawStationaryData
    design htie hprimitive dual frame relabel pattern data
  obtain ⟨multiplier, hstationary, hpositive⟩ :=
    exists_positive_fiveThreeStationary_of_rawStationary
      design htie hprimitive dual frame relabel pattern
      halpha hbeta1 hgamma3 data stationary
  exact ⟨relabel, multiplier, fiveThreeExplicitTightRow data,
    hstationary, hpositive⟩

end Gtz
