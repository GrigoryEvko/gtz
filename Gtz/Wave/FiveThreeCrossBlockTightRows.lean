/-
# The canonical four tight rows feed the checkerboard relation

This module is the semantic consumer of
`exists_strict_checkerboard_fourProjector_relation`.  A strong stationary
datum whose active family contains `013, 014, 023, 024` supplies one unit tight
vector on each block.  Strict chart pair minors through the shared atom make
all eight cross coordinates nonzero.  Therefore every nonzero pure cross
block in the range of the chart is the strict checkerboard relation of those
four selected active projectors.
-/
import Gtz.Wave.FiveThreeCrossBlockProjectorRelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6000000

namespace Gtz

open Matrix Finset

variable {projection : Matrix (Fin 5) (Fin 5) ℝ} {weight : Fin 5 → ℝ}

/-- The scalar rows of a zero-value tight vector on `013`. -/
theorem zeroTight013_rows {tight : Fin 5 → ℝ}
    (htight : IsChartTightDirection projection weight 0 {0, 1, 3} tight) :
    tight 2 = 0 ∧ tight 4 = 0 ∧ tight ⬝ᵥ tight = 1
      ∧ ((projection 0 0 - weight 0) * tight 0
        + projection 0 1 * tight 1 + projection 0 3 * tight 3 = 0)
      ∧ (projection 1 0 * tight 0 + (projection 1 1 - weight 1) * tight 1
        + projection 1 3 * tight 3 = 0)
      ∧ (projection 3 0 * tight 0 + projection 3 1 * tight 1
        + (projection 3 3 - weight 3) * tight 3 = 0) := by
  have h2 := htight.hasSupport 2 (by decide)
  have h4 := htight.hasSupport 4 (by decide)
  have h0 := htight.isTight 0 (by norm_num)
  have h1 := htight.isTight 1 (by norm_num)
  have h3 := htight.isTight 3 (by norm_num)
  simp [chartStationaryGap, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    h2, h4] at h0 h1 h3
  exact ⟨h2, h4, htight.isUnit, by linarith, by linarith, by linarith⟩

/-- The scalar rows of a zero-value tight vector on `014`. -/
theorem zeroTight014_rows {tight : Fin 5 → ℝ}
    (htight : IsChartTightDirection projection weight 0 {0, 1, 4} tight) :
    tight 2 = 0 ∧ tight 3 = 0 ∧ tight ⬝ᵥ tight = 1
      ∧ ((projection 0 0 - weight 0) * tight 0
        + projection 0 1 * tight 1 + projection 0 4 * tight 4 = 0)
      ∧ (projection 1 0 * tight 0 + (projection 1 1 - weight 1) * tight 1
        + projection 1 4 * tight 4 = 0)
      ∧ (projection 4 0 * tight 0 + projection 4 1 * tight 1
        + (projection 4 4 - weight 4) * tight 4 = 0) := by
  have h2 := htight.hasSupport 2 (by decide)
  have h3 := htight.hasSupport 3 (by decide)
  have h0 := htight.isTight 0 (by norm_num)
  have h1 := htight.isTight 1 (by norm_num)
  have h4 := htight.isTight 4 (by norm_num)
  simp [chartStationaryGap, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    h2, h3] at h0 h1 h4
  exact ⟨h2, h3, htight.isUnit, by linarith, by linarith, by linarith⟩

/-- The scalar rows of a zero-value tight vector on `023`. -/
theorem zeroTight023_rows {tight : Fin 5 → ℝ}
    (htight : IsChartTightDirection projection weight 0 {0, 2, 3} tight) :
    tight 1 = 0 ∧ tight 4 = 0 ∧ tight ⬝ᵥ tight = 1
      ∧ ((projection 0 0 - weight 0) * tight 0
        + projection 0 2 * tight 2 + projection 0 3 * tight 3 = 0)
      ∧ (projection 2 0 * tight 0 + (projection 2 2 - weight 2) * tight 2
        + projection 2 3 * tight 3 = 0)
      ∧ (projection 3 0 * tight 0 + projection 3 2 * tight 2
        + (projection 3 3 - weight 3) * tight 3 = 0) := by
  have h1 := htight.hasSupport 1 (by decide)
  have h4 := htight.hasSupport 4 (by decide)
  have h0 := htight.isTight 0 (by norm_num)
  have h2 := htight.isTight 2 (by norm_num)
  have h3 := htight.isTight 3 (by norm_num)
  simp [chartStationaryGap, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    h1, h4] at h0 h2 h3
  exact ⟨h1, h4, htight.isUnit, by linarith, by linarith, by linarith⟩

/-- The scalar rows of a zero-value tight vector on `024`. -/
theorem zeroTight024_rows {tight : Fin 5 → ℝ}
    (htight : IsChartTightDirection projection weight 0 {0, 2, 4} tight) :
    tight 1 = 0 ∧ tight 3 = 0 ∧ tight ⬝ᵥ tight = 1
      ∧ ((projection 0 0 - weight 0) * tight 0
        + projection 0 2 * tight 2 + projection 0 4 * tight 4 = 0)
      ∧ (projection 2 0 * tight 0 + (projection 2 2 - weight 2) * tight 2
        + projection 2 4 * tight 4 = 0)
      ∧ (projection 4 0 * tight 0 + projection 4 2 * tight 2
        + (projection 4 4 - weight 4) * tight 4 = 0) := by
  have h1 := htight.hasSupport 1 (by decide)
  have h3 := htight.hasSupport 3 (by decide)
  have h0 := htight.isTight 0 (by norm_num)
  have h2 := htight.isTight 2 (by norm_num)
  have h4 := htight.isTight 4 (by norm_num)
  simp [chartStationaryGap, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    h1, h3] at h0 h2 h4
  exact ⟨h1, h3, htight.isUnit, by linarith, by linarith, by linarith⟩

/-- A unit three-coordinate vector cannot vanish in the third coordinate when
the other two coordinates enter a positive-determinant kernel system. -/
theorem target_ne_zero_of_twoByTwo_kernel_of_unit
    {a b d c e x y target : ℝ}
    (hdet : 0 < a * d - b ^ 2)
    (hfirst : a * x + b * y + c * target = 0)
    (hsecond : b * x + d * y + e * target = 0)
    (hunit : x ^ 2 + y ^ 2 + target ^ 2 = 1) :
    target ≠ 0 := by
  intro htarget
  have hfirst' : a * x + b * y = 0 := by rw [htarget, mul_zero, add_zero] at hfirst; exact hfirst
  have hsecond' : b * x + d * y = 0 := by rw [htarget, mul_zero, add_zero] at hsecond; exact hsecond
  obtain ⟨hx, hy⟩ := eq_zero_of_twoByTwo_kernel_of_det_pos hdet hfirst' hsecond'
  rw [hx, hy, htarget] at hunit
  norm_num at hunit

/-- **STRONG STATIONARITY SUPPLIES THE STRICT CHECKERBOARD DIRECTION.**

This is the direct semantic consumer of the algebraic theorem: no tight vector
or coordinate nonvanishing is left as a free hypothesis. -/
theorem exists_strict_checkerboard_relation_of_strongStationarity
    {activeSet : Finset (Finset (Fin 5))}
    (hdata : IsChartStrongStationaryData 3 projection weight 0 activeSet
      (id : Finset (Fin 5) → Finset (Fin 5)))
    (h013mem : ({0, 1, 3} : Finset (Fin 5)) ∈ activeSet)
    (h014mem : ({0, 1, 4} : Finset (Fin 5)) ∈ activeSet)
    (h023mem : ({0, 2, 3} : Finset (Fin 5)) ∈ activeSet)
    (h024mem : ({0, 2, 4} : Finset (Fin 5)) ∈ activeSet)
    (direction : Matrix (Fin 5) (Fin 5) ℝ)
    (hdirectionNe : direction ≠ 0)
    (hdirectionSymm : directionᵀ = direction)
    (hdiag : ∀ label, direction label label = 0)
    (hshared : ∀ label, direction 0 label = 0)
    (hpair12 : direction 1 2 = 0)
    (hpair34 : direction 3 4 = 0)
    (hrange : projection * direction = direction)
    (hminor1 : 0 < chartGapPairMinor projection weight 0 1)
    (hminor2 : 0 < chartGapPairMinor projection weight 0 2)
    (hminor3 : 0 < chartGapPairMinor projection weight 0 3)
    (hminor4 : 0 < chartGapPairMinor projection weight 0 4) :
    ∃ (selection : Finset (Fin 5) → (Fin 5 → ℝ))
      (coeff013 coeff014 coeff023 coeff024 : ℝ),
      (∀ selected ∈ activeSet,
        IsChartTightDirection projection weight 0 selected (selection selected))
      ∧ direction = coeff013 • atomMatrix (selection {0, 1, 3})
        + coeff014 • atomMatrix (selection {0, 1, 4})
        + coeff023 • atomMatrix (selection {0, 2, 3})
        + coeff024 • atomMatrix (selection {0, 2, 4})
      ∧ coeff013 + coeff014 + coeff023 + coeff024 = 0
      ∧ coeff013 * coeff014 < 0
      ∧ coeff013 * coeff023 < 0
      ∧ 0 < coeff013 * coeff024 := by
  classical
  let selection : Finset (Fin 5) → (Fin 5 → ℝ) := fun selected =>
    if hmem : selected ∈ activeSet then
      Classical.choose (hdata.exists_tightDir selected hmem)
    else 0
  have hselection : ∀ selected ∈ activeSet,
      IsChartTightDirection projection weight 0 selected (selection selected) := by
    intro selected hmem
    dsimp only [selection]
    rw [dite_eq_left hmem]
    simpa only [id_eq] using Classical.choose_spec (hdata.exists_tightDir selected hmem)
  let tight013 := selection ({0, 1, 3} : Finset (Fin 5))
  let tight014 := selection ({0, 1, 4} : Finset (Fin 5))
  let tight023 := selection ({0, 2, 3} : Finset (Fin 5))
  let tight024 := selection ({0, 2, 4} : Finset (Fin 5))
  have htight013 : IsChartTightDirection projection weight 0 {0, 1, 3} tight013 :=
    hselection _ h013mem
  have htight014 : IsChartTightDirection projection weight 0 {0, 1, 4} tight014 :=
    hselection _ h014mem
  have htight023 : IsChartTightDirection projection weight 0 {0, 2, 3} tight023 :=
    hselection _ h023mem
  have htight024 : IsChartTightDirection projection weight 0 {0, 2, 4} tight024 :=
    hselection _ h024mem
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
    have hentry := congrFun (congrFun hdata.isSymmetric second) first
    simpa only [Matrix.transpose_apply] using hentry
  have hminor1' : 0 < (projection 0 0 - weight 0)
      * (projection 1 1 - weight 1) - projection 0 1 ^ 2 := by
    simpa only [chartGapPairMinor] using hminor1
  have hminor2' : 0 < (projection 0 0 - weight 0)
      * (projection 2 2 - weight 2) - projection 0 2 ^ 2 := by
    simpa only [chartGapPairMinor] using hminor2
  have hminor3' : 0 < (projection 0 0 - weight 0)
      * (projection 3 3 - weight 3) - projection 0 3 ^ 2 := by
    simpa only [chartGapPairMinor] using hminor3
  have hminor4' : 0 < (projection 0 0 - weight 0)
      * (projection 4 4 - weight 4) - projection 0 4 ^ 2 := by
    simpa only [chartGapPairMinor] using hminor4
  have hunit013 : tight013 0 ^ 2 + tight013 1 ^ 2 + tight013 3 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_five, h013_2, h013_4, pow_two] using h013unit
  have hunit014 : tight014 0 ^ 2 + tight014 1 ^ 2 + tight014 4 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_five, h014_2, h014_3, pow_two] using h014unit
  have hunit023 : tight023 0 ^ 2 + tight023 2 ^ 2 + tight023 3 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_five, h023_1, h023_4, pow_two] using h023unit
  have hunit024 : tight024 0 ^ 2 + tight024 2 ^ 2 + tight024 4 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_five, h024_1, h024_3, pow_two] using h024unit

  have h013read1 : tight013 1 ≠ 0 := by
    have hrow3 := h013_3
    rw [hprojectionEntry 3 0] at hrow3
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0 - weight 0) (b := projection 0 3)
      (d := projection 3 3 - weight 3) (c := projection 0 1)
      (e := projection 3 1) (x := tight013 0) (y := tight013 3)
      (target := tight013 1) hminor3'
      (by linarith [h013_0]) (by linarith [hrow3]) (by linarith [hunit013])
  have h013read3 : tight013 3 ≠ 0 := by
    have hrow1 := h013_1
    rw [hprojectionEntry 1 0] at hrow1
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0 - weight 0) (b := projection 0 1)
      (d := projection 1 1 - weight 1) (c := projection 0 3)
      (e := projection 1 3) (x := tight013 0) (y := tight013 1)
      (target := tight013 3) hminor1'
      (by linarith [h013_0]) (by linarith [hrow1]) hunit013
  have h014read1 : tight014 1 ≠ 0 := by
    have hrow4 := h014_4
    rw [hprojectionEntry 4 0] at hrow4
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0 - weight 0) (b := projection 0 4)
      (d := projection 4 4 - weight 4) (c := projection 0 1)
      (e := projection 4 1) (x := tight014 0) (y := tight014 4)
      (target := tight014 1) hminor4'
      (by linarith [h014_0]) (by linarith [hrow4]) (by linarith [hunit014])
  have h014read4 : tight014 4 ≠ 0 := by
    have hrow1 := h014_1
    rw [hprojectionEntry 1 0] at hrow1
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0 - weight 0) (b := projection 0 1)
      (d := projection 1 1 - weight 1) (c := projection 0 4)
      (e := projection 1 4) (x := tight014 0) (y := tight014 1)
      (target := tight014 4) hminor1'
      (by linarith [h014_0]) (by linarith [hrow1]) hunit014
  have h023read2 : tight023 2 ≠ 0 := by
    have hrow3 := h023_3
    rw [hprojectionEntry 3 0] at hrow3
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0 - weight 0) (b := projection 0 3)
      (d := projection 3 3 - weight 3) (c := projection 0 2)
      (e := projection 3 2) (x := tight023 0) (y := tight023 3)
      (target := tight023 2) hminor3'
      (by linarith [h023_0]) (by linarith [hrow3]) (by linarith [hunit023])
  have h023read3 : tight023 3 ≠ 0 := by
    have hrow2 := h023_2
    rw [hprojectionEntry 2 0] at hrow2
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0 - weight 0) (b := projection 0 2)
      (d := projection 2 2 - weight 2) (c := projection 0 3)
      (e := projection 2 3) (x := tight023 0) (y := tight023 2)
      (target := tight023 3) hminor2'
      (by linarith [h023_0]) (by linarith [hrow2]) hunit023
  have h024read2 : tight024 2 ≠ 0 := by
    have hrow4 := h024_4
    rw [hprojectionEntry 4 0] at hrow4
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0 - weight 0) (b := projection 0 4)
      (d := projection 4 4 - weight 4) (c := projection 0 2)
      (e := projection 4 2) (x := tight024 0) (y := tight024 4)
      (target := tight024 2) hminor4'
      (by linarith [h024_0]) (by linarith [hrow4]) (by linarith [hunit024])
  have h024read4 : tight024 4 ≠ 0 := by
    have hrow2 := h024_2
    rw [hprojectionEntry 2 0] at hrow2
    exact target_ne_zero_of_twoByTwo_kernel_of_unit
      (a := projection 0 0 - weight 0) (b := projection 0 2)
      (d := projection 2 2 - weight 2) (c := projection 0 4)
      (e := projection 2 4) (x := tight024 0) (y := tight024 2)
      (target := tight024 4) hminor2'
      (by linarith [h024_0]) (by linarith [hrow2]) hunit024

  obtain ⟨coeff013, coeff014, coeff023, coeff024,
      hassembly, hsum, hsignRow, hsignCol, hsignFar⟩ :=
    exists_strict_checkerboard_fourProjector_relation projection weight direction
      tight013 tight014 tight023 tight024 hdata.isSymmetric hdirectionNe
      hdirectionSymm hdiag hshared hpair12 hpair34 hrange
      hminor1 hminor2 hminor3 hminor4
      h013_2 h013_4 h014_2 h014_3 h023_1 h023_4 h024_1 h024_3
      h013_0 h013_1 h013_3 h014_0 h014_1 h014_4
      h023_0 h023_2 h023_3 h024_0 h024_2 h024_4
      h013unit h014unit h023unit h024unit
      h013read1 h013read3 h014read1 h014read4
      h023read2 h023read3 h024read2 h024read4
  exact ⟨selection, coeff013, coeff014, coeff023, coeff024,
    hselection, by simpa only [tight013, tight014, tight023, tight024] using hassembly,
    hsum, hsignRow, hsignCol, hsignFar⟩

end Gtz
