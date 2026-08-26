/-
# The GRASSMANNIAN clause, read as a cross block and as an exclusion

`Gtz.IsChartStationaryData` carries two first-order fields.  `assembly_diagonal`
is stationarity in the WEIGHTS.  `assembly_commutes` is stationarity in the
GRASSMANNIAN.  The tree reads the commutation field only through the two SANDWICH
forms `P Xi = P Xi P` and `(1 - P) Xi = (1 - P) Xi (1 - P)`.  This file subtracts
the two sandwiches, states the CROSS BLOCK

    `P Xi (1 - P) = 0`

and turns it into a refusal.  The file also lands the multiplier average of the
weighted energy, which the diagonal field carries and which no theorem states.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.chartOffBlock_eq_zero_of_isChartStationaryData` — the cross block vanishes.
* `Gtz.sum_activeWeight_mul_crossEntry_eq_zero` — the entry form.  At every pair
  of atoms the multiplier average of `(P u_i)_r ((1 - P) u_i)_c` is zero.
* `Gtz.sum_activeWeight_mul_crossForm_eq_zero` — the bilinear form.  For EVERY
  matrix `Y` the multiplier average of `(P u_i) . Y ((1 - P) u_i)` is zero.
* `Gtz.not_isChartStationaryData_of_forall_crossForm_pos` — **THE TILT
  SEPARATION.**  One matrix `Y` that reads a strictly positive cross form at every
  active label with positive multiplier refuses the datum.  No hypothesis on the
  value enters.
* `Gtz.sum_activeWeight_mul_weightEnergy_eq_inv_size` — **THE ENERGY AVERAGE**:
  `sum_i mu_i (sum_c t_c (u_i)_c ^ 2) = 1/size`.
* `Gtz.exists_mem_activeSet_weightEnergy_le_inv_size` and
  `Gtz.not_isChartStationaryData_of_forall_inv_size_lt_weightEnergy` — the floor
  and its refusal at the explicit threshold `1/size`.
* `Gtz.sum_activeWeight_mul_sq_projection_tightDir_eq` — **THE ALIGNMENT
  AVERAGE**: `sum_i mu_i ||P u_i||^2 = value + 1/size`, and
  `Gtz.zero_le_value_of_forall_inv_size_le_sq_projection_tightDir`, which reads
  `0 <= value` off a chart alignment floor at every active label.
* `Gtz.sum_chartCoverageMass_eq_rank` and
  `Gtz.exists_mem_activeSet_inv_size_le_coverageMass_mul_sq_tightDir` — **THE
  SHARPENED TIGHT-DIRECTION FLOOR.**  The threshold of
  `Gtz.exists_mem_activeSet_inv_size_le_sq_tightDir` improves from `1/size` to
  `1/(size * m_c)`, where `m_c` is the multiplier mass of the active labels whose
  subset contains the atom.  The masses sum to `rank`, so one atom carries a mass
  of `rank/size` or less, and there the floor is `1/rank`.

## WHAT THE MEASUREMENT SAYS, and what it does not

The commutation field is NOT redundant on the interior.  At the split-tetrahedron
tie family the multiplier system has `12` free parameters.  The diagonal field and
the trace pin `6` of them.  The commutation field pins `4` more, and the solution
set drops from dimension `6` to dimension `2`.  At
`Gtz.nonUniformLeverageTieDesign` the diagonal field leaves dimension `4` and the
commutation field pins the multiplier UNIQUELY.  At the boundary limit of the
escape family — the rigid `(4,3)` tie with two atoms of weight zero — the
commutation field adds NOTHING: the rank of the joint system equals the rank of
the diagonal system.  So the Grassmannian clause is an interior instrument, and it
is empty exactly where the weight floor saturates.

DISCLOSURE, so the reach is not overstated.  The tilt separation is the trivial
half of a shipped alternative.  `Gtz.dotProduct_chartOffBlockDirection_mulVec`
identifies the cross form with `chartTangentSlope` at an off-block tangent
direction, and `Gtz.not_hasBalancedMultiplier_of_forall_chartTangentSlope_neg`
carries the same sign arithmetic against `Gtz.HasBalancedMultiplier`.  What is new
here is the composite in the vocabulary of the shipped bundle, not the argument.
The refusal supplies no lower bound on `|value|`, it does not move
`Gtz.GtzWeighted 6 3`, and it is field blind, so it cannot close the problem
alone — `Gtz.not_complexHingeHoldsAtSize_six_three` forbids that.
-/
import Mathlib
import Gtz.Quantitative.ChartStationary
import Gtz.Quantitative.ChartStrongStationary
import Gtz.Wave.OuterSharerDualScaffold
import Gtz.Wave.SupportTwoClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {size rank : ℕ} {activeIndex : Type*}
variable {projection : Matrix (Fin size) (Fin size) ℝ} {weight : Fin size → ℝ}
variable {value : ℝ} {activeSet : Finset activeIndex}
variable {activeSubset : activeIndex → Finset (Fin size)}
variable {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → (Fin size → ℝ)}

/-! ## L1: the cross block -/

/-- **THE CROSS BLOCK VANISHES.**  The two shipped sandwich forms differ by the
cross block, so commutation says the cross block is zero. -/
theorem chartOffBlock_eq_zero_of_isChartStationaryData
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) :
    projection * chartMultiplierAssembly activeSet activeWeight tightDir
        * (1 - projection) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one,
    ← projection_mul_multiplier_eq_sandwich_of_isChartStationaryData hdata, sub_self]

/-- **THE ENTRY FORM.**  At every pair of atoms the multiplier average of the
product of a range coordinate and a kernel coordinate is zero. -/
theorem sum_activeWeight_mul_crossEntry_eq_zero
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) (rowIndex colIndex : Fin size) :
    ∑ activeLabel ∈ activeSet, activeWeight activeLabel
        * ((projection *ᵥ tightDir activeLabel) rowIndex
          * ((1 - projection) *ᵥ tightDir activeLabel) colIndex) = 0 := by
  have hexpand := offBlock_chartMultiplierAssembly_apply hdata.isSymmetric activeSet
    activeWeight tightDir rowIndex colIndex
  rw [← hexpand, chartOffBlock_eq_zero_of_isChartStationaryData hdata]
  rfl

/-- **THE BILINEAR FORM.**  For every matrix `Y` the multiplier average of the
cross form `(P u) . Y ((1 - P) u)` is zero. -/
theorem sum_activeWeight_mul_crossForm_eq_zero
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) (probe : Matrix (Fin size) (Fin size) ℝ) :
    ∑ activeLabel ∈ activeSet, activeWeight activeLabel
        * ((projection *ᵥ tightDir activeLabel)
          ⬝ᵥ (probe *ᵥ ((1 - projection) *ᵥ tightDir activeLabel))) = 0 := by
  classical
  have hexpand : ∀ leftVec rightVec : Fin size → ℝ,
      leftVec ⬝ᵥ (probe *ᵥ rightVec)
        = ∑ rowIndex : Fin size, ∑ colIndex : Fin size,
            probe rowIndex colIndex * (leftVec rowIndex * rightVec colIndex) := by
    intro leftVec rightVec
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun rowIndex _ =>
      Finset.sum_congr rfl fun colIndex _ => by ring
  calc ∑ activeLabel ∈ activeSet, activeWeight activeLabel
        * ((projection *ᵥ tightDir activeLabel)
          ⬝ᵥ (probe *ᵥ ((1 - projection) *ᵥ tightDir activeLabel)))
      = ∑ activeLabel ∈ activeSet, ∑ rowIndex : Fin size, ∑ colIndex : Fin size,
          probe rowIndex colIndex * (activeWeight activeLabel
            * ((projection *ᵥ tightDir activeLabel) rowIndex
              * ((1 - projection) *ᵥ tightDir activeLabel) colIndex)) := by
        refine Finset.sum_congr rfl fun activeLabel _ => ?_
        rw [hexpand, Finset.mul_sum]
        exact Finset.sum_congr rfl fun rowIndex _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun colIndex _ => by ring
    _ = ∑ rowIndex : Fin size, ∑ colIndex : Fin size, probe rowIndex colIndex
          * ∑ activeLabel ∈ activeSet, activeWeight activeLabel
              * ((projection *ᵥ tightDir activeLabel) rowIndex
                * ((1 - projection) *ᵥ tightDir activeLabel) colIndex) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rowIndex _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun colIndex _ => by rw [Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun rowIndex _ => Finset.sum_eq_zero fun colIndex _ => ?_
        rw [sum_activeWeight_mul_crossEntry_eq_zero hdata rowIndex colIndex, mul_zero]

/-- **THE TILT SEPARATION.**  One matrix that reads a strictly positive cross form
at every active label of positive multiplier refuses the datum.  The multipliers
are nonnegative and one of them is positive, so the average of a family of
nonnegative terms with one positive term cannot vanish. -/
theorem not_isChartStationaryData_of_forall_crossForm_pos
    (probe : Matrix (Fin size) (Fin size) ℝ)
    (hseparate : ∀ activeLabel ∈ activeSet, 0 < activeWeight activeLabel →
      0 < (projection *ᵥ tightDir activeLabel)
        ⬝ᵥ (probe *ᵥ ((1 - projection) *ᵥ tightDir activeLabel))) :
    ¬ IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir := by
  classical
  intro hdata
  obtain ⟨witness, hwitness, hpos⟩ := exists_pos_activeWeight_of_isChartStationaryData hdata
  have hterm : ∀ activeLabel ∈ activeSet, 0 ≤ activeWeight activeLabel
      * ((projection *ᵥ tightDir activeLabel)
        ⬝ᵥ (probe *ᵥ ((1 - projection) *ᵥ tightDir activeLabel))) := by
    intro activeLabel hmem
    rcases lt_or_eq_of_le (hdata.activeWeight_nonneg activeLabel hmem) with hstrict | hzero
    · exact le_of_lt (mul_pos hstrict (hseparate activeLabel hmem hstrict))
    · rw [← hzero, zero_mul]
  have hstrict : 0 < activeWeight witness
      * ((projection *ᵥ tightDir witness)
        ⬝ᵥ (probe *ᵥ ((1 - projection) *ᵥ tightDir witness))) :=
    mul_pos hpos (hseparate witness hwitness hpos)
  have hsumPos : 0 < ∑ activeLabel ∈ activeSet, activeWeight activeLabel
      * ((projection *ᵥ tightDir activeLabel)
        ⬝ᵥ (probe *ᵥ ((1 - projection) *ᵥ tightDir activeLabel))) :=
    Finset.sum_pos' hterm ⟨witness, hwitness, hstrict⟩
  rw [sum_activeWeight_mul_crossForm_eq_zero hdata probe] at hsumPos
  exact lt_irrefl 0 hsumPos

/-! ## L2: the energy average -/

/-- The weighted energy of a direction: the weights read against the squared
coordinates. -/
def chartWeightEnergy (weight : Fin size → ℝ) (direction : Fin size → ℝ) : ℝ :=
  ∑ atomIndex : Fin size, weight atomIndex * direction atomIndex ^ 2

/-- **THE ENERGY AVERAGE.**  The multiplier average of the weighted energy is
`1/size`.  The diagonal field makes every assembly diagonal entry `1/size`, and
the weights sum to one. -/
theorem sum_activeWeight_mul_weightEnergy_eq_inv_size
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) :
    ∑ activeLabel ∈ activeSet, activeWeight activeLabel
        * chartWeightEnergy weight (tightDir activeLabel) = ((size : ℝ))⁻¹ := by
  have hswap := dual_pairing_swap weight activeSet activeWeight tightDir
  simp only [chartWeightEnergy]
  rw [← hswap]
  have hdiag : ∀ atomIndex : Fin size, weight atomIndex
      * chartMultiplierAssembly activeSet activeWeight tightDir atomIndex atomIndex
      = weight atomIndex * ((size : ℝ))⁻¹ := fun atomIndex => by
    rw [hdata.assembly_diagonal atomIndex]
  rw [Finset.sum_congr rfl fun atomIndex _ => hdiag atomIndex, ← Finset.sum_mul,
    hdata.weight_sum_one, one_mul]

/-- **THE ENERGY FLOOR.**  Some active label has weighted energy at most `1/size`.
A convex combination is never below its smallest term. -/
theorem exists_mem_activeSet_weightEnergy_le_inv_size
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) :
    ∃ activeLabel ∈ activeSet,
      chartWeightEnergy weight (tightDir activeLabel) ≤ ((size : ℝ))⁻¹ := by
  classical
  obtain ⟨least, hleast, hmin⟩ :=
    Finset.exists_min_image activeSet (fun activeLabel =>
      chartWeightEnergy weight (tightDir activeLabel))
      (activeSet_nonempty_of_isChartStationaryData hdata)
  refine ⟨least, hleast, ?_⟩
  have hle : ∑ activeLabel ∈ activeSet, activeWeight activeLabel
        * chartWeightEnergy weight (tightDir least)
      ≤ ∑ activeLabel ∈ activeSet, activeWeight activeLabel
        * chartWeightEnergy weight (tightDir activeLabel) :=
    Finset.sum_le_sum fun activeLabel hmem =>
      mul_le_mul_of_nonneg_left (hmin activeLabel hmem)
        (hdata.activeWeight_nonneg activeLabel hmem)
  rw [← Finset.sum_mul, hdata.activeWeight_sum_one, one_mul,
    sum_activeWeight_mul_weightEnergy_eq_inv_size hdata] at hle
  exact hle

/-- **THE ENERGY REFUSAL.**  A datum whose active labels all carry weighted energy
strictly above `1/size` is not stationary.  No hypothesis on the value enters. -/
theorem not_isChartStationaryData_of_forall_inv_size_lt_weightEnergy
    (hheavy : ∀ activeLabel ∈ activeSet,
      ((size : ℝ))⁻¹ < chartWeightEnergy weight (tightDir activeLabel)) :
    ¬ IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir := by
  intro hdata
  obtain ⟨least, hleast, hle⟩ := exists_mem_activeSet_weightEnergy_le_inv_size hdata
  exact absurd hle (not_le.mpr (hheavy least hleast))

/-! ## L3: the chart alignment -/

/-- The alignment of a tight direction with the chart is the value plus the
weighted energy.  This is the shipped energy read composed with the idempotent
read. -/
theorem sq_projection_tightDir_eq_value_add_weightEnergy
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) {activeLabel : activeIndex} (hmem : activeLabel ∈ activeSet) :
    (projection *ᵥ tightDir activeLabel) ⬝ᵥ (projection *ᵥ tightDir activeLabel)
      = value + chartWeightEnergy weight (tightDir activeLabel) := by
  rw [← projection_energy_eq hdata activeLabel, tight_energy_read hdata hmem]
  simp only [chartWeightEnergy]

/-- **THE ALIGNMENT AVERAGE.**  The multiplier average of the squared norm of the
projected tight direction is `value + 1/size`. -/
theorem sum_activeWeight_mul_sq_projection_tightDir_eq
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) :
    ∑ activeLabel ∈ activeSet, activeWeight activeLabel
        * ((projection *ᵥ tightDir activeLabel) ⬝ᵥ (projection *ᵥ tightDir activeLabel))
      = value + ((size : ℝ))⁻¹ := by
  have hterm : ∀ activeLabel ∈ activeSet, activeWeight activeLabel
      * ((projection *ᵥ tightDir activeLabel) ⬝ᵥ (projection *ᵥ tightDir activeLabel))
      = activeWeight activeLabel * value
        + activeWeight activeLabel * chartWeightEnergy weight (tightDir activeLabel) :=
    fun activeLabel hmem => by
      rw [sq_projection_tightDir_eq_value_add_weightEnergy hdata hmem, mul_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    hdata.activeWeight_sum_one, one_mul,
    sum_activeWeight_mul_weightEnergy_eq_inv_size hdata]

/-- **THE ALIGNMENT FLOOR.**  Some active label has projected squared norm at most
`value + 1/size`. -/
theorem exists_mem_activeSet_sq_projection_tightDir_le
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) :
    ∃ activeLabel ∈ activeSet,
      (projection *ᵥ tightDir activeLabel) ⬝ᵥ (projection *ᵥ tightDir activeLabel)
        ≤ value + ((size : ℝ))⁻¹ := by
  classical
  obtain ⟨least, hleast, hmin⟩ :=
    Finset.exists_min_image activeSet (fun activeLabel =>
      (projection *ᵥ tightDir activeLabel) ⬝ᵥ (projection *ᵥ tightDir activeLabel))
      (activeSet_nonempty_of_isChartStationaryData hdata)
  refine ⟨least, hleast, ?_⟩
  have hle : ∑ activeLabel ∈ activeSet, activeWeight activeLabel
        * ((projection *ᵥ tightDir least) ⬝ᵥ (projection *ᵥ tightDir least))
      ≤ ∑ activeLabel ∈ activeSet, activeWeight activeLabel
        * ((projection *ᵥ tightDir activeLabel) ⬝ᵥ (projection *ᵥ tightDir activeLabel)) :=
    Finset.sum_le_sum fun activeLabel hmem =>
      mul_le_mul_of_nonneg_left (hmin activeLabel hmem)
        (hdata.activeWeight_nonneg activeLabel hmem)
  rw [← Finset.sum_mul, hdata.activeWeight_sum_one, one_mul,
    sum_activeWeight_mul_sq_projection_tightDir_eq hdata] at hle
  exact hle

/-- **THE VALUE READ.**  A chart alignment floor of `1/size` at every active label
forces a nonnegative value.  A crux carries a strictly negative value, so no crux
datum has every tight direction that far inside the range of the chart. -/
theorem zero_le_value_of_forall_inv_size_le_sq_projection_tightDir
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir)
    (haligned : ∀ activeLabel ∈ activeSet, ((size : ℝ))⁻¹
      ≤ (projection *ᵥ tightDir activeLabel) ⬝ᵥ (projection *ᵥ tightDir activeLabel)) :
    0 ≤ value := by
  obtain ⟨least, hleast, hle⟩ := exists_mem_activeSet_sq_projection_tightDir_le hdata
  have hfloor := haligned least hleast
  linarith

/-! ## L4: the coverage mass, and the sharpened tight-direction floor -/

/-- The multiplier mass of the active labels whose subset contains the atom. -/
noncomputable def chartCoverageMass [DecidableEq activeIndex]
    (activeSet : Finset activeIndex) (activeSubset : activeIndex → Finset (Fin size))
    (activeWeight : activeIndex → ℝ) (atomIndex : Fin size) : ℝ :=
  ∑ activeLabel ∈ activeSet.filter (fun label => atomIndex ∈ activeSubset label),
    activeWeight activeLabel

/-- **THE MASS BUDGET.**  The coverage masses sum to the rank.  Every active
subset has exactly `rank` atoms, and the multipliers sum to one. -/
theorem sum_chartCoverageMass_eq_rank [DecidableEq activeIndex]
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) :
    ∑ atomIndex : Fin size,
      chartCoverageMass activeSet activeSubset activeWeight atomIndex = (rank : ℝ) := by
  classical
  have hswap : ∑ atomIndex : Fin size,
        chartCoverageMass activeSet activeSubset activeWeight atomIndex
      = ∑ activeLabel ∈ activeSet, activeWeight activeLabel
          * ((activeSubset activeLabel).card : ℝ) := by
    simp only [chartCoverageMass, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun activeLabel _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  have hcard : ∀ activeLabel ∈ activeSet, activeWeight activeLabel
      * ((activeSubset activeLabel).card : ℝ) = activeWeight activeLabel * (rank : ℝ) :=
    fun activeLabel hmem => by rw [hdata.activeSubset_card activeLabel hmem]
  rw [Finset.sum_congr rfl hcard, ← Finset.sum_mul, hdata.activeWeight_sum_one, one_mul]

/-- **THE SHARPENED TIGHT-DIRECTION FLOOR.**  At every atom some active label
whose subset contains that atom satisfies

    `1/size <= m_c * (u_i)_c ^ 2` ,

where `m_c` is the coverage mass at the atom.  The support field kills every term
of the constant diagonal outside the covering labels, so the diagonal `1/size` is
a sum over the covering labels alone.  Since `m_c <= 1`, this implies the shipped
`Gtz.exists_mem_activeSet_inv_size_le_sq_tightDir`, and it is strictly stronger at
every atom whose coverage mass is below one. -/
theorem exists_mem_activeSet_inv_size_le_coverageMass_mul_sq_tightDir
    [DecidableEq activeIndex]
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) (atomIndex : Fin size) :
    ∃ activeLabel ∈ activeSet, atomIndex ∈ activeSubset activeLabel
      ∧ ((size : ℝ))⁻¹
        ≤ chartCoverageMass activeSet activeSubset activeWeight atomIndex
          * tightDir activeLabel atomIndex ^ 2 := by
  classical
  set covering := activeSet.filter (fun label => atomIndex ∈ activeSubset label) with hcovering
  have hdiagonal := hdata.assembly_diagonal atomIndex
  rw [chartMultiplierAssembly_diagonal] at hdiagonal
  have hrestrict : ∑ activeLabel ∈ activeSet,
        activeWeight activeLabel * tightDir activeLabel atomIndex ^ 2
      = ∑ activeLabel ∈ covering,
        activeWeight activeLabel * tightDir activeLabel atomIndex ^ 2 := by
    rw [hcovering]
    refine (Finset.sum_filter_of_ne ?_).symm
    intro activeLabel hmem hne
    by_contra hmiss
    rw [hdata.tightDir_support activeLabel hmem atomIndex hmiss] at hne
    exact hne (by ring)
  rw [hrestrict] at hdiagonal
  have hnonempty : covering.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hdiagonal
    have hpos : (0 : ℝ) < ((size : ℝ))⁻¹ :=
      inv_pos.mpr (size_cast_pos_of_isChartStationaryData hdata)
    rw [← hdiagonal] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨best, hbest, hmax⟩ :=
    Finset.exists_max_image covering (fun label => tightDir label atomIndex ^ 2) hnonempty
  have hbestMem : best ∈ activeSet := (Finset.mem_filter.mp hbest).1
  have hbestSub : atomIndex ∈ activeSubset best := by
    have := (Finset.mem_filter.mp hbest).2
    simpa using this
  refine ⟨best, hbestMem, hbestSub, ?_⟩
  have hle : ∑ activeLabel ∈ covering,
        activeWeight activeLabel * tightDir activeLabel atomIndex ^ 2
      ≤ ∑ activeLabel ∈ covering,
        activeWeight activeLabel * tightDir best atomIndex ^ 2 :=
    Finset.sum_le_sum fun activeLabel hmem =>
      mul_le_mul_of_nonneg_left (hmax activeLabel hmem)
        (hdata.activeWeight_nonneg activeLabel (Finset.mem_filter.mp hmem).1)
  rw [hdiagonal, ← Finset.sum_mul] at hle
  rw [chartCoverageMass, ← hcovering]
  exact hle

end Gtz
