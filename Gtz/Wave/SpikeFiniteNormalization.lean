/-
# The normalized base of a spike-carrying tie, at every finite design

At a `(6,3)` design with spike atom `e = sqrt(L) d`, the five base atoms
carry the defect moment `1 - (t_e L) d d^T` with weights that sum to
`1 - t_e`.  Dividing the weights by `1 - t_e` and scaling the atoms by
`sqrt(1 - t_e)` keeps the moment and makes the weights sum to one.  So the
normalized base is a raw defect object at EVERY finite design, and its plane
shadow is an exact rank-two weighted design.

Two exact consequences at a finite tie follow:

* the spiked-pair refusal, in normalized coordinates, reads

  ```
    x^T ((1 - t_e) S_p - 1) x <= (1 - t_e) (x^T S_p d)^2 / (s_p + L - 1) - t_e ,
  ```

  which is the exact finite form of the measured resolution slope
  `1 - (u . S d)^2 / sigma`;

* the rank-two theorem gives a dominating normalized shadow pair, and the
  refusal at that pair forces its cross reading energy above the share:

  ```
    t_e (s_p + L - 1) <= (1 - t_e) (x^T S_p d)^2 .
  ```

The second statement is the finite floor that the six-jaw ceiling of the
limit object must be compared with in the finite-weight wedge.
-/
import Gtz.Wave.SpikeFaceLimitTie

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- The normalized base weight at a base label. -/
noncomputable def normalizedBaseWeight (D : WeightedDesign 6 3) (e : Fin 6)
    (j : Fin 5) : ℝ :=
  D.weight (e.succAbove j) / (1 - D.weight e)

/-- The normalized base atom at a base label. -/
noncomputable def normalizedBaseAtom (D : WeightedDesign 6 3) (e : Fin 6)
    (j : Fin 5) : Fin 3 → ℝ :=
  Real.sqrt (1 - D.weight e) • D.atom (e.succAbove j)

/-- The weights different from the spike sum to `1 - t_e`. -/
theorem sum_base_weight (D : WeightedDesign 6 3) (e : Fin 6) :
    ∑ j : Fin 5, D.weight (e.succAbove j) = 1 - D.weight e := by
  have hsplit := Fin.sum_univ_succAbove D.weight e
  rw [D.weight_sum_one] at hsplit
  linarith

/-- The spike weight is below one. -/
theorem spike_weight_lt_one (D : WeightedDesign 6 3) (e : Fin 6) :
    D.weight e < 1 := by
  have hsum := sum_base_weight D e
  have hpos : 0 < ∑ j : Fin 5, D.weight (e.succAbove j) :=
    Finset.sum_pos (fun j _ => D.weight_pos _) Finset.univ_nonempty
  linarith

theorem normalizedBaseWeight_pos (D : WeightedDesign 6 3) (e : Fin 6) (j : Fin 5) :
    0 < normalizedBaseWeight D e j :=
  div_pos (D.weight_pos _) (sub_pos.mpr (spike_weight_lt_one D e))

theorem sum_normalizedBaseWeight (D : WeightedDesign 6 3) (e : Fin 6) :
    ∑ j : Fin 5, normalizedBaseWeight D e j = 1 := by
  have hne : (1 - D.weight e) ≠ 0 := ne_of_gt (sub_pos.mpr (spike_weight_lt_one D e))
  simp only [normalizedBaseWeight]
  rw [← Finset.sum_div, sum_base_weight, div_self hne]

/-- **THE NORMALIZED BASE IS A RAW DEFECT OBJECT.**  Its weighted moment is
the defect Parseval form with the spike share. -/
theorem normalizedBase_parseval (D : WeightedDesign 6 3) {e : Fin 6}
    {spikeLev : ℝ} (hlev : 0 ≤ spikeLev) {d : Fin 3 → ℝ}
    (hatom : D.atom e = Real.sqrt spikeLev • d) :
    ∑ j : Fin 5, normalizedBaseWeight D e j • atomMatrix (normalizedBaseAtom D e j)
      = 1 - (D.weight e * spikeLev) • atomMatrix d := by
  have hne : (1 - D.weight e) ≠ 0 := ne_of_gt (sub_pos.mpr (spike_weight_lt_one D e))
  have hnonneg : 0 ≤ 1 - D.weight e := (sub_pos.mpr (spike_weight_lt_one D e)).le
  have hterm : ∀ j : Fin 5,
      normalizedBaseWeight D e j • atomMatrix (normalizedBaseAtom D e j)
        = D.weight (e.succAbove j) • atomMatrix (D.atom (e.succAbove j)) := by
    intro j
    rw [normalizedBaseAtom, atomMatrix_smul, Real.sq_sqrt hnonneg, smul_smul,
      normalizedBaseWeight, div_mul_cancel₀ _ hne]
  rw [Finset.sum_congr rfl fun j _ => hterm j,
    ← sum_erase_eq_sum_succAbove (fun i => D.weight i • atomMatrix (D.atom i)) e]
  exact defectParseval_of_spike D hlev hatom

/-- The gap form of a scaled subset sum, at a probe. -/
theorem dotProduct_smul_sub_one_mulVec (S : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (x : Fin 3 → ℝ) :
    x ⬝ᵥ ((c • S - 1) *ᵥ x) = c * (x ⬝ᵥ ((S - 1) *ᵥ x)) + (c - 1) * (x ⬝ᵥ x) := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

/-- **THE NORMALIZED REFUSAL AT A FINITE TIE.**  For every base pair the
normalized shadow pair form at the refusal probe is at most the scaled cross
term minus the spike weight.  This is the exact finite form of the resolution
slope. -/
theorem exists_normalized_refusal_of_spike_isTie
    (D : WeightedDesign 6 3) {e : Fin 6} {spikeLev : ℝ} (hlev : 1 < spikeLev)
    {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1)
    (hatom : D.atom e = Real.sqrt spikeLev • d) (htie : IsTie D)
    {i j : Fin 6} (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e) :
    ∃ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ d = 0
      ∧ x ⬝ᵥ (((1 - D.weight e) • subsetSum D {i, j} - 1) *ᵥ x)
          ≤ (1 - D.weight e) * ((x ⬝ᵥ (subsetSum D {i, j} *ᵥ d)) ^ 2
              / (d ⬝ᵥ (subsetSum D {i, j} *ᵥ d) + spikeLev - 1)) - D.weight e := by
  obtain ⟨x, hx, hperp, hle⟩ :=
    exists_pair_compression_bound_of_spike_isTie D hlev hunit hatom htie hij hie hje
  obtain ⟨y, hyunit, hyperp, hyle⟩ := exists_unit_probe_of_refusal_probe hx hperp hle
  refine ⟨y, hyunit, hyperp, ?_⟩
  rw [dotProduct_smul_sub_one_mulVec, hyunit, mul_one]
  have hscale : 0 ≤ 1 - D.weight e := (sub_pos.mpr (spike_weight_lt_one D e)).le
  have := mul_le_mul_of_nonneg_left hyle hscale
  linarith

/-- **THE FINITE CROSS-ENERGY FLOOR.**  At a finite tie with spike atom `e`,
the rank-two theorem gives a dominating pair of the normalized shadow, and the
refusal at that pair forces its cross reading energy above the spike share:
`t_e (s_p + L - 1) <= (1 - t_e) (x^T S_p d)^2` at a unit probe orthogonal to
`d`. -/
theorem exists_pair_crossEnergy_floor_of_spike_isTie
    (D : WeightedDesign 6 3) {e : Fin 6} {spikeLev : ℝ} (hlev : 1 < spikeLev)
    (frame : AxisFrame) (haxis : frame.axis = Real.sqrt spikeLev⁻¹ • D.atom e)
    (hunit : frame.axis ⬝ᵥ frame.axis = 1)
    (htie : IsTie D) :
    ∃ j k : Fin 5, j ≠ k ∧ ∃ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ frame.axis = 0
      ∧ D.weight e * (frame.axis ⬝ᵥ (subsetSum D {e.succAbove j, e.succAbove k} *ᵥ frame.axis)
            + spikeLev - 1)
        ≤ (1 - D.weight e)
          * (x ⬝ᵥ (subsetSum D {e.succAbove j, e.succAbove k} *ᵥ frame.axis)) ^ 2 := by
  have hlevNonneg : 0 ≤ spikeLev := by linarith
  have hsqrtPos : 0 < Real.sqrt spikeLev := Real.sqrt_pos.mpr (by linarith)
  have hatom : D.atom e = Real.sqrt spikeLev • frame.axis := by
    rw [haxis, smul_smul, Real.sqrt_inv, mul_inv_cancel₀ (ne_of_gt hsqrtPos), one_smul]
  set shadow : WeightedDesign 5 2 :=
    selectionDefectShadowDesign (normalizedBaseAtom D e) (normalizedBaseWeight D e)
      frame (D.weight e * spikeLev) (normalizedBaseWeight_pos D e)
      (sum_normalizedBaseWeight D e) (normalizedBase_parseval D hlevNonneg hatom)
    with hshadow
  obtain ⟨C, hcard, hdom⟩ := gtz_rank_two 5 shadow
  obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp hcard
  refine ⟨j, k, hjk, ?_⟩
  have hij : e.succAbove j ≠ e.succAbove k := Fin.succAbove_right_injective.ne hjk
  obtain ⟨x, hxunit, hxperp, hxle⟩ :=
    exists_normalized_refusal_of_spike_isTie D hlev hunit hatom htie hij
      (Fin.succAbove_ne e j) (Fin.succAbove_ne e k)
  refine ⟨x, hxunit, hxperp, ?_⟩
  -- the dominating normalized shadow pair is nonnegative at the plane probe
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 (frame.planeCoords x)
  rw [star_trivial,
    planeCoords_shadowPair_gap_form (normalizedBaseAtom D e) frame shadow
      (fun _ => rfl) hjk hxperp] at hpsd
  have hnonneg : 0 ≤ 1 - D.weight e := (sub_pos.mpr (spike_weight_lt_one D e)).le
  have hscaled : atomMatrix (normalizedBaseAtom D e j) + atomMatrix (normalizedBaseAtom D e k) - 1
      = (1 - D.weight e) • subsetSum D {e.succAbove j, e.succAbove k} - 1 := by
    rw [subsetSum, Finset.sum_pair hij, normalizedBaseAtom, normalizedBaseAtom,
      atomMatrix_smul, atomMatrix_smul, Real.sq_sqrt hnonneg, smul_add]
  rw [hscaled] at hpsd
  have hentry : 0 < frame.axis ⬝ᵥ (subsetSum D {e.succAbove j, e.succAbove k} *ᵥ frame.axis)
      + spikeLev - 1 := by
    have := dotProduct_subsetSum_mulVec_self_nonneg D {e.succAbove j, e.succAbove k} frame.axis
    linarith
  have hkey : D.weight e ≤ (1 - D.weight e)
      * ((x ⬝ᵥ (subsetSum D {e.succAbove j, e.succAbove k} *ᵥ frame.axis)) ^ 2
        / (frame.axis ⬝ᵥ (subsetSum D {e.succAbove j, e.succAbove k} *ᵥ frame.axis)
            + spikeLev - 1)) := by
    linarith
  rw [← mul_div_assoc, le_div_iff₀ hentry] at hkey
  linarith

end Gtz
