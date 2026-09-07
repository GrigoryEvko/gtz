import Gtz.Wave.LeakKernelPositivity

/-!
# The support floor of the multiplier

At a chart point with a tight selection, a multiplier `μ ≥ 0` with the weight equations
`Σ_T μ_T y_{T,c}² = 1/6`, and the commutation `[P, Ξ] = 0` of the assembly `Ξ = Σ_T μ_T y_T y_Tᵀ`,
the blocks with a positive multiplier obey a floor: **at least four of them carry a positive
multiplier** whenever every level weight `w_c = t_c + v` is positive and the level weights sum
to less than one (that is, `v < 0`).  The floor is first-order: it uses no second-order
certificate and no geometry of the atoms.

## The two laws

Write `S_{cd} = Σ_T μ_T (P y_T)_c (P y_T)_d = (P Ξ P)_{cd}`.  Two identities carry the module:

* **The diagonal law** `S_{cc} = w_c / 6` (`sum_mul_chart_mulVec_sq_eq`), from the landed
  `(Ξ P)_{cc} = w_c / 6` and `P Ξ P = Ξ P`.
* **The block row law** `Σ_{T ∋ c} μ_T (P y_T)_c (P y_T)_d = w_c S_{cd}`
  (`sum_ite_mem_mul_eq_weight_mul_sum`): the commutation gives
  `Σ_T μ_T y_{T,c} (P y_T)_d = S_{cd}`, and tightness turns `y_{T,c}` into `(P y_T)_c / w_c` on
  the block and into zero off it.

## The kill

An atom in every positive block gives `S_{cc} = w_c S_{cc}`, impossible for `0 < w_c < 1`.  An
atom in no positive block contradicts the weight equation.  If an atom `p` lies in exactly one
positive block `B` and an atom `q` lies in every positive block but `B`, the row law gives
`μ_B (P y_B)_p (P y_B)_d = w_p S_{pd}` and `(1 - w_q) S_{qd} = μ_B (P y_B)_q (P y_B)_d` for every
`d`.  The symmetry `S_{pq} = S_{qp}` then forces `w_p + w_q = 1` unless `S_{pq} = 0`, and
`S_{pq} = 0` forces one of `S_{pp}, S_{qq}` to vanish.  Both contradict the level weights.

Three or fewer positive blocks, each a triple, always contain such a pair `(p, q, B)`
(`exists_complementary_pair_of_card_le_three`): two positive blocks are distinct triples, and
three positive blocks split according to whether the second and third block meet.

## Measured

At all 88 stationary data of counts five to nine (`qcoord_supportfloor.log`), the two laws hold
to `4e-72`, the least number of positive blocks is four, and no complementary pair exists.
-/

namespace Gtz

open Matrix

section Point

variable (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
  {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}

/-- Tightness in chart form: on its block, the chart image of a tight direction is the level
weight times the direction. -/
theorem chart_mulVec_tightDir_apply_of_mem
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    {triple : Finset (Fin 6)} (hmem : triple ∈ family) {atomIndex : Fin 6}
    (hin : atomIndex ∈ triple) :
    (point.chart *ᵥ tightDir triple) atomIndex
      = (point.weight atomIndex + chartObjective point) * tightDir triple atomIndex := by
  have htightRow := (htight triple hmem).isTight atomIndex hin
  rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal] at htightRow
  linarith

/-- The entry `(Ξ P)_{cd}` of the assembly times the chart, as a sum over the family. -/
theorem assembly_mul_chart_apply_eq_sum (rowIndex colIndex : Fin 6) :
    (chartAssemblyMatrix family multiplier tightDir * point.chart) rowIndex colIndex
      = ∑ triple ∈ family, multiplier triple
        * (tightDir triple rowIndex * (point.chart *ᵥ tightDir triple) colIndex) := by
  simp only [Matrix.mul_apply, chartAssemblyMatrix_apply, Finset.sum_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun triple _ => Finset.sum_congr rfl fun index _ => ?_
  rw [show point.chart index colIndex = point.chart colIndex index from by
    rw [← point.isSymmetric, Matrix.transpose_apply, point.isSymmetric]]
  ring

/-- The entry `(P Ξ P)_{cd}` of the chart-absorbed assembly, as a sum over the family. -/
theorem chart_mul_assembly_mul_chart_apply_eq_sum (rowIndex colIndex : Fin 6) :
    (point.chart * chartAssemblyMatrix family multiplier tightDir * point.chart)
        rowIndex colIndex
      = ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) rowIndex
          * (point.chart *ᵥ tightDir triple) colIndex) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [assembly_mul_chart_apply_eq_sum point, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun triple _ => ?_
  rw [show (point.chart *ᵥ tightDir triple) rowIndex
      = ∑ index, point.chart rowIndex index * tightDir triple index from by
    simp [Matrix.mulVec, dotProduct]]
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun index _ => by ring

/-- **The diagonal law** `Σ_T μ_T (P y_T)_c² = w_c / 6`. -/
theorem sum_mul_chart_mulVec_sq_eq
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (atomIndex : Fin 6) :
    ∑ triple ∈ family, multiplier triple * (point.chart *ᵥ tightDir triple) atomIndex ^ 2
      = (point.weight atomIndex + chartObjective point) * (6 : ℝ)⁻¹ := by
  have hentry := chart_mul_assembly_mul_chart_apply_eq_sum point atomIndex atomIndex
    (family := family) (multiplier := multiplier) (tightDir := tightDir)
  rw [chart_mul_assembly_mul_chart_eq point.isIdempotent hcommute,
    assembly_mul_chart_diag_eq point htight hassembly atomIndex] at hentry
  rw [hentry]
  exact Finset.sum_congr rfl fun triple _ => by ring

/-- **The row law** `Σ_T μ_T y_{T,c} (P y_T)_d = Σ_T μ_T (P y_T)_c (P y_T)_d`, the commutation
`[P, Ξ] = 0` read entrywise. -/
theorem sum_mul_tightDir_mul_chart_mulVec_eq
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (rowIndex colIndex : Fin 6) :
    ∑ triple ∈ family, multiplier triple
        * (tightDir triple rowIndex * (point.chart *ᵥ tightDir triple) colIndex)
      = ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) rowIndex
          * (point.chart *ᵥ tightDir triple) colIndex) := by
  rw [← assembly_mul_chart_apply_eq_sum point, ← chart_mul_assembly_mul_chart_apply_eq_sum point,
    chart_mul_assembly_mul_chart_eq point.isIdempotent hcommute]

/-- **The block row law**: the row sum restricted to the blocks through `c` is `w_c` times the
full row sum. -/
theorem sum_ite_mem_mul_eq_weight_mul_sum
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (rowIndex colIndex : Fin 6) :
    ∑ triple ∈ family, multiplier triple
        * (if rowIndex ∈ triple then
            (point.chart *ᵥ tightDir triple) rowIndex * (point.chart *ᵥ tightDir triple) colIndex
          else 0)
      = (point.weight rowIndex + chartObjective point)
        * ∑ triple ∈ family, multiplier triple
          * ((point.chart *ᵥ tightDir triple) rowIndex
            * (point.chart *ᵥ tightDir triple) colIndex) := by
  rw [← sum_mul_tightDir_mul_chart_mulVec_eq point hcommute, Finset.mul_sum]
  refine Finset.sum_congr rfl fun triple hmem => ?_
  by_cases hin : rowIndex ∈ triple
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hin), chart_mulVec_tightDir_apply_of_mem point htight hmem hin]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hin), (htight triple hmem).hasSupport rowIndex hin]
    ring

/-- Every atom lies in a block with a positive multiplier: the weight equation. -/
theorem exists_pos_multiplier_mem
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple) (atomIndex : Fin 6) :
    ∃ triple ∈ family, 0 < multiplier triple ∧ atomIndex ∈ triple := by
  have hne : ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 ≠ 0 := by
    rw [hassembly atomIndex]
    norm_num
  obtain ⟨triple, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨triple, hmem, ?_, ?_⟩
  · rcases (hnonneg triple hmem).lt_or_eq with hpos | hzero
    · exact hpos
    · exact absurd (by rw [← hzero, zero_mul]) hterm
  · by_contra hnot
    exact hterm (by rw [(htight triple hmem).hasSupport atomIndex hnot]; ring)

/-- Every atom misses a block with a positive multiplier: the diagonal law against
`0 < w_c < 1`. -/
theorem exists_pos_multiplier_not_mem
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (hfloor : ∀ atomIndex : Fin 6, 0 < point.weight atomIndex + chartObjective point)
    (hlt : ∀ atomIndex : Fin 6, point.weight atomIndex + chartObjective point < 1)
    (atomIndex : Fin 6) :
    ∃ triple ∈ family, 0 < multiplier triple ∧ atomIndex ∉ triple := by
  by_contra hnot
  push Not at hnot
  have hstar := sum_ite_mem_mul_eq_weight_mul_sum point htight hcommute atomIndex atomIndex
  have hall : ∑ triple ∈ family, multiplier triple
        * (if atomIndex ∈ triple then
            (point.chart *ᵥ tightDir triple) atomIndex
              * (point.chart *ᵥ tightDir triple) atomIndex
          else 0)
      = ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) atomIndex
          * (point.chart *ᵥ tightDir triple) atomIndex) := by
    refine Finset.sum_congr rfl fun triple hmem => ?_
    rcases (hnonneg triple hmem).lt_or_eq with hpos | hzero
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hnot triple hmem hpos))]
    · rw [← hzero, zero_mul, zero_mul]
  have hdiag : ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) atomIndex
          * (point.chart *ᵥ tightDir triple) atomIndex)
      = (point.weight atomIndex + chartObjective point) * (6 : ℝ)⁻¹ := by
    rw [← sum_mul_chart_mulVec_sq_eq point htight hassembly hcommute atomIndex]
    exact Finset.sum_congr rfl fun triple _ => by ring
  rw [hall, hdiag] at hstar
  have hw := hfloor atomIndex
  have hw1 := hlt atomIndex
  have hprod := mul_pos hw (sub_pos.mpr hw1)
  nlinarith

/-- **The complementary-pair kill.**  An atom `single` in exactly one positive block `base`
and an atom `double` in every positive block but `base` force `w_single + w_double = 1`, which
the level weights forbid. -/
theorem false_of_complementary_pair
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (hfloor : ∀ atomIndex : Fin 6, 0 < point.weight atomIndex + chartObjective point)
    (hsum : ∑ atomIndex : Fin 6, (point.weight atomIndex + chartObjective point) < 1)
    {base : Finset (Fin 6)} (hbase : base ∈ family) (hbasePos : 0 < multiplier base)
    {single double : Fin 6}
    (hsingle : ∀ triple ∈ family, 0 < multiplier triple → (single ∈ triple ↔ triple = base))
    (hdouble : ∀ triple ∈ family, 0 < multiplier triple → (double ∈ triple ↔ triple ≠ base)) :
    False := by
  have hsin : single ∈ base := (hsingle base hbase hbasePos).mpr rfl
  have hdin : double ∉ base := fun h => (hdouble base hbase hbasePos).mp h rfl
  have hne : single ≠ double := fun h => hdin (h ▸ hsin)
  have hpair : point.weight single + chartObjective point
      + (point.weight double + chartObjective point) < 1 := by
    have hle : ∑ atomIndex ∈ ({single, double} : Finset (Fin 6)),
          (point.weight atomIndex + chartObjective point)
        ≤ ∑ atomIndex : Fin 6, (point.weight atomIndex + chartObjective point) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun atomIndex _ _ => (hfloor atomIndex).le)
    rw [Finset.sum_pair hne] at hle
    linarith
  have hsq : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple
          * ((point.chart *ᵥ tightDir triple) atomIndex
            * (point.chart *ᵥ tightDir triple) atomIndex)
        = (point.weight atomIndex + chartObjective point) * (6 : ℝ)⁻¹ := by
    intro atomIndex
    rw [← sum_mul_chart_mulVec_sq_eq point htight hassembly hcommute atomIndex]
    exact Finset.sum_congr rfl fun triple _ => by ring
  -- the row law at the singly covered atom collapses to the base block
  have hp : ∀ colIndex : Fin 6,
      multiplier base
          * ((point.chart *ᵥ tightDir base) single * (point.chart *ᵥ tightDir base) colIndex)
        = (point.weight single + chartObjective point)
          * ∑ triple ∈ family, multiplier triple
            * ((point.chart *ᵥ tightDir triple) single
              * (point.chart *ᵥ tightDir triple) colIndex) := by
    intro colIndex
    rw [← sum_ite_mem_mul_eq_weight_mul_sum point htight hcommute single colIndex,
      Finset.sum_eq_single base]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsin)]
    · intro triple hmem hTne
      rcases (hnonneg triple hmem).lt_or_eq with hpos | hzero
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hTne ((hsingle triple hmem hpos).mp h)),
          mul_zero]
      · rw [← hzero, zero_mul]
    · intro h
      exact absurd hbase h
  -- the row law at the doubly covered atom removes the base block
  have hq : ∀ colIndex : Fin 6,
      (1 - (point.weight double + chartObjective point))
          * ∑ triple ∈ family, multiplier triple
            * ((point.chart *ᵥ tightDir triple) double
              * (point.chart *ᵥ tightDir triple) colIndex)
        = multiplier base
          * ((point.chart *ᵥ tightDir base) double
            * (point.chart *ᵥ tightDir base) colIndex) := by
    intro colIndex
    have hstar := sum_ite_mem_mul_eq_weight_mul_sum point htight hcommute double colIndex
    have hsplit : ∑ triple ∈ family, multiplier triple
          * ((point.chart *ᵥ tightDir triple) double
            * (point.chart *ᵥ tightDir triple) colIndex)
        = multiplier base
            * ((point.chart *ᵥ tightDir base) double
              * (point.chart *ᵥ tightDir base) colIndex)
          + ∑ triple ∈ family, multiplier triple
            * (if double ∈ triple then
                (point.chart *ᵥ tightDir triple) double
                  * (point.chart *ᵥ tightDir triple) colIndex
              else 0) := by
      rw [← Finset.add_sum_erase family (fun triple => multiplier triple
        * (if double ∈ triple then
            (point.chart *ᵥ tightDir triple) double
              * (point.chart *ᵥ tightDir triple) colIndex
          else 0)) hbase,
        ← Finset.add_sum_erase family (fun triple => multiplier triple
        * ((point.chart *ᵥ tightDir triple) double
          * (point.chart *ᵥ tightDir triple) colIndex)) hbase]
      simp only [hdin, ↓reduceIte, mul_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun triple hT => ?_
      have hmem := Finset.mem_of_mem_erase hT
      have hTne := Finset.ne_of_mem_erase hT
      rcases (hnonneg triple hmem).lt_or_eq with hpos | hzero
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hdouble triple hmem hpos).mpr hTne))]
      · rw [← hzero, zero_mul, zero_mul]
    rw [hstar] at hsplit
    linarith
  have hsym : ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) single * (point.chart *ᵥ tightDir triple) double)
      = ∑ triple ∈ family, multiplier triple
        * ((point.chart *ᵥ tightDir triple) double
          * (point.chart *ᵥ tightDir triple) single) :=
    Finset.sum_congr rfl fun triple _ => by ring
  have hpq := hp double
  have hqp := hq single
  rw [← hsym] at hqp
  have hwp := hfloor single
  have hwq := hfloor double
  have hwq1 : point.weight double + chartObjective point < 1 := by linarith
  by_cases hcross : ∑ triple ∈ family, multiplier triple
      * ((point.chart *ᵥ tightDir triple) single
        * (point.chart *ᵥ tightDir triple) double) = 0
  · rw [hcross, mul_zero] at hpq hqp
    have hzero : (point.chart *ᵥ tightDir base) single = 0
        ∨ (point.chart *ᵥ tightDir base) double = 0 := by
      have := mul_eq_zero.mp hpq
      rcases this with h | h
      · exact absurd h hbasePos.ne'
      · exact mul_eq_zero.mp h
    rcases hzero with hzs | hzd
    · have hpp := hp single
      rw [hzs, hsq single] at hpp
      have := mul_pos hwp (mul_pos hwp (by norm_num : (0 : ℝ) < 6⁻¹))
      nlinarith
    · have hqq := hq double
      rw [hzd, hsq double] at hqq
      have := mul_pos (sub_pos.mpr hwq1) (mul_pos hwq (by norm_num : (0 : ℝ) < 6⁻¹))
      nlinarith
  · have hkey : (point.weight single + chartObjective point)
        * ∑ triple ∈ family, multiplier triple
          * ((point.chart *ᵥ tightDir triple) single
            * (point.chart *ᵥ tightDir triple) double)
        = (1 - (point.weight double + chartObjective point))
          * ∑ triple ∈ family, multiplier triple
            * ((point.chart *ᵥ tightDir triple) single
              * (point.chart *ᵥ tightDir triple) double) := by
      rw [← hpq, hqp]
      ring
    have hcancel := mul_right_cancel₀ hcross hkey
    linarith

end Point

/-- **The combinatorial core.**  Three or fewer distinct triples that cover every atom and miss
every atom contain a block `base`, an atom in exactly that block, and an atom in exactly the
other blocks. -/
theorem exists_complementary_pair_of_card_le_three {pos : Finset (Finset (Fin 6))}
    (hcard : ∀ triple ∈ pos, triple.card = 3)
    (hcover : ∀ atomIndex : Fin 6, ∃ triple ∈ pos, atomIndex ∈ triple)
    (hmiss : ∀ atomIndex : Fin 6, ∃ triple ∈ pos, atomIndex ∉ triple)
    (hle : pos.card ≤ 3) :
    ∃ base ∈ pos, ∃ single double : Fin 6,
      (∀ triple ∈ pos, single ∈ triple ↔ triple = base)
        ∧ (∀ triple ∈ pos, double ∈ triple ↔ triple ≠ base) := by
  have hcases : pos.card = 0 ∨ pos.card = 1 ∨ pos.card = 2 ∨ pos.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero] at h0
    obtain ⟨triple, hmem, _⟩ := hcover 0
    rw [h0] at hmem
    exact absurd hmem (Finset.notMem_empty triple)
  · obtain ⟨block, hpos⟩ := Finset.card_eq_one.mp h1
    obtain ⟨tripleIn, hmemIn, hin⟩ := hcover 0
    obtain ⟨tripleOut, hmemOut, hout⟩ := hmiss 0
    rw [hpos, Finset.mem_singleton] at hmemIn hmemOut
    rw [hmemIn] at hin
    rw [hmemOut] at hout
    exact (hout hin).elim
  · obtain ⟨first, second, hne, hpos⟩ := Finset.card_eq_two.mp h2
    have hmem1 : first ∈ pos := by rw [hpos]; simp
    have hmem2 : second ∈ pos := by rw [hpos]; simp
    have hc1 := hcard first hmem1
    have hc2 := hcard second hmem2
    have hnsub12 : ¬ first ⊆ second :=
      fun h => hne (Finset.eq_of_subset_of_card_le h (by omega))
    have hnsub21 : ¬ second ⊆ first :=
      fun h => hne.symm (Finset.eq_of_subset_of_card_le h (by omega))
    obtain ⟨single, hs1, hs2⟩ := Finset.not_subset.mp hnsub12
    obtain ⟨double, hd2, hd1⟩ := Finset.not_subset.mp hnsub21
    refine ⟨first, hmem1, single, double, ?_, ?_⟩
    · intro triple hmem
      rw [hpos, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => hs1⟩
      · exact ⟨fun h => absurd h hs2, fun h => absurd h hne.symm⟩
    · intro triple hmem
      rw [hpos, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨fun h => absurd h hd1, fun h => absurd rfl h⟩
      · exact ⟨fun _ => hne.symm, fun _ => hd2⟩
  · obtain ⟨first, second, third, h12, h13, h23, hpos⟩ := Finset.card_eq_three.mp h3
    have hmem1 : first ∈ pos := by rw [hpos]; simp
    have hmem2 : second ∈ pos := by rw [hpos]; simp
    have hmem3 : third ∈ pos := by rw [hpos]; simp
    have hc1 := hcard first hmem1
    have hc2 := hcard second hmem2
    have hc3 := hcard third hmem3
    have hmem : ∀ triple ∈ pos, triple = first ∨ triple = second ∨ triple = third := by
      intro triple hmem
      rw [hpos] at hmem
      simpa using hmem
    by_cases hint : ∃ atomIndex, atomIndex ∈ second ∧ atomIndex ∈ third
    · obtain ⟨double, hd2, hd3⟩ := hint
      have hd1 : double ∉ first := by
        intro hd1
        obtain ⟨triple, hmemT, hout⟩ := hmiss double
        rcases hmem triple hmemT with rfl | rfl | rfl
        · exact hout hd1
        · exact hout hd2
        · exact hout hd3
      have hex : ∃ single ∈ first, single ∉ second ∧ single ∉ third := by
        by_contra hnone
        push Not at hnone
        have huniv : second ∪ third = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro atomIndex
          rw [Finset.mem_union]
          by_cases hin1 : atomIndex ∈ first
          · by_cases hin2 : atomIndex ∈ second
            · exact Or.inl hin2
            · exact Or.inr (hnone atomIndex hin1 hin2)
          · obtain ⟨triple, hmemT, hinT⟩ := hcover atomIndex
            rcases hmem triple hmemT with rfl | rfl | rfl
            · exact absurd hinT hin1
            · exact Or.inl hinT
            · exact Or.inr hinT
        have hcardU : (second ∪ third).card = 6 := by
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        have hinter : 0 < (second ∩ third).card :=
          Finset.card_pos.mpr ⟨double, Finset.mem_inter.mpr ⟨hd2, hd3⟩⟩
        have := Finset.card_union_add_card_inter second third
        omega
      obtain ⟨single, hs1, hs2, hs3⟩ := hex
      refine ⟨first, hmem1, single, double, ?_, ?_⟩
      · intro triple hmemT
        rcases hmem triple hmemT with rfl | rfl | rfl
        · exact ⟨fun _ => rfl, fun _ => hs1⟩
        · exact ⟨fun h => absurd h hs2, fun h => absurd h h12.symm⟩
        · exact ⟨fun h => absurd h hs3, fun h => absurd h h13.symm⟩
      · intro triple hmemT
        rcases hmem triple hmemT with rfl | rfl | rfl
        · exact ⟨fun h => absurd h hd1, fun h => absurd rfl h⟩
        · exact ⟨fun _ => h12.symm, fun _ => hd2⟩
        · exact ⟨fun _ => h13.symm, fun _ => hd3⟩
    · push Not at hint
      have hdisj : second ∩ third = ∅ := by
        ext atomIndex
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        exact fun h => hint atomIndex h.1 h.2
      have hcardU : (second ∪ third).card = 6 := by
        have := Finset.card_union_add_card_inter second third
        rw [hdisj, Finset.card_empty] at this
        omega
      have huniv : second ∪ third = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcardU, Fintype.card_fin])
      have hexq : ∃ double ∈ first, double ∈ second := by
        by_contra hnone
        push Not at hnone
        have hsub : first ⊆ third := by
          intro atomIndex hin
          have hcu : atomIndex ∈ second ∪ third := by
            rw [huniv]
            exact Finset.mem_univ atomIndex
          rcases Finset.mem_union.mp hcu with h | h
          · exact absurd h (hnone atomIndex hin)
          · exact h
        exact h13 (Finset.eq_of_subset_of_card_le hsub (by omega))
      obtain ⟨double, hd1, hd2⟩ := hexq
      have hd3 : double ∉ third := hint double hd2
      have hexp : ∃ single ∈ third, single ∉ first := by
        by_contra hnone
        push Not at hnone
        exact h13.symm
          (Finset.eq_of_subset_of_card_le (fun atomIndex hin => hnone atomIndex hin) (by omega))
      obtain ⟨single, hs3, hs1⟩ := hexp
      have hs2 : single ∉ second := fun h => hint single h hs3
      refine ⟨third, hmem3, single, double, ?_, ?_⟩
      · intro triple hmemT
        rcases hmem triple hmemT with rfl | rfl | rfl
        · exact ⟨fun h => absurd h hs1, fun h => absurd h h13⟩
        · exact ⟨fun h => absurd h hs2, fun h => absurd h h23⟩
        · exact ⟨fun _ => rfl, fun _ => hs3⟩
      · intro triple hmemT
        rcases hmem triple hmemT with rfl | rfl | rfl
        · exact ⟨fun _ => h13, fun _ => hd1⟩
        · exact ⟨fun _ => h23, fun _ => hd2⟩
        · exact ⟨fun h => absurd h hd3, fun h => absurd rfl h⟩

section Floor

variable (point : ChartPoint 6 3) {family : Finset (Finset (Fin 6))}
  {multiplier : Finset (Fin 6) → ℝ} {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}

/-- **THE SUPPORT FLOOR.**  At a chart point with positive level weights that sum to less than
one, every tight selection with a nonnegative commuting multiplier that satisfies the weight
equations has at least four blocks with a positive multiplier. -/
theorem four_le_card_filter_pos_multiplier
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ family, multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    (hcommute : point.chart * chartAssemblyMatrix family multiplier tightDir
      = chartAssemblyMatrix family multiplier tightDir * point.chart)
    (hcard : ∀ triple ∈ family, triple.card = 3)
    (hfloor : ∀ atomIndex : Fin 6, 0 < point.weight atomIndex + chartObjective point)
    (hsum : ∑ atomIndex : Fin 6, (point.weight atomIndex + chartObjective point) < 1) :
    4 ≤ (family.filter fun triple => 0 < multiplier triple).card := by
  by_contra hlt
  push Not at hlt
  have hlt1 : ∀ atomIndex : Fin 6, point.weight atomIndex + chartObjective point < 1 := by
    intro atomIndex
    have hle : point.weight atomIndex + chartObjective point
        ≤ ∑ index : Fin 6, (point.weight index + chartObjective point) :=
      Finset.single_le_sum (fun index _ => (hfloor index).le) (Finset.mem_univ atomIndex)
    linarith
  obtain ⟨base, hbase, single, double, hsingle, hdouble⟩ :=
    exists_complementary_pair_of_card_le_three
      (pos := family.filter fun triple => 0 < multiplier triple)
      (fun triple hmem => hcard triple (Finset.mem_filter.mp hmem).1)
      (fun atomIndex => by
        obtain ⟨triple, hmem, hpos, hin⟩ :=
          exists_pos_multiplier_mem point htight hassembly hnonneg atomIndex
        exact ⟨triple, Finset.mem_filter.mpr ⟨hmem, hpos⟩, hin⟩)
      (fun atomIndex => by
        obtain ⟨triple, hmem, hpos, hout⟩ :=
          exists_pos_multiplier_not_mem point htight hassembly hnonneg hcommute hfloor hlt1
            atomIndex
        exact ⟨triple, Finset.mem_filter.mpr ⟨hmem, hpos⟩, hout⟩)
      (by omega)
  rw [Finset.mem_filter] at hbase
  exact false_of_complementary_pair point htight hassembly hnonneg hcommute hfloor hsum hbase.1
    hbase.2
    (fun triple hmem hpos => hsingle triple (Finset.mem_filter.mpr ⟨hmem, hpos⟩))
    (fun triple hmem hpos => hdouble triple (Finset.mem_filter.mpr ⟨hmem, hpos⟩))

end Floor

/-- **The support floor at a crux**, for the kernel's own selection: at least four active
triples carry a positive multiplier. -/
theorem SixThreeCrux.four_le_card_filter_pos_multiplier (crux : SixThreeCrux)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    4 ≤ ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card := by
  have hcommuteBlock : (chartPointOfDesign crux.design).chart
      * chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartAssemblyMatrix (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart := hcommute
  have hsum : ∑ atomIndex : Fin 6, ((chartPointOfDesign crux.design).weight atomIndex
      + chartObjective (chartPointOfDesign crux.design)) < 1 := by
    rw [Finset.sum_add_distrib, hweightSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have := crux.hasNegativeChartValue
    linarith
  exact Gtz.four_le_card_filter_pos_multiplier (chartPointOfDesign crux.design) htight hassembly
    hnonneg hcommuteBlock
    (fun triple hmem => ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp
      hmem).1)
    (crux.weight_add_value_pos_of_tightDir htight) hsum

end Gtz
