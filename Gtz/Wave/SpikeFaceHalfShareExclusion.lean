/-
# Excluding floored spike sequences at share at most one half

The merge-closed spike limit has share strictly above one half.  Exposing the
share convergence from the compactness extraction turns that qualitative
fact into a direct sequence exclusion: a floored sequence of primitive ties
under the strict pair family cannot have an unbounded spike whose share stays
at most one half.
-/
import Gtz.Wave.SpikeFacePrimitiveLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- **NO FLOORED PRIMITIVE TIE SPIKE CAN STAY AT HALF SHARE.** -/
theorem false_of_floored_spikeFace_of_pairMinorPositive_of_share_le_half
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (hpair : PairMinorPositiveSixThree)
    (hlight : Tendsto (fun n => (D n).weight e) atTop (nhds 0))
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hfloor : ∀ n i, i ≠ e → w₀ ≤ (D n).weight i)
    (hshareHalf : ∀ n, (D n).weight e * spikeLev n ≤ 1/2) : False := by
  obtain ⟨φ, _g, _t, _frame, σlim, _hφ, _hg, _ht, _hd, hσlim,
      _hσmem, _hfloorLim, _hsum, _hpars, hshareLimit⟩ :=
    exists_spikeFace_limit_share_gt_half_of_pairMinorPositive
      D e hlevNonneg hlev hunit hatom htie hprimitive hpair hlight hw₀ hfloor
  have hlimitHalf : σlim ≤ 1/2 :=
    le_of_tendsto' hσlim fun n => hshareHalf (φ n)
  linarith

/-- **A FLOORED PRIMITIVE TIE SPIKE EVENTUALLY HAS SHARE ABOVE ONE HALF.**

If the conclusion failed frequently, extract a strictly monotone subsequence
on which the shares are all at most one half.  Every geometric hypothesis is
stable under that reindexing, contradicting the preceding exclusion. -/
theorem eventually_spikeShare_gt_half_of_pairMinorPositive
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (hpair : PairMinorPositiveSixThree)
    (hlight : Tendsto (fun n => (D n).weight e) atTop (nhds 0))
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hfloor : ∀ n i, i ≠ e → w₀ ≤ (D n).weight i) :
    ∀ᶠ n in atTop, 1/2 < (D n).weight e * spikeLev n := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ψ, hψ, hhalf⟩ := extraction_of_frequently_atTop hnot
  exact false_of_floored_spikeFace_of_pairMinorPositive_of_share_le_half
    (fun n => D (ψ n)) e (fun n => hlevNonneg (ψ n))
    (hlev.comp hψ.tendsto_atTop) (fun n => hunit (ψ n))
    (fun n => hatom (ψ n)) (fun n => htie (ψ n))
    (fun n => hprimitive (ψ n)) hpair (hlight.comp hψ.tendsto_atTop)
    hw₀ (fun n i hie => hfloor (ψ n) i hie) hhalf

/-- **A HALF-SHARE SPIKE FORCES A SECOND LIGHT ATOM.**

If the spike share never exceeds one half, no positive floor can hold on the
other five weights.  At every requested scale some other atom is lighter.
This is the exact two-light-atom recursion entry supplied by the closed
single-spike face. -/
theorem exists_second_light_of_spike_of_pairMinorPositive_of_share_le_half
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (hpair : PairMinorPositiveSixThree)
    (hlight : Tendsto (fun n => (D n).weight e) atTop (nhds 0))
    (hshareHalf : ∀ n, (D n).weight e * spikeLev n ≤ 1/2)
    (weightFloor : ℝ) (hweightFloor : 0 < weightFloor) :
    ∃ n i, i ≠ e ∧ (D n).weight i < weightFloor := by
  by_contra hnot
  push Not at hnot
  exact false_of_floored_spikeFace_of_pairMinorPositive_of_share_le_half
    D e hlevNonneg hlev hunit hatom htie hprimitive hpair hlight hweightFloor
    (fun n i hie => hnot n i hie) hshareHalf

/-- **THE FLOORED SPIKE SHARE HAS A FIXED EVENTUAL GAP ABOVE ONE HALF.**

For one sequence, eventual strictness upgrades to a positive margin.  If no
margin existed, choose a diagonal subsequence with share below
`1/2 + 1/(n+1)`.  Compactness supplies a further subsequence whose shares
converge to a limit strictly above one half, while the diagonal upper bounds
converge to one half—a contradiction. -/
theorem exists_eventually_half_add_lt_spikeShare_of_pairMinorPositive
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (hpair : PairMinorPositiveSixThree)
    (hlight : Tendsto (fun n => (D n).weight e) atTop (nhds 0))
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hfloor : ∀ n i, i ≠ e → w₀ ≤ (D n).weight i) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ᶠ n in atTop, 1/2 + margin ≤ (D n).weight e * spikeLev n := by
  by_contra hnone
  push Not at hnone
  have hfrequent : ∀ n : ℕ, ∃ᶠ k in atTop,
      (D k).weight e * spikeLev k < 1/2 + 1 / ((n : ℝ) + 1) := by
    intro n
    exact hnone (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨ψ, hψ, hupper⟩ := extraction_forall_of_frequently hfrequent
  obtain ⟨φ, _g, _t, _frame, σlim, hφ, _hg, _ht, _hd, hshareTend,
      _hσmem, _hfloorLim, _hsum, _hpars, hshareGt⟩ :=
    exists_spikeFace_limit_share_gt_half_of_pairMinorPositive
      (fun n => D (ψ n)) e (fun n => hlevNonneg (ψ n))
      (hlev.comp hψ.tendsto_atTop) (fun n => hunit (ψ n))
      (fun n => hatom (ψ n)) (fun n => htie (ψ n))
      (fun n => hprimitive (ψ n)) hpair (hlight.comp hψ.tendsto_atTop)
      hw₀ (fun n i hie => hfloor (ψ n) i hie)
  have heps : Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hupperTend : Tendsto
      (fun n : ℕ => (1/2 : ℝ) + 1 / (((φ n : ℕ) : ℝ) + 1))
      atTop (nhds (1/2 : ℝ)) := by
    convert tendsto_const_nhds.add heps using 1 <;> norm_num
  have hlimitLe : σlim ≤ 1/2 :=
    le_of_tendsto_of_tendsto' hshareTend hupperTend
      (fun n => (hupper (φ n)).le)
  linarith

/-- **A SPIKE WHOSE SHARE TENDS TO ONE HALF FORCES A SECOND LIGHT ATOM.**

This is the recursion form used at a vanishing-margin boundary.  A uniform
floor on the other five atoms would give a fixed eventual share gap, while
the assumed convergence to one half gives an eventual upper bound inside
that gap. -/
theorem exists_second_light_of_spikeShare_tendsto_half
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (hpair : PairMinorPositiveSixThree)
    (hlight : Tendsto (fun n => (D n).weight e) atTop (nhds 0))
    (hshare : Tendsto (fun n => (D n).weight e * spikeLev n)
      atTop (nhds (1/2 : ℝ)))
    (weightFloor : ℝ) (hweightFloor : 0 < weightFloor) :
    ∃ n i, i ≠ e ∧ (D n).weight i < weightFloor := by
  by_contra hnot
  push Not at hnot
  obtain ⟨margin, hmargin, hlower⟩ :=
    exists_eventually_half_add_lt_spikeShare_of_pairMinorPositive
      D e hlevNonneg hlev hunit hatom htie hprimitive hpair hlight
      hweightFloor (fun n i hie => hnot n i hie)
  have hupper : ∀ᶠ n in atTop,
      (D n).weight e * spikeLev n < 1/2 + margin :=
    (tendsto_order.1 hshare).2 _ (by linarith)
  obtain ⟨n, hnLower, hnUpper⟩ := (hlower.and hupper).exists
  linarith

end Gtz
