/-
# Extracting one fixed second light atom at the half-share spike face

The qualitative spike-face theorem says that if the spike share tends to one
half, then for every positive weight floor some other atom eventually falls
below that floor.  The label and index in that statement depend on the floor.

There are only five labels outside the spike.  A diagonal extraction followed
by the infinite pigeonhole principle therefore selects one fixed second label
and a strictly monotone subsequence along which its weight tends to zero.  This
is the sequence interface required by the two-light/double-merge recursion.
-/
import Gtz.Wave.SpikeFaceHalfShareExclusion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- At every positive scale, second-light occurrences happen frequently, not
merely once.  Otherwise a tail has a uniform floor on all five other atoms,
which forces a fixed share gap above one half. -/
theorem frequently_exists_second_light_of_spikeShare_tendsto_half
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, dotProduct (d n) (d n) = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (hpair : PairMinorPositiveSixThree)
    (hlight : Tendsto (fun n => (D n).weight e) atTop (nhds 0))
    (hshare : Tendsto (fun n => (D n).weight e * spikeLev n)
      atTop (nhds (1/2 : ℝ)))
    (weightFloor : ℝ) (hweightFloor : 0 < weightFloor) :
    ∃ᶠ n in atTop, ∃ i, i ≠ e ∧ (D n).weight i < weightFloor := by
  by_contra hnot
  rw [not_frequently] at hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  let shift : ℕ → ℕ := fun n => n + N
  have hshift : Tendsto shift atTop atTop := tendsto_add_atTop_nat N
  have hfloor : ∀ n i, i ≠ e → weightFloor ≤ (D (shift n)).weight i := by
    intro n i hie
    have hn := hN (shift n) (by
      dsimp only [shift]
      exact Nat.le_add_left N n)
    by_contra hlt
    push Not at hlt
    exact hn ⟨i, hie, hlt⟩
  obtain ⟨margin, hmargin, hlower⟩ :=
    exists_eventually_half_add_lt_spikeShare_of_pairMinorPositive
      (fun n => D (shift n)) e (fun n => hlevNonneg (shift n))
      (hlev.comp hshift) (fun n => hunit (shift n))
      (fun n => hatom (shift n)) (fun n => htie (shift n))
      (fun n => hprimitive (shift n)) hpair (hlight.comp hshift)
      hweightFloor hfloor
  have hupper : ∀ᶠ n in atTop,
      (D (shift n)).weight e * spikeLev (shift n) < 1/2 + margin :=
    (tendsto_order.1 (hshare.comp hshift)).2 _ (by linarith)
  obtain ⟨n, hnLower, hnUpper⟩ := (hlower.and hupper).exists
  linarith

/-- **FIXED SECOND-LIGHT SUBSEQUENCE.**  A spike whose share tends to one
half has one fixed other label whose weight tends to zero along a strictly
monotone subsequence. -/
theorem exists_fixed_second_light_subseq_of_spikeShare_tendsto_half
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, dotProduct (d n) (d n) = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (hpair : PairMinorPositiveSixThree)
    (hlight : Tendsto (fun n => (D n).weight e) atTop (nhds 0))
    (hshare : Tendsto (fun n => (D n).weight e * spikeLev n)
      atTop (nhds (1/2 : ℝ))) :
    ∃ second : Fin 6, second ≠ e ∧
      ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
        Tendsto (fun n => (D (subseq n)).weight second) atTop (nhds 0) := by
  have hfrequent : ∀ scale : ℕ, ∃ᶠ n in atTop,
      ∃ i, i ≠ e ∧ (D n).weight i < 1 / ((scale : ℝ) + 1) := by
    intro scale
    exact frequently_exists_second_light_of_spikeShare_tendsto_half
      D e hlevNonneg hlev hunit hatom htie hprimitive hpair hlight hshare
      (1 / ((scale : ℝ) + 1)) (by positivity)
  obtain ⟨firstSubseq, hfirstSubseq, hsmall⟩ :=
    extraction_forall_of_frequently hfrequent
  choose label hlabelNe hlabelSmall using hsmall
  obtain ⟨second, hsecondFiber⟩ := Finite.exists_infinite_fiber label
  have hinfinite : (label ⁻¹' {second}).Infinite :=
    Set.infinite_coe_iff.mp hsecondFiber
  have hfrequentSecond : ∃ᶠ n in atTop, label n = second := by
    rw [Nat.frequently_atTop_iff_infinite]
    change Set.Infinite {n | label n = second} at hinfinite
    exact hinfinite
  obtain ⟨secondSubseq, hsecondSubseq, hlabelEq⟩ :=
    extraction_of_frequently_atTop hfrequentSecond
  let subseq := firstSubseq ∘ secondSubseq
  have hsecondNe : second ≠ e := by
    rw [← hlabelEq 0]
    exact hlabelNe (secondSubseq 0)
  refine ⟨second, hsecondNe, subseq, hfirstSubseq.comp hsecondSubseq, ?_⟩
  have hupper : Tendsto (fun n : ℕ => 1 / (((secondSubseq n : ℕ) : ℝ) + 1))
      atTop (nhds 0) := by
    simpa only [Function.comp_def] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        hsecondSubseq.tendsto_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun n => (D (subseq n)).weight_pos second |>.le
  · exact Filter.Eventually.of_forall fun n => by
      have hbound := hlabelSmall (secondSubseq n)
      rw [hlabelEq n] at hbound
      simpa only [subseq, Function.comp_apply] using hbound.le

end Gtz
