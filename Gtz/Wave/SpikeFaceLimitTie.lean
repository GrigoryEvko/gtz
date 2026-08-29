/-
# Every floored spike-face limit of ties has a rank-two tie shadow

This module composes the compactness half of the finite-weight wedge.  A
sequence of `(6,3)` ties whose atom `e` is a spike with leverage tending to
infinity, whose spike weight tends to zero, and whose base weights stay
above a floor, has a subsequence with converging base data.  The limit base
is a raw defect object with positive weights that sum to one.  Its plane
shadow, for any frame with the limit spike direction as axis, is a rank-two
tie: the finite spiked-pair refusals survive the limit, and `gtz_rank_two`
supplies a dominating shadow pair.

The base labels are enumerated by `Fin.succAbove e`, which lists the five
labels different from `e` in order.
-/
import Gtz.Wave.SpikeFaceExtraction
import Gtz.Wave.SelectionDefectShadowDesign

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- A sum over the labels different from `e` is a sum over `Fin 5` through
`Fin.succAbove e`. -/
theorem sum_erase_eq_sum_succAbove {M : Type*} [AddCommGroup M]
    (f : Fin 6 → M) (e : Fin 6) :
    ∑ i ∈ Finset.univ.erase e, f i = ∑ j : Fin 5, f (e.succAbove j) := by
  have hfull := Fin.sum_univ_succAbove f e
  have herase := Finset.add_sum_erase Finset.univ f (Finset.mem_univ e)
  exact add_left_cancel (herase.trans hfull)

/-- The share of a spike atom lies in `[0, 1]`. -/
theorem spikeShare_mem_Icc (D : WeightedDesign 6 3) {e : Fin 6}
    {spikeLev : ℝ} (hlev : 0 ≤ spikeLev) {d : Fin 3 → ℝ} (hunit : d ⬝ᵥ d = 1)
    (hatom : D.atom e = Real.sqrt spikeLev • d) :
    D.weight e * spikeLev ∈ Set.Icc (0 : ℝ) 1 := by
  have hbound := weighted_leverage_le_one D e
  rw [hatom, leverageOf_smul, Real.sq_sqrt hlev, leverageOf_eq_dotProduct, hunit,
    mul_one] at hbound
  exact ⟨mul_nonneg (D.weight_pos e).le hlev, hbound⟩

/-- **THE FLOORED SPIKE-FACE LIMIT IS A CLASSIFIED OBJECT.**  Along a
sequence of spike-carrying ties with vanishing spike weight and floored base
weights, a subsequence converges to a raw defect object whose plane shadow is
a rank-two tie for every frame with the limit direction as axis. -/
theorem exists_spikeFace_limit_shadow_isTie
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hlight : Tendsto (fun n => (D n).weight e) atTop (𝓝 0))
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hfloor : ∀ n i, i ≠ e → w₀ ≤ (D n).weight i) :
    ∃ (φ : ℕ → ℕ) (g : Fin 6 → Fin 3 → ℝ) (t : Fin 6 → ℝ) (dlim : Fin 3 → ℝ) (σlim : ℝ),
      StrictMono φ
      ∧ (∀ i, i ≠ e → Tendsto (fun n => (D (φ n)).atom i) atTop (𝓝 (g i)))
      ∧ (∀ i, Tendsto (fun n => (D (φ n)).weight i) atTop (𝓝 (t i)))
      ∧ Tendsto (d ∘ φ) atTop (𝓝 dlim) ∧ dlim ⬝ᵥ dlim = 1
      ∧ Tendsto (fun n => (D (φ n)).weight e * spikeLev (φ n))
          atTop (nhds σlim)
      ∧ σlim ∈ Set.Icc (0 : ℝ) 1
      ∧ (∀ j : Fin 5, w₀ ≤ t (e.succAbove j))
      ∧ (∑ j : Fin 5, t (e.succAbove j) = 1)
      ∧ (∑ j : Fin 5, t (e.succAbove j) • atomMatrix (g (e.succAbove j))
          = 1 - σlim • atomMatrix dlim)
      ∧ ∀ (frame : AxisFrame), frame.axis = dlim →
          ∀ (hpos : ∀ j : Fin 5, 0 < t (e.succAbove j))
            (hsum : ∑ j : Fin 5, t (e.succAbove j) = 1)
            (hpars : ∑ j : Fin 5, t (e.succAbove j)
                • atomMatrix (g (e.succAbove j)) = 1 - σlim • atomMatrix frame.axis),
            IsTie (selectionDefectShadowDesign (fun j => g (e.succAbove j))
              (fun j => t (e.succAbove j)) frame σlim hpos hsum hpars) := by
  have hσ : ∀ n, (D n).weight e * spikeLev n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    spikeShare_mem_Icc (D n) (hlevNonneg n) (hunit n) (hatom n)
  obtain ⟨φ, hφ, g, t, dlim, σlim, hg, ht, hd, hdunit, hσlim, hσmem⟩ :=
    exists_convergent_subseq_of_weight_floor D e hunit hσ hw₀ hfloor
  have hfloorφ : ∀ n i, i ≠ e → w₀ ≤ (D (φ n)).weight i := fun n i hie =>
    hfloor (φ n) i hie
  have hlightφ : Tendsto (fun n => (D (φ n)).weight e) atTop (𝓝 0) :=
    hlight.comp hφ.tendsto_atTop
  obtain ⟨hsumAll, hfloorLim, hte⟩ :=
    limit_weights_of_tendsto (fun n => D (φ n)) e ht hfloorφ hlightφ
  have hsumBase : ∑ j : Fin 5, t (e.succAbove j) = 1 := by
    have hsplit := Fin.sum_univ_succAbove t e
    rw [hsumAll, hte, zero_add] at hsplit
    exact hsplit.symm
  have hpars : ∑ j : Fin 5, t (e.succAbove j) • atomMatrix (g (e.succAbove j))
      = 1 - σlim • atomMatrix dlim := by
    rw [← sum_erase_eq_sum_succAbove (fun i => t i • atomMatrix (g i)) e]
    exact defectParseval_of_tendsto (fun n => D (φ n)) e (fun n => hlevNonneg (φ n))
      (fun n => hatom (φ n)) hg ht hd hσlim
  refine ⟨φ, g, t, dlim, σlim, hφ, hg, ht, hd, hdunit, ?_, hσmem,
    fun j => hfloorLim _ (Fin.succAbove_ne e j), hsumBase, hpars, ?_⟩
  · simpa [Function.comp_def] using hσlim
  intro frame haxis hpos hsum hparsFrame
  refine isTie_of_perpRefusals (fun j => g (e.succAbove j)) frame _ (fun _ => rfl) ?_
  intro j k hjk
  have hlevφ : Tendsto (spikeLev ∘ φ) atTop atTop := hlev.comp hφ.tendsto_atTop
  obtain ⟨x, hxunit, hxperp, hxform⟩ := exists_perp_refusal_of_spike_isTie_seq
    (fun n => D (φ n)) (e := e) hlevφ hd (fun n => hunit (φ n))
    (fun n => hatom (φ n)) (fun n => htie (φ n)) hg
    (Fin.succAbove_right_injective.ne hjk) (Fin.succAbove_ne e j) (Fin.succAbove_ne e k)
  refine ⟨x, ?_, ?_, hxform⟩
  · intro hzero
    rw [hzero, zero_dotProduct] at hxunit
    exact zero_ne_one hxunit
  · rw [haxis]
    exact hxperp

end Gtz
