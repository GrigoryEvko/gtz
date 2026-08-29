/-
# The floored spike-face limit, including the merge face

Under the global strict pair family, every finite primitive tie supplies its
distinct determinant refusals before the limit is taken.  Compactness gives a
raw defect limit with a tie shadow.  Primitive raw limits fire the positive
five-atom boundary certificate.  Nonprimitive limits merge exactly to four
raw atoms; the determinant refusals survive as positive-weight barycenters,
and the four-jaw fires there.  Hence every floored limit has share above one
half.
-/
import Gtz.Wave.SpikeFaceDistinctRefusal
import Gtz.Wave.SelectionDefectMergeClosure
import Gtz.Wave.SpikeFaceMomentMargin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- **A FLOORED PRIMITIVE STRICT-PAIR TIE LIMIT HAS SHARE ABOVE ONE HALF.** -/
theorem exists_spikeFace_limit_share_gt_half_of_pairMinorPositive
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (hpair : PairMinorPositiveSixThree)
    (hlight : Tendsto (fun n => (D n).weight e) atTop (𝓝 0))
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hfloor : ∀ n i, i ≠ e → w₀ ≤ (D n).weight i) :
    ∃ (φ : ℕ → ℕ) (g : Fin 6 → Fin 3 → ℝ) (t : Fin 6 → ℝ)
      (frame : AxisFrame) (σlim : ℝ),
      StrictMono φ
      ∧ (∀ i, i ≠ e → Tendsto (fun n => (D (φ n)).atom i) atTop (𝓝 (g i)))
      ∧ (∀ i, Tendsto (fun n => (D (φ n)).weight i) atTop (𝓝 (t i)))
      ∧ Tendsto (d ∘ φ) atTop (𝓝 frame.axis)
      ∧ Tendsto (fun n => (D (φ n)).weight e * spikeLev (φ n))
          atTop (nhds σlim)
      ∧ σlim ∈ Set.Icc (0 : ℝ) 1
      ∧ (∀ j : Fin 5, w₀ ≤ t (e.succAbove j))
      ∧ (∑ j : Fin 5, t (e.succAbove j) = 1)
      ∧ (∑ j : Fin 5, t (e.succAbove j) • atomMatrix (g (e.succAbove j))
          = 1 - σlim • atomMatrix frame.axis)
      ∧ 1/2 < σlim := by
  obtain ⟨φ, g, t, dlim, σlim, hφ, hg, ht, hd, hdunit, hσlim, hσmem,
      hfloorLim, hsumBase, hpars, htieShadow⟩ :=
    exists_spikeFace_limit_shadow_isTie D e hlevNonneg hlev hunit hatom htie
      hlight hw₀ hfloor
  obtain ⟨frame, haxis⟩ := exists_axisFrame_of_unit hdunit
  have hpos : ∀ j : Fin 5, 0 < t (e.succAbove j) := fun j =>
    lt_of_lt_of_le hw₀ (hfloorLim j)
  have hparsFrame : ∑ j : Fin 5, t (e.succAbove j)
      • atomMatrix (g (e.succAbove j)) = 1 - σlim • atomMatrix frame.axis := by
    rw [haxis]
    exact hpars
  have hshadowTie := htieShadow frame haxis hpos hsumBase hparsFrame
  have hrefusal : DistinctTripleRefusal (fun j : Fin 5 => g (e.succAbove j)) :=
    distinctTripleRefusal_of_tendsto_primitive_ties
      D e φ hg htie hprimitive hpair
  refine ⟨φ, g, t, frame, σlim, hφ, hg, ht, ?_, hσlim, hσmem, hfloorLim,
    hsumBase, hparsFrame, ?_⟩
  · rw [haxis]
    exact hd
  · exact selectionDefect_share_gt_half_without_primitivity
      (fun j => g (e.succAbove j)) (fun j => t (e.succAbove j)) frame σlim
      hpos hsumBase hparsFrame hshadowTie hrefusal

end Gtz
