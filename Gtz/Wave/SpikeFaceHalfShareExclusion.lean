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

end Gtz
