/-
# The floored spike-face limit meets the classified boundary interface

The compactness lane produces a limit object with a rank-two tie shadow.  The
certificate lane consumes a classified boundary and gives the strict moment
margin.  This module joins the two.

The join needs a frame whose axis is the limit spike direction.  The landed
orthonormal frame construction supplies one.  The limit weights, the limit
defect Parseval equation, and the tie shadow then match the interface of
`exists_selectionDefect_momentMargin` exactly.

Three hypotheses stay outside the join, and the statement names each one at
the limit object:

* primitivity of the limit base, which no theorem transports through a limit;
* the exclusion of a triple of parallel limit shadows, which separates the
  `(2,2,1)` class pattern from the `(3,1,1)` pattern;
* the distinct-label triple refusal of the limit base.

The conclusion is the strict moment margin of the limit object, and the
statement gives its spike share as the limit share.
-/
import Gtz.Wave.SpikeFaceLimitTie
import Gtz.Wave.DefectBoundaryVacuity
import Gtz.Wave.SelectionDefectPositiveBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Filter Topology

/-- A unit axis carries an orthonormal frame. -/
theorem exists_axisFrame_of_unit {axis : Fin 3 → ℝ} (hunit : axis ⬝ᵥ axis = 1) :
    ∃ frame : AxisFrame, frame.axis = axis := by
  obtain ⟨pOne, pTwo, hOneOne, hTwoTwo, hOneTwo, hOneAxis, hTwoAxis⟩ :=
    exists_orthonormal_planarFrame hunit
  exact ⟨⟨pOne, pTwo, axis, hOneOne, hTwoTwo, hunit, hOneTwo, hOneAxis,
    hTwoAxis⟩, rfl⟩

/-- **THE FLOORED SPIKE FACE FIRES THE STRICT MOMENT MARGIN.**

Along a sequence of `(6,3)` ties whose atom `e` is a spike with leverage
tending to infinity and weight tending to zero, and whose base weights stay
above a floor, the limit base carries the strict moment margin of the
classified boundary.  The three residual hypotheses are stated at the limit
base itself. -/
theorem exists_spikeFace_limit_momentMargin
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hlight : Tendsto (fun n => (D n).weight e) atTop (𝓝 0))
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hfloor : ∀ n i, i ≠ e → w₀ ≤ (D n).weight i) :
    ∃ (φ : ℕ → ℕ) (g : Fin 6 → Fin 3 → ℝ) (t : Fin 6 → ℝ) (frame : AxisFrame)
      (σlim : ℝ),
      StrictMono φ
      ∧ (∀ i, i ≠ e → Tendsto (fun n => (D (φ n)).atom i) atTop (𝓝 (g i)))
      ∧ (∀ i, Tendsto (fun n => (D (φ n)).weight i) atTop (𝓝 (t i)))
      ∧ Tendsto (d ∘ φ) atTop (𝓝 frame.axis)
      ∧ σlim ∈ Set.Icc (0 : ℝ) 1
      ∧ ((∀ (keptLabel dropLabel : Fin 5) (ratio : ℝ),
            keptLabel ≠ dropLabel →
            g (e.succAbove dropLabel) ≠ ratio • g (e.succAbove keptLabel)) →
          (∀ pivot first second : Fin 5,
            pivot ≠ first → pivot ≠ second → first ≠ second →
            ∀ firstSign secondSign : ℝ,
              selectionRawShadow (fun j => g (e.succAbove j)) frame first
                  = firstSign
                    • selectionRawShadow (fun j => g (e.succAbove j)) frame pivot →
              selectionRawShadow (fun j => g (e.succAbove j)) frame second
                  = secondSign
                    • selectionRawShadow (fun j => g (e.succAbove j)) frame pivot →
              False) →
          DistinctTripleRefusal (fun j => g (e.succAbove j)) →
        ∃ relabel : Equiv.Perm (Fin 5),
          ∃ a b gg betaMemberSign gammaMemberSign betaClassSign gammaClassSign k : ℝ,
            0 < a ∧ 0 < b ∧ 0 < gg
              ∧ k^2/2 < σlim-1/2) := by
  obtain ⟨φ, g, t, dlim, σlim, hφ, hg, ht, hd, hdunit, _hσlim, hσmem, hfloorLim,
      hsumBase, hpars, htieShadow⟩ :=
    exists_spikeFace_limit_shadow_isTie D e hlevNonneg hlev hunit hatom htie
      hlight hw₀ hfloor
  obtain ⟨frame, haxis⟩ := exists_axisFrame_of_unit hdunit
  refine ⟨φ, g, t, frame, σlim, hφ, hg, ht, by rw [haxis]; exact hd, hσmem, ?_⟩
  intro hprimitive hnoParallelShadowTriple hrefusal
  have hpos : ∀ j : Fin 5, 0 < t (e.succAbove j) := fun j =>
    lt_of_lt_of_le hw₀ (hfloorLim j)
  have hparsFrame : ∑ j : Fin 5, t (e.succAbove j)
      • atomMatrix (g (e.succAbove j)) = 1 - σlim • atomMatrix frame.axis := by
    rw [haxis]
    exact hpars
  have hshadowTie := htieShadow frame haxis hpos hsumBase hparsFrame
  have hclassCap := tieClass_card_le_two_of_no_parallel_triple
    (selectionDefectShadowDesign (fun j => g (e.succAbove j))
      (fun j => t (e.succAbove j)) frame σlim hpos hsumBase hparsFrame)
    hshadowTie hnoParallelShadowTriple
  obtain ⟨relabel, a, b, gg, betaMemberSign, gammaMemberSign, betaClassSign,
      gammaClassSign, k, ha, hb, hgg, -, -, -, -, -, -, -, hmargin, -⟩ :=
    exists_selectionDefect_momentMargin (fun j => g (e.succAbove j))
      (fun j => t (e.succAbove j)) frame σlim hpos hsumBase hparsFrame
      hprimitive hshadowTie hclassCap hrefusal
  exact ⟨relabel, a, b, gg, betaMemberSign, gammaMemberSign, betaClassSign,
    gammaClassSign, k, ha, hb, hgg, hmargin⟩

/-- **THE SHARE OF A FLOORED SPIKE-FACE LIMIT IS ABOVE ONE HALF.**  The margin
of the classified boundary forces it, with no chart data in the statement. -/
theorem spikeFace_limit_share_gt_half
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6)
    {spikeLev : ℕ → ℝ} (hlevNonneg : ∀ n, 0 ≤ spikeLev n)
    (hlev : Tendsto spikeLev atTop atTop)
    {d : ℕ → Fin 3 → ℝ} (hunit : ∀ n, d n ⬝ᵥ d n = 1)
    (hatom : ∀ n, (D n).atom e = Real.sqrt (spikeLev n) • d n)
    (htie : ∀ n, IsTie (D n))
    (hlight : Tendsto (fun n => (D n).weight e) atTop (𝓝 0))
    {w₀ : ℝ} (hw₀ : 0 < w₀) (hfloor : ∀ n i, i ≠ e → w₀ ≤ (D n).weight i) :
    ∃ (φ : ℕ → ℕ) (g : Fin 6 → Fin 3 → ℝ) (frame : AxisFrame) (σlim : ℝ),
      StrictMono φ
      ∧ (∀ i, i ≠ e → Tendsto (fun n => (D (φ n)).atom i) atTop (𝓝 (g i)))
      ∧ ((∀ (keptLabel dropLabel : Fin 5) (ratio : ℝ),
            keptLabel ≠ dropLabel →
            g (e.succAbove dropLabel) ≠ ratio • g (e.succAbove keptLabel)) →
          (∀ pivot first second : Fin 5,
            pivot ≠ first → pivot ≠ second → first ≠ second →
            ∀ firstSign secondSign : ℝ,
              selectionRawShadow (fun j => g (e.succAbove j)) frame first
                  = firstSign
                    • selectionRawShadow (fun j => g (e.succAbove j)) frame pivot →
              selectionRawShadow (fun j => g (e.succAbove j)) frame second
                  = secondSign
                    • selectionRawShadow (fun j => g (e.succAbove j)) frame pivot →
              False) →
          DistinctTripleRefusal (fun j => g (e.succAbove j)) →
        1/2 < σlim) := by
  obtain ⟨φ, g, t, frame, σlim, hφ, hg, -, -, -, hmargin⟩ :=
    exists_spikeFace_limit_momentMargin D e hlevNonneg hlev hunit hatom htie
      hlight hw₀ hfloor
  refine ⟨φ, g, frame, σlim, hφ, hg, ?_⟩
  intro hprimitive hnoParallelShadowTriple hrefusal
  obtain ⟨-, -, -, -, -, -, -, -, k, -, -, -, hk⟩ :=
    hmargin hprimitive hnoParallelShadowTriple hrefusal
  nlinarith [sq_nonneg k]

end Gtz
