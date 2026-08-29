/-
# Distinct triple refusals survive a primitive strict-pair tie limit

The repaired positive-boundary capstones consume only pairwise-distinct raw
triple refusals.  At every primitive `(6,3)` tie under the strict pair family,
the landed tie sign law supplies precisely those inequalities.  Since
`tripleGapDet` is a continuous polynomial of its three atoms, the inequalities
survive every convergent spike-face subsequence.
-/
import Gtz.Wave.SpikeFaceTripleRefusal
import Gtz.Wave.DefectBoundaryVacuity
import Gtz.Wave.PairMinorTarget
import Gtz.Wave.TieSignLaw
import Gtz.Wave.TwentyVolumeMarginals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Filter Topology

/-- The triple gap determinant is continuous in its three vector arguments. -/
theorem continuous_tripleGapDet : Continuous
    (fun data : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      tripleGapDet data.1 data.2.1 data.2.2) := by
  have hmatrix : Continuous
      (fun data : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        tripleGram data.1 data.2.1 data.2.2 - 1) :=
    continuous_tripleGram.sub continuous_const
  have hdet := hmatrix.matrix_det
  convert hdet using 1
  funext data
  exact tripleGapDet_eq_det_tripleGram_sub_one _ _ _

/-- Converging atoms carry their triple gap determinants to the limit. -/
theorem tendsto_tripleGapDet
    {first second third : ℕ → Fin 3 → ℝ}
    {firstLim secondLim thirdLim : Fin 3 → ℝ}
    (hfirst : Tendsto first atTop (𝓝 firstLim))
    (hsecond : Tendsto second atTop (𝓝 secondLim))
    (hthird : Tendsto third atTop (𝓝 thirdLim)) :
    Tendsto (fun n => tripleGapDet (first n) (second n) (third n)) atTop
      (𝓝 (tripleGapDet firstLim secondLim thirdLim)) := by
  have hgram : Tendsto
      (fun n => tripleGram (first n) (second n) (third n) - 1) atTop
      (𝓝 (tripleGram firstLim secondLim thirdLim - 1)) :=
    ((continuous_tripleGram.tendsto (firstLim, secondLim, thirdLim)).comp
      (hfirst.prodMk_nhds (hsecond.prodMk_nhds hthird))).sub_const 1
  have hdetContinuous : Continuous
      (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.det) := continuous_id.matrix_det
  have hdet := (hdetContinuous.tendsto
    (tripleGram firstLim secondLim thirdLim - 1)).comp hgram
  convert hdet using 1
  · funext n
    exact tripleGapDet_eq_det_tripleGram_sub_one _ _ _
  · rw [tripleGapDet_eq_det_tripleGram_sub_one]

/-- **THE DISTINCT TIE SIGN LAW IS CLOSED UNDER A CONVERGENT SUBSEQUENCE.** -/
theorem distinctTripleRefusal_of_tendsto_primitive_ties
    (D : ℕ → WeightedDesign 6 3) (e : Fin 6) (φ : ℕ → ℕ)
    {g : Fin 6 → Fin 3 → ℝ}
    (hg : ∀ i, i ≠ e → Tendsto (fun n => (D (φ n)).atom i) atTop (𝓝 (g i)))
    (htie : ∀ n, IsTie (D n))
    (hprimitive : ∀ n, IsPrimitiveDesign (D n))
    (hpair : PairMinorPositiveSixThree) :
    DistinctTripleRefusal (fun j : Fin 5 => g (e.succAbove j)) := by
  intro first second third hfirstSecond hfirstThird hsecondThird
  have hab : e.succAbove first ≠ e.succAbove second :=
    Fin.succAbove_right_injective.ne hfirstSecond
  have hac : e.succAbove first ≠ e.succAbove third :=
    Fin.succAbove_right_injective.ne hfirstThird
  have hbc : e.succAbove second ≠ e.succAbove third :=
    Fin.succAbove_right_injective.ne hsecondThird
  have hlimit := tendsto_tripleGapDet
    (hg (e.succAbove first) (Fin.succAbove_ne e first))
    (hg (e.succAbove second) (Fin.succAbove_ne e second))
    (hg (e.succAbove third) (Fin.succAbove_ne e third))
  have hnonpos : ∀ n,
      tripleGapDet ((D (φ n)).atom (e.succAbove first))
        ((D (φ n)).atom (e.succAbove second))
        ((D (φ n)).atom (e.succAbove third)) ≤ 0 := by
    intro n
    have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
      (D (φ n)) (hprimitive (φ n)) (htie (φ n))
    exact tripleGapDet_nonpos_of_pairGapMinor_pos (D (φ n))
      (htie (φ n)).2 hab hac hbc
      (hpair (D (φ n)) (htie (φ n)) (hprimitive (φ n))
        (e.succAbove first) (e.succAbove second) hab)
      (hheavy (e.succAbove first)) (hheavy (e.succAbove second))
  exact le_of_tendsto_of_tendsto' hlimit tendsto_const_nhds hnonpos

end Gtz
