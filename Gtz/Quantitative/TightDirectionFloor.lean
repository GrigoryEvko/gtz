/-
# The tight-direction floor at every atom

The shipped `Gtz.exists_mem_activeSubset_of_isChartStationaryData` reads the
constant-diagonal clause `assembly_diagonal` as a NONVANISHING statement: every
atom lies in some active subset.  The same clause carries a NUMBER, and this file
extracts it.

`Gtz.exists_mem_activeSet_inv_size_le_sq_tightDir` says that at every atom some
active tight direction has squared coordinate at least `1/size`.  The step is one
line of averaging: the multipliers are nonnegative and sum to one, so the constant
diagonal `1/size` is a convex combination of the squared coordinates, and a convex
combination never exceeds its largest term.

## Why this is an exclusion and the weight floor is not

`Gtz.weight_ge_neg_value_of_isChartStationaryData` discloses in its own docstring
that it is a structural identity, implied unconditionally by `0 <= value`.  The
bound here has no such degeneracy.  Its right side is a coordinate of a UNIT
vector, and its left side is a fixed positive rational.  As a result
`Gtz.not_isChartStationaryData_of_forall_sq_tightDir_lt_inv_size` is a genuine
refusal: a datum whose active tight directions are all thin at one atom is not
stationary, whatever its value is.

## What the bound measures

At `(6,3)` the threshold is `1/6`.  A measurement of the two-atom escape family
at 300 bits gives the two ends of the bound:

  * At the boundary limit of that family — the rigid `(4,3)` tie with two atoms of
    weight zero — all twenty triples attain the objective.  There
    `min_c max_i (tightDir i c)^2` is `1/3`, so the bound holds with a factor of
    two in hand, and the multiplier system is feasible with `Xi_cc = 1/6` at every
    atom.  Twelve of the thirteen clauses hold, and the one that fails is
    `weight_pos`.
  * At every interior point of that family the twenty-fold degeneracy breaks and
    one triple attains the objective alone.  There `min_c max_i (tightDir i c)^2`
    is `0`, because the three atoms outside that triple carry no active mass, and
    the bound refuses the point.

So the bound separates the corner boundary from the interior of the escape, which
is what a first-order exclusion is supposed to do.

WHAT THIS DOES NOT DO.  It supplies no lower bound on `|value|`, it does not move
`Gtz.GtzWeighted 6 3`, and it does not exclude the corner boundary, where it holds
with equality.
-/
import Mathlib
import Gtz.Quantitative.ChartStationary

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {size : ℕ} {activeIndex : Type*}
variable {rank : ℕ} {projection : Matrix (Fin size) (Fin size) ℝ} {weight : Fin size → ℝ}
  {value : ℝ} {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin size)}
  {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → (Fin size → ℝ)}

/-- **THE TIGHT-DIRECTION FLOOR.**  At every atom some active tight direction has
squared coordinate at least `1/size`.

The constant diagonal `Xi_cc = 1/size` is the convex combination
`sum_i lambda_i (u_i)_c ^ 2` of the squared coordinates, because the multipliers
are nonnegative and sum to one.  A convex combination is at most its largest
term. -/
theorem exists_mem_activeSet_inv_size_le_sq_tightDir
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) (atomIndex : Fin size) :
    ∃ activeLabel ∈ activeSet, ((size : ℝ))⁻¹ ≤ tightDir activeLabel atomIndex ^ 2 := by
  classical
  obtain ⟨best, hbest, hmax⟩ :=
    Finset.exists_max_image activeSet (fun activeLabel => tightDir activeLabel atomIndex ^ 2)
      (activeSet_nonempty_of_isChartStationaryData hdata)
  refine ⟨best, hbest, ?_⟩
  have hdiagonal := hdata.assembly_diagonal atomIndex
  rw [chartMultiplierAssembly_diagonal] at hdiagonal
  have hle : ∑ activeLabel ∈ activeSet,
        activeWeight activeLabel * tightDir activeLabel atomIndex ^ 2
      ≤ ∑ activeLabel ∈ activeSet,
        activeWeight activeLabel * tightDir best atomIndex ^ 2 :=
    Finset.sum_le_sum fun activeLabel hmem =>
      mul_le_mul_of_nonneg_left (hmax activeLabel hmem)
        (hdata.activeWeight_nonneg activeLabel hmem)
  rw [← Finset.sum_mul, hdata.activeWeight_sum_one, one_mul, hdiagonal] at hle
  exact hle

/-- **THE REFUSAL.**  A datum whose active tight directions are all thin at one
atom is not stationary.  No hypothesis on `value` enters, so this is an exclusion
and not a structural identity. -/
theorem not_isChartStationaryData_of_forall_sq_tightDir_lt_inv_size (atomIndex : Fin size)
    (hthin : ∀ activeLabel ∈ activeSet,
      tightDir activeLabel atomIndex ^ 2 < ((size : ℝ))⁻¹) :
    ¬ IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir := by
  intro hdata
  obtain ⟨best, hbest, hfloor⟩ := exists_mem_activeSet_inv_size_le_sq_tightDir hdata atomIndex
  exact absurd hfloor (not_le.mpr (hthin best hbest))

/-- **THE SHARPENED COVERAGE.**  The shipped
`Gtz.exists_mem_activeSubset_of_isChartStationaryData` puts every atom in some
active subset.  The same active label carries the numerical floor. -/
theorem exists_mem_activeSubset_inv_size_le_sq_tightDir
    (hdata : IsChartStationaryData rank projection weight value activeSet activeSubset
      activeWeight tightDir) (atomIndex : Fin size) :
    ∃ activeLabel ∈ activeSet, atomIndex ∈ activeSubset activeLabel
      ∧ ((size : ℝ))⁻¹ ≤ tightDir activeLabel atomIndex ^ 2 := by
  obtain ⟨best, hbest, hfloor⟩ := exists_mem_activeSet_inv_size_le_sq_tightDir hdata atomIndex
  refine ⟨best, hbest, ?_, hfloor⟩
  by_contra hnotMem
  rw [hdata.tightDir_support best hbest atomIndex hnotMem] at hfloor
  have hpositive : (0 : ℝ) < ((size : ℝ))⁻¹ :=
    inv_pos.mpr (size_cast_pos_of_isChartStationaryData hdata)
  rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hfloor
  linarith

/-- **THE FLOOR AT `(6,3)`, with the threshold evaluated.**  The number the
measurement tracks is `1/6`. -/
theorem exists_mem_activeSet_inv_six_le_sq_tightDir_six_three
    {projectionSix : Matrix (Fin 6) (Fin 6) ℝ} {weightSix : Fin 6 → ℝ} {valueSix : ℝ}
    {activeSetSix : Finset activeIndex} {activeSubsetSix : activeIndex → Finset (Fin 6)}
    {activeWeightSix : activeIndex → ℝ} {tightDirSix : activeIndex → (Fin 6 → ℝ)}
    (hdata : IsChartStationaryData 3 projectionSix weightSix valueSix activeSetSix
      activeSubsetSix activeWeightSix tightDirSix) (atomIndex : Fin 6) :
    ∃ activeLabel ∈ activeSetSix, (1 : ℝ) / 6 ≤ tightDirSix activeLabel atomIndex ^ 2 := by
  have hbound := exists_mem_activeSet_inv_size_le_sq_tightDir hdata atomIndex
  norm_num at hbound
  exact hbound

end Gtz
