/-
# The uniform split tie of type C: the uniform-weight floor `1/6` is attained

At uniform weight `1/6` the chart objective of a `WeightedDesign 6 3` has the exact
minimum `1/6`, and that minimum is attained at four types of "split tie", classified
by the atom shares. Before this module the tree carried no design of any of the four
types, so the constant `1/6` had no witness of attainment, and every tie fixture of
the tree sat at leverage `3` or at a non-uniform weight.

This module lands the simplest of the four, type C, over the field `Q(sqrt 5)`.

## The design

`splitTieCAtom` carries three heavy atoms at leverage `13/3` and three light atoms at
leverage `5/3`, at the uniform weight `1/6`. The three light atoms are the SAME line:
atom `3` and atom `5` are equal, and atom `1` is their negative. The shares
`weight * leverage` are `13/18` three times and `5/18` three times, which is the share
pattern that names the type.

The Gram is exactly the rank three projector of the record, whose entries are
`sign * sqrt n / 3` with `n` in `{169, 25, 5}`, that is `13/3`, `5/3` and `sqrt 5 / 3`.

## What the design proves

`splitTieCDesign_dominates` gives the triple `{0, 1, 2}`, and its excess is the sum of
two squares. So the design is NOT a counterexample to `GtzWeighted 6 3`.

`splitTieCDesign_not_posDef` gives the other half, and it is the point of the module.
NO triple of the design has a positive definite excess. The domination at `{0, 1, 2}`
is exact, and every one of the twenty triples fails the strict test. So the constant
`1` in `Dominates` admits no improvement, and the uniform-weight floor `1/6` is sharp.

## The twenty triples, and the two mechanisms

Ten triples are TIGHT, at `123 125 134 135 136 145 156 235 345 356` in the one-based
naming of the record, which is `012 014 023 024 025 034 045 124 234 245` here. Each
has a null direction of its excess, so it dominates and it does not dominate strictly.

Ten triples are SINGULAR. Each holds two of the three light atoms, which are parallel,
so the three atoms of the triple span a plane. A vector normal to that plane makes the
excess `-1`.

Seven probe vectors cover all twenty triples. Each probe is exact in `Q(sqrt 3)`.

## A caution that the tree already records

`Gtz/Ties/NonUniformLeverageTie.lean` records that a test which reads only the
determinant is unsound. This design shows the same trap. The triple `{1, 3, 5}` holds
the three light atoms, its excess is `diagonal (-1, -1, 4)`, and the determinant is
`+4`, which is positive. That triple is not positive definite all the same. So
nineteen of the twenty triples fail by a nonpositive determinant and the twentieth
does not, and this module uses a probe vector at every triple instead.

## The spike budget boundary

At a heavy pivot of share `13/18` at weight `1/6` the deflation data are
`K_pp = 5/9`, spike trace `e = 1/12` and off-pivot mass `W' = 5/6`, so `2 e + W' = 1`
EXACTLY. The landed `Gtz.exists_deflated_pair_of_pivot_budget` asks for
`2 e + W' < 1`, so this design sits exactly on the boundary of that theorem and the
constant `2` there admits no increase. `splitTieCDesign_spikeBudget_boundary` records
the arithmetic, in the landed theorem's own division-free form: the hypothesis holds
with EQUALITY, so it fails by exactly zero.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Core.Sanity
import Gtz.Reduction.RayleighCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix

/-! ## The two square roots -/

/-- The square of `sqrt 3`. -/
theorem splitTieC_root_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The square of `sqrt 15`. -/
theorem splitTieC_root_fifteen_sq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)

/-! ## The atoms -/

/-- The six atoms of the type C uniform split tie. Atoms `0`, `2` and `4` are heavy at
leverage `13/3`. Atoms `1`, `3` and `5` are light at leverage `5/3` and lie on one
line, with `atom 3 = atom 5 = - atom 1`. -/
noncomputable def splitTieCAtom : Fin 6 → Fin 3 → ℝ :=
  ![![2, 0, Real.sqrt 3 / 3],
    ![0, 0, -(Real.sqrt 15 / 3)],
    ![1, Real.sqrt 3, -(Real.sqrt 3 / 3)],
    ![0, 0, Real.sqrt 15 / 3],
    ![-1, Real.sqrt 3, Real.sqrt 3 / 3],
    ![0, 0, Real.sqrt 15 / 3]]

/-- **The leverage table**: `13/3` at the heavy atoms and `5/3` at the light ones. -/
theorem splitTieCAtom_leverage (index : Fin 6) :
    leverageOf (splitTieCAtom index) = if index = 0 ∨ index = 2 ∨ index = 4 then 13 / 3 else 5 / 3 := by
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  fin_cases index <;>
    simp [splitTieCAtom, leverageOf, Fin.sum_univ_three] <;> nlinarith [h3, h15]

/-- The three light atoms lie on one line: atom `3` equals atom `5`. -/
theorem splitTieCAtom_three_eq_five : splitTieCAtom 3 = splitTieCAtom 5 := rfl

/-! ## The design -/

/-- **The type C uniform split tie** as a weighted `(6,3)` design at the uniform
weight `1/6`. Parseval is exact: the heavy atoms give `6` on each diagonal entry of
the first two coordinates, the light atoms give `5/3` each on the third, and every
cross term cancels between atom `2` and atom `4`. -/
noncomputable def splitTieCDesign : WeightedDesign 6 3 where
  atom := splitTieCAtom
  weight := fun _ => (1 : ℝ) / 6
  weight_pos := fun _ => by norm_num
  weight_sum_one := by rw [Fin.sum_univ_six]; norm_num
  isParseval := by
    have h3 := splitTieC_root_three_sq
    have h15 := splitTieC_root_fifteen_sq
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul]
    fin_cases rowIndex <;> fin_cases colIndex <;>
      simp [splitTieCAtom] <;> nlinarith [h3, h15]

@[simp] theorem splitTieCDesign_atom : splitTieCDesign.atom = splitTieCAtom := rfl

@[simp] theorem splitTieCDesign_weight (index : Fin 6) :
    splitTieCDesign.weight index = 1 / 6 := rfl

/-- **The share table**: `weight * leverage` is `13/18` at the heavy atoms and `5/18`
at the light ones. This is the share pattern that names type C. -/
theorem splitTieCDesign_share (index : Fin 6) :
    splitTieCDesign.weight index * leverageOf (splitTieCDesign.atom index)
      = if index = 0 ∨ index = 2 ∨ index = 4 then 13 / 18 else 5 / 18 := by
  rw [splitTieCDesign_weight, splitTieCDesign_atom, splitTieCAtom_leverage]
  split <;> norm_num

/-! ## The gap form at a triple -/

/-- The excess quadratic form of a triple, written out on the three atoms. -/
theorem splitTieC_gap_triple (first second third : Fin 6) (hfs : first ≠ second)
    (hft : first ≠ third) (hst : second ≠ third) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ ((subsetSum splitTieCDesign {first, second, third} - 1) *ᵥ probe)
      = (splitTieCAtom first ⬝ᵥ probe) ^ 2 + (splitTieCAtom second ⬝ᵥ probe) ^ 2
        + (splitTieCAtom third ⬝ᵥ probe) ^ 2 - probe ⬝ᵥ probe := by
  rw [dominationGap_form, Finset.sum_insert (by simp [hfs, hft]),
    Finset.sum_insert (by simp [hst]), Finset.sum_singleton]
  simp only [splitTieCDesign_atom]
  ring

/-! ## Domination at the triple `{0, 1, 2}` -/

/-- **The excess of `{0, 1, 2}` is a sum of two squares.** The first square is the
heavy combination and the second is the light one, and their coefficients are exact
rationals once `sqrt 3` is squared. -/
theorem splitTieCDesign_excess_form (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ ((subsetSum splitTieCDesign {0, 1, 2} - 1) *ᵥ probe)
      = (2 * probe 0 + Real.sqrt 3 / 2 * probe 1 + Real.sqrt 3 / 6 * probe 2) ^ 2
        + 5 / 4 * (probe 1 - probe 2) ^ 2 := by
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 0 1 2 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  linear_combination (3 / 4 * probe 1 ^ 2 + 7 / 36 * probe 2 ^ 2
    - 5 / 6 * probe 1 * probe 2) * h3 + 1 / 9 * probe 2 ^ 2 * h15

/-- **The design dominates at `{0, 1, 2}`**, so it is not a counterexample to
`GtzWeighted 6 3`. -/
theorem splitTieCDesign_dominates : Dominates splitTieCDesign {0, 1, 2} := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun probe => ?_⟩
  · exact ((Matrix.posSemidef_sum ({0, 1, 2} : Finset (Fin 6)) fun c _ =>
      posSemidef_atomMatrix (splitTieCDesign.atom c)).1).sub Matrix.isHermitian_one
  · rw [star_trivial, splitTieCDesign_excess_form]
    positivity

/-! ## No triple dominates strictly -/

/-- A probe vector of nonpositive excess refutes strict domination. -/
theorem not_posDef_of_gap_nonpos {m dim : ℕ} (D : WeightedDesign m dim)
    (selected : Finset (Fin m)) (probe : Fin dim → ℝ) (hne : probe ≠ 0)
    (hval : probe ⬝ᵥ ((subsetSum D selected - 1) *ᵥ probe) ≤ 0) :
    ¬ (subsetSum D selected - 1).PosDef := by
  intro hposDef
  have hstep := (Matrix.posDef_iff_dotProduct_mulVec.mp hposDef).2 hne
  rw [star_trivial] at hstep
  linarith

/-- The twenty three-element subsets of `Fin 6`. -/
theorem splitTieC_triple_cases (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    selected = {0, 1, 2} ∨ selected = {0, 1, 3} ∨ selected = {0, 1, 4} ∨
    selected = {0, 1, 5} ∨ selected = {0, 2, 3} ∨ selected = {0, 2, 4} ∨
    selected = {0, 2, 5} ∨ selected = {0, 3, 4} ∨ selected = {0, 3, 5} ∨
    selected = {0, 4, 5} ∨ selected = {1, 2, 3} ∨ selected = {1, 2, 4} ∨
    selected = {1, 2, 5} ∨ selected = {1, 3, 4} ∨ selected = {1, 3, 5} ∨
    selected = {1, 4, 5} ∨ selected = {2, 3, 4} ∨ selected = {2, 3, 5} ∨
    selected = {2, 4, 5} ∨ selected = {3, 4, 5} := by
  revert hcard
  revert selected
  decide

/-- The probe `(-sqrt 3, 3, 3)` is nonzero. -/
theorem splitTieC_probeA_ne : (![-Real.sqrt 3, 3, 3] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero; have h1 := congrFun hzero 1; simp at h1

/-- The probe `(-sqrt 3, -3, 3)` is nonzero. -/
theorem splitTieC_probeB_ne : (![-Real.sqrt 3, -3, 3] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero; have h1 := congrFun hzero 1; simp at h1

/-- The probe `(0, 1, 0)` is nonzero. -/
theorem splitTieC_probeC_ne : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero; have h1 := congrFun hzero 1; simp at h1

/-- The probe `(0, 0, 1)` is nonzero. -/
theorem splitTieC_probeD_ne : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero; have h1 := congrFun hzero 2; simp at h1

/-- The probe `(2 sqrt 3, 0, 3)` is nonzero. -/
theorem splitTieC_probeE_ne : (![2 * Real.sqrt 3, 0, 3] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero; have h1 := congrFun hzero 2; simp at h1

/-- The probe `(13, -7 sqrt 3, -sqrt 3)` is nonzero. -/
theorem splitTieC_probeF_ne : (![13, -(7 * Real.sqrt 3), -Real.sqrt 3] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero; have h1 := congrFun hzero 0; simp at h1

/-- The probe `(13, 7 sqrt 3, -sqrt 3)` is nonzero. -/
theorem splitTieC_probeG_ne : (![13, 7 * Real.sqrt 3, -Real.sqrt 3] : Fin 3 → ℝ) ≠ 0 := by
  intro hzero; have h1 := congrFun hzero 0; simp at h1

section Triples

/-- The triple `{0, 1, 2}` does not dominate strictly. Its excess vanishes at the
probe `(-sqrt 3, 3, 3)`. -/
theorem splitTieCDesign_not_posDef_012 :
    ¬ (subsetSum splitTieCDesign {0, 1, 2} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeA_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 0 1 2 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{0, 1, 3}` does not dominate strictly. It holds two light atoms, and
its excess is `-1` at the probe `(0, 1, 0)`. -/
theorem splitTieCDesign_not_posDef_013 :
    ¬ (subsetSum splitTieCDesign {0, 1, 3} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeC_ne ?_
  rw [splitTieC_gap_triple 0 1 3 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 1, 4}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_014 :
    ¬ (subsetSum splitTieCDesign {0, 1, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeB_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 0 1 4 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{0, 1, 5}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_015 :
    ¬ (subsetSum splitTieCDesign {0, 1, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeC_ne ?_
  rw [splitTieC_gap_triple 0 1 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 2, 3}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_023 :
    ¬ (subsetSum splitTieCDesign {0, 2, 3} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeA_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 0 2 3 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{0, 2, 4}` of the three heavy atoms does not dominate strictly. Its
excess vanishes at the probe `(0, 0, 1)`, the common light direction. -/
theorem splitTieCDesign_not_posDef_024 :
    ¬ (subsetSum splitTieCDesign {0, 2, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeD_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 0 2 4 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{0, 2, 5}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_025 :
    ¬ (subsetSum splitTieCDesign {0, 2, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeA_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 0 2 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{0, 3, 4}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_034 :
    ¬ (subsetSum splitTieCDesign {0, 3, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeB_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 0 3 4 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{0, 3, 5}` does not dominate strictly. It holds two light atoms. -/
theorem splitTieCDesign_not_posDef_035 :
    ¬ (subsetSum splitTieCDesign {0, 3, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeC_ne ?_
  rw [splitTieC_gap_triple 0 3 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]

/-- The triple `{0, 4, 5}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_045 :
    ¬ (subsetSum splitTieCDesign {0, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeB_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 0 4 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{1, 2, 3}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_123 :
    ¬ (subsetSum splitTieCDesign {1, 2, 3} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeF_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 1 2 3 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{1, 2, 4}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_124 :
    ¬ (subsetSum splitTieCDesign {1, 2, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeE_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 1 2 4 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{1, 2, 5}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_125 :
    ¬ (subsetSum splitTieCDesign {1, 2, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeF_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 1 2 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{1, 3, 4}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_134 :
    ¬ (subsetSum splitTieCDesign {1, 3, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeG_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 1 3 4 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{1, 3, 5}` of the three light atoms does not dominate strictly. Its
excess is `diagonal (-1, -1, 4)`, whose determinant is the POSITIVE number `4`, so a
determinant test accepts this triple and is unsound. The probe `(0, 1, 0)` settles
it. -/
theorem splitTieCDesign_not_posDef_135 :
    ¬ (subsetSum splitTieCDesign {1, 3, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeC_ne ?_
  rw [splitTieC_gap_triple 1 3 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]

/-- The triple `{1, 4, 5}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_145 :
    ¬ (subsetSum splitTieCDesign {1, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeG_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 1 4 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{2, 3, 4}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_234 :
    ¬ (subsetSum splitTieCDesign {2, 3, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeE_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 2 3 4 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{2, 3, 5}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_235 :
    ¬ (subsetSum splitTieCDesign {2, 3, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeF_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 2 3 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{2, 4, 5}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_245 :
    ¬ (subsetSum splitTieCDesign {2, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeE_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 2 4 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

/-- The triple `{3, 4, 5}` does not dominate strictly. -/
theorem splitTieCDesign_not_posDef_345 :
    ¬ (subsetSum splitTieCDesign {3, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ _ splitTieC_probeG_ne ?_
  have h3 := splitTieC_root_three_sq
  have h15 := splitTieC_root_fifteen_sq
  rw [splitTieC_gap_triple 3 4 5 (by decide) (by decide) (by decide)]
  simp [splitTieCAtom, dotProduct, Fin.sum_univ_three]
  nlinarith [h3, h15]

end Triples

/-- **NO TRIPLE OF THE DESIGN DOMINATES STRICTLY.** All twenty triples fail the strict
test, so the constant `1` in `Dominates` admits no improvement at uniform weight. -/
theorem splitTieCDesign_not_posDef (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    ¬ (subsetSum splitTieCDesign selected - 1).PosDef := by
  rcases splitTieC_triple_cases selected hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact splitTieCDesign_not_posDef_012
  · exact splitTieCDesign_not_posDef_013
  · exact splitTieCDesign_not_posDef_014
  · exact splitTieCDesign_not_posDef_015
  · exact splitTieCDesign_not_posDef_023
  · exact splitTieCDesign_not_posDef_024
  · exact splitTieCDesign_not_posDef_025
  · exact splitTieCDesign_not_posDef_034
  · exact splitTieCDesign_not_posDef_035
  · exact splitTieCDesign_not_posDef_045
  · exact splitTieCDesign_not_posDef_123
  · exact splitTieCDesign_not_posDef_124
  · exact splitTieCDesign_not_posDef_125
  · exact splitTieCDesign_not_posDef_134
  · exact splitTieCDesign_not_posDef_135
  · exact splitTieCDesign_not_posDef_145
  · exact splitTieCDesign_not_posDef_234
  · exact splitTieCDesign_not_posDef_235
  · exact splitTieCDesign_not_posDef_245
  · exact splitTieCDesign_not_posDef_345

/-- **THE TYPE C UNIFORM SPLIT TIE IS AN EXACT TIE.** A triple dominates, and no
triple dominates strictly. So the uniform-weight design floor is attained, and the
domination constant is sharp. -/
theorem splitTieCDesign_isTie :
    (∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates splitTieCDesign selected)
      ∧ ∀ selected : Finset (Fin 6), selected.card = 3 →
          ¬ (subsetSum splitTieCDesign selected - 1).PosDef :=
  ⟨⟨{0, 1, 2}, by decide, splitTieCDesign_dominates⟩, splitTieCDesign_not_posDef⟩

/-! ## The spike budget boundary -/

/-- **The design sits exactly on the boundary of the landed spike budget.** At a heavy
pivot the share is `13/18` and the weight is `1/6`, so the shifted diagonal is
`K_pp = 13/18 - 1/6 = 5/9`, the spike trace is
`e = (1/6) * (1 - 13/18) / (5/9) = 1/12`, the off-pivot mass is `W' = 1 - 1/6 = 5/6`,
and `2 e + W' = 1` EXACTLY. The landed `Gtz.exists_deflated_pair_of_pivot_budget`
asks for `2 e + W' < 1`, so the constant `2` of that theorem admits no increase. -/
theorem splitTieCDesign_spikeBudget_boundary (index : Fin 6)
    (hheavy : index = 0 ∨ index = 2 ∨ index = 4) :
    (splitTieCDesign.weight index * leverageOf (splitTieCDesign.atom index) = 13 / 18)
      ∧ (splitTieCDesign.weight index * leverageOf (splitTieCDesign.atom index)
          - splitTieCDesign.weight index = 5 / 9)
      ∧ (1 - splitTieCDesign.weight index)
            * (splitTieCDesign.weight index
                * leverageOf (splitTieCDesign.atom index) - splitTieCDesign.weight index)
          + 2 * splitTieCDesign.weight index
              * (1 - splitTieCDesign.weight index
                  * leverageOf (splitTieCDesign.atom index))
        = splitTieCDesign.weight index
            * leverageOf (splitTieCDesign.atom index) - splitTieCDesign.weight index := by
  have hshare : splitTieCDesign.weight index
      * leverageOf (splitTieCDesign.atom index) = 13 / 18 := by
    rw [splitTieCDesign_share index]; simp [hheavy]
  rw [hshare, splitTieCDesign_weight]
  norm_num

end Gtz
