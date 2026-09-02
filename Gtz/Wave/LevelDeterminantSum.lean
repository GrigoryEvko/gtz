/-
# The level determinant sign law and the sum of the twenty level determinants

At a crux the chart objective is the value, so no level block is positive
definite. On a triple whose pair block is positive definite, the block is
positive definite exactly when its determinant is positive
(`Gtz.posDef_levelBlock_of_levelTripleMinor_pos`). So the argmax condition
of a crux reads, triple by triple: EVERY level triple minor with a positive
pair minor is nonpositive (`SixThreeCrux.levelTripleMinor_nonpos`). This is
the first kernel consumer of the argmax condition, and it is the law that
the kernel witness `Gtz/Wave/DatumWitnessSqrtTwo.lean` fails at four triples.

The twenty level determinants have a closed sum. Write `q_c = P_cc - t_c - v`
for the level diagonal and `s_c = P_cc` for the share. The level triple minor
is symmetric in its three indices. Its sum over ALL ordered triples, repeated
indices included, is

    (sum q)^3 + 6 - 9 sum q,

because `sum_{a,b,c} P_ab P_ac P_bc = tr P^3 = 3` and `sum_{b,c} P_bc^2 = 3`.
The sum over the ordered triples with a repeated index decomposes as three
copies of the repeated sum `R = sum_{a,c} f(a,a,c)` minus two copies of the
diagonal cube `D = sum_a f(a,a,a)`, so

    sum over ordered distinct triples = (sum q)^3 + 6 - 9 sum q - 3 R + 2 D,

with the closed forms

    R = (sum q^2)(sum q) + 2 sum s^2 - 2 sum q s - (sum s^2)(sum q),
    D = sum (q^3 + 2 s^3 - 3 q s^2).

The ordered distinct sum is six times the sum of the twenty determinants. At a
crux with every pair minor positive, every term of the distinct sum is
nonpositive, so the closed cubic in `q`, `s` and `v` is nonpositive
(`SixThreeCrux.level_cubic_bound`). At the kernel witness the distinct sum
is `-3 sqrt2 / 4`, six times `-sqrt2 / 8`.

The identity was checked at 256 bits on two hundred random chart points
(`scratchpad/fakecrux/cubic_check.jl`, residual below `1e-74`). At the uniform
fake crux (shares `1/2`, weights `1/6`) the cubic is `1 - 12 d + 30 d^2 - 20 d^3`
with `d = 1/6 + v`, which is negative at every level above `-37/1000`, so the
closed cubic does not move the corner floor. Its value is the per-triple sign
law that it aggregates.
-/
import Gtz.Wave.PairAveragingLaw

namespace Gtz

open Matrix

/-! ### Symmetry of the level triple minor -/

/-- The level triple minor does not change when the first two indices swap. -/
theorem levelTripleMinor_swap_left (point : ChartPoint 6 3) (value : ℝ)
    (left right outside : Fin 6) :
    levelTripleMinor point value left right outside
      = levelTripleMinor point value right left outside := by
  simp only [levelTripleMinor]
  rw [chart_apply_comm point left right]
  ring

/-- The level triple minor does not change when the last two indices swap. -/
theorem levelTripleMinor_swap_right (point : ChartPoint 6 3) (value : ℝ)
    (left right outside : Fin 6) :
    levelTripleMinor point value left right outside
      = levelTripleMinor point value left outside right := by
  simp only [levelTripleMinor]
  rw [chart_apply_comm point right outside]
  ring

/-- The squared entries of a row of the chart sum to its diagonal entry. -/
theorem sum_chart_sq (point : ChartPoint 6 3) (left : Fin 6) :
    ∑ index : Fin 6, point.chart left index ^ 2 = point.chart left left := by
  have h := sum_chart_mul_chart point left left
  simpa only [sq] using h

/-! ### The three sums -/

/-- The level triple minor summed over all ordered triples, repeated indices included. -/
noncomputable def levelTripleSum (point : ChartPoint 6 3) (value : ℝ) : ℝ :=
  ∑ left : Fin 6, ∑ right : Fin 6, ∑ outside : Fin 6,
    levelTripleMinor point value left right outside

/-- The level triple minor summed over the ordered pairs `(a, a, c)`. -/
noncomputable def levelRepeatedSum (point : ChartPoint 6 3) (value : ℝ) : ℝ :=
  ∑ left : Fin 6, ∑ outside : Fin 6, levelTripleMinor point value left left outside

/-- The level triple minor summed over the diagonal `(a, a, a)`. -/
noncomputable def levelDiagonalCube (point : ChartPoint 6 3) (value : ℝ) : ℝ :=
  ∑ left : Fin 6, levelTripleMinor point value left left left

/-- The level triple minor summed over the ordered triples of distinct indices. It is
six times the sum of the twenty level determinants. -/
noncomputable def levelDistinctSum (point : ChartPoint 6 3) (value : ℝ) : ℝ :=
  ∑ left : Fin 6, ∑ right ∈ Finset.univ.erase left,
    ∑ outside ∈ (Finset.univ.erase left).erase right,
      levelTripleMinor point value left right outside

/-- **The full ordered sum is closed:** `(sum q)^3 + 6 - 9 sum q` with `sum q = 2 - 6 v`. -/
theorem levelTripleSum_eq (point : ChartPoint 6 3) (value : ℝ) :
    levelTripleSum point value = (2 - 6 * value) ^ 3 + 6 - 9 * (2 - 6 * value) := by
  have hq := sum_levelDiag point value
  have hcube : ∑ left : Fin 6, ∑ right : Fin 6, ∑ outside : Fin 6,
      levelDiag point value left * levelDiag point value right * levelDiag point value outside
        = (∑ index : Fin 6, levelDiag point value index) ^ 3 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hcyclic : ∑ left : Fin 6, ∑ right : Fin 6, ∑ outside : Fin 6,
      2 * point.chart left right * point.chart left outside * point.chart right outside = 6 := by
    simp only [mul_assoc, ← Finset.mul_sum, sum_chart_mul_chart, sum_chart_diag]
    norm_num
  have hfirst : ∑ left : Fin 6, ∑ right : Fin 6, ∑ outside : Fin 6,
      levelDiag point value left * point.chart right outside ^ 2
        = 3 * ∑ index : Fin 6, levelDiag point value index := by
    simp only [← Finset.mul_sum, sum_chart_sq, sum_chart_diag, ← Finset.sum_mul]
    ring
  have hsecond : ∑ left : Fin 6, ∑ right : Fin 6, ∑ outside : Fin 6,
      levelDiag point value right * point.chart left outside ^ 2
        = 3 * ∑ index : Fin 6, levelDiag point value index := by
    simp only [← Finset.mul_sum, sum_chart_sq, ← Finset.sum_mul, sum_chart_diag]
    ring
  have hthird : ∑ left : Fin 6, ∑ right : Fin 6, ∑ outside : Fin 6,
      levelDiag point value outside * point.chart left right ^ 2
        = 3 * ∑ index : Fin 6, levelDiag point value index := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_chart_sq, sum_chart_diag]
    ring
  unfold levelTripleSum
  simp only [levelTripleMinor, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcube, hcyclic, hfirst, hsecond, hthird, hq]
  ring

/-- **The repeated sum is closed.** -/
theorem levelRepeatedSum_eq (point : ChartPoint 6 3) (value : ℝ) :
    levelRepeatedSum point value
      = (∑ index : Fin 6, levelDiag point value index ^ 2) * (2 - 6 * value)
        + 2 * ∑ index : Fin 6, point.chart index index ^ 2
        - 2 * ∑ index : Fin 6, levelDiag point value index * point.chart index index
        - (∑ index : Fin 6, point.chart index index ^ 2) * (2 - 6 * value) := by
  have hq := sum_levelDiag point value
  have hcube : ∑ left : Fin 6, ∑ outside : Fin 6,
      levelDiag point value left * levelDiag point value left * levelDiag point value outside
        = (∑ index : Fin 6, levelDiag point value index ^ 2)
          * ∑ index : Fin 6, levelDiag point value index := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hcyclic : ∑ left : Fin 6, ∑ outside : Fin 6,
      2 * point.chart left left * point.chart left outside * point.chart left outside
        = 2 * ∑ index : Fin 6, point.chart index index ^ 2 := by
    simp only [mul_assoc, ← Finset.mul_sum, sum_chart_mul_chart, sq]
  have hmixed : ∑ left : Fin 6, ∑ outside : Fin 6,
      levelDiag point value left * point.chart left outside ^ 2
        = ∑ index : Fin 6, levelDiag point value index * point.chart index index := by
    simp only [← Finset.mul_sum, sum_chart_sq]
  have hshare : ∑ left : Fin 6, ∑ outside : Fin 6,
      levelDiag point value outside * point.chart left left ^ 2
        = (∑ index : Fin 6, point.chart index index ^ 2)
          * ∑ index : Fin 6, levelDiag point value index := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  unfold levelRepeatedSum
  simp only [levelTripleMinor, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcube, hcyclic, hmixed, hshare, hq]
  ring

/-- **The diagonal cube is closed.** -/
theorem levelDiagonalCube_eq (point : ChartPoint 6 3) (value : ℝ) :
    levelDiagonalCube point value
      = ∑ index : Fin 6, (levelDiag point value index ^ 3 + 2 * point.chart index index ^ 3
          - 3 * levelDiag point value index * point.chart index index ^ 2) := by
  unfold levelDiagonalCube
  refine Finset.sum_congr rfl fun index _ => ?_
  simp only [levelTripleMinor]
  ring

/-! ### The decomposition of the full sum -/

/-- **The full ordered sum decomposes:** distinct triples, three copies of the repeated
sum, minus two copies of the diagonal cube. -/
theorem levelTripleSum_eq_distinct (point : ChartPoint 6 3) (value : ℝ) :
    levelTripleSum point value
      = levelDistinctSum point value + 3 * levelRepeatedSum point value
        - 2 * levelDiagonalCube point value := by
  have hA : ∑ left : Fin 6, ∑ right : Fin 6, levelTripleMinor point value left right left
      = levelRepeatedSum point value := by
    unfold levelRepeatedSum
    refine Finset.sum_congr rfl fun left _ => Finset.sum_congr rfl fun right _ => ?_
    exact levelTripleMinor_swap_right point value left right left
  have hB : ∑ left : Fin 6, ∑ outside ∈ Finset.univ.erase left,
      levelTripleMinor point value left left outside
        = levelRepeatedSum point value - levelDiagonalCube point value := by
    unfold levelRepeatedSum levelDiagonalCube
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun left _ => ?_
    exact Finset.sum_erase_eq_sub (Finset.mem_univ left)
  have hC : ∑ left : Fin 6, ∑ right ∈ Finset.univ.erase left,
      levelTripleMinor point value left right right
        = levelRepeatedSum point value - levelDiagonalCube point value := by
    have hswap : ∀ left right : Fin 6, levelTripleMinor point value left right right
        = levelTripleMinor point value right right left := by
      intro left right
      rw [levelTripleMinor_swap_left, levelTripleMinor_swap_right]
    rw [Finset.sum_congr rfl fun left _ => Finset.sum_congr rfl fun right _ => hswap left right]
    have hrow : ∀ left : Fin 6, ∑ right ∈ Finset.univ.erase left,
        levelTripleMinor point value right right left
          = (∑ right : Fin 6, levelTripleMinor point value right right left)
            - levelTripleMinor point value left left left :=
      fun left => Finset.sum_erase_eq_sub (Finset.mem_univ left)
    rw [Finset.sum_congr rfl fun left _ => hrow left, Finset.sum_sub_distrib, Finset.sum_comm]
    rfl
  have hsplit : ∀ left right : Fin 6, ∑ outside : Fin 6,
      levelTripleMinor point value left right outside
        = levelTripleMinor point value left right left
          + ∑ outside ∈ Finset.univ.erase left, levelTripleMinor point value left right outside :=
    fun left right => (Finset.add_sum_erase _ _ (Finset.mem_univ left)).symm
  have hsplitRight : ∀ left : Fin 6, ∑ right : Fin 6, ∑ outside ∈ Finset.univ.erase left,
      levelTripleMinor point value left right outside
        = (∑ outside ∈ Finset.univ.erase left, levelTripleMinor point value left left outside)
          + ∑ right ∈ Finset.univ.erase left, ∑ outside ∈ Finset.univ.erase left,
              levelTripleMinor point value left right outside :=
    fun left => (Finset.add_sum_erase _ _ (Finset.mem_univ left)).symm
  have hsplitOutside : ∀ left : Fin 6, ∑ right ∈ Finset.univ.erase left,
      ∑ outside ∈ Finset.univ.erase left, levelTripleMinor point value left right outside
        = (∑ right ∈ Finset.univ.erase left, levelTripleMinor point value left right right)
          + ∑ right ∈ Finset.univ.erase left, ∑ outside ∈ (Finset.univ.erase left).erase right,
              levelTripleMinor point value left right outside := by
    intro left
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun right hright => ?_
    exact (Finset.add_sum_erase _ _ hright).symm
  unfold levelTripleSum
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun left _ => hsplitRight left, Finset.sum_add_distrib,
    Finset.sum_congr rfl fun left _ => hsplitOutside left, Finset.sum_add_distrib]
  unfold levelDistinctSum
  rw [hA, hB, hC]
  ring

/-! ### The crux consumers -/

/-- **THE LEVEL DETERMINANT SIGN LAW OF A CRUX.** At a crux, every triple whose pair
block is positive definite has a nonpositive level triple minor. This is the argmax
condition of the crux, read on that triple. -/
theorem SixThreeCrux.levelTripleMinor_nonpos (crux : SixThreeCrux) {left right outside : Fin 6}
    (hlr : left ≠ right) (hlo : left ≠ outside) (hro : right ≠ outside)
    (hpair : 0 < levelPairMinor (chartPointOfDesign crux.design)
      (chartObjective (chartPointOfDesign crux.design)) left right) :
    levelTripleMinor (chartPointOfDesign crux.design)
      (chartObjective (chartPointOfDesign crux.design)) left right outside ≤ 0 := by
  by_contra hcon
  rw [not_le] at hcon
  have hpd := posDef_levelBlock_of_levelTripleMinor_pos _ _ hlr hlo hro (crux.levelDiag_pos left)
    hpair hcon
  have hinjective : Function.Injective ![left, right, outside] := by
    intro first second hfirstSecond
    fin_cases first <;> fin_cases second <;>
      simp [hlr, hlr.symm, hlo, hlo.symm, hro, hro.symm] at hfirstSecond ⊢
  exact lt_irrefl _
    (value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective _ hinjective hpd)

/-- At a crux with every pair minor positive, the distinct sum is nonpositive. -/
theorem SixThreeCrux.levelDistinctSum_nonpos (crux : SixThreeCrux)
    (hpairs : ∀ left right : Fin 6, left ≠ right →
      0 < levelPairMinor (chartPointOfDesign crux.design)
        (chartObjective (chartPointOfDesign crux.design)) left right) :
    levelDistinctSum (chartPointOfDesign crux.design)
      (chartObjective (chartPointOfDesign crux.design)) ≤ 0 := by
  unfold levelDistinctSum
  refine Finset.sum_nonpos fun left _ => Finset.sum_nonpos fun right hright =>
    Finset.sum_nonpos fun outside houtside => ?_
  have hlr : left ≠ right := (Finset.ne_of_mem_erase hright).symm
  have hlo : left ≠ outside :=
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase houtside)).symm
  have hro : right ≠ outside := (Finset.ne_of_mem_erase houtside).symm
  exact crux.levelTripleMinor_nonpos hlr hlo hro (hpairs left right hlr)

/-- **THE CLOSED CUBIC BOUND OF A CRUX.** At a crux with every pair minor positive, the
closed cubic in the level diagonal `q`, the shares `s` and the value `v` is nonpositive:
`(2 - 6v)^3 + 6 - 9(2 - 6v) - 3 R + 2 D <= 0` with
`R = (sum q^2)(2 - 6v) + 2 sum s^2 - 2 sum q s - (sum s^2)(2 - 6v)` and
`D = sum (q^3 + 2 s^3 - 3 q s^2)`. -/
theorem SixThreeCrux.level_cubic_bound (crux : SixThreeCrux)
    (hpairs : ∀ left right : Fin 6, left ≠ right →
      0 < levelPairMinor (chartPointOfDesign crux.design)
        (chartObjective (chartPointOfDesign crux.design)) left right) :
    (2 - 6 * chartObjective (chartPointOfDesign crux.design)) ^ 3 + 6
        - 9 * (2 - 6 * chartObjective (chartPointOfDesign crux.design))
      - 3 * ((∑ index : Fin 6, levelDiag (chartPointOfDesign crux.design)
              (chartObjective (chartPointOfDesign crux.design)) index ^ 2)
            * (2 - 6 * chartObjective (chartPointOfDesign crux.design))
          + 2 * ∑ index : Fin 6, (chartPointOfDesign crux.design).chart index index ^ 2
          - 2 * ∑ index : Fin 6, levelDiag (chartPointOfDesign crux.design)
              (chartObjective (chartPointOfDesign crux.design)) index
              * (chartPointOfDesign crux.design).chart index index
          - (∑ index : Fin 6, (chartPointOfDesign crux.design).chart index index ^ 2)
            * (2 - 6 * chartObjective (chartPointOfDesign crux.design)))
      + 2 * ∑ index : Fin 6, (levelDiag (chartPointOfDesign crux.design)
            (chartObjective (chartPointOfDesign crux.design)) index ^ 3
          + 2 * (chartPointOfDesign crux.design).chart index index ^ 3
          - 3 * levelDiag (chartPointOfDesign crux.design)
              (chartObjective (chartPointOfDesign crux.design)) index
            * (chartPointOfDesign crux.design).chart index index ^ 2) ≤ 0 := by
  have hsum := crux.levelDistinctSum_nonpos hpairs
  have hkey := levelTripleSum_eq_distinct (chartPointOfDesign crux.design)
    (chartObjective (chartPointOfDesign crux.design))
  rw [levelTripleSum_eq, levelRepeatedSum_eq, levelDiagonalCube_eq] at hkey
  linarith

end Gtz
