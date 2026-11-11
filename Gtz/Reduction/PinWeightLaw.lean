/-
# The window of a pin at general weights

The pin-weight law is a statement about an atom `x` of a `(6,3)` design: if each triple that
does not contain `x` is below the best triple that contains `x` by a gap, then the best triple
that contains `x` dominates with a margin in proportion to the gap and to the weight of `x`. The
law is open. With a zero pin value it is the absence of pinned ties, which is the cell
(`Gtz.gtzWeighted_six_three_iff_noPinnedTieAt`).

This module gives the part of the question that the landed theorems decide at each weight. It
uses two scalars of an atom: the share `t l` (weight times leverage) and the co-atom reading
`rho = g (S_all - 1)⁻¹ g` (`Gtz.totalGapReading`).

## The share of the sharp dual

`Gtz.weight_mul_leverageOf_naimarkSharpDesign`: the share of an atom in the sharp dual is
`1 - (1 - t) rho`. The inputs are the chart of the sharp design
(`Gtz.projectionOfDesign_naimarkSharpDesign`) and the landed criterion
`Gtz.one_sub_naimarkSharpShare`.

## The dual polar cover at each weight

`Gtz.exists_dominating_triple_not_mem_of_totalGapReading_le`: if `rho <= 1/3` at an atom, then
some dominating triple does not contain the atom. The polar budget theorem
`Gtz.exists_dominating_triple_mem_of_polarBudget` applies to the sharp dual, where the budget
`(2 + t)/3 <= 1 - (1 - t) rho` is `rho <= 1/3`. The complement law of the sharp dual moves the
triple back. `Gtz.exists_dominating_triple_not_mem_of_uniform_diagonal` is the case of the uniform
weight, where `rho <= 1/3` is `P_dd <= 5/18`.

`Gtz.exists_posDef_triple_mem_of_one_lt_totalGapReading`: if `1 < rho` at an atom, then some
triple that contains the atom dominates strictly. The light-atom theorem
`Gtz.exists_posDef_of_lightAtom` applies to the sharp dual. The landed
`Gtz.dominating_of_coSingleton_not_posDef_sixThree` gives a dominating triple from `1 <= rho`,
with no membership and no strict sign.

## The window

`Gtz.hasDominatingSubset_of_outside_weightedWindow`: a `(6,3)` design has a dominating triple if
one atom has `l < 1`, or `(2 + t)/3 <= t l`, or `rho <= 1/3`, or `1 <= rho`. The open part of the
cell at general weights is `1 <= l`, `t l < (2 + t)/3` and `1/3 < rho < 1` at each atom. The part
`rho <= 1/3` is the part that this module adds.

## The pin

`Gtz.one_third_lt_totalGapReading_of_isPinnedAt`: a design whose dominating triples all contain
`x` has `1/3 < rho_x`. This is the exchange at the pin on the part `rho_x <= 1/3`.
`Gtz.pinnedWindow_of_isTie_of_isPinnedAt`: at a tie that is pinned at `x`, the pin has
`1 < l_x` and `1/3 < rho_x < 1`. `Gtz.weight_mul_leverageOf_lt_of_isAvoidingAt` is the mirror
statement: an atom that no dominating triple contains is below the polar budget.

## The field

Each step that gives a dominating triple uses `Gtz.gtz_rank_two` or `Gtz.GtzWeighted 5 3`. The
two inputs are false for Hermitian charts.
-/
import Mathlib
import Gtz.Reduction.UniformPolarCover
import Gtz.Reduction.PinnedAvoidingDuality
import Gtz.Wave.ChartSharpDesignGap
import Gtz.Wave.SharpShareCoAtom
import Gtz.Design.StratumEmptinessLedger
import Gtz.Reduction.NaimarkLeverage

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. The share of the sharp dual -/

/-- **THE SHARE OF THE SHARP DUAL.** The weight times the leverage of an atom of the sharp design
is `1 - (1 - t) rho`, with `rho` the co-atom reading of the atom in the design. -/
theorem weight_mul_leverageOf_naimarkSharpDesign {m k r : ℕ} {D : WeightedDesign m k}
    {N : NaimarkDual D r} (F : SharpFrame N) (hm : 2 ≤ m) (label : Fin m) :
    D.weight label * leverageOf ((naimarkSharpDesign F hm).atom label)
      = 1 - (1 - D.weight label) * totalGapReading D label := by
  have hchart := congrFun (congrFun (projectionOfDesign_naimarkSharpDesign F hm) label) label
  have hweight : (naimarkSharpDesign F hm).weight label = D.weight label := rfl
  have hsqrt : Real.sqrt (D.weight label) * Real.sqrt (D.weight label) = D.weight label :=
    Real.mul_self_sqrt (D.weight_pos label).le
  rw [projectionOfDesign_apply, sharpHat_diag D N hm label, hweight, hsqrt] at hchart
  have hkey := one_sub_naimarkSharpShare D N hm label
  rw [leverageOf_eq_dotProduct]
  linarith

/-! ## 2. The dual polar cover and the dual light atom -/

/-- **THE DUAL POLAR COVER AT EACH WEIGHT.** In a `(6,3)` design, if the co-atom reading of an
atom is `1/3` or less, then some dominating triple does not contain the atom. The sharp dual has
the atom in its polar budget, and the complement of a dominating triple of the sharp dual
dominates the design. -/
theorem exists_dominating_triple_not_mem_of_totalGapReading_le (D : WeightedDesign 6 3)
    (label : Fin 6) (hread : totalGapReading D label ≤ 1 / 3) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ label ∉ C ∧ Dominates D C := by
  have hm : 2 ≤ 6 := by norm_num
  obtain ⟨N⟩ := exists_naimarkDual D (r := 3) (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N hm
  have hshare := weight_mul_leverageOf_naimarkSharpDesign F hm label
  have hco : (0 : ℝ) < 1 - D.weight label := by linarith [weight_lt_one D hm label]
  have hmul := mul_le_mul_of_nonneg_left hread hco.le
  have hbudget : (2 + (naimarkSharpDesign F hm).weight label) / 3
      ≤ (naimarkSharpDesign F hm).weight label
        * leverageOf ((naimarkSharpDesign F hm).atom label) := by
    rw [naimarkSharpDesign_weight, hshare]
    linarith
  obtain ⟨T, hT, hmem, hdom⟩ :=
    exists_dominating_triple_mem_of_polarBudget (naimarkSharpDesign F hm) label hbudget
  have hcard : Tᶜ.card = 3 := card_compl_of_naimark' (N := N) hT
  refine ⟨Tᶜ, hcard, fun hin => (Finset.mem_compl.mp hin) hmem, ?_⟩
  exact (dominates_iff_dominates_naimarkSharpDesign_compl_finset F hm Tᶜ hcard).mpr
    (by rwa [compl_compl])

/-- **THE DUAL LIGHT ATOM.** In a `(6,3)` design, if the co-atom reading of an atom is more than
one, then some triple that contains the atom dominates strictly. The atom is light in the sharp
dual, and the complement of a strict dominator of the sharp dual that does not contain the atom
is a strict dominator of the design. -/
theorem exists_posDef_triple_mem_of_one_lt_totalGapReading (D : WeightedDesign 6 3)
    (label : Fin 6) (hread : 1 < totalGapReading D label) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ label ∈ C ∧ (subsetSum D C - 1).PosDef := by
  have hm : 2 ≤ 6 := by norm_num
  obtain ⟨N⟩ := exists_naimarkDual D (r := 3) (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N hm
  have hshare := weight_mul_leverageOf_naimarkSharpDesign F hm label
  have hpos := D.weight_pos label
  have hco : (0 : ℝ) < 1 - D.weight label := by linarith [weight_lt_one D hm label]
  have hmul := mul_lt_mul_of_pos_left hread hco
  have hlight : leverageOf ((naimarkSharpDesign F hm).atom label) < 1 := by
    by_contra hnot
    have hheavy := mul_le_mul_of_nonneg_left (not_lt.mp hnot) hpos.le
    linarith
  obtain ⟨S, hS, hnotMem, hpd⟩ := exists_posDef_of_lightAtom (m := 5) (k := 3)
    (naimarkSharpDesign F hm) (by norm_num)
    (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) label hlight
  have hcard : Sᶜ.card = 3 := card_compl_of_naimark' (N := N) hS
  refine ⟨Sᶜ, hcard, Finset.mem_compl.mpr hnotMem, ?_⟩
  exact (posDef_gap_iff_posDef_gap_naimarkSharpDesign_compl_finset F hm Sᶜ hcard).mpr
    (by rwa [compl_compl])

/-- At a `(6,3)` tie each co-atom reading is one or less. A reading above one gives a strict
dominator. `Gtz.totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree` is the strict
form at a primitive tie. -/
theorem totalGapReading_le_one_of_isTie_sixThree (D : WeightedDesign 6 3) (htie : IsTie D)
    (label : Fin 6) : totalGapReading D label ≤ 1 := by
  by_contra hnot
  obtain ⟨C, hC, -, hpd⟩ :=
    exists_posDef_triple_mem_of_one_lt_totalGapReading D label (not_le.mp hnot)
  exact htie.2 C hC hpd

/-! ## 3. The window of the cell at general weights -/

/-- **THE CELL OUT OF THE WEIGHTED WINDOW.** A `(6,3)` design has a dominating triple if one of
its atoms has a leverage below one, or is in the polar budget `(2 + t)/3 <= t l`, or has a
co-atom reading of `1/3` or less, or has a co-atom reading of one or more. The last part is the
landed `Gtz.dominating_of_coSingleton_not_posDef_sixThree`. The open part of the cell is
`1 <= l`, `t l < (2 + t)/3` and `1/3 < rho < 1` at each atom. -/
theorem hasDominatingSubset_of_outside_weightedWindow (D : WeightedDesign 6 3) (label : Fin 6)
    (hout : leverageOf (D.atom label) < 1
      ∨ (2 + D.weight label) / 3 ≤ D.weight label * leverageOf (D.atom label)
      ∨ totalGapReading D label ≤ 1 / 3 ∨ 1 ≤ totalGapReading D label) :
    HasDominatingSubset D := by
  rcases hout with hlight | hbudget | hlow | hhigh
  · obtain ⟨C, hC, -, hpd⟩ := exists_posDef_of_lightAtom (m := 5) (k := 3) D (by norm_num)
      (gtzWeighted_of_le_five 5 3 (by norm_num) (by norm_num)) label hlight
    exact ⟨C, hC, hpd.posSemidef⟩
  · obtain ⟨C, hC, -, hdom⟩ := exists_dominating_triple_mem_of_polarBudget D label hbudget
    exact ⟨C, hC, hdom⟩
  · obtain ⟨C, hC, -, hdom⟩ :=
      exists_dominating_triple_not_mem_of_totalGapReading_le D label hlow
    exact ⟨C, hC, hdom⟩
  · have hset : ({label}ᶜ : Finset (Fin 6)) = Finset.univ.erase label := by
      ext c
      simp
    have hfail : ¬ (subsetSum D {label}ᶜ - 1).PosDef := by
      rw [hset]
      intro hpd
      exact absurd ((posDef_gap_erase_iff D (by norm_num) label).mp hpd) (not_lt.mpr hhigh)
    obtain ⟨C, hC, hdom⟩ := dominating_of_coSingleton_not_posDef_sixThree D label hfail
    exact ⟨C, hC, hdom⟩

/-! ## 4. The pin and the avoided atom -/

/-- **THE EXCHANGE AT THE PIN BELOW THE DUAL BUDGET.** If each dominating triple of a `(6,3)`
design contains the atom `x`, then the co-atom reading of `x` is more than `1/3`. -/
theorem one_third_lt_totalGapReading_of_isPinnedAt (D : WeightedDesign 6 3) {x : Fin 6}
    (hpin : IsPinnedAt D x) : 1 / 3 < totalGapReading D x := by
  by_contra hnot
  obtain ⟨C, hC, hnotMem, hdom⟩ :=
    exists_dominating_triple_not_mem_of_totalGapReading_le D x (not_lt.mp hnot)
  exact hnotMem (hpin C hC hdom)

/-- If no dominating triple of a design of rank three contains the atom `x`, then `x` is below
the polar budget. -/
theorem weight_mul_leverageOf_lt_of_isAvoidingAt {m : ℕ} (D : WeightedDesign m 3) {x : Fin m}
    (havoid : IsAvoidingAt D x) :
    D.weight x * leverageOf (D.atom x) < (2 + D.weight x) / 3 := by
  by_contra hnot
  obtain ⟨C, hC, hmem, hdom⟩ :=
    exists_dominating_triple_mem_of_polarBudget D x (not_lt.mp hnot)
  exact havoid C hC hdom hmem

/-- A `(6,3)` tie that is pinned at an atom is primitive. A tie with a parallel pair is not
pinned (`Gtz.not_dominatorsPinnedAt_of_isTie_sixThree_of_parallel`). -/
theorem isPrimitiveDesign_of_isTie_of_isPinnedAt (D : WeightedDesign 6 3) (htie : IsTie D)
    {x : Fin 6} (hpin : IsPinnedAt D x) : IsPrimitiveDesign D := by
  by_contra hprim
  obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ :=
    exists_parallel_of_not_isPrimitiveDesign hprim
  exact not_dominatorsPinnedAt_of_isTie_sixThree_of_parallel D htie hdistinct hparallel x hpin

/-- **THE WINDOW OF A PIN.** At a `(6,3)` tie that is pinned at `x`, the pin has a leverage above
one and a co-atom reading in the open interval from `1/3` to one. The two strict bounds at one
are the landed laws of a primitive tie. The bound at `1/3` is the dual polar cover. -/
theorem pinnedWindow_of_isTie_of_isPinnedAt (D : WeightedDesign 6 3) (htie : IsTie D) {x : Fin 6}
    (hpin : IsPinnedAt D x) :
    1 < leverageOf (D.atom x) ∧ 1 / 3 < totalGapReading D x ∧ totalGapReading D x < 1 :=
  ⟨allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D
      (isPrimitiveDesign_of_isTie_of_isPinnedAt D htie hpin) htie x,
    one_third_lt_totalGapReading_of_isPinnedAt D hpin,
    totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D
      (isPrimitiveDesign_of_isTie_of_isPinnedAt D htie hpin) htie x⟩

end Gtz
