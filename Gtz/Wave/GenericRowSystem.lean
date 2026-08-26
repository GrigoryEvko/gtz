import Gtz.Wave.ProbeFreeParsevalBudget
import Gtz.Wave.InsertionDowndateLedger
import Gtz.Design.KOneCappedMinimiser

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The row system of a triple, and the outside pair-minor mass

`Gtz.sum_weight_mul_pairGapMinor` totals one label's pair minors against the whole
design.  This module splits that total at a triple.  The result is the weighted
pair-minor mass that the triple's COMPLEMENT carries, in closed form.

  **`Gtz.sum_compl_weight_mul_pairGapMinor`**

      `Σ_{d ∉ {x,y,z}} t_d · q(g_x, g_d)`
        `= ℓ_x − 2 + t_x (2 ℓ_x − 1) − t_y q(g_x, g_y) − t_z q(g_x, g_z)`

The identity is exact at every design, every size, and every triple.  It needs no
domination, no tie, and no probe.  Three instances of it, one for each label of
the triple, make the ROW SYSTEM.  `Gtz.sum_triple_sum_compl_weight_mul_pairGapMinor`
totals the three rows.

## What the generic stratum spends

`Gtz.GenericStratumClosedSixThree` supplies three STRICTLY POSITIVE inside pair
minors.  Each row then carries two strictly positive subtractions, and the outside
mass of that row falls strictly below the leverage-and-weight part:

  **`Gtz.sum_compl_weight_mul_pairGapMinor_lt`**

      `Σ_{d ∉ {x,y,z}} t_d · q(g_x, g_d) < ℓ_x − 2 + t_x (2 ℓ_x − 1)`

That is the first upper bound on the outside pair-minor mass of a triple in the
tree.  `Gtz.sum_triple_sum_compl_weight_mul_pairGapMinor_lt` is the aggregate form.

## The budget form of the same total

`Gtz.pairAdjForm_outside_budget` prices the same complement in adjugate currency.
`Gtz.sum_triple_sum_compl_weight_mul_pairGapMinor_budget` substitutes it, and the
three inside minors leave the right side as one multiple of the second invariant
`Gtz.pairMinorTotal` and one outside adjugate total.

## Where primitivity enters, and what it costs

A pair is parallel exactly when its cross norm vanishes, and
`Gtz.pairGapMinor_eq_crossNormSq` reads that as `q(g_a, g_b) = 1 − ℓ_a − ℓ_b`.  So
primitivity is one strict inequality for each pair:

  **`Gtz.lt_pairGapMinor_of_isPrimitiveDesign`:  `1 − ℓ_a − ℓ_b < q(g_a, g_b)`**

Applied inside the row, that floor is the ONLY quantitative content primitivity
carries.  `Gtz.sum_compl_weight_mul_pairGapMinor_sub_primitive_floor` measures the
exact loss of the step: the weighted cross-norm mass of the complement.  A
measurement at the three named `(6,3)` ties puts that loss at `1.667`, `0.889` and
`2.000`.  A certificate that closes the generic stratum must have NO loss at a
tie, because primitivity carries no margin.  The row system alone therefore does
not close, and the residual above is the exact size of the shortfall.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The three-element set, and the sum over its complement -/

/-- The complement of a triple is stable under a rotation of its labels. -/
theorem triple_rotate_left {a b c : Fin m} :
    ({b, a, c} : Finset (Fin m)) = ({a, b, c} : Finset (Fin m)) := by
  ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- The complement of a triple is stable under a cyclic shift of its labels. -/
theorem triple_rotate_last {a b c : Fin m} :
    ({c, a, b} : Finset (Fin m)) = ({a, b, c} : Finset (Fin m)) := by
  ext probe; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- The three terms of a sum over a triple, peeled. -/
theorem sum_triple_peel {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin m → ℝ) :
    ∑ d ∈ ({a, b, c} : Finset (Fin m)), f d = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

/-! ## 2. The row -/

/-- **THE ROW OF A TRIPLE.**  The weighted pair-minor mass that the complement of a
triple carries against one of the triple's own labels, in closed form.

The proof is one split of `Gtz.sum_weight_mul_pairGapMinor`.  The diagonal term
`q(g_x, g_x) = 1 − 2 ℓ_x` is `Gtz.pairGapMinor_self`, and the two off-diagonal
inside terms stay as they are.  No domination, no tie, no probe, every size. -/
theorem sum_compl_weight_mul_pairGapMinor (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom x) (D.atom d)
      = leverageOf (D.atom x) - 2
        + D.weight x * (2 * leverageOf (D.atom x) - 1)
        - D.weight y * pairGapMinor (D.atom x) (D.atom y)
        - D.weight z * pairGapMinor (D.atom x) (D.atom z) := by
  classical
  have htotal := sum_weight_mul_pairGapMinor D x
  have hsplit := Finset.sum_add_sum_compl ({x, y, z} : Finset (Fin m))
    (fun d => D.weight d * pairGapMinor (D.atom x) (D.atom d))
  have hinside := sum_triple_peel hxy hxz hyz
    (fun d => D.weight d * pairGapMinor (D.atom x) (D.atom d))
  have hdiag : pairGapMinor (D.atom x) (D.atom x) = 1 - 2 * leverageOf (D.atom x) :=
    pairGapMinor_self (D.atom x)
  rw [hinside, hdiag] at hsplit
  rw [htotal] at hsplit
  linarith

/-- **THE ROW UNDER THE GENERIC STRATUM.**  Two strictly positive inside pair minors
push the complement's mass strictly below the leverage-and-weight part.

This is the first upper bound in the tree on the weighted pair-minor mass of the
complement of a triple. -/
theorem sum_compl_weight_mul_pairGapMinor_lt (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hXY : 0 < pairGapMinor (D.atom x) (D.atom y))
    (hXZ : 0 < pairGapMinor (D.atom x) (D.atom z)) :
    ∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom x) (D.atom d)
      < leverageOf (D.atom x) - 2 + D.weight x * (2 * leverageOf (D.atom x) - 1) := by
  have hrow := sum_compl_weight_mul_pairGapMinor D hxy hxz hyz
  have hy : 0 < D.weight y * pairGapMinor (D.atom x) (D.atom y) :=
    mul_pos (D.weight_pos y) hXY
  have hz : 0 < D.weight z * pairGapMinor (D.atom x) (D.atom z) :=
    mul_pos (D.weight_pos z) hXZ
  linarith

/-! ## 3. The system -/

/-- **THE ROW SYSTEM, TOTALLED.**  The three rows of a triple share one complement.
Their total prices the whole outside pair-minor mass of the triple against the
triple's leverages, the triple's weights, and the three inside minors.

Each inside minor appears with the total of the two weights that do NOT own it. -/
theorem sum_triple_sum_compl_weight_mul_pairGapMinor (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom x) (D.atom d))
      + (∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom y) (D.atom d))
      + (∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom z) (D.atom d))
      = (leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z) - 6)
        + (D.weight x * (2 * leverageOf (D.atom x) - 1)
          + D.weight y * (2 * leverageOf (D.atom y) - 1)
          + D.weight z * (2 * leverageOf (D.atom z) - 1))
        - (D.weight x + D.weight y) * pairGapMinor (D.atom x) (D.atom y)
        - (D.weight x + D.weight z) * pairGapMinor (D.atom x) (D.atom z)
        - (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z) := by
  classical
  have hrowX := sum_compl_weight_mul_pairGapMinor D hxy hxz hyz
  have hrowY := sum_compl_weight_mul_pairGapMinor D hxy.symm hyz hxz
  have hrowZ := sum_compl_weight_mul_pairGapMinor D hxz.symm hyz.symm hxy
  rw [show ({y, x, z} : Finset (Fin m)) = ({x, y, z} : Finset (Fin m)) from triple_rotate_left]
    at hrowY
  rw [show ({z, x, y} : Finset (Fin m)) = ({x, y, z} : Finset (Fin m)) from triple_rotate_last]
    at hrowZ
  rw [pairGapMinor_comm (D.atom y) (D.atom x)] at hrowY
  rw [pairGapMinor_comm (D.atom z) (D.atom x), pairGapMinor_comm (D.atom z) (D.atom y)] at hrowZ
  linarith

/-- **THE SYSTEM UNDER THE GENERIC STRATUM.**  All three inside pair minors strictly
positive, so the whole outside mass falls strictly below the leverage-and-weight
part.  This is the aggregate deliverable of the generic stratum's hypothesis. -/
theorem sum_triple_sum_compl_weight_mul_pairGapMinor_lt (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hXY : 0 < pairGapMinor (D.atom x) (D.atom y))
    (hXZ : 0 < pairGapMinor (D.atom x) (D.atom z))
    (hYZ : 0 < pairGapMinor (D.atom y) (D.atom z)) :
    (∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom x) (D.atom d))
      + (∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom y) (D.atom d))
      + (∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom z) (D.atom d))
      < (leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z) - 6)
        + (D.weight x * (2 * leverageOf (D.atom x) - 1)
          + D.weight y * (2 * leverageOf (D.atom y) - 1)
          + D.weight z * (2 * leverageOf (D.atom z) - 1)) := by
  have hsystem := sum_triple_sum_compl_weight_mul_pairGapMinor D hxy hxz hyz
  have hXYpos : 0 < (D.weight x + D.weight y) * pairGapMinor (D.atom x) (D.atom y) :=
    mul_pos (add_pos (D.weight_pos x) (D.weight_pos y)) hXY
  have hXZpos : 0 < (D.weight x + D.weight z) * pairGapMinor (D.atom x) (D.atom z) :=
    mul_pos (add_pos (D.weight_pos x) (D.weight_pos z)) hXZ
  have hYZpos : 0 < (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z) :=
    mul_pos (add_pos (D.weight_pos y) (D.weight_pos z)) hYZ
  linarith

/-! ## 4. The budget form -/

/-- **THE SYSTEM IN ADJUGATE CURRENCY.**  `Gtz.pairAdjForm_outside_budget` prices the
same complement through the adjugate form of the triple's gap.  Substituting it
collapses the three inside minors into one multiple of the second invariant
`Gtz.pairMinorTotal` and one outside adjugate total.

The hypotheses are those of the budget: a probe the triple's atom sum fixes, of
unit length.  Every weak dominator with a singular gap supplies one. -/
theorem sum_triple_sum_compl_weight_mul_pairGapMinor_budget (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {probe : Fin 3 → ℝ}
    (hfix : subsetSum D ({x, y, z} : Finset (Fin m)) *ᵥ probe = probe)
    (hnorm : probe ⬝ᵥ probe = 1) :
    (∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom x) (D.atom d))
      + (∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom y) (D.atom d))
      + (∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * pairGapMinor (D.atom z) (D.atom d))
      = (leverageOf (D.atom x) + leverageOf (D.atom y) + leverageOf (D.atom z) - 6)
        + (D.weight x * (2 * leverageOf (D.atom x) - 1)
          + D.weight y * (2 * leverageOf (D.atom y) - 1)
          + D.weight z * (2 * leverageOf (D.atom z) - 1))
        + (1 - (D.weight x + D.weight y + D.weight z))
            * pairMinorTotal (D.atom x) (D.atom y) (D.atom z)
        - ∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
            D.weight d * pairAdjForm (D.atom x) (D.atom y) (D.atom z) (D.atom d) := by
  have hsystem := sum_triple_sum_compl_weight_mul_pairGapMinor D hxy hxz hyz
  have hbudget := pairAdjForm_outside_budget D hxy hxz hyz hfix hnorm
  rw [pairMinorTotal]
  linarith

/-! ## 5. What primitivity is worth, and what the step costs -/

/-- An atom of leverage more than one is not the zero vector. -/
theorem atom_ne_zero_of_one_lt_leverageOf {a : Fin 3 → ℝ} (hheavy : 1 < leverageOf a) :
    a ≠ 0 := by
  intro hzero
  rw [hzero] at hheavy
  simp only [leverageOf, Pi.zero_apply] at hheavy
  norm_num at hheavy

/-- **PRIMITIVITY, IN PAIR-MINOR CURRENCY.**  A pair is parallel exactly when its
cross norm vanishes, and `Gtz.pairGapMinor_eq_crossNormSq` reads that as
`q(g_a, g_b) = 1 − ℓ_a − ℓ_b`.  So a primitive design floors every pair minor
strictly above that value.

This is the whole quantitative content of primitivity.  The floor is attained in
the limit, so it carries NO margin. -/
theorem lt_pairGapMinor_of_isPrimitiveDesign (D : WeightedDesign m 3)
    (hprimitive : IsPrimitiveDesign D) {a b : Fin m} (hab : a ≠ b)
    (hheavy : 1 < leverageOf (D.atom a)) :
    1 - leverageOf (D.atom a) - leverageOf (D.atom b)
      < pairGapMinor (D.atom a) (D.atom b) := by
  have hcross : 0 < crossNormSq (D.atom a) (D.atom b) :=
    crossNormSq_pos_of_not_parallel (D.atom a) (D.atom b)
      (atom_ne_zero_of_one_lt_leverageOf hheavy)
      (fun ratio => hprimitive a b ratio hab)
  rw [pairGapMinor_eq_crossNormSq]
  linarith

/-- **THE EXACT COST OF THE PRIMITIVITY STEP.**  Replacing each outside pair minor
by its primitivity floor loses exactly the weighted cross-norm mass of the
complement.

The residual is a total of nonnegative terms, and it vanishes only when EVERY
outside atom is parallel to `g_x`.  A measurement at the three named `(6,3)` ties
puts the smallest residual at `1.667` for `Gtz.uniformTieDesign`, `0.889` for
`Gtz.nonUniformLeverageTieDesign` and `2.000` for `Gtz.chartSplitSixDesign`.  A
certificate that closes the generic stratum must have residual zero at a tie, so
the row system alone does not close, and this is the size of the shortfall. -/
theorem sum_compl_weight_mul_pairGapMinor_sub_primitive_floor (D : WeightedDesign m 3)
    (x : Fin m) (T : Finset (Fin m)) :
    (∑ d ∈ Tᶜ, D.weight d * pairGapMinor (D.atom x) (D.atom d))
        - ∑ d ∈ Tᶜ,
            D.weight d * (1 - leverageOf (D.atom x) - leverageOf (D.atom d))
      = ∑ d ∈ Tᶜ, D.weight d * crossNormSq (D.atom x) (D.atom d) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pairGapMinor_eq_crossNormSq]
  ring

/-- The residual of the primitivity step is not negative. -/
theorem sum_compl_weight_mul_crossNormSq_nonneg (D : WeightedDesign m 3)
    (x : Fin m) (T : Finset (Fin m)) :
    0 ≤ ∑ d ∈ Tᶜ, D.weight d * crossNormSq (D.atom x) (D.atom d) :=
  Finset.sum_nonneg fun d _ =>
    mul_nonneg (D.weight_pos d).le (crossNormSq_nonneg (D.atom x) (D.atom d))

/-- **THE ROW, FLOORED BY PRIMITIVITY.**  The primitivity floor on each outside pair
minor turns the row into an upper bound on the two inside minors that the row
spends.  The bound uses no domination and no tie. -/
theorem weighted_insidePair_lt_of_isPrimitiveDesign (D : WeightedDesign m 3)
    (hprimitive : IsPrimitiveDesign D) (hsize : 3 < m) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hheavy : 1 < leverageOf (D.atom x)) :
    D.weight y * pairGapMinor (D.atom x) (D.atom y)
        + D.weight z * pairGapMinor (D.atom x) (D.atom z)
      < leverageOf (D.atom x) - 2 + D.weight x * (2 * leverageOf (D.atom x) - 1)
        - ∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
            D.weight d * (1 - leverageOf (D.atom x) - leverageOf (D.atom d)) := by
  classical
  have hrow := sum_compl_weight_mul_pairGapMinor D hxy hxz hyz
  have hresidual := sum_compl_weight_mul_pairGapMinor_sub_primitive_floor D x
    ({x, y, z} : Finset (Fin m))
  have hpos : 0 < ∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
      D.weight d * crossNormSq (D.atom x) (D.atom d) := by
    have hthree : ({x, y, z} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hcompl : ({x, y, z} : Finset (Fin m))ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, hthree, Fintype.card_fin]
      omega
    refine Finset.sum_pos (fun d hd => ?_) hcompl
    refine mul_pos (D.weight_pos d) ?_
    have hne : x ≠ d := by
      intro hxd
      rw [Finset.mem_compl] at hd
      exact hd (hxd ▸ (by simp : x ∈ ({x, y, z} : Finset (Fin m))))
    exact crossNormSq_pos_of_not_parallel (D.atom x) (D.atom d)
      (atom_ne_zero_of_one_lt_leverageOf hheavy)
      (fun ratio => hprimitive x d ratio hne)
  linarith

end Gtz
