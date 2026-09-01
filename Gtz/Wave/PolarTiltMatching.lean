/-
# The tilt budget as a fractional matching law

At a long pole `e` of a rank-three tie, every pair that dominates the exact
planar design pays tilt at least the budget `t_e l_e (l_e - 1)/(1 - t_e)`.
Parseval caps the weighted tilt total of the other atoms at
`l_e (1 - t_e l_e)`.  A nonnegative weighting of the pairs whose vertex loads
stay below the atom weights is a fractional matching.  The two facts give one
law: the mass of a fractional matching on the paid pairs is at most
`2 l_e (1 - t_e l_e)` divided by the budget.

Three consequences are exact:

* The weak tilt law.  A pair that dominates the planar design weakly pays
  the full budget at a tie.  The landed law covers the strict pair only.
* The dominating pair mass.  The product weights of the dominating planar
  pairs are a fractional matching, so their mass is at most
  `(1 - t_e)^2 (1 - t_e l_e)/(t_e (l_e - 1))` in absolute weights.
* The threshold at a tie-branch pole.  The eight cross pairs of the
  `(2,2,1)` pattern all dominate.  If no class holds more than half the
  remaining weight, they carry a perfect fractional matching of mass
  `(1 - t_e)/2`, and the pole obeys `3 t_e l_e <= 2 + t_e`, the rigid `(4,3)`
  relation.  If one class is heavier, the matching into that class gives
  `(1 - t_e - T) t_e (l_e - 1) <= (1 - t_e)(1 - t_e l_e)` with `T` its weight.
-/
import Gtz.Wave.PolarStrictBranchTilt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. The weak tilt law -/

/-- **A DOMINATING PLANAR PAIR PAYS THE FULL BUDGET.**  At a rank-three tie,
a pair that dominates the exact planar design at a long pole, weakly or
strictly, has tilt at least `t_e l_e (l_e - 1)/(1 - t_e)`. -/
theorem tilt_ge_of_dominates_planar_pair_of_isTie (D : WeightedDesign (m + 1) 3)
    (htie : IsTie D) {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    {a b : Fin m} (hab : a ≠ b)
    (hdom : Dominates (polarPlanarDesignAt D hlong) {a, b}) :
    D.weight pole / (1 - D.weight pole)
        * (D.atom pole ⬝ᵥ D.atom pole) * (D.atom pole ⬝ᵥ D.atom pole - 1)
      ≤ (D.atom (pole.succAbove a) ⬝ᵥ D.atom pole) ^ 2
        + (D.atom (pole.succAbove b) ⬝ᵥ D.atom pole) ^ 2 := by
  classical
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hweightPos := D.weight_pos pole
  set margin : ℝ := D.weight pole / (1 - D.weight pole) with hmargin
  have hmarginPos : 0 < margin := div_pos hweightPos hslack
  have hfactor : (1 + margin) * (1 - D.weight pole) = 1 := by
    rw [hmargin, add_mul, one_mul, div_mul_cancel₀ _ hslack.ne']
    ring
  have hplanar := (dominates_polarPlanarDesignAt_iff D hlong hab).mp hdom
  have hne : pole.succAbove a ≠ pole.succAbove b := fun h => hab (Fin.succAbove_right_injective h)
  have hcover : ∀ probe : Fin 3 → ℝ, probe ⬝ᵥ D.atom pole = 0 →
      (1 + margin) * (probe ⬝ᵥ probe)
        ≤ ∑ label ∈ ({pole.succAbove a, pole.succAbove b} : Finset (Fin (m + 1))),
            (D.atom label ⬝ᵥ probe) ^ 2 := by
    intro probe hprobe
    have hp := hplanar probe hprobe
    rw [Finset.sum_pair hne]
    calc (1 + margin) * (probe ⬝ᵥ probe)
        ≤ (1 + margin) * ((1 - D.weight pole)
            * ((D.atom (pole.succAbove a) ⬝ᵥ probe) ^ 2
              + (D.atom (pole.succAbove b) ⬝ᵥ probe) ^ 2)) :=
          mul_le_mul_of_nonneg_left hp (by linarith)
      _ = ((1 + margin) * (1 - D.weight pole))
            * ((D.atom (pole.succAbove a) ⬝ᵥ probe) ^ 2
              + (D.atom (pole.succAbove b) ⬝ᵥ probe) ^ 2) := by ring
      _ = _ := by rw [hfactor, one_mul]
  have hnotMem : pole ∉ ({pole.succAbove a, pole.succAbove b} : Finset (Fin (m + 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => Fin.succAbove_ne pole a h.symm, fun h => Fin.succAbove_ne pole b h.symm⟩
  by_contra hlt
  push Not at hlt
  have htilt : ∑ label ∈ ({pole.succAbove a, pole.succAbove b} : Finset (Fin (m + 1))),
      (D.atom label ⬝ᵥ D.atom pole) ^ 2
      < margin * (D.atom pole ⬝ᵥ D.atom pole) * (D.atom pole ⬝ᵥ D.atom pole - 1) := by
    rw [Finset.sum_pair hne]
    exact hlt
  have hposDef := posDef_insert_of_polarCover D hnotMem hlong hmarginPos hcover htilt
  refine htie.2 _ ?_ hposDef
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_pair hne]

/-! ## 2. The Parseval row over the other atoms -/

/-- The weights of the other atoms total `1 - t_e`. -/
theorem sum_succAbove_weight (D : WeightedDesign (m + 1) 3) (pole : Fin (m + 1)) :
    ∑ j : Fin m, D.weight (pole.succAbove j) = 1 - D.weight pole := by
  have hsplit : ∑ i, D.weight i = D.weight pole + ∑ j : Fin m, D.weight (pole.succAbove j) :=
    Fin.sum_univ_succAbove D.weight pole
  rw [D.weight_sum_one] at hsplit
  linarith

/-- **THE PARSEVAL ROW AT A POLE.**  The weighted squared pairings of the
other atoms with the pole total `l_e - t_e l_e^2`. -/
theorem sum_succAbove_weight_mul_sq_pairing (D : WeightedDesign (m + 1) 3)
    (pole : Fin (m + 1)) :
    ∑ j : Fin m, D.weight (pole.succAbove j) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove j)) ^ 2
      = leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2 := by
  have hsplit : ∑ b, D.weight b * (D.atom pole ⬝ᵥ D.atom b) ^ 2
      = D.weight pole * (D.atom pole ⬝ᵥ D.atom pole) ^ 2
        + ∑ j : Fin m, D.weight (pole.succAbove j)
            * (D.atom pole ⬝ᵥ D.atom (pole.succAbove j)) ^ 2 :=
    Fin.sum_univ_succAbove (fun b => D.weight b * (D.atom pole ⬝ᵥ D.atom b) ^ 2) pole
  rw [sum_weight_mul_sq_pairing_right D pole, dotProduct_self_eq_leverage] at hsplit
  linarith

/-! ## 3. The abstract matching law -/

/-- **THE FRACTIONAL MATCHING LAW.**  Nonnegative symmetric pair weights `y`
with vertex loads at most `w` are a fractional matching.  If every pair of
positive weight reads at least `budget` and the weighted readings total at
most `row`, the mass of the matching times the budget is at most `2 row`. -/
theorem matching_budget_law (w Q : Fin m → ℝ) (y : Fin m → Fin m → ℝ) (budget row : ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hsymm : ∀ i j, y i j = y j i) (hnonneg : ∀ i j, 0 ≤ y i j)
    (hload : ∀ i, ∑ j ∈ Finset.univ.erase i, y i j ≤ w i)
    (htilt : ∀ i j, i ≠ j → 0 < y i j → budget ≤ Q i + Q j)
    (hrow : ∑ j, w j * Q j ≤ row) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, y i j) * budget ≤ 2 * row := by
  classical
  have hterm : ∀ i, ∀ j ∈ Finset.univ.erase i, y i j * budget ≤ y i j * (Q i + Q j) := by
    intro i j hj
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases (hnonneg i j).lt_or_eq with hpos | hzero
    · exact mul_le_mul_of_nonneg_left (htilt i j (Ne.symm hij) hpos) hpos.le
    · rw [← hzero]
      simp
  have hsum1 : (∑ i, ∑ j ∈ Finset.univ.erase i, y i j) * budget
      ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, y i j * (Q i + Q j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => hterm i j hj
  have hswap : ∑ i, ∑ j ∈ Finset.univ.erase i, y i j * Q j
      = ∑ j, ∑ i ∈ Finset.univ.erase j, y i j * Q j := by
    refine Finset.sum_comm' ?_
    intro i j
    simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    exact ne_comm
  have hinner : ∀ j, ∑ i ∈ Finset.univ.erase j, y i j * Q j
      = Q j * ∑ i ∈ Finset.univ.erase j, y j i := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsymm i j]
    ring
  have hsplit : ∑ i, ∑ j ∈ Finset.univ.erase i, y i j * (Q i + Q j)
      = 2 * ∑ i, Q i * ∑ j ∈ Finset.univ.erase i, y i j := by
    calc ∑ i, ∑ j ∈ Finset.univ.erase i, y i j * (Q i + Q j)
        = ∑ i, ∑ j ∈ Finset.univ.erase i, y i j * Q i
          + ∑ i, ∑ j ∈ Finset.univ.erase i, y i j * Q j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i, Q i * ∑ j ∈ Finset.univ.erase i, y i j
          + ∑ j, Q j * ∑ i ∈ Finset.univ.erase j, y j i := by
          rw [hswap]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          · exact Finset.sum_congr rfl fun j _ => hinner j
      _ = 2 * ∑ i, Q i * ∑ j ∈ Finset.univ.erase i, y i j := by ring
  have hbound : ∑ i, Q i * ∑ j ∈ Finset.univ.erase i, y i j ≤ ∑ j, w j * Q j := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc Q i * ∑ j ∈ Finset.univ.erase i, y i j
        ≤ Q i * w i := mul_le_mul_of_nonneg_left (hload i) (hQ i)
      _ = w i * Q i := mul_comm _ _
  calc (∑ i, ∑ j ∈ Finset.univ.erase i, y i j) * budget
      ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, y i j * (Q i + Q j) := hsum1
    _ = 2 * ∑ i, Q i * ∑ j ∈ Finset.univ.erase i, y i j := hsplit
    _ ≤ 2 * ∑ j, w j * Q j := by linarith [hbound]
    _ ≤ 2 * row := by linarith [hrow]

/-! ## 4. The dominating pair mass at a pole -/

open scoped Classical in
/-- **THE DOMINATING PAIR MASS.**  At a rank-three tie, the product weights
of the pairs that dominate the exact planar design at a long pole are a
fractional matching.  Their mass, over ordered pairs, times `t_e l_e (l_e - 1)`
is at most `2 (1 - t_e)^2 (l_e - t_e l_e^2)`. -/
theorem dominatingPairMass_le_of_isTie (D : WeightedDesign (m + 1) 3) (htie : IsTie D)
    {pole : Fin (m + 1)} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
        if Dominates (polarPlanarDesignAt D hlong) {i, j}
          then D.weight (pole.succAbove i) * D.weight (pole.succAbove j) else 0)
      * (D.weight pole * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1))
      ≤ 2 * (1 - D.weight pole) ^ 2
        * (leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2) := by
  classical
  set E := polarPlanarDesignAt D hlong with hE
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have htot := sum_succAbove_weight D pole
  set y : Fin m → Fin m → ℝ := fun i j =>
    (if Dominates E {i, j} then D.weight (pole.succAbove i) * D.weight (pole.succAbove j) else 0)
      / (1 - D.weight pole) with hy
  have hsymm : ∀ i j, y i j = y j i := by
    intro i j
    simp only [hy]
    rw [Finset.pair_comm i j, mul_comm (D.weight (pole.succAbove i))]
  have hnonneg : ∀ i j, 0 ≤ y i j := by
    intro i j
    simp only [hy]
    refine div_nonneg ?_ hslack.le
    split_ifs
    · exact mul_nonneg (D.weight_pos _).le (D.weight_pos _).le
    · exact le_refl 0
  have hload : ∀ i, ∑ j ∈ Finset.univ.erase i, y i j ≤ D.weight (pole.succAbove i) := by
    intro i
    have hwi := D.weight_pos (pole.succAbove i)
    have hsumw : ∑ j ∈ Finset.univ.erase i, D.weight (pole.succAbove j)
        = 1 - D.weight pole - D.weight (pole.succAbove i) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), htot]
    calc ∑ j ∈ Finset.univ.erase i, y i j
        ≤ ∑ j ∈ Finset.univ.erase i,
            D.weight (pole.succAbove i) * D.weight (pole.succAbove j) / (1 - D.weight pole) := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [hy]
          refine div_le_div_of_nonneg_right ?_ hslack.le
          split_ifs
          · exact le_refl _
          · exact mul_nonneg hwi.le (D.weight_pos _).le
      _ = D.weight (pole.succAbove i) * (1 - D.weight pole - D.weight (pole.succAbove i))
            / (1 - D.weight pole) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, hsumw]
      _ ≤ D.weight (pole.succAbove i) := by
          rw [div_le_iff₀ hslack]
          nlinarith [mul_pos hwi hwi]
  have htilt : ∀ i j, i ≠ j → 0 < y i j →
      D.weight pole * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1)
          / (1 - D.weight pole)
        ≤ (D.atom pole ⬝ᵥ D.atom (pole.succAbove i)) ^ 2
          + (D.atom pole ⬝ᵥ D.atom (pole.succAbove j)) ^ 2 := by
    intro i j hij hpos
    have hdom : Dominates E {i, j} := by
      by_contra hnot
      simp only [hy, hnot, ite_false, zero_div, lt_self_iff_false] at hpos
    have h := tilt_ge_of_dominates_planar_pair_of_isTie D htie hlong hij hdom
    rw [dotProduct_self_eq_leverage, dotProduct_comm (D.atom (pole.succAbove i)),
      dotProduct_comm (D.atom (pole.succAbove j))] at h
    calc D.weight pole * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1)
          / (1 - D.weight pole)
        = D.weight pole / (1 - D.weight pole) * leverageOf (D.atom pole)
            * (leverageOf (D.atom pole) - 1) := by ring
      _ ≤ _ := h
  have hlaw := matching_budget_law (fun j => D.weight (pole.succAbove j))
    (fun j => (D.atom pole ⬝ᵥ D.atom (pole.succAbove j)) ^ 2) y
    (D.weight pole * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1)
      / (1 - D.weight pole))
    (leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2)
    (fun j => sq_nonneg _) hsymm hnonneg hload htilt
    (sum_succAbove_weight_mul_sq_pairing D pole).le
  have hS : ∑ i, ∑ j ∈ Finset.univ.erase i, y i j
      = (∑ i, ∑ j ∈ Finset.univ.erase i,
          if Dominates E {i, j}
            then D.weight (pole.succAbove i) * D.weight (pole.succAbove j) else 0)
        / (1 - D.weight pole) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
  have hpos : 0 < (1 - D.weight pole) * (1 - D.weight pole) := mul_pos hslack hslack
  rw [hS, div_mul_div_comm, div_le_iff₀ hpos] at hlaw
  calc (∑ i, ∑ j ∈ Finset.univ.erase i,
          if Dominates E {i, j}
            then D.weight (pole.succAbove i) * D.weight (pole.succAbove j) else 0)
        * (D.weight pole * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1))
      ≤ 2 * (leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2)
          * ((1 - D.weight pole) * (1 - D.weight pole)) := hlaw
    _ = 2 * (1 - D.weight pole) ^ 2
          * (leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2) := by
          ring

/-! ## 5. The cross-pair matchings of the `(2,2,1)` pattern -/

/-- **THE BALANCED MATCHING.**  Five weights in classes `{a,b}`, `{c,d}`,
`{f}`, no class heavier than the other two together.  If the eight cross
pairs read at least the budget and the weighted readings total at most the
row, then half the total weight times the budget is at most the row. -/
theorem crossPair_matching_balanced {ta tb tc td tf Qa Qb Qc Qd Qf budget row : ℝ}
    (hta : 0 < ta) (htb : 0 < tb) (htc : 0 < tc) (htd : 0 < td)
    (hac : budget ≤ Qa + Qc) (had : budget ≤ Qa + Qd) (hbc : budget ≤ Qb + Qc)
    (hbd : budget ≤ Qb + Qd) (haf : budget ≤ Qa + Qf) (hbf : budget ≤ Qb + Qf)
    (hcf : budget ≤ Qc + Qf) (hdf : budget ≤ Qd + Qf)
    (hrow : ta * Qa + tb * Qb + tc * Qc + td * Qd + tf * Qf ≤ row)
    (hbal1 : ta + tb ≤ tc + td + tf) (hbal2 : tc + td ≤ ta + tb + tf)
    (hbal3 : tf ≤ ta + tb + tc + td) :
    (ta + tb + tc + td + tf) / 2 * budget ≤ row := by
  have hx12 : 0 ≤ (ta + tb + tc + td - tf) / 2 := by linarith
  have hx13 : 0 ≤ (ta + tb + tf - tc - td) / 2 := by linarith
  have hx23 : 0 ≤ (tc + td + tf - ta - tb) / 2 := by linarith
  have hT : 0 < (ta + tb) * (tc + td) := by positivity
  have key : 0 ≤
      (ta + tb + tc + td - tf) / 2 * ta * tc * (Qa + Qc - budget)
      + (ta + tb + tc + td - tf) / 2 * ta * td * (Qa + Qd - budget)
      + (ta + tb + tc + td - tf) / 2 * tb * tc * (Qb + Qc - budget)
      + (ta + tb + tc + td - tf) / 2 * tb * td * (Qb + Qd - budget)
      + (ta + tb + tf - tc - td) / 2 * ta * (tc + td) * (Qa + Qf - budget)
      + (ta + tb + tf - tc - td) / 2 * tb * (tc + td) * (Qb + Qf - budget)
      + (tc + td + tf - ta - tb) / 2 * tc * (ta + tb) * (Qc + Qf - budget)
      + (tc + td + tf - ta - tb) / 2 * td * (ta + tb) * (Qd + Qf - budget) := by
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg hx12 hta.le) htc.le) (sub_nonneg.mpr hac)
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg hx12 hta.le) htd.le) (sub_nonneg.mpr had)
    have h3 := mul_nonneg (mul_nonneg (mul_nonneg hx12 htb.le) htc.le) (sub_nonneg.mpr hbc)
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg hx12 htb.le) htd.le) (sub_nonneg.mpr hbd)
    have h5 := mul_nonneg (mul_nonneg (mul_nonneg hx13 hta.le) (by linarith : 0 ≤ tc + td))
      (sub_nonneg.mpr haf)
    have h6 := mul_nonneg (mul_nonneg (mul_nonneg hx13 htb.le) (by linarith : 0 ≤ tc + td))
      (sub_nonneg.mpr hbf)
    have h7 := mul_nonneg (mul_nonneg (mul_nonneg hx23 htc.le) (by linarith : 0 ≤ ta + tb))
      (sub_nonneg.mpr hcf)
    have h8 := mul_nonneg (mul_nonneg (mul_nonneg hx23 htd.le) (by linarith : 0 ≤ ta + tb))
      (sub_nonneg.mpr hdf)
    linarith
  have hident :
      (ta + tb + tc + td - tf) / 2 * ta * tc * (Qa + Qc - budget)
      + (ta + tb + tc + td - tf) / 2 * ta * td * (Qa + Qd - budget)
      + (ta + tb + tc + td - tf) / 2 * tb * tc * (Qb + Qc - budget)
      + (ta + tb + tc + td - tf) / 2 * tb * td * (Qb + Qd - budget)
      + (ta + tb + tf - tc - td) / 2 * ta * (tc + td) * (Qa + Qf - budget)
      + (ta + tb + tf - tc - td) / 2 * tb * (tc + td) * (Qb + Qf - budget)
      + (tc + td + tf - ta - tb) / 2 * tc * (ta + tb) * (Qc + Qf - budget)
      + (tc + td + tf - ta - tb) / 2 * td * (ta + tb) * (Qd + Qf - budget)
      = (ta + tb) * (tc + td) * (ta * Qa + tb * Qb + tc * Qc + td * Qd + tf * Qf)
        - (ta + tb) * (tc + td) * ((ta + tb + tc + td + tf) / 2 * budget) := by ring
  have hmul : (ta + tb) * (tc + td) * ((ta + tb + tc + td + tf) / 2 * budget)
      ≤ (ta + tb) * (tc + td) * row := by
    have := mul_le_mul_of_nonneg_left hrow hT.le
    linarith
  exact le_of_mul_le_mul_left hmul hT

/-- **THE MATCHING INTO A HEAVY PAIR CLASS.**  If the class `{a,b}` weighs
at least the other three atoms together, the matching of those atoms into
the class gives the bound with mass `tc + td + tf`. -/
theorem crossPair_matching_heavy {ta tb tc td tf Qa Qb Qc Qd Qf budget row : ℝ}
    (hta : 0 < ta) (htb : 0 < tb) (htc : 0 < tc) (htd : 0 < td) (htf : 0 < tf)
    (hQa : 0 ≤ Qa) (hQb : 0 ≤ Qb)
    (hac : budget ≤ Qa + Qc) (had : budget ≤ Qa + Qd) (haf : budget ≤ Qa + Qf)
    (hbc : budget ≤ Qb + Qc) (hbd : budget ≤ Qb + Qd) (hbf : budget ≤ Qb + Qf)
    (hrow : ta * Qa + tb * Qb + tc * Qc + td * Qd + tf * Qf ≤ row)
    (hheavy : tc + td + tf ≤ ta + tb) :
    (tc + td + tf) * budget ≤ row := by
  have hT : 0 < ta + tb := by linarith
  have key : 0 ≤ ta * tc * (Qa + Qc - budget) + ta * td * (Qa + Qd - budget)
      + ta * tf * (Qa + Qf - budget) + tb * tc * (Qb + Qc - budget)
      + tb * td * (Qb + Qd - budget) + tb * tf * (Qb + Qf - budget) := by
    have h1 := mul_nonneg (mul_nonneg hta.le htc.le) (sub_nonneg.mpr hac)
    have h2 := mul_nonneg (mul_nonneg hta.le htd.le) (sub_nonneg.mpr had)
    have h3 := mul_nonneg (mul_nonneg hta.le htf.le) (sub_nonneg.mpr haf)
    have h4 := mul_nonneg (mul_nonneg htb.le htc.le) (sub_nonneg.mpr hbc)
    have h5 := mul_nonneg (mul_nonneg htb.le htd.le) (sub_nonneg.mpr hbd)
    have h6 := mul_nonneg (mul_nonneg htb.le htf.le) (sub_nonneg.mpr hbf)
    linarith
  have hident : ta * tc * (Qa + Qc - budget) + ta * td * (Qa + Qd - budget)
      + ta * tf * (Qa + Qf - budget) + tb * tc * (Qb + Qc - budget)
      + tb * td * (Qb + Qd - budget) + tb * tf * (Qb + Qf - budget)
      = (tc + td + tf) * (ta * Qa + tb * Qb) + (ta + tb) * (tc * Qc + td * Qd + tf * Qf)
        - (ta + tb) * ((tc + td + tf) * budget) := by ring
  have hslack : (tc + td + tf) * (ta * Qa + tb * Qb) ≤ (ta + tb) * (ta * Qa + tb * Qb) :=
    mul_le_mul_of_nonneg_right hheavy (by positivity)
  have hmul : (ta + tb) * ((tc + td + tf) * budget) ≤ (ta + tb) * row := by
    have := mul_le_mul_of_nonneg_left hrow hT.le
    linarith
  exact le_of_mul_le_mul_left hmul hT

/-- **THE MATCHING INTO A HEAVY SINGLETON.**  If the singleton `{f}` weighs
at least the four other atoms together, the matching of those atoms into
`f` gives the bound with mass `ta + tb + tc + td`. -/
theorem crossPair_matching_heavyThird {ta tb tc td tf Qa Qb Qc Qd Qf budget row : ℝ}
    (hta : 0 < ta) (htb : 0 < tb) (htc : 0 < tc) (htd : 0 < td) (hQf : 0 ≤ Qf)
    (haf : budget ≤ Qa + Qf) (hbf : budget ≤ Qb + Qf) (hcf : budget ≤ Qc + Qf)
    (hdf : budget ≤ Qd + Qf)
    (hrow : ta * Qa + tb * Qb + tc * Qc + td * Qd + tf * Qf ≤ row)
    (hheavy : ta + tb + tc + td ≤ tf) :
    (ta + tb + tc + td) * budget ≤ row := by
  have key : 0 ≤ ta * (Qa + Qf - budget) + tb * (Qb + Qf - budget)
      + tc * (Qc + Qf - budget) + td * (Qd + Qf - budget) := by
    have h1 := mul_nonneg hta.le (sub_nonneg.mpr haf)
    have h2 := mul_nonneg htb.le (sub_nonneg.mpr hbf)
    have h3 := mul_nonneg htc.le (sub_nonneg.mpr hcf)
    have h4 := mul_nonneg htd.le (sub_nonneg.mpr hdf)
    linarith
  have hslack : (ta + tb + tc + td) * Qf ≤ tf * Qf := mul_le_mul_of_nonneg_right hheavy hQf
  linarith

/-! ## 6. The threshold at a tie-branch pole -/

/-- **THE MATCHING THRESHOLD AT A TIE-BRANCH POLE.**  At a primitive `(6,3)`
tie, a long pole whose planar design is a rank-two tie carries the `(2,2,1)`
pattern `{a,b}`, `{c,d}`, `{f}`, and its eight cross pairs all pay the
budget.  If no class holds more than half of the remaining weight, the
perfect fractional matching gives `3 t_e l_e <= 2 + t_e`.  If one class
holds more than half, the matching into that class gives
`(1 - t_e - T) t_e (l_e - 1) <= (1 - t_e)(1 - t_e l_e)` with `T` the class
weight. -/
theorem tieBranch_pole_threshold (D : WeightedDesign 6 3)
    (hprim : IsPrimitiveDesign D) (htie : IsTie D) {pole : Fin 6}
    (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (htieE : IsTie (polarPlanarDesignAt D hlong)) :
    ∃ a b c d f : Fin 5,
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ f ∧ c ≠ d ∧ c ≠ f ∧ d ≠ f)
      ∧ tripleBracket (D.atom pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) = 0
      ∧ tripleBracket (D.atom pole) (D.atom (pole.succAbove c)) (D.atom (pole.succAbove d)) = 0
      ∧ (3 * D.weight pole * leverageOf (D.atom pole) ≤ 2 + D.weight pole
        ∨ ((1 - D.weight pole) / 2
              < D.weight (pole.succAbove a) + D.weight (pole.succAbove b)
            ∧ (1 - D.weight pole - (D.weight (pole.succAbove a) + D.weight (pole.succAbove b)))
                * D.weight pole * (leverageOf (D.atom pole) - 1)
              ≤ (1 - D.weight pole) * (1 - D.weight pole * leverageOf (D.atom pole)))
        ∨ ((1 - D.weight pole) / 2
              < D.weight (pole.succAbove c) + D.weight (pole.succAbove d)
            ∧ (1 - D.weight pole - (D.weight (pole.succAbove c) + D.weight (pole.succAbove d)))
                * D.weight pole * (leverageOf (D.atom pole) - 1)
              ≤ (1 - D.weight pole) * (1 - D.weight pole * leverageOf (D.atom pole)))
        ∨ ((1 - D.weight pole) / 2 < D.weight (pole.succAbove f)
            ∧ (1 - D.weight pole - D.weight (pole.succAbove f))
                * D.weight pole * (leverageOf (D.atom pole) - 1)
              ≤ (1 - D.weight pole) * (1 - D.weight pole * leverageOf (D.atom pole)))) := by
  classical
  set E := polarPlanarDesignAt D hlong with hE
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, hab0, hcd0⟩ :=
    two_coplanar_pairs_of_polarPlanarDesignAt_isTie D hprim htie hlong htieE
  -- the fifth label
  have hnotA4 : a ∉ ({b, c, d} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac, had⟩
  have hnotB4 : b ∉ ({c, d} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hbc, hbd⟩
  have hcard4 : ({a, b, c, d} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnotA4,
      Finset.card_insert_of_notMem hnotB4, Finset.card_pair hcd]
    norm_num
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard4
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
  obtain ⟨hfa, hfb, hfc, hfd⟩ := hf
  have haf : a ≠ f := fun h => hfa h.symm
  have hbf : b ≠ f := fun h => hfb h.symm
  have hcf : c ≠ f := fun h => hfc h.symm
  have hdf : d ≠ f := fun h => hfd h.symm
  -- the class structure
  have hcap : ∀ x : Fin 5, (rankTwoParallelClass E x).card ≤ 2 :=
    parallelClass_card_le_two_of_polarPlanarDesignAt_isTie D hprim htie hlong htieE
  have hsym : ∀ x y : Fin 5, y ∈ rankTwoParallelClass E x → x ∈ rankTwoParallelClass E y := by
    intro x y h
    rw [mem_parallelClass_iff] at h ⊢
    unfold pairBracket at h ⊢
    linear_combination -h
  have hbmem : b ∈ rankTwoParallelClass E a :=
    (mem_parallelClass_polarPlanarDesignAt_iff D hlong a b).mpr hab0
  have hdmem : d ∈ rankTwoParallelClass E c :=
    (mem_parallelClass_polarPlanarDesignAt_iff D hlong c d).mpr hcd0
  have hamem : a ∈ rankTwoParallelClass E b := hsym a b hbmem
  have hcmem : c ∈ rankTwoParallelClass E d := hsym c d hdmem
  have hthree : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      y ∈ rankTwoParallelClass E x → z ∈ rankTwoParallelClass E x → False := by
    intro x y z hxy hxz hyz hy hz
    have hsub : ({x, y, z} : Finset (Fin 5)) ⊆ rankTwoParallelClass E x := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact self_mem_parallelClass E _
      · exact hy
      · exact hz
    have hcard := Finset.card_le_card hsub
    have hnot : x ∉ ({y, z} : Finset (Fin 5)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy, hxz⟩
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hyz] at hcard
    have := hcap x
    omega
  -- every cross pair dominates the planar design
  have hdom : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → y ∈ rankTwoParallelClass E x →
      Dominates E {x, z} := by
    intro x y z hxy hxz hyz hy
    refine (dominates_pair_iff_pairBracket_ne_zero E (by norm_num) htieE hxz).mpr ?_
    intro h0
    exact hthree x y z hxy hxz hyz hy ((mem_parallelClass_iff E x z).mpr h0)
  have dom_ac := hdom a b c hab hac hbc hbmem
  have dom_ad := hdom a b d hab had hbd hbmem
  have dom_bc := hdom b a c hab.symm hbc hac hamem
  have dom_bd := hdom b a d hab.symm hbd had hamem
  have dom_af := hdom a b f hab haf hbf hbmem
  have dom_bf := hdom b a f hab.symm hbf haf hamem
  have dom_cf := hdom c d f hcd hcf hdf hdmem
  have dom_df := hdom d c f hcd.symm hdf hcf hcmem
  -- the tilt budget on every dominating pair
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hne : (1 - D.weight pole) ≠ 0 := hslack.ne'
  have hl1 : 1 < leverageOf (D.atom pole) := by
    rw [← dotProduct_self_eq_leverage]
    exact hlong
  have hlpos : 0 < leverageOf (D.atom pole) := by linarith
  have hQ : ∀ x y : Fin 5, x ≠ y → Dominates E {x, y} →
      D.weight pole / (1 - D.weight pole) * leverageOf (D.atom pole)
          * (leverageOf (D.atom pole) - 1)
        ≤ (D.atom pole ⬝ᵥ D.atom (pole.succAbove x)) ^ 2
          + (D.atom pole ⬝ᵥ D.atom (pole.succAbove y)) ^ 2 := by
    intro x y hxy hxy'
    have h := tilt_ge_of_dominates_planar_pair_of_isTie D htie hlong hxy hxy'
    rw [dotProduct_self_eq_leverage, dotProduct_comm (D.atom (pole.succAbove x)),
      dotProduct_comm (D.atom (pole.succAbove y))] at h
    exact h
  have tac := hQ a c hac dom_ac
  have tad := hQ a d had dom_ad
  have tbc := hQ b c hbc dom_bc
  have tbd := hQ b d hbd dom_bd
  have taf := hQ a f haf dom_af
  have tbf := hQ b f hbf dom_bf
  have tcf := hQ c f hcf dom_cf
  have tdf := hQ d f hdf dom_df
  -- the five-label sums
  have hnotA : a ∉ ({b, c, d, f} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac, had, haf⟩
  have hnotB : b ∉ ({c, d, f} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hbc, hbd, hbf⟩
  have hnotC : c ∉ ({d, f} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hcd, hcf⟩
  have hnotD : d ∉ ({f} : Finset (Fin 5)) := by
    simp only [Finset.mem_singleton]
    exact hdf
  have hcard5 : ({a, b, c, d, f} : Finset (Fin 5)).card = 5 := by
    rw [Finset.card_insert_of_notMem hnotA, Finset.card_insert_of_notMem hnotB,
      Finset.card_insert_of_notMem hnotC, Finset.card_insert_of_notMem hnotD,
      Finset.card_singleton]
  have huniv : ({a, b, c, d, f} : Finset (Fin 5)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard5, Fintype.card_fin])
  have hsum5 : ∀ g : Fin 5 → ℝ, ∑ j, g j = g a + g b + g c + g d + g f := by
    intro g
    rw [← huniv, Finset.sum_insert hnotA, Finset.sum_insert hnotB, Finset.sum_insert hnotC,
      Finset.sum_insert hnotD, Finset.sum_singleton]
    ring
  have hw5 : ∑ j : Fin 5, D.weight (pole.succAbove j)
      = D.weight (pole.succAbove a) + D.weight (pole.succAbove b) + D.weight (pole.succAbove c)
        + D.weight (pole.succAbove d) + D.weight (pole.succAbove f) := hsum5 _
  have hwsum : D.weight (pole.succAbove a) + D.weight (pole.succAbove b)
      + D.weight (pole.succAbove c) + D.weight (pole.succAbove d) + D.weight (pole.succAbove f)
      = 1 - D.weight pole := by
    rw [← hw5]
    exact sum_succAbove_weight D pole
  have hq5 : ∑ j : Fin 5, D.weight (pole.succAbove j)
        * (D.atom pole ⬝ᵥ D.atom (pole.succAbove j)) ^ 2
      = D.weight (pole.succAbove a) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove a)) ^ 2
        + D.weight (pole.succAbove b) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove b)) ^ 2
        + D.weight (pole.succAbove c) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove c)) ^ 2
        + D.weight (pole.succAbove d) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove d)) ^ 2
        + D.weight (pole.succAbove f) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove f)) ^ 2 :=
    hsum5 _
  have hrow5 : D.weight (pole.succAbove a) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove a)) ^ 2
        + D.weight (pole.succAbove b) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove b)) ^ 2
        + D.weight (pole.succAbove c) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove c)) ^ 2
        + D.weight (pole.succAbove d) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove d)) ^ 2
        + D.weight (pole.succAbove f) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove f)) ^ 2
      ≤ leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2 := by
    rw [← hq5]
    exact (sum_succAbove_weight_mul_sq_pairing D pole).le
  -- the budget in its two forms
  have hdiv : (1 - D.weight pole) * (D.weight pole / (1 - D.weight pole)) = D.weight pole := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hne
  -- the heavy-class conversion
  have hconvert : ∀ X : ℝ,
      X * (D.weight pole / (1 - D.weight pole) * leverageOf (D.atom pole)
          * (leverageOf (D.atom pole) - 1))
        ≤ leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2 →
      X * D.weight pole * (leverageOf (D.atom pole) - 1)
        ≤ (1 - D.weight pole) * (1 - D.weight pole * leverageOf (D.atom pole)) := by
    intro X hk
    have hm := mul_le_mul_of_nonneg_left hk hslack.le
    have hk2 : X * D.weight pole * (leverageOf (D.atom pole) - 1) * leverageOf (D.atom pole)
        ≤ (1 - D.weight pole) * (1 - D.weight pole * leverageOf (D.atom pole))
          * leverageOf (D.atom pole) := by
      calc X * D.weight pole * (leverageOf (D.atom pole) - 1) * leverageOf (D.atom pole)
          = ((1 - D.weight pole) * (D.weight pole / (1 - D.weight pole)))
              * (X * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1)) := by
            rw [hdiv]
            ring
        _ = (1 - D.weight pole) * (X * (D.weight pole / (1 - D.weight pole)
              * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1))) := by ring
        _ ≤ (1 - D.weight pole)
              * (leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2) := hm
        _ = (1 - D.weight pole) * (1 - D.weight pole * leverageOf (D.atom pole))
              * leverageOf (D.atom pole) := by ring
    exact le_of_mul_le_mul_right hk2 hlpos
  refine ⟨a, b, c, d, f, ⟨hab, hac, had, haf, hbc, hbd, hbf, hcd, hcf, hdf⟩, hab0, hcd0, ?_⟩
  by_cases hA : (1 - D.weight pole) / 2 < D.weight (pole.succAbove a) + D.weight (pole.succAbove b)
  · right; left
    refine ⟨hA, ?_⟩
    have hk := crossPair_matching_heavy (D.weight_pos _) (D.weight_pos _) (D.weight_pos _)
      (D.weight_pos _) (D.weight_pos _) (sq_nonneg _) (sq_nonneg _)
      tac tad taf tbc tbd tbf hrow5 (by linarith)
    have hX : D.weight (pole.succAbove c) + D.weight (pole.succAbove d) + D.weight (pole.succAbove f)
        = 1 - D.weight pole - (D.weight (pole.succAbove a) + D.weight (pole.succAbove b)) := by
      linarith
    rw [hX] at hk
    exact hconvert _ hk
  by_cases hC : (1 - D.weight pole) / 2 < D.weight (pole.succAbove c) + D.weight (pole.succAbove d)
  · right; right; left
    refine ⟨hC, ?_⟩
    have tca : D.weight pole / (1 - D.weight pole) * leverageOf (D.atom pole)
          * (leverageOf (D.atom pole) - 1)
        ≤ (D.atom pole ⬝ᵥ D.atom (pole.succAbove c)) ^ 2
          + (D.atom pole ⬝ᵥ D.atom (pole.succAbove a)) ^ 2 := by linarith [tac]
    have tcb : D.weight pole / (1 - D.weight pole) * leverageOf (D.atom pole)
          * (leverageOf (D.atom pole) - 1)
        ≤ (D.atom pole ⬝ᵥ D.atom (pole.succAbove c)) ^ 2
          + (D.atom pole ⬝ᵥ D.atom (pole.succAbove b)) ^ 2 := by linarith [tbc]
    have tda : D.weight pole / (1 - D.weight pole) * leverageOf (D.atom pole)
          * (leverageOf (D.atom pole) - 1)
        ≤ (D.atom pole ⬝ᵥ D.atom (pole.succAbove d)) ^ 2
          + (D.atom pole ⬝ᵥ D.atom (pole.succAbove a)) ^ 2 := by linarith [tad]
    have tdb : D.weight pole / (1 - D.weight pole) * leverageOf (D.atom pole)
          * (leverageOf (D.atom pole) - 1)
        ≤ (D.atom pole ⬝ᵥ D.atom (pole.succAbove d)) ^ 2
          + (D.atom pole ⬝ᵥ D.atom (pole.succAbove b)) ^ 2 := by linarith [tbd]
    have hrow' : D.weight (pole.succAbove c) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove c)) ^ 2
          + D.weight (pole.succAbove d) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove d)) ^ 2
          + D.weight (pole.succAbove a) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove a)) ^ 2
          + D.weight (pole.succAbove b) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove b)) ^ 2
          + D.weight (pole.succAbove f) * (D.atom pole ⬝ᵥ D.atom (pole.succAbove f)) ^ 2
        ≤ leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2 := by
      linarith [hrow5]
    have hk := crossPair_matching_heavy (D.weight_pos (pole.succAbove c))
      (D.weight_pos (pole.succAbove d)) (D.weight_pos (pole.succAbove a))
      (D.weight_pos (pole.succAbove b)) (D.weight_pos (pole.succAbove f))
      (sq_nonneg _) (sq_nonneg _) tca tcb tcf tda tdb tdf hrow' (by linarith)
    have hX : D.weight (pole.succAbove a) + D.weight (pole.succAbove b) + D.weight (pole.succAbove f)
        = 1 - D.weight pole - (D.weight (pole.succAbove c) + D.weight (pole.succAbove d)) := by
      linarith
    rw [hX] at hk
    exact hconvert _ hk
  by_cases hF : (1 - D.weight pole) / 2 < D.weight (pole.succAbove f)
  · right; right; right
    refine ⟨hF, ?_⟩
    have hk := crossPair_matching_heavyThird (D.weight_pos _) (D.weight_pos _) (D.weight_pos _)
      (D.weight_pos _) (sq_nonneg _) taf tbf tcf tdf hrow5 (by linarith)
    have hX : D.weight (pole.succAbove a) + D.weight (pole.succAbove b) + D.weight (pole.succAbove c)
        + D.weight (pole.succAbove d) = 1 - D.weight pole - D.weight (pole.succAbove f) := by
      linarith
    rw [hX] at hk
    exact hconvert _ hk
  -- the balanced case
  left
  push Not at hA hC hF
  have hk := crossPair_matching_balanced (D.weight_pos _) (D.weight_pos _) (D.weight_pos _)
    (D.weight_pos _) tac tad tbc tbd taf tbf tcf tdf hrow5 (by linarith) (by linarith)
    (by linarith)
  rw [hwsum] at hk
  have hk2 : D.weight pole * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1)
      ≤ 2 * (leverageOf (D.atom pole) - D.weight pole * leverageOf (D.atom pole) ^ 2) := by
    have hform : (1 - D.weight pole) / 2 * (D.weight pole / (1 - D.weight pole)
          * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1))
        = D.weight pole * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1) / 2 := by
      calc (1 - D.weight pole) / 2 * (D.weight pole / (1 - D.weight pole)
            * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1))
          = ((1 - D.weight pole) * (D.weight pole / (1 - D.weight pole)))
              * (leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1)) / 2 := by ring
        _ = D.weight pole * (leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1)) / 2 := by
            rw [hdiv]
        _ = D.weight pole * leverageOf (D.atom pole) * (leverageOf (D.atom pole) - 1) / 2 := by
            ring
    linarith
  have hk3 : D.weight pole * (leverageOf (D.atom pole) - 1)
      ≤ 2 * (1 - D.weight pole * leverageOf (D.atom pole)) := by
    have h' : leverageOf (D.atom pole) * (D.weight pole * (leverageOf (D.atom pole) - 1))
        ≤ leverageOf (D.atom pole) * (2 * (1 - D.weight pole * leverageOf (D.atom pole))) := by
      linarith [hk2]
    exact le_of_mul_le_mul_left h' hlpos
  linarith

end Gtz
