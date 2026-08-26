import Gtz.Wave.CornerGapWindow
import Gtz.Wave.CornerAdjugateWeightCap
import Gtz.Wave.CornerLambdaTwo

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# Two closed regions of the corner gap scale above the wall value two

A CORNER is a dominating triple whose defect has rank one,
`S_C - 1 = lam • u uᵀ`, with `u` a unit vector.  The scalar `lam` is the GAP
SCALE.  The campaign wants `2 < lam` at a boundary system.

## The fence

`Gtz.cornerFloor_obstruction` is a kernel object with two weights at zero.  It
obeys every structural clause of the corner package, at gap scale `5/3`.  No
certificate over the closed simplex `t ≥ 0` gives `2 < lam`.  Each region in
this module has a weight hypothesis that is false at that object.  The two
numbers are in the paragraphs that follow.

## The strict leverage cap

The landed `Gtz.corner_leverage_le` reads `l_a ≤ 1 + lam`, and it is weak.
Under all-heavy the other two inside leverages are each more than one.  The
trace law `Σ_C l = 3 + lam` then makes the cap strict
(`Gtz.corner_leverage_lt_of_allHeavy`).

## Region A, the weight spread

`Gtz.corner_gapScale_floor_concrete` gives an inside label `e` and an outside
label `d` with `1 - t_e - t_d ≤ t_e * lam`.  If `3*t_e + t_d < 1` at that pair,
then `2*t_e < t_e * lam`.  The weight `t_e` is positive, so `2 < lam`
(`Gtz.two_lt_gapScale_of_weight_spread`).  Uniform weights give
`3*(1/6) + 1/6 = 2/3`, and every near-balanced corner is inside the region.
The fence object gives `3*(1/2) + 1/6 = 5/3`, which is not less than one.

## Region B, the heavy slot

`Gtz.corner_leverage_weight_cap` reads `l_x + (1 + lam)*t_x ≤ 2 + lam`, with no
boundary hypothesis.  Below the wall the factor `2 - lam` is nonnegative and
the weight is less than one, so `l_x + 3*t_x ≤ 4`.  One inside atom with
`4 < l_x + 3*t_x` puts the gap scale above two
(`Gtz.two_lt_gapScale_of_heavy_slot`).  The maximum of `l + 3*t` over the
corner triple of the fence object is `19/6`, which is less than four.

## The slack product

`Gtz.corner_offDiagonal_weight_cap` reads the squared inside pairing against
the product of the two diagonal slacks.  The landed `Gtz.corner_pair_sq` gives
that pairing as the product of the two leverage excesses.  The cap becomes a
product law on the excesses (`Gtz.corner_slack_product_ge_excess_product`).
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The strict leverage cap of an all-heavy corner -/

/-- **THE STRICT LEVERAGE CAP.**  At an all-heavy corner no inside leverage
reaches one plus the gap scale.  The landed `Gtz.corner_leverage_le` gives the
weak form from Cauchy-Schwarz.  The strict form comes from the trace law: the
other two inside atoms each use up more than one unit of the total `3 + lam`. -/
theorem corner_leverage_lt_of_allHeavy (D : WeightedDesign m 3) (C : Finset (Fin m))
    (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hheavy : ∀ b ∈ C, 1 < leverageOf (D.atom b))
    {a : Fin m} (ha : a ∈ C) :
    leverageOf (D.atom a) < 1 + lam := by
  classical
  have htotal := corner_sum_leverage D C hcard hunit hgap
  have hsplit : ∑ e ∈ C.erase a, leverageOf (D.atom e) + leverageOf (D.atom a)
      = 3 + lam := by
    rw [Finset.sum_erase_add _ _ ha]; exact htotal
  have hcard0 : (C.erase a).card = C.card - 1 := Finset.card_erase_of_mem ha
  have hcard' : (C.erase a).card = 2 := by omega
  have hne : (C.erase a).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [hcard']; norm_num
  have hconst : ∑ _e ∈ C.erase a, (1 : ℝ) = 2 := by
    rw [Finset.sum_const, hcard']; norm_num
  have hlt : ∑ _e ∈ C.erase a, (1 : ℝ) < ∑ e ∈ C.erase a, leverageOf (D.atom e) :=
    Finset.sum_lt_sum_of_nonempty hne fun e he => hheavy e (Finset.mem_of_mem_erase he)
  rw [hconst] at hlt
  linarith

/-! ## 2. Region A, the weight spread -/

/-- **THE WEIGHT SPREAD REGION.**  At a corner of a `(6,3)` tie, take the
heaviest inside label `e` and the heaviest outside label `d` of the landed
floor.  If three times the inside weight plus the outside weight stays below
one at EVERY such pair, then the gap scale is above two.

Uniform weights give `3*(1/6) + 1/6 = 2/3`, so every near-balanced corner is
inside this region.  The weight-boundary obstruction
`Gtz.cornerFloor_obstruction` gives `3*(1/2) + 1/6 = 5/3` at its own heaviest
inside label, and it is outside this region. -/
theorem two_lt_gapScale_of_weight_spread (D : WeightedDesign 6 3) (htie : IsTie D)
    (C : Finset (Fin 6)) (hcard : C.card = 3)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hspread : ∀ e ∈ C, ∀ d ∈ Cᶜ, 3 * D.weight e + D.weight d < 1) :
    2 < lam := by
  obtain ⟨e, he, d, hd, -, hbound⟩ :=
    corner_gapScale_floor_concrete D htie C hcard hlam hunit hgap
  have hsp := hspread e he d hd
  have hte : 0 < D.weight e := D.weight_pos e
  have hkey : D.weight e * 2 < D.weight e * lam := by linarith
  exact lt_of_mul_lt_mul_left hkey hte.le

/-! ## 3. Region B, the heavy slot -/

/-- **THE HEAVY SLOT REGION.**  One inside atom whose leverage plus three times
its weight is above four puts the gap scale above two.  No tie and no
primitivity.

Below the wall the factor `2 - lam` is nonnegative, and the weight is less than
one, so the landed `Gtz.corner_leverage_weight_cap` reads
`l_x + 3*t_x ≤ (2 + lam) + (2 - lam)*t_x ≤ 4`.  The weight-boundary obstruction
`Gtz.cornerFloor_obstruction` has maximum `19/6` for `l + 3*t` over its corner
triple, and it is outside this region. -/
theorem two_lt_gapScale_of_heavy_slot (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u)
    (hfire : 4 < leverageOf (D.atom x) + 3 * D.weight x) :
    2 < lam := by
  by_contra hcon
  rw [not_lt] at hcon
  have hm : 2 ≤ m := by
    have h1 := x.isLt
    have h2 := y.isLt
    have hv : (x : ℕ) ≠ (y : ℕ) := fun h => hxy (Fin.val_injective h)
    omega
  have hcap := corner_leverage_weight_cap D hxy hxz hyz hlam hunit hgap
  rw [← leverageOf_eq_dotProduct] at hcap
  have hw := weight_lt_one D hm x
  nlinarith [hcap, hw, hcon,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - lam) (by linarith : (0 : ℝ) ≤ 1 - D.weight x)]

/-! ## 4. The slack product against the pair identity -/

/-- **THE SLACK PRODUCT LAW.**  The two diagonal slacks of the corner weight cap
multiply to at least the product of the two leverage excesses they belong to.
The landed `Gtz.corner_offDiagonal_weight_cap` reads the squared inside pairing
against the same product of slacks, and the landed `Gtz.corner_pair_sq` gives
that squared pairing as the product of the two excesses. -/
theorem corner_slack_product_ge_excess_product (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D ({x, y, z} : Finset (Fin m)) - 1 = lam • atomMatrix u) :
    (leverageOf (D.atom y) - 1) * (leverageOf (D.atom z) - 1)
      ≤ (2 + lam - leverageOf (D.atom y) - (1 + lam) * D.weight y)
        * (2 + lam - leverageOf (D.atom z) - (1 + lam) * D.weight z) := by
  have hoff := corner_offDiagonal_weight_cap D hxy hxz hyz hlam hunit hgap
  have hpair := corner_pair_sq D _ (card_triple_eq hxy hxz hyz) hlam hunit hgap
    (by simp : y ∈ ({x, y, z} : Finset (Fin m)))
    (by simp : z ∈ ({x, y, z} : Finset (Fin m))) hyz
  rw [← leverageOf_eq_dotProduct (D.atom y), ← leverageOf_eq_dotProduct (D.atom z),
    hpair] at hoff
  exact hoff

end Gtz
