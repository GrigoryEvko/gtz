/-
# Pair separation in the K4 circuit-incidence branch

In the third branch of
`primitiveTie_enemy_or_partialShell_or_kFourIncidence`, three basis labels
`a,b,c` have three exceptional circuit completions `x,y,z`.  Every other
completion of each basis pair is a weak dominator.

Each of the nine basis--circuit pairs therefore lies inside one of those weak
dominators.  Its pair minor is nonnegative.  This has a useful quantitative
reading: for heavy atoms the squared area of every mixed pair is greater than
one, and under a common leverage cap `L` its normalized squared area is at
least `1/L^2`.  Thus a mixed pair can approach parallelism only by escaping
every leverage cap.
-/
import Gtz.Wave.PositivePairCircuitIncidence
import Gtz.Wave.ComplementPairDeterminantLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- Nonnegative pair minor is exactly the lower area bound
`l_left + l_right - 1 <= area^2`. -/
theorem leverage_sum_sub_one_le_crossNormSq_of_pairGapMinor_nonneg
    {left right : Fin 3 → ℝ}
    (hminor : 0 ≤ pairGapMinor left right) :
    leverageOf left + leverageOf right - 1 ≤ crossNormSq left right := by
  rw [pairGapMinor_eq_crossNormSq] at hminor
  linarith

/-- A nonnegative pair minor between two heavy atoms has squared area
strictly greater than one. -/
theorem one_lt_crossNormSq_of_pairGapMinor_nonneg_of_heavy
    {left right : Fin 3 → ℝ}
    (hleft : 1 < leverageOf left) (hright : 1 < leverageOf right)
    (hminor : 0 ≤ pairGapMinor left right) :
    1 < crossNormSq left right := by
  have harea :=
    leverage_sum_sub_one_le_crossNormSq_of_pairGapMinor_nonneg hminor
  linarith

/-- **BOUNDED LEVERAGE GIVES UNIFORM ANGULAR SEPARATION.**  In division-free
form, `sin^2(angle) >= 1 / cap^2` reads

```
  l_left * l_right <= cap^2 * crossNormSq left right.
```

The slightly weaker hypotheses `1 <= leverage` are sufficient. -/
theorem leverage_product_le_cap_sq_mul_crossNormSq
    {left right : Fin 3 → ℝ} {cap : ℝ}
    (hleftOne : 1 ≤ leverageOf left) (hrightOne : 1 ≤ leverageOf right)
    (hleftCap : leverageOf left ≤ cap) (hrightCap : leverageOf right ≤ cap)
    (hminor : 0 ≤ pairGapMinor left right) :
    leverageOf left * leverageOf right
      ≤ cap ^ 2 * crossNormSq left right := by
  have hleftNonneg : 0 ≤ leverageOf left := by linarith
  have hrightNonneg : 0 ≤ leverageOf right := by linarith
  have hcapNonneg : 0 ≤ cap := le_trans hleftNonneg hleftCap
  have hproductCap : leverageOf left * leverageOf right ≤ cap ^ 2 := by
    calc
      leverageOf left * leverageOf right
          ≤ cap * leverageOf right :=
            mul_le_mul_of_nonneg_right hleftCap hrightNonneg
      _ ≤ cap * cap := mul_le_mul_of_nonneg_left hrightCap hcapNonneg
      _ = cap ^ 2 := by ring
  have hareaOne : 1 ≤ crossNormSq left right := by
    have harea :=
      leverage_sum_sub_one_le_crossNormSq_of_pairGapMinor_nonneg hminor
    linarith
  have hcapArea : cap ^ 2 ≤ cap ^ 2 * crossNormSq left right := by
    nlinarith [sq_nonneg cap,
      mul_nonneg (sq_nonneg cap) (sub_nonneg.mpr hareaOne)]
  exact hproductCap.trans hcapArea

/-- **WEIGHTS THEMSELVES GIVE ANGULAR SEPARATION.**

At any design, two atoms of leverage at least one and nonnegative pair minor
satisfy

```
  (t_left l_left) (t_right l_right) <= |left × right|^2.
```

Since each parenthesized factor is at most one by Parseval, this is exactly
the division-free form of
`sin²(angle) >= t_left t_right`.  No externally chosen leverage cap appears. -/
theorem weightedLeverage_product_le_crossNormSq_of_pairGapMinor_nonneg
    {m : ℕ} (D : WeightedDesign m 3) (left right : Fin m)
    (hleftOne : 1 ≤ leverageOf (D.atom left))
    (hrightOne : 1 ≤ leverageOf (D.atom right))
    (hminor : 0 ≤ pairGapMinor (D.atom left) (D.atom right)) :
    (D.weight left * leverageOf (D.atom left))
        * (D.weight right * leverageOf (D.atom right))
      ≤ crossNormSq (D.atom left) (D.atom right) := by
  have hleftShare := weighted_leverage_le_one D left
  have hrightShare := weighted_leverage_le_one D right
  have hleftShareNonneg :
      0 ≤ D.weight left * leverageOf (D.atom left) :=
    mul_nonneg (D.weight_pos left).le (le_trans zero_le_one hleftOne)
  have hrightShareNonneg :
      0 ≤ D.weight right * leverageOf (D.atom right) :=
    mul_nonneg (D.weight_pos right).le (le_trans zero_le_one hrightOne)
  have hshareProduct :
      (D.weight left * leverageOf (D.atom left))
          * (D.weight right * leverageOf (D.atom right)) ≤ 1 := by
    calc
      (D.weight left * leverageOf (D.atom left))
            * (D.weight right * leverageOf (D.atom right))
          ≤ 1 * (D.weight right * leverageOf (D.atom right)) :=
        mul_le_mul_of_nonneg_right hleftShare hrightShareNonneg
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hrightShare zero_le_one
      _ = 1 := one_mul 1
  have hareaOne : 1 ≤ crossNormSq (D.atom left) (D.atom right) := by
    have harea :=
      leverage_sum_sub_one_le_crossNormSq_of_pairGapMinor_nonneg hminor
    linarith
  exact hshareProduct.trans hareaOne

/-- **THE NINE MIXED PAIRS OF A K4 INCIDENCE ARE NONNEGATIVE.**

`x` is the exceptional completion of `{a,b}`, `y` of `{a,c}`, and `z` of
`{b,c}`.  The other fan dominators place every basis--circuit pair inside a
dominating triple.  No tie or primitivity hypothesis is needed once this
incidence package is supplied. -/
theorem kFourIncidence_mixedPairMinors_nonneg
    (D : WeightedDesign 6 3)
    {a b c x y z : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hfanAB : ∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ x →
      Dominates D {a, b, other})
    (hfanAC : ∀ other : Fin 6, other ≠ a → other ≠ c → other ≠ y →
      Dominates D {a, c, other})
    (hfanBC : ∀ other : Fin 6, other ≠ b → other ≠ c → other ≠ z →
      Dominates D {b, c, other}) :
    0 ≤ pairGapMinor (D.atom a) (D.atom x)
      ∧ 0 ≤ pairGapMinor (D.atom b) (D.atom x)
      ∧ 0 ≤ pairGapMinor (D.atom c) (D.atom x)
      ∧ 0 ≤ pairGapMinor (D.atom a) (D.atom y)
      ∧ 0 ≤ pairGapMinor (D.atom b) (D.atom y)
      ∧ 0 ≤ pairGapMinor (D.atom c) (D.atom y)
      ∧ 0 ≤ pairGapMinor (D.atom a) (D.atom z)
      ∧ 0 ≤ pairGapMinor (D.atom b) (D.atom z)
      ∧ 0 ≤ pairGapMinor (D.atom c) (D.atom z) := by
  have hdomACX : Dominates D {a, c, x} :=
    hfanAC x hxa hxc hxy
  have hdomBCX : Dominates D {b, c, x} :=
    hfanBC x hxb hxc hxz
  have hdomABY : Dominates D {a, b, y} :=
    hfanAB y hya hyb (Ne.symm hxy)
  have hdomBCY : Dominates D {b, c, y} :=
    hfanBC y hyb hyc hyz
  have hdomABZ : Dominates D {a, b, z} :=
    hfanAB z hza hzb (Ne.symm hxz)
  have hdomACZ : Dominates D {a, c, z} :=
    hfanAC z hza hzc (Ne.symm hyz)
  have hdomReorder {first second third p q r : Fin 6}
      (hdom : Dominates D {first, second, third})
      (hset : ({first, second, third} : Finset (Fin 6)) = {p, q, r}) :
      Dominates D {p, q, r} := by
    rw [← hset]
    exact hdom
  have hpairAX : 0 ≤ pairGapMinor (D.atom a) (D.atom x) := by
    apply pairGapMinor_nonneg_of_dominates_triple D a x c
      (Ne.symm hxa) hac hxc
    exact hdomReorder hdomACX (by
      ext label; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hpairBX : 0 ≤ pairGapMinor (D.atom b) (D.atom x) := by
    apply pairGapMinor_nonneg_of_dominates_triple D b x c
      (Ne.symm hxb) hbc hxc
    exact hdomReorder hdomBCX (by
      ext label; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hpairCX : 0 ≤ pairGapMinor (D.atom c) (D.atom x) := by
    apply pairGapMinor_nonneg_of_dominates_triple D c x a
      (Ne.symm hxc) (Ne.symm hac) hxa
    exact hdomReorder hdomACX (by
      ext label; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hpairAY : 0 ≤ pairGapMinor (D.atom a) (D.atom y) := by
    apply pairGapMinor_nonneg_of_dominates_triple D a y b
      (Ne.symm hya) hab hyb
    exact hdomReorder hdomABY (by
      ext label; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hpairBY : 0 ≤ pairGapMinor (D.atom b) (D.atom y) := by
    apply pairGapMinor_nonneg_of_dominates_triple D b y a
      (Ne.symm hyb) (Ne.symm hab) hya
    exact hdomReorder hdomABY (by
      ext label; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hpairCY : 0 ≤ pairGapMinor (D.atom c) (D.atom y) := by
    apply pairGapMinor_nonneg_of_dominates_triple D c y b
      (Ne.symm hyc) (Ne.symm hbc) hyb
    exact hdomReorder hdomBCY (by
      ext label; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hpairAZ : 0 ≤ pairGapMinor (D.atom a) (D.atom z) := by
    apply pairGapMinor_nonneg_of_dominates_triple D a z b
      (Ne.symm hza) hab hzb
    exact hdomReorder hdomABZ (by
      ext label; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hpairBZ : 0 ≤ pairGapMinor (D.atom b) (D.atom z) := by
    apply pairGapMinor_nonneg_of_dominates_triple D b z a
      (Ne.symm hzb) (Ne.symm hab) hza
    exact hdomReorder hdomABZ (by
      ext label; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hpairCZ : 0 ≤ pairGapMinor (D.atom c) (D.atom z) := by
    apply pairGapMinor_nonneg_of_dominates_triple D c z a
      (Ne.symm hzc) (Ne.symm hac) hza
    exact hdomReorder hdomACZ (by
      ext label; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  exact ⟨hpairAX, hpairBX, hpairCX, hpairAY, hpairBY, hpairCY,
    hpairAZ, hpairBZ, hpairCZ⟩

/-- Set-valued interface: every edge between the basis triangle and the
three circuit labels has nonnegative pair minor. -/
theorem kFourIncidence_mixedPairMinor_nonneg_of_mem
    (D : WeightedDesign 6 3)
    {a b c x y z : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hfanAB : ∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ x →
      Dominates D {a, b, other})
    (hfanAC : ∀ other : Fin 6, other ≠ a → other ≠ c → other ≠ y →
      Dominates D {a, c, other})
    (hfanBC : ∀ other : Fin 6, other ≠ b → other ≠ c → other ≠ z →
      Dominates D {b, c, other})
    {basis circuit : Fin 6}
    (hbasis : basis ∈ ({a, b, c} : Finset (Fin 6)))
    (hcircuit : circuit ∈ ({x, y, z} : Finset (Fin 6))) :
    0 ≤ pairGapMinor (D.atom basis) (D.atom circuit) := by
  obtain ⟨hAX, hBX, hCX, hAY, hBY, hCY, hAZ, hBZ, hCZ⟩ :=
    kFourIncidence_mixedPairMinors_nonneg D hab hac hbc
      hxa hxb hxc hya hyb hyc hza hzb hzc hxy hxz hyz
      hfanAB hfanAC hfanBC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hbasis hcircuit
  rcases hbasis with rfl | rfl | rfl <;>
    rcases hcircuit with rfl | rfl | rfl <;> assumption

/-- **THE K4 MIXED EDGES HAVE A WEIGHT-FLOOR ANGULAR GAP.**

At a primitive tie the atoms are heavy.  Therefore every mixed edge of the
K4 circuit incidence satisfies the preceding weight-normalized area bound.
In particular, if both endpoint weights stay above `w`, its squared sine is
at least `w²`; a mixed edge can become parallel only on a weight-collapse
face. -/
theorem kFourIncidence_mixedPair_weightedAngularSeparation
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D)
    {a b c x y z : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hfanAB : ∀ other : Fin 6, other ≠ a → other ≠ b → other ≠ x →
      Dominates D {a, b, other})
    (hfanAC : ∀ other : Fin 6, other ≠ a → other ≠ c → other ≠ y →
      Dominates D {a, c, other})
    (hfanBC : ∀ other : Fin 6, other ≠ b → other ≠ c → other ≠ z →
      Dominates D {b, c, other})
    {basis circuit : Fin 6}
    (hbasis : basis ∈ ({a, b, c} : Finset (Fin 6)))
    (hcircuit : circuit ∈ ({x, y, z} : Finset (Fin 6))) :
    (D.weight basis * leverageOf (D.atom basis))
        * (D.weight circuit * leverageOf (D.atom circuit))
      ≤ crossNormSq (D.atom basis) (D.atom circuit) := by
  have hall := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree
    D hprimitive htie
  have hminor := kFourIncidence_mixedPairMinor_nonneg_of_mem
    D hab hac hbc hxa hxb hxc hya hyb hyc hza hzb hzc hxy hxz hyz
      hfanAB hfanAC hfanBC hbasis hcircuit
  exact weightedLeverage_product_le_crossNormSq_of_pairGapMinor_nonneg
    D basis circuit (hall basis).le (hall circuit).le hminor

end Gtz
