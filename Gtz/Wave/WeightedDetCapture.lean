/-
# The weighted twenty-determinant identity, and the forced capture

This module lands the identity layer and the forced capture of the no-generic
assembly at `(6,3)`.

**The pair-row law is landed.**  Theorem A1 of the assembly is the landed
`Gtz.weighted_tripleGapDet_pairCompl` (`Gtz/Wave/PairComplementBudget.lean`):
for each pair `{a, b}`, the design-weighted total of the gap determinants of
the triples through the pair is a closed form in the pair data alone.  The
polynomial `dTri` of the assembly text is the landed `Gtz.tripleGapDet`, the
bridge `dTri = det(S_T − 1)` is the landed
`Gtz.subsetSum_gapDet_eq_tripleGapDet`, and the all-label row (A1-all) is
the landed `Gtz.sum_weight_mul_tripleGapDet`
(`Gtz/Wave/PlaneShadowPairBridge.lean`).  This module reuses all of them and
lands only the two missing diagonal evaluations (A1-diag).

**The identity** (`Gtz.sum_tripleWeight_mul_gapDet_sixThree`, Theorem A2).
At every `(6,3)` design the triple-weighted total of the twenty gap
determinants is a closed form in the leverage total `L = ∑ ℓ_c`:

  `∑_{|T|=3} τ_T · det(S_T − 1) = −2·(L − 4)` ,   `τ_T = ∑_{c ∈ T} t_c` .

The proof reads the fifteen pair rows once each.  One regrouping through the
label that carries the weight equates the pair total with the triple total:
the two sides are the same sum `∑_r t_r · (total of the triples through r)`.
The aggregate of the fifteen closed right sides closes with two Parseval
readings (`Gtz.parseval_bilinear`), the trace identity
(`Gtz.sum_weighted_leverage`), and the weight normalization.

**The capture** (`Gtz.exists_dependent_of_pairMinorNonneg_of_coMinorNonneg`,
Theorem A3).  At a primitive `(6,3)` tie the two weak minor families force a
DEPENDENT triple: some triple has `Gtz.tripleBracket = 0`.  The chain: the
families give the support law
(`Gtz.supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg`, landed).  If
every triple were independent, the law would make every triple dominate.  A
dominator at a tie has gap determinant exactly zero
(`Gtz.gapDet_eq_zero_of_dominates_of_isTie`, here).  The identity then forces
`L = 4`.  But a primitive tie is all-heavy
(`Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree`, landed), so `L > 6`.
The capture consumes NO generic entry: no stratum Prop, no dominator census.

[NUMERICAL GATE.  At `Gtz.uniformTieDesign` the six leverages are
`5/3, 5/3, 11/3, 11/3, 11/3, 11/3`, total `18`.  Each triple weight `τ_T` is
`3·(1/6) = 1/2`, and the identity reads `−2·(18 − 4) = −28`, so the twenty
raw determinants total `−56`.  Landed below as
`Gtz.sum_tripleWeight_mul_gapDet_uniformTieDesign`.]
-/
import Gtz.Wave.SupportLawChain
import Gtz.Wave.PairComplementBudget
import Gtz.Wave.MixedPolyClosedForm
import Gtz.Wave.PairNormalParseval
import Gtz.Quantitative.UniformWeightTie
import Gtz.Wave.FixtureDebts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. The exact zero of a dominator at a tie -/

/-- **A dominator at a tie has gap determinant exactly zero.**  Domination
gives a positive semidefinite gap, so the determinant is not negative.  A
nonzero determinant would upgrade the gap to positive definite, and the tie
forbids that.  Generic in the size and the rank. -/
theorem gapDet_eq_zero_of_dominates_of_isTie {k : ℕ} (D : WeightedDesign m k)
    (htie : IsTie D) {T : Finset (Fin m)} (hcard : T.card = k)
    (hdom : Dominates D T) : (subsetSum D T - 1).det = 0 := by
  by_contra hne
  exact htie.2 T hcard (hdom.posDef_iff_det_ne_zero.mpr hne)

/-! ## 2. The two Parseval readings of a squared pairing -/

/-- **Parseval at a fixed left probe.**  The weighted squared pairings of one
atom against the design total the leverage of that atom.  The weight is on
the summed index. -/
theorem sum_weight_mul_sq_pairing_right (D : WeightedDesign m 3) (a : Fin m) :
    ∑ b, D.weight b * (D.atom a ⬝ᵥ D.atom b) ^ 2 = leverageOf (D.atom a) := by
  have hsq : ∀ b : Fin m, D.weight b * (D.atom a ⬝ᵥ D.atom b) ^ 2
      = D.weight b * ((D.atom b ⬝ᵥ D.atom a) * (D.atom b ⬝ᵥ D.atom a)) := fun b => by
    rw [dotProduct_comm (D.atom a) (D.atom b), sq]
  rw [Finset.sum_congr rfl fun b _ => hsq b,
    parseval_bilinear D (D.atom a) (D.atom a), dotProduct_self_eq_leverage]

/-- **Parseval at a fixed right probe.**  The same law with the weight on the
first slot of the pairing. -/
theorem sum_weight_mul_sq_pairing_left (D : WeightedDesign m 3) (b : Fin m) :
    ∑ a, D.weight a * (D.atom a ⬝ᵥ D.atom b) ^ 2 = leverageOf (D.atom b) := by
  have hsq : ∀ a : Fin m, D.weight a * (D.atom a ⬝ᵥ D.atom b) ^ 2
      = D.weight a * ((D.atom a ⬝ᵥ D.atom b) * (D.atom a ⬝ᵥ D.atom b)) := fun a => by
    rw [sq]
  rw [Finset.sum_congr rfl fun a _ => hsq a,
    parseval_bilinear D (D.atom b) (D.atom b), dotProduct_self_eq_leverage]

/-! ## 3. The regrouping: pair total and triple total are one label sum

Both totals equal the middle form `∑_r t_r · (total over the triples through
`r`)`.  The extraction engine is the landed
`Gtz.sum_powersetCard_three_filter_mem`. -/

/-- **The triple total regroups through the weighted label.**  The
triple-weighted determinant total is the label sum of the per-label triple
totals. -/
theorem sum_tripleWeight_mul_gapDet_regroup (D : WeightedDesign m 3) :
    ∑ T ∈ Finset.univ.powersetCard 3,
        (∑ c ∈ T, D.weight c) * (subsetSum D T - 1).det
      = ∑ r, D.weight r * ∑ S ∈ (Finset.univ.erase r).powersetCard 2,
          (subsetSum D (insert r S) - 1).det := by
  classical
  have hstep : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
      (∑ c ∈ T, D.weight c) * (subsetSum D T - 1).det
        = ∑ r, (if r ∈ T then D.weight r * (subsetSum D T - 1).det else 0) := by
    intro T _
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpull : ∀ T : Finset (Fin m),
      (if r ∈ T then D.weight r * (subsetSum D T - 1).det else 0)
        = D.weight r * (if r ∈ T then (subsetSum D T - 1).det else 0) := fun T => by
    rw [mul_ite, mul_zero]
  rw [Finset.sum_congr rfl fun T _ => hpull T, ← Finset.mul_sum,
    sum_powersetCard_three_filter_mem (Finset.mem_univ r)]

/-- **The pair total regroups through the weighted outsider.**  The pair sum
of the weighted outside determinants is the same label sum. -/
theorem sum_pairCompl_weight_mul_gapDet_regroup (D : WeightedDesign m 3) :
    ∑ P ∈ Finset.univ.powersetCard 2,
        ∑ r ∈ Pᶜ, D.weight r * (subsetSum D (insert r P) - 1).det
      = ∑ r, D.weight r * ∑ S ∈ (Finset.univ.erase r).powersetCard 2,
          (subsetSum D (insert r S) - 1).det := by
  classical
  have hstep : ∀ P ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
      (∑ r ∈ Pᶜ, D.weight r * (subsetSum D (insert r P) - 1).det)
        = ∑ r, (if r ∈ Pᶜ
            then D.weight r * (subsetSum D (insert r P) - 1).det else 0) := by
    intro P _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpull : ∀ P : Finset (Fin m),
      (if r ∈ Pᶜ then D.weight r * (subsetSum D (insert r P) - 1).det else 0)
        = D.weight r * (if r ∈ Pᶜ
            then (subsetSum D (insert r P) - 1).det else 0) := fun P => by
    rw [mul_ite, mul_zero]
  have hfilter : ((Finset.univ.powersetCard 2).filter
        fun P : Finset (Fin m) => r ∈ Pᶜ)
      = (Finset.univ.erase r).powersetCard 2 := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_compl,
      Finset.subset_erase]
    tauto
  rw [Finset.sum_congr rfl fun P _ => hpull P, ← Finset.mul_sum,
    ← Finset.sum_filter, hfilter]

/-- The pair doubling, at the pair total.  The unordered pair sum doubles to
the ordered double sum, through the landed
`Gtz.two_mul_sum_powersetCard_two`. -/
theorem two_mul_sum_pairCompl_weight_mul_gapDet (D : WeightedDesign m 3) :
    2 * ∑ P ∈ Finset.univ.powersetCard 2,
        ∑ r ∈ Pᶜ, D.weight r * (subsetSum D (insert r P) - 1).det
      = ∑ a, ∑ b ∈ Finset.univ.erase a,
          ∑ r ∈ (insert a ({b} : Finset (Fin m)))ᶜ,
            D.weight r * (subsetSum D (insert r (insert a {b})) - 1).det :=
  two_mul_sum_powersetCard_two Finset.univ
    (fun P => ∑ r ∈ Pᶜ, D.weight r * (subsetSum D (insert r P) - 1).det)

/-! ## 4. The pair row, read by the landed budget -/

/-- **One ordered pair row.**  For distinct labels the weighted outside
determinant total is the landed pair budget: the pair minor against the pair
weight, less the two crossed excesses.  The determinant enters through the
landed bridge `Gtz.subsetSum_gapDet_eq_tripleGapDet`. -/
theorem pairCompl_weight_mul_gapDet_eq_pairBudget (D : WeightedDesign m 3)
    {a b : Fin m} (hab : a ≠ b) :
    ∑ r ∈ (insert a ({b} : Finset (Fin m)))ᶜ,
        D.weight r * (subsetSum D (insert r (insert a {b})) - 1).det
      = 2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
        - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
        - (leverageOf (D.atom b) - 1) * (1 - D.weight a) := by
  classical
  rw [← weighted_tripleGapDet_pairCompl D hab]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ∉ (insert a ({b} : Finset (Fin m))) := Finset.mem_compl.mp hr
  have hra : r ≠ a := fun h => hr' (by rw [h]; exact Finset.mem_insert_self a {b})
  have hrb : r ≠ b := fun h =>
    hr' (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  congr 1
  have hset : insert r (insert a ({b} : Finset (Fin m))) = {a, b, r} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset, subsetSum_gapDet_eq_tripleGapDet D a b r hab (Ne.symm hra) (Ne.symm hrb)]

/-! ## 4b. The diagonals of the pair row (A1-diag)

The all-label pair row (A1-all) is LANDED: `Gtz.sum_weight_mul_tripleGapDet`
(`Gtz/Wave/PlaneShadowPairBridge.lean`) gives
`∑_r t_r · tripleGapDet(g_a, g_b, g_r) = 2 − ℓ_a − ℓ_b` with no distinctness
hypothesis.  The two diagonal evaluations of `Gtz.tripleGapDet` connect that
full row to the landed complement row `Gtz.weighted_tripleGapDet_pairCompl`.
They are fresh: no repeated-slot evaluation exists in the tree. -/

/-- **The left diagonal of the triple gap determinant (A1-diag).**  At the
repeated first atom the polynomial collapses to one excess against one
squared pairing. -/
theorem tripleGapDet_diag_left (a b : Fin 3 → ℝ) :
    tripleGapDet a b a
      = -((leverageOf b - 1) * (2 * leverageOf a - 1)) + 2 * (a ⬝ᵥ b) ^ 2 := by
  rw [tripleGapDet, dotProduct_self_eq_leverage, dotProduct_comm b a]
  ring

/-- **The right diagonal of the triple gap determinant.**  The same collapse
at the repeated second atom. -/
theorem tripleGapDet_diag_right (a b : Fin 3 → ℝ) :
    tripleGapDet a b b
      = -((leverageOf a - 1) * (2 * leverageOf b - 1)) + 2 * (a ⬝ᵥ b) ^ 2 := by
  rw [tripleGapDet, dotProduct_self_eq_leverage]
  ring

/-! ## 5. The aggregate of the fifteen pair rows -/

/-- **The ordered pair-budget aggregate.**  Over ordered distinct pairs the
fifteen doubled pair budgets total `−4·(L − 4)`.  The diagonal splits off
with `Gtz.pairGapMinor_self`, the squared pairings close with the two
Parseval readings, and the products of single sums close with the trace
identity and the weight normalization. -/
theorem sum_ordered_pairBudget_sixThree (D : WeightedDesign 6 3) :
    ∑ a, ∑ b ∈ Finset.univ.erase a,
        (2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
          - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
          - (leverageOf (D.atom b) - 1) * (1 - D.weight a))
      = -4 * ((∑ c, leverageOf (D.atom c)) - 4) := by
  classical
  have hone : ∑ c, D.weight c = 1 := D.weight_sum_one
  have hlev : ∑ c, D.weight c * leverageOf (D.atom c) = 3 := sum_weighted_leverage D
  have hSix : ∑ _c : Fin 6, (1 : ℝ) = 6 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hX : ∑ c, (leverageOf (D.atom c) - 1)
      = (∑ c, leverageOf (D.atom c)) - 6 := by
    rw [Finset.sum_sub_distrib, hSix]
  have hW : ∑ c, D.weight c * (leverageOf (D.atom c) - 1) = 2 := by
    have hpoint : ∀ c : Fin 6, D.weight c * (leverageOf (D.atom c) - 1)
        = D.weight c * leverageOf (D.atom c) - D.weight c := fun c => by ring
    rw [Finset.sum_congr rfl fun c _ => hpoint c, Finset.sum_sub_distrib, hlev, hone]
    norm_num
  have hFive : ∑ c : Fin 6, (1 - D.weight c) = 5 := by
    rw [Finset.sum_sub_distrib, hSix, hone]
    norm_num
  -- the full square, in six named double sums
  have hS1 : ∑ a : Fin 6, ∑ b, (2 * (D.weight a * (leverageOf (D.atom a) - 1)))
      * (leverageOf (D.atom b) - 1)
      = 2 * 2 * ((∑ c, leverageOf (D.atom c)) - 6) := by
    rw [← Finset.sum_mul_sum, ← Finset.mul_sum, hW, hX]
  have hS2 : ∑ a : Fin 6, ∑ b, (leverageOf (D.atom a) - 1)
      * (2 * (D.weight b * (leverageOf (D.atom b) - 1)))
      = ((∑ c, leverageOf (D.atom c)) - 6) * (2 * 2) := by
    rw [← Finset.sum_mul_sum, ← Finset.mul_sum, hW, hX]
  have hS3 : ∑ a : Fin 6, ∑ b, 2 * (D.weight a * (D.atom a ⬝ᵥ D.atom b) ^ 2)
      = 2 * ∑ c, leverageOf (D.atom c) := by
    have hcol : ∀ b : Fin 6, ∑ a, 2 * (D.weight a * (D.atom a ⬝ᵥ D.atom b) ^ 2)
        = 2 * leverageOf (D.atom b) := fun b => by
      rw [← Finset.mul_sum, sum_weight_mul_sq_pairing_left D b]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => hcol b, ← Finset.mul_sum]
  have hS4 : ∑ a : Fin 6, ∑ b, 2 * (D.weight b * (D.atom a ⬝ᵥ D.atom b) ^ 2)
      = 2 * ∑ c, leverageOf (D.atom c) := by
    have hrow : ∀ a : Fin 6, ∑ b, 2 * (D.weight b * (D.atom a ⬝ᵥ D.atom b) ^ 2)
        = 2 * leverageOf (D.atom a) := fun a => by
      rw [← Finset.mul_sum, sum_weight_mul_sq_pairing_right D a]
    rw [Finset.sum_congr rfl fun a _ => hrow a, ← Finset.mul_sum]
  have hS5 : ∑ a : Fin 6, ∑ b, (leverageOf (D.atom a) - 1) * (1 - D.weight b)
      = ((∑ c, leverageOf (D.atom c)) - 6) * 5 := by
    rw [← Finset.sum_mul_sum, hX, hFive]
  have hS6 : ∑ a : Fin 6, ∑ b, (1 - D.weight a) * (leverageOf (D.atom b) - 1)
      = 5 * ((∑ c, leverageOf (D.atom c)) - 6) := by
    rw [← Finset.sum_mul_sum, hFive, hX]
  have hsquare : ∑ a : Fin 6, ∑ b,
      (2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
        - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
        - (leverageOf (D.atom b) - 1) * (1 - D.weight a))
      = -6 * (∑ c, leverageOf (D.atom c)) + 12 := by
    calc ∑ a : Fin 6, ∑ b,
        (2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
          - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
          - (leverageOf (D.atom b) - 1) * (1 - D.weight a))
        = ∑ a : Fin 6, ∑ b,
            ((2 * (D.weight a * (leverageOf (D.atom a) - 1)))
                * (leverageOf (D.atom b) - 1)
              + (leverageOf (D.atom a) - 1)
                * (2 * (D.weight b * (leverageOf (D.atom b) - 1)))
              - 2 * (D.weight a * (D.atom a ⬝ᵥ D.atom b) ^ 2)
              - 2 * (D.weight b * (D.atom a ⬝ᵥ D.atom b) ^ 2)
              - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
              - (1 - D.weight a) * (leverageOf (D.atom b) - 1)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [pairGapMinor]
          ring
      _ = (∑ a : Fin 6, ∑ b, (2 * (D.weight a * (leverageOf (D.atom a) - 1)))
              * (leverageOf (D.atom b) - 1))
          + (∑ a : Fin 6, ∑ b, (leverageOf (D.atom a) - 1)
              * (2 * (D.weight b * (leverageOf (D.atom b) - 1))))
          - (∑ a : Fin 6, ∑ b, 2 * (D.weight a * (D.atom a ⬝ᵥ D.atom b) ^ 2))
          - (∑ a : Fin 6, ∑ b, 2 * (D.weight b * (D.atom a ⬝ᵥ D.atom b) ^ 2))
          - (∑ a : Fin 6, ∑ b, (leverageOf (D.atom a) - 1) * (1 - D.weight b))
          - (∑ a : Fin 6, ∑ b, (1 - D.weight a) * (leverageOf (D.atom b) - 1)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib]
      _ = 2 * 2 * ((∑ c, leverageOf (D.atom c)) - 6)
          + ((∑ c, leverageOf (D.atom c)) - 6) * (2 * 2)
          - 2 * (∑ c, leverageOf (D.atom c))
          - 2 * (∑ c, leverageOf (D.atom c))
          - ((∑ c, leverageOf (D.atom c)) - 6) * 5
          - 5 * ((∑ c, leverageOf (D.atom c)) - 6) := by
          rw [hS1, hS2, hS3, hS4, hS5, hS6]
      _ = -6 * (∑ c, leverageOf (D.atom c)) + 12 := by ring
  -- the diagonal
  have hdiagonal : ∑ a : Fin 6,
      (2 * pairGapMinor (D.atom a) (D.atom a) * (D.weight a + D.weight a)
        - (leverageOf (D.atom a) - 1) * (1 - D.weight a)
        - (leverageOf (D.atom a) - 1) * (1 - D.weight a))
      = -2 * (∑ c, leverageOf (D.atom c)) - 4 := by
    have hpoint : ∀ a : Fin 6,
        (2 * pairGapMinor (D.atom a) (D.atom a) * (D.weight a + D.weight a)
          - (leverageOf (D.atom a) - 1) * (1 - D.weight a)
          - (leverageOf (D.atom a) - 1) * (1 - D.weight a))
        = 2 * D.weight a - 6 * (D.weight a * leverageOf (D.atom a))
          - 2 * leverageOf (D.atom a) + 2 := fun a => by
      rw [pairGapMinor_self]
      ring
    rw [Finset.sum_congr rfl fun a _ => hpoint a, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, hone, hlev, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- assemble: full square minus diagonal
  have herase : ∀ a : Fin 6,
      ∑ b ∈ Finset.univ.erase a,
          (2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
            - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
            - (leverageOf (D.atom b) - 1) * (1 - D.weight a))
        = (∑ b, (2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
            - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
            - (leverageOf (D.atom b) - 1) * (1 - D.weight a)))
          - (2 * pairGapMinor (D.atom a) (D.atom a) * (D.weight a + D.weight a)
            - (leverageOf (D.atom a) - 1) * (1 - D.weight a)
            - (leverageOf (D.atom a) - 1) * (1 - D.weight a)) := fun a =>
    Finset.sum_erase_eq_sub (Finset.mem_univ a)
  rw [Finset.sum_congr rfl fun a _ => herase a, Finset.sum_sub_distrib,
    hsquare, hdiagonal]
  ring

/-! ## 6. THEOREM A2: the weighted twenty-determinant identity -/

/-- **THE WEIGHTED TWENTY-DETERMINANT IDENTITY.**  At every `(6,3)` design
the triple-weighted total of the twenty gap determinants is `−2·(L − 4)`,
with `L` the leverage total.  Exact, with no tie hypothesis and no sign
hypothesis.  At `Gtz.uniformTieDesign` the two sides equal `−28`. -/
theorem sum_tripleWeight_mul_gapDet_sixThree (D : WeightedDesign 6 3) :
    ∑ T ∈ Finset.univ.powersetCard 3,
        (∑ c ∈ T, D.weight c) * (subsetSum D T - 1).det
      = -2 * ((∑ c, leverageOf (D.atom c)) - 4) := by
  classical
  have hdoubled : 2 * ∑ T ∈ Finset.univ.powersetCard 3,
      (∑ c ∈ T, D.weight c) * (subsetSum D T - 1).det
      = -4 * ((∑ c, leverageOf (D.atom c)) - 4) := by
    calc 2 * ∑ T ∈ Finset.univ.powersetCard 3,
        (∑ c ∈ T, D.weight c) * (subsetSum D T - 1).det
        = 2 * ∑ r, D.weight r * ∑ S ∈ (Finset.univ.erase r).powersetCard 2,
            (subsetSum D (insert r S) - 1).det := by
          rw [sum_tripleWeight_mul_gapDet_regroup D]
      _ = 2 * ∑ P ∈ Finset.univ.powersetCard 2,
            ∑ r ∈ Pᶜ, D.weight r * (subsetSum D (insert r P) - 1).det := by
          rw [sum_pairCompl_weight_mul_gapDet_regroup D]
      _ = ∑ a, ∑ b ∈ Finset.univ.erase a,
            ∑ r ∈ (insert a ({b} : Finset (Fin 6)))ᶜ,
              D.weight r * (subsetSum D (insert r (insert a {b})) - 1).det :=
          two_mul_sum_pairCompl_weight_mul_gapDet D
      _ = ∑ a, ∑ b ∈ Finset.univ.erase a,
            (2 * pairGapMinor (D.atom a) (D.atom b) * (D.weight a + D.weight b)
              - (leverageOf (D.atom a) - 1) * (1 - D.weight b)
              - (leverageOf (D.atom b) - 1) * (1 - D.weight a)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
            pairCompl_weight_mul_gapDet_eq_pairBudget D
              (Finset.ne_of_mem_erase hb).symm
      _ = -4 * ((∑ c, leverageOf (D.atom c)) - 4) :=
          sum_ordered_pairBudget_sixThree D
  linarith

/-! ## 7. The numerical gate at the uniform tie

The leverage total of the uniform tie is the landed
`Gtz.sum_leverage_uniformTieDesign` (`Gtz/Wave/FixtureDebts.lean`): the total
is exactly `18`. -/

/-- **The gate.**  At `Gtz.uniformTieDesign` the identity evaluates to
`−2·(18 − 4) = −28`.  Every triple weight is `1/2` there, so the twenty raw
gap determinants total `−56`. -/
theorem sum_tripleWeight_mul_gapDet_uniformTieDesign :
    ∑ T ∈ Finset.univ.powersetCard 3,
        (∑ c ∈ T, uniformTieDesign.weight c)
          * (subsetSum uniformTieDesign T - 1).det
      = -28 := by
  rw [sum_tripleWeight_mul_gapDet_sixThree, sum_leverage_uniformTieDesign]
  norm_num

/-! ## 8. THEOREM A3: the forced capture -/

/-- **The capture at one design.**  Take a primitive `(6,3)` tie on which
every independent triple dominates.  Then some triple is DEPENDENT: its
bracket vanishes.  If every bracket were nonzero, every triple would
dominate, every gap determinant would vanish at the tie, and the identity
would read `L = 4`.  The all-heavy law gives `L > 6`. -/
theorem exists_dependent_triple_of_supportLawAt (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6))) :
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hzero : ∀ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      (subsetSum D T - 1).det = 0 := by
    intro T hT
    obtain ⟨-, hcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hcard
    subst hTeq
    exact gapDet_eq_zero_of_dominates_of_isTie D htie hcard
      (hlaw x y z hxy hxz hyz (hcon x y z hxy hxz hyz))
  have hcollapse : ∑ T ∈ Finset.univ.powersetCard 3,
      (∑ c ∈ T, D.weight c) * (subsetSum D T - 1).det = 0 :=
    Finset.sum_eq_zero fun T hT => by rw [hzero T hT, mul_zero]
  have hiden := sum_tripleWeight_mul_gapDet_sixThree D
  rw [hcollapse] at hiden
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie
  have hsix : (6 : ℝ) < ∑ c, leverageOf (D.atom c) := by
    have hlt : ∑ _c : Fin 6, (1 : ℝ) < ∑ c, leverageOf (D.atom c) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hheavy c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    push_cast at hlt
    linarith
  linarith

/-- The capture under the support law itself. -/
theorem exists_dependent_triple_of_supportLaw (hlaw : SupportLawSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) :
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 :=
  exists_dependent_triple_of_supportLawAt D htie hprimitive (hlaw D htie hprimitive)

/-- **THE FORCED CAPTURE (Theorem A3).**  At a primitive `(6,3)` tie the two
weak minor families `Gtz.PairMinorNonnegSixThree` and
`Gtz.CoMinorNonnegSixThree` force a DEPENDENT triple: some triple of the tie
has `Gtz.tripleBracket = 0`.  The families give the support law through the
landed Theorem D, and the twenty-determinant identity converts totality of
domination into `L = 4`, against the all-heavy floor `L > 6`.  No generic
entry: no stratum Prop and no dominator census enters. -/
theorem exists_dependent_of_pairMinorNonneg_of_coMinorNonneg
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree) :
    ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 :=
  exists_dependent_triple_of_supportLaw
    (supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg hminor hco)
    D htie hprim

end Gtz
