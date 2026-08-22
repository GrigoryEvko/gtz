/-
# The off-pair moment, and a PRODUCER of dominating triples at rank three

Every aggregate the campaign owns over the third Sylvester minor runs over ALL
labels.  `Gtz.sum_weight_mul_tripleGapDet` totals `2 - l_y - l_z`, and its two
readings so far — the corner total `Gtz.sum_outside_weight_mul_tripleGapDet_corner`
and the `K1` ledger `Gtz.kOne_outside_null_mass` — are both NO-GOs, because at
those strata every summand already has a known sign.

**The total over the OFF-PAIR labels is different, and it produces.**  The two
labels of the pair contribute REPEATED-ATOM minors, which are pair quantities:
`Gtz.tripleGapDet_repeat_left_pairMinor` prices them exactly.  Peeling them off
leaves, with no hypothesis at all,

  **`Gtz.sum_offPair_weight_mul_tripleGapDet`:**

    `Sum_{e not in {y,z}} t_e det(gap of {y,z,e})
        = 2 (t_y + t_z) Q_yz + t_y x_z + t_z x_y - x_y - x_z`

where `x_c = l_c - 1` and `Q_yz` is the pair gap minor.  A weighted average is at
most its largest member, so a POSITIVE right side hands over a third label whose
triple minor is strictly positive.

## The producer

Sylvester's criterion turns that into domination.  At a triple ordered `(y, z, e)`
the three leading minors of the Gram gap are `x_y`, `Q_yz` and the triple minor, and
`Gtz.leverageSub_mul_tripleGapDet_add_sq` upgrades the leading minors to ALL SEVEN
principal minors:

* `x_y > 0` and `Q_yz > 0` force `x_z > 0`;
* `x_y * D + (square) = Q_yz * Q_ye` forces `Q_ye > 0`, hence `x_e > 0`;
* the mirror at the pivot `z` forces `Q_ze > 0`.

So `Gtz.dominates_of_leadingMinors_pos` holds, and with the moment it gives

  **`Gtz.exists_dominates_of_pairProducer`:**  at a rank-three weighted design, if

    `x_y + x_z  <  2 (t_y + t_z) Q_yz + t_y x_z + t_z x_y`

  and `1 < l_y`, then some triple through `{y, z}` DOMINATES.

The admissibility of the pair costs nothing: `Gtz.pairGapMinor_pos_of_pairProducer`
shows the firing inequality forces `Q_yz > 0` on its own, because a nonpositive `Q`
makes the right side at most `t_y x_z + t_z x_y`, which is below `x_y + x_z`.

## Sharpness

`Gtz.tetraDesign_pairProducer_tight`: at the regular tetrahedron the two sides are
EQUAL, at every pair.  The tetrahedron is the campaign's extremal object — the
`(4,3)` tie whose every triple dominates weakly and none strictly — so the
producer's threshold is exactly the tie boundary there and cannot be improved by
any constant.

## The contrapositive

`Gtz.pairProducer_le_of_no_dominating_triple`: a design with NO dominating triple
obeys, at EVERY ordered pair,

    `2 (t_y + t_z) Q_yz + t_y x_z + t_z x_y  <=  x_y + x_z` .

At `(6,3)` that is THIRTY scalar inequalities on the six weights, six leverages and
fifteen pairings of a counterexample, and they are pair inequalities, not triple
ones.  Nothing in the campaign previously constrained a counterexample at the level
of a pair with the weights present.

[MEASURED, `scratchpad/k1complex/producer.jl` and `producer3.jl`, double precision.
The off-pair moment was checked at 200000 random weighted designs of rank three and
sizes four to seven, at random pairs: worst relative error `2.7e-11`.  At the
regular tetrahedron the two sides of the producer agree to `0.0` exactly.  Over
41924 random all-heavy `(6,3)` designs the bare producer fires at `95.3` percent of
them and its Sylvester-discard sharpening at `99.78` percent, with ZERO soundness
violations in either case — every firing was confirmed against a strictly
dominating triple found by eigenvalues.  The remaining fraction is a genuine limit
of the AVERAGING method and not of the producer: the average of four numbers can be
nonpositive while one of them is positive.  Adversarial descent drives the score to
`-1.6`, so no constant improvement closes the gap.]
-/
import Gtz.Wave.ElliptopeTrichotomy
import Gtz.Wave.CornerAxisPairAdjugateLaw
import Gtz.Design.RhoNormalForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the two repeated-atom minors -/

/-- The repeated-atom minor at the RIGHT slot, in pair-minor vocabulary.  The tree
carries the left slot (`Gtz.tripleGapDet_repeat_left_pairMinor`) and the squared-area
form of both. -/
theorem tripleGapDet_repeat_right_pairMinor (a b : Fin 3 → ℝ) :
    tripleGapDet a b b = -2 * pairGapMinor a b - leverageOf a + 1 := by
  rw [tripleGapDet_repeat_right, pairGapMinor_eq_crossNormSq]
  ring

/-- The triple minor does not read the order of its first two slots. -/
theorem tripleGapDet_swap_left (a b c : Fin 3 → ℝ) :
    tripleGapDet b a c = tripleGapDet a b c := by
  simp only [tripleGapDet, dotProduct_comm b a, dotProduct_comm b c, dotProduct_comm a c]
  ring

/-! ## Part 2 — the off-pair moment -/

/-- **THE OFF-PAIR MOMENT.**  The weighted total of the third Sylvester minor over
every label OUTSIDE a pair, in closed form.  Hypothesis-free at every size.

The tree's total over ALL labels is `2 - l_y - l_z`; the two labels of the pair
contribute repeated-atom minors, which are pair quantities, and peeling them off
leaves a right side in which the pair minor appears with the POSITIVE coefficient
`2 (t_y + t_z)`.  That sign is what makes this aggregate a producer where the total
over all labels is a no-go. -/
theorem sum_offPair_weight_mul_tripleGapDet (D : WeightedDesign m 3) {y z : Fin m}
    (hyz : y ≠ z) :
    ∑ e ∈ ({y, z} : Finset (Fin m))ᶜ,
        D.weight e * tripleGapDet (D.atom y) (D.atom z) (D.atom e)
      = 2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)
        - (leverageOf (D.atom y) - 1) - (leverageOf (D.atom z) - 1) := by
  classical
  have htotal := sum_weight_mul_tripleGapDet D y z
  have hsplit := Finset.sum_add_sum_compl ({y, z} : Finset (Fin m))
    fun e => D.weight e * tripleGapDet (D.atom y) (D.atom z) (D.atom e)
  rw [Finset.sum_pair hyz, htotal] at hsplit
  rw [tripleGapDet_repeat_left_pairMinor, tripleGapDet_repeat_right_pairMinor] at hsplit
  linarith

/-! ## Part 3 — Sylvester's criterion, upgraded to all seven principal minors -/

/-- The tie discriminant IS the third Sylvester minor of the triple. -/
theorem discriminantTie_eq_tripleGapDet (D : WeightedDesign m 3) (first second third : Fin m) :
    discriminantTie D first second third
      = tripleGapDet (D.atom first) (D.atom second) (D.atom third) := by
  simp only [discriminantTie, tripleGapDet, heavyExcess, atomPairing]
  ring

/-- **TWO LEADING MINORS AND THE DETERMINANT FORCE ALL SEVEN.**  The Sylvester-Jacobi
identity read at each of the two pair slots turns the ordered leading minors
`x_y > 0`, `Q_yz > 0`, `D > 0` into positivity of every principal minor of the Gram
gap, so the triple DOMINATES. -/
theorem dominates_of_leadingMinors_pos (D : WeightedDesign m 3) {y z e : Fin m}
    (hyz : y ≠ z) (hye : y ≠ e) (hze : z ≠ e)
    (hheavy : 1 < leverageOf (D.atom y))
    (hpair : 0 < pairGapMinor (D.atom y) (D.atom z))
    (hdet : 0 < tripleGapDet (D.atom y) (D.atom z) (D.atom e)) :
    Dominates D {y, z, e} := by
  have hxy : 0 < leverageOf (D.atom y) - 1 := by linarith
  have hxz : 0 < leverageOf (D.atom z) - 1 := by
    rw [pairGapMinor] at hpair
    nlinarith [hpair, hxy, sq_nonneg (D.atom y ⬝ᵥ D.atom z)]
  -- the pivot `y` reading of Sylvester-Jacobi
  have hjacobiY := leverageSub_mul_tripleGapDet_add_sq (D.atom y) (D.atom z) (D.atom e)
  have hpairYE : 0 < pairGapMinor (D.atom y) (D.atom e) := by
    nlinarith [hjacobiY, mul_pos hxy hdet, hpair,
      sq_nonneg ((leverageOf (D.atom y) - 1) * (D.atom z ⬝ᵥ D.atom e)
        - (D.atom y ⬝ᵥ D.atom z) * (D.atom y ⬝ᵥ D.atom e))]
  -- the pivot `z` reading of the same identity
  have hjacobiZ := leverageSub_mul_tripleGapDet_add_sq (D.atom z) (D.atom y) (D.atom e)
  have hdetZ : 0 < tripleGapDet (D.atom z) (D.atom y) (D.atom e) := by
    rwa [tripleGapDet_swap_left]
  have hpairZY : 0 < pairGapMinor (D.atom z) (D.atom y) := by
    rwa [pairGapMinor_comm]
  have hpairZE : 0 < pairGapMinor (D.atom z) (D.atom e) := by
    nlinarith [hjacobiZ, mul_pos hxz hdetZ, hpairZY,
      sq_nonneg ((leverageOf (D.atom z) - 1) * (D.atom y ⬝ᵥ D.atom e)
        - (D.atom z ⬝ᵥ D.atom y) * (D.atom z ⬝ᵥ D.atom e))]
  have hxe : 0 < leverageOf (D.atom e) - 1 := by
    rw [pairGapMinor] at hpairYE
    nlinarith [hpairYE, hxy, sq_nonneg (D.atom y ⬝ᵥ D.atom e)]
  rw [dominates_triple_iff_posSemidef_tripleGapMatrix D hyz hye hze]
  refine posSemidef_three_of_principalMinors (tripleGapMatrix_transpose D y z e) ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · show (0 : ℝ) ≤ heavyExcess D y
    rw [heavyExcess]; linarith
  · show (0 : ℝ) ≤ heavyExcess D z
    rw [heavyExcess]; linarith
  · show (0 : ℝ) ≤ heavyExcess D e
    rw [heavyExcess]; linarith
  · show (0 : ℝ) ≤ heavyExcess D y * heavyExcess D z - atomPairing D y z ^ 2
    rw [← pairGapMinor_eq_excess_mul_sub]; linarith
  · show (0 : ℝ) ≤ heavyExcess D y * heavyExcess D e - atomPairing D y e ^ 2
    rw [← pairGapMinor_eq_excess_mul_sub]; linarith
  · show (0 : ℝ) ≤ heavyExcess D z * heavyExcess D e - atomPairing D z e ^ 2
    rw [← pairGapMinor_eq_excess_mul_sub]; linarith
  · rw [det_tripleGapMatrix, discriminantTie_eq_tripleGapDet]; linarith

/-! ## Part 4 — the producer -/

/-- The complement of a pair is nonempty at size three or more. -/
theorem offPair_nonempty (hsize : 3 ≤ m) (first second : Fin m) :
    (({first, second} : Finset (Fin m))ᶜ).Nonempty := by
  classical
  rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
  have hcard : ({first, second} : Finset (Fin m)).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by simp)
  omega

/-- **THE FIRING INEQUALITY FORCES ADMISSIBILITY.**  A nonpositive pair minor makes
the producer's right side at most `t_y x_z + t_z x_y`, which is strictly below
`x_y + x_z` at any pair of an all-heavy design.  So the producer never has to assume
that the pair is admissible. -/
theorem pairGapMinor_pos_of_pairProducer (D : WeightedDesign m 3) {y z : Fin m}
    (hheavyY : 1 < leverageOf (D.atom y)) (hheavyZ : 1 < leverageOf (D.atom z))
    (hfire : (leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1)
      < 2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)) :
    0 < pairGapMinor (D.atom y) (D.atom z) := by
  classical
  by_contra hnonpos
  push_neg at hnonpos
  have hyw : D.weight y ≤ 1 := by
    rw [← D.weight_sum_one]
    exact Finset.single_le_sum (fun c _ => (D.weight_pos c).le) (Finset.mem_univ y)
  have hzw : D.weight z ≤ 1 := by
    rw [← D.weight_sum_one]
    exact Finset.single_le_sum (fun c _ => (D.weight_pos c).le) (Finset.mem_univ z)
  have hxy : 0 < leverageOf (D.atom y) - 1 := by linarith
  have hxz : 0 < leverageOf (D.atom z) - 1 := by linarith
  have hweight : 0 < D.weight y + D.weight z := by
    linarith [D.weight_pos y, D.weight_pos z]
  nlinarith [hnonpos, hweight, hxy, hxz, hyw, hzw, hfire]

/-- **THE PAIR PRODUCER.**  At a rank-three weighted design of size three or more, a
pair whose firing inequality holds completes to a DOMINATING triple.

The hypothesis is six scalars of the pair and its two weights.  No triple is
inspected, no eigenvalue is taken and no genericity is assumed. -/
theorem exists_dominates_of_pairProducer (D : WeightedDesign m 3) (hsize : 3 ≤ m)
    {y z : Fin m} (hyz : y ≠ z) (hheavy : 1 < leverageOf (D.atom y))
    (hadmissible : 0 < pairGapMinor (D.atom y) (D.atom z))
    (hfire : (leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1)
      < 2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)) :
    ∃ e : Fin m, y ≠ e ∧ z ≠ e ∧ Dominates D {y, z, e} := by
  classical
  have hmoment := sum_offPair_weight_mul_tripleGapDet D hyz
  have hpos : 0 < ∑ e ∈ ({y, z} : Finset (Fin m))ᶜ,
      D.weight e * tripleGapDet (D.atom y) (D.atom z) (D.atom e) := by
    rw [hmoment]; linarith
  obtain ⟨e, hmem, hterm⟩ : ∃ e ∈ ({y, z} : Finset (Fin m))ᶜ,
      0 < D.weight e * tripleGapDet (D.atom y) (D.atom z) (D.atom e) := by
    by_contra hnone
    push_neg at hnone
    exact absurd (Finset.sum_nonpos hnone) (not_le.mpr hpos)
  have hmemNot := Finset.mem_compl.mp hmem
  have hye : y ≠ e := by intro heq; exact hmemNot (by rw [← heq]; simp)
  have hze : z ≠ e := by intro heq; exact hmemNot (by rw [← heq]; simp)
  have hdet : 0 < tripleGapDet (D.atom y) (D.atom z) (D.atom e) := by
    by_contra hnonpos
    push_neg at hnonpos
    exact absurd hterm (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (D.weight_pos e).le hnonpos))
  exact ⟨e, hye, hze, dominates_of_leadingMinors_pos D hyz hye hze hheavy hadmissible hdet⟩

/-- **THE `Gtz.GtzWeighted` READING.**  A design carrying one firing pair carries a
dominating triple, which is exactly the conclusion of the main statement at that
design. -/
theorem exists_dominating_triple_of_pairProducer (D : WeightedDesign m 3) (hsize : 3 ≤ m)
    {y z : Fin m} (hyz : y ≠ z) (hheavy : 1 < leverageOf (D.atom y))
    (hadmissible : 0 < pairGapMinor (D.atom y) (D.atom z))
    (hfire : (leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1)
      < 2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)) :
    ∃ triple : Finset (Fin m), triple.card = 3 ∧ Dominates D triple := by
  obtain ⟨e, hye, hze, hdom⟩ :=
    exists_dominates_of_pairProducer D hsize hyz hheavy hadmissible hfire
  exact ⟨{y, z, e}, card_triple_eq hyz hye hze, hdom⟩

/-! ## Part 5 — the sharpened producer

The average of the off-pair minors can be nonpositive while one of them is
positive.  Sylvester-Jacobi caps EVERY off-pair minor by `Q_yz Q_ye / x_y`, so any
set of labels may be DISCARDED from the average at the price of adding back that
cap.  Discarding the labels whose cap is negative strictly sharpens the producer,
and taking the empty discard recovers it. -/

/-- **THE SYLVESTER CAP ON AN OFF-PAIR MINOR.**  Cleared of denominators: the
leverage excess of the pivot times the triple minor never exceeds the product of
the two pair minors through the pivot. -/
theorem leverageSub_mul_tripleGapDet_le (a b c : Fin 3 → ℝ) :
    (leverageOf a - 1) * tripleGapDet a b c ≤ pairGapMinor a b * pairGapMinor a c := by
  have hkey := leverageSub_mul_tripleGapDet_add_sq a b c
  nlinarith [sq_nonneg ((leverageOf a - 1) * (b ⬝ᵥ c) - (a ⬝ᵥ b) * (a ⬝ᵥ c)), hkey]

/-- **THE SHARPENED PAIR PRODUCER.**  Any set of off-pair labels may be discarded
from the average, at the price of the Sylvester cap on each discarded term.  The
empty discard is the plain producer, and discarding the labels of negative cap is
strictly stronger.

MEASURED: at `(6,3)` the plain producer decides `95.3` percent of all-heavy random
designs and this one `99.78` percent, with zero soundness violations in either. -/
theorem exists_dominating_triple_of_sharpPairProducer (D : WeightedDesign m 3)
    {y z : Fin m} (hyz : y ≠ z) (hheavy : 1 < leverageOf (D.atom y))
    (hadmissible : 0 < pairGapMinor (D.atom y) (D.atom z))
    (discard : Finset (Fin m)) (hsub : discard ⊆ ({y, z} : Finset (Fin m))ᶜ)
    (hfire : pairGapMinor (D.atom y) (D.atom z)
          * ∑ e ∈ discard, D.weight e * pairGapMinor (D.atom y) (D.atom e)
        < (leverageOf (D.atom y) - 1)
          * (2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
            + D.weight y * (leverageOf (D.atom z) - 1)
            + D.weight z * (leverageOf (D.atom y) - 1)
            - (leverageOf (D.atom y) - 1) - (leverageOf (D.atom z) - 1))) :
    ∃ e : Fin m, y ≠ e ∧ z ≠ e ∧ Dominates D {y, z, e} := by
  classical
  have hxy : 0 < leverageOf (D.atom y) - 1 := by linarith
  have hmoment := sum_offPair_weight_mul_tripleGapDet D hyz
  -- the discarded terms are capped by Sylvester
  have hcap : ∑ e ∈ discard, D.weight e
        * ((leverageOf (D.atom y) - 1) * tripleGapDet (D.atom y) (D.atom z) (D.atom e))
      ≤ ∑ e ∈ discard, D.weight e
        * (pairGapMinor (D.atom y) (D.atom z) * pairGapMinor (D.atom y) (D.atom e)) := by
    refine Finset.sum_le_sum fun e _ => ?_
    exact mul_le_mul_of_nonneg_left
      (leverageSub_mul_tripleGapDet_le (D.atom y) (D.atom z) (D.atom e)) (D.weight_pos e).le
  have hcapPull : ∑ e ∈ discard, D.weight e
        * (pairGapMinor (D.atom y) (D.atom z) * pairGapMinor (D.atom y) (D.atom e))
      = pairGapMinor (D.atom y) (D.atom z)
        * ∑ e ∈ discard, D.weight e * pairGapMinor (D.atom y) (D.atom e) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  -- the whole off-pair total, scaled by the pivot excess
  have hscaled : ∑ e ∈ ({y, z} : Finset (Fin m))ᶜ, D.weight e
        * ((leverageOf (D.atom y) - 1) * tripleGapDet (D.atom y) (D.atom z) (D.atom e))
      = (leverageOf (D.atom y) - 1)
        * (2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
          + D.weight y * (leverageOf (D.atom z) - 1)
          + D.weight z * (leverageOf (D.atom y) - 1)
          - (leverageOf (D.atom y) - 1) - (leverageOf (D.atom z) - 1)) := by
    rw [← hmoment, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hsplit := Finset.sum_sdiff (f := fun e => D.weight e
    * ((leverageOf (D.atom y) - 1) * tripleGapDet (D.atom y) (D.atom z) (D.atom e))) hsub
  have hkeepPos : 0 < ∑ e ∈ (({y, z} : Finset (Fin m))ᶜ) \ discard, D.weight e
      * ((leverageOf (D.atom y) - 1) * tripleGapDet (D.atom y) (D.atom z) (D.atom e)) := by
    rw [hcapPull] at hcap
    have := hsplit.trans hscaled
    linarith
  obtain ⟨e, hmem, hterm⟩ : ∃ e ∈ (({y, z} : Finset (Fin m))ᶜ) \ discard,
      0 < D.weight e
        * ((leverageOf (D.atom y) - 1) * tripleGapDet (D.atom y) (D.atom z) (D.atom e)) := by
    by_contra hnone
    push_neg at hnone
    exact absurd (Finset.sum_nonpos hnone) (not_le.mpr hkeepPos)
  have hmemCompl := Finset.mem_compl.mp (Finset.mem_sdiff.mp hmem).1
  have hye : y ≠ e := by intro heq; exact hmemCompl (by rw [← heq]; simp)
  have hze : z ≠ e := by intro heq; exact hmemCompl (by rw [← heq]; simp)
  have hdet : 0 < tripleGapDet (D.atom y) (D.atom z) (D.atom e) := by
    by_contra hnonpos
    push_neg at hnonpos
    have : D.weight e
        * ((leverageOf (D.atom y) - 1) * tripleGapDet (D.atom y) (D.atom z) (D.atom e)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (D.weight_pos e).le
        (mul_nonpos_of_nonneg_of_nonpos hxy.le hnonpos)
    linarith
  exact ⟨e, hye, hze, dominates_of_leadingMinors_pos D hyz hye hze hheavy hadmissible hdet⟩

/-! ## Part 6 — the contrapositive, and sharpness at the tetrahedron -/

/-- **THE COUNTEREXAMPLE INEQUALITY.**  A design with no dominating triple obeys the
producer's inequality in reverse at EVERY admissible heavy pair.  At `(6,3)` this is
a system of scalar inequalities on the pairs of a counterexample, with the weights
present. -/
theorem pairProducer_le_of_no_dominating_triple (D : WeightedDesign m 3) (hsize : 3 ≤ m)
    (hnone : ∀ triple : Finset (Fin m), triple.card = 3 → ¬ Dominates D triple)
    {y z : Fin m} (hyz : y ≠ z) (hheavy : 1 < leverageOf (D.atom y))
    (hadmissible : 0 < pairGapMinor (D.atom y) (D.atom z)) :
    2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)
      ≤ (leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1) := by
  by_contra hfire
  push_neg at hfire
  obtain ⟨triple, hcard, hdom⟩ :=
    exists_dominating_triple_of_pairProducer D hsize hyz hheavy hadmissible hfire
  exact hnone triple hcard hdom

/-- **THE TIE READING.**  An all-heavy tie obeys the same inequality at every
admissible pair, because a tie has no strictly dominating triple and the producer
delivers one. -/
theorem pairProducer_le_of_isTie (D : WeightedDesign m 3) (hsize : 3 ≤ m)
    (htie : IsTie D) {y z : Fin m} (hyz : y ≠ z) (hheavy : 1 < leverageOf (D.atom y))
    (hheavyZ : 1 < leverageOf (D.atom z))
    (hadmissible : 0 < pairGapMinor (D.atom y) (D.atom z)) :
    2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)
      ≤ (leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1) := by
  classical
  by_contra hfire
  push_neg at hfire
  have hmoment := sum_offPair_weight_mul_tripleGapDet D hyz
  have hpos : 0 < ∑ e ∈ ({y, z} : Finset (Fin m))ᶜ,
      D.weight e * tripleGapDet (D.atom y) (D.atom z) (D.atom e) := by
    rw [hmoment]; linarith
  obtain ⟨e, hmem, hterm⟩ : ∃ e ∈ ({y, z} : Finset (Fin m))ᶜ,
      0 < D.weight e * tripleGapDet (D.atom y) (D.atom z) (D.atom e) := by
    by_contra hnone
    push_neg at hnone
    exact absurd (Finset.sum_nonpos hnone) (not_le.mpr hpos)
  have hmemNot := Finset.mem_compl.mp hmem
  have hye : y ≠ e := by intro heq; exact hmemNot (by rw [← heq]; simp)
  have hze : z ≠ e := by intro heq; exact hmemNot (by rw [← heq]; simp)
  have hdet : 0 < tripleGapDet (D.atom y) (D.atom z) (D.atom e) := by
    by_contra hnonpos
    push_neg at hnonpos
    exact absurd hterm (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (D.weight_pos e).le hnonpos))
  exact absurd hdet (not_lt.mpr (tripleGapDet_nonpos_of_isTie D htie hyz hye hze hheavy
    hadmissible))

/-- **THE PRODUCER IS SHARP AT THE REGULAR TETRAHEDRON.**  Every leverage is `3`,
every weight is `1/4`, every pairing is `-1`, so the pair minor is `3` and the two
sides of the firing inequality are both `4`.

The tetrahedron is the extremal `(4,3)` tie: every one of its triples dominates
weakly and none dominates strictly.  So the producer's threshold sits exactly on the
tie boundary there, and no constant improvement of it is possible. -/
theorem tetraDesign_pairProducer_tight :
    2 * (tetraDesign.weight 0 + tetraDesign.weight 1)
          * pairGapMinor (tetraDesign.atom 0) (tetraDesign.atom 1)
        + tetraDesign.weight 0 * (leverageOf (tetraDesign.atom 1) - 1)
        + tetraDesign.weight 1 * (leverageOf (tetraDesign.atom 0) - 1)
      = (leverageOf (tetraDesign.atom 0) - 1) + (leverageOf (tetraDesign.atom 1) - 1) := by
  have hminor : pairGapMinor (tetraDesign.atom 0) (tetraDesign.atom 1) = 3 := by
    rw [pairGapMinor, tetraDesign_leverage, tetraDesign_leverage,
      show tetraDesign.atom 0 ⬝ᵥ tetraDesign.atom 1 = atomPairing tetraDesign 0 1 from rfl,
      tetraDesign_atomPairing_zeroOne]
    norm_num
  rw [hminor, tetraDesign_leverage, tetraDesign_leverage,
    show tetraDesign.weight 0 = 1 / 4 from rfl, show tetraDesign.weight 1 = 1 / 4 from rfl]
  norm_num

end Gtz
