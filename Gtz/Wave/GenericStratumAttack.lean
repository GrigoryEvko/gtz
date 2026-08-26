import Gtz.Wave.CornerBadTriangleMerge
import Gtz.Wave.OffPairMomentProducer
import Gtz.Wave.ComplementPairDeterminantLaw
import Gtz.Wave.GenericRowSystem
import Gtz.Wave.PrimitiveTiePackage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-!
# The generic stratum at `(6,3)`: the row shortfall in closed form, and the pair
# producer at a generic dominator

`Gtz.GenericStratumClosedSixThree` says that a primitive all-heavy `(6,3)` tie has
no dominating triple of three strictly positive pair minors.  This module does
three things for that target.  It prices the row system exactly, it points the
pair producer at the target, and it measures the weight-boundary fence.

## 1. The row system carries no information

`Gtz.sum_compl_weight_mul_pairGapMinor_sub_primitive_floor` prices the loss of the
primitivity step as the weighted squared-area mass of the complement.  That mass
has a CLOSED FORM, and the form has no domination, no tie and no probe in it:

  **`Gtz.sum_compl_weight_mul_crossNormSq_triple`**

      `Σ_{d ∉ {x,y,z}} t_d · w(g_x, g_d)`
        `= 2 ℓ_x − t_y w(g_x, g_y) − t_z w(g_x, g_z)` ,   `w = crossNormSq` .

It is one split of the landed `Gtz.sum_weight_mul_crossNormSq`, which is weighted
Parseval.  So the row system floored by primitivity reduces to

  **`Gtz.weighted_insidePair_crossNormSq_lt`:**
      `t_y w(g_x, g_y) + t_z w(g_x, g_z) < 2 ℓ_x` ,

and that inequality is Parseval minus a strictly positive complement mass.  The
measured shortfalls `1.667`, `0.889`, `2.000` and `1.111` are values of the closed
form, not limits of a method.  No multiplier makes the mass vanish at a primitive
design, because `Gtz.sum_compl_weight_mul_crossNormSq_pos` is strict.

## 2. The pair producer, at a generic dominator

`Gtz.pairProducer_le_of_isTie` needs one admissible heavy pair.  A generic
dominator supplies THREE of them at once, so all three pairs of the triple obey
the producer bound in reverse:

  **`Gtz.genericStratum_pairProducer_triple`** and its total
  **`Gtz.genericStratum_pairProducer_total`**.

`Gtz.tripleGapDet_eq_zero_of_pairProducer_eq` reads the equality case: at a design
with strictly positive weights, equality at one pair forces EVERY triple through
that pair to have a singular gap.

That equality case is INHABITED at rank three, so the dichotomy has no bite of its
own.  At the `(5,3)` primitive all-heavy tie `Gtz.uniformTieParentDesign`, whose
five weights are all strictly positive, the producer bound is attained with
equality at every pair of two rim atoms, and every off-pair triple minor there is
zero.  A proof that kills the equality case must spend the size six.

## 3. The fence, measured

`Gtz.cornerFloor_obstruction` carries every clause of a primitive all-heavy
`(6,3)` tie with a generic dominator, and only two zero weights keep it outside
the design space.  At that witness the producer bound is attained with EQUALITY,
both at the pair `(3,4)` inside the generic dominator `{3,4,5}` and at the pair
`(0,3)` inside the generic dominator `{0,3,4}`:

  **`Gtz.cornerFloor_pairProducer_tight_threeFour`**,
  **`Gtz.cornerFloor_pairProducer_tight_zeroThree`**.

So the producer bound does not separate the witness, and no strengthening of it by
a constant closes the generic stratum.

## 4. The all-heavy clause is free

`Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree` makes `AllHeavy` redundant
in the target.  `Gtz.genericStratumClosedSixThree_iff_core` records the
equivalence, and `Gtz.gtzWeighted_six_three_of_core_of_selector` restates the
cell.

[MEASURED, 80 decimal digits, mpmath.  The four beds are `Gtz.uniformTieDesign`,
`Gtz.nonUniformLeverageTieDesign`, `Gtz.chartSplitSixDesign` and the atom-weight
pair of `Gtz.cornerFloor_obstruction`.  Parseval holds at every bed to `1.1e-81`
or better.  The generic dominators number twelve, ten, twelve and four.  The
smallest complement mass over the generic dominators is `5/3`, `8/9`, `2` and
`10/9`.  The producer bound holds at every pair of every generic dominator at
every bed, and it is attained with equality at all six pairs of the four generic
dominators of the weight-boundary witness.

The fifth bed is the `(5,3)` primitive all-heavy tie `Gtz.uniformTieParentDesign`.
It has eight generic dominators.  Its complement masses are `5/3`, `3.5`, `3`
and `23/6`, all strictly positive.  Its producer gaps are `0`, `-5/3` and `-10/3`,
and every gap of zero comes with four vanishing off-pair triple minors at strictly
positive weights.]
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The complement mass of a triple, in closed form -/

/-- **THE ROW SYSTEM'S SHORTFALL, IN CLOSED FORM.**  The weighted squared-area mass
that the complement of a triple carries against one of the triple's own labels.

`Gtz.sum_compl_weight_mul_pairGapMinor_sub_primitive_floor` identifies this mass
with the exact loss of the primitivity step in the row system.  The proof here is
one split of the landed `Gtz.sum_weight_mul_crossNormSq`, whose own proof is
weighted Parseval.  The diagonal term drops out because a vector spans no area
with itself.

No domination, no tie, no probe, every size. -/
theorem sum_compl_weight_mul_crossNormSq_triple (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ, D.weight d * crossNormSq (D.atom x) (D.atom d)
      = 2 * leverageOf (D.atom x)
        - D.weight y * crossNormSq (D.atom x) (D.atom y)
        - D.weight z * crossNormSq (D.atom x) (D.atom z) := by
  classical
  have htotal := sum_weight_mul_crossNormSq D x
  have hsplit := Finset.sum_add_sum_compl ({x, y, z} : Finset (Fin m))
    (fun d => D.weight d * crossNormSq (D.atom x) (D.atom d))
  have hinside := sum_triple_peel hxy hxz hyz
    (fun d => D.weight d * crossNormSq (D.atom x) (D.atom d))
  rw [hinside, crossNormSq_self, mul_zero] at hsplit
  rw [htotal] at hsplit
  linarith

/-- **THE COMPLEMENT MASS IS STRICTLY POSITIVE AT A PRIMITIVE DESIGN.**  Every
outside atom spans a positive area with a heavy inside atom, and every weight is
positive.  The complement of a triple is nonempty above size three.

This is the reason the row system never closes: the loss of the primitivity step
is bounded away from zero, and primitivity carries no margin to pay it with. -/
theorem sum_compl_weight_mul_crossNormSq_pos (D : WeightedDesign m 3)
    (hprimitive : IsPrimitiveDesign D) (hsize : 3 < m) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hheavy : 1 < leverageOf (D.atom x)) :
    0 < ∑ d ∈ ({x, y, z} : Finset (Fin m))ᶜ,
        D.weight d * crossNormSq (D.atom x) (D.atom d) := by
  classical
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

/-- **THE ROW SYSTEM, FLOORED BY PRIMITIVITY, IS PARSEVAL.**  The whole content of
`Gtz.weighted_insidePair_lt_of_isPrimitiveDesign` is this one inequality, and the
inequality is the landed total `Gtz.sum_weight_mul_crossNormSq` less a strictly
positive complement mass.

The statement mentions no domination and no tie.  It holds at every primitive
design with a heavy label, inside the generic stratum and outside it.  A
certificate built from the rows and the primitivity floor alone therefore cannot
separate the generic stratum from anything. -/
theorem weighted_insidePair_crossNormSq_lt (D : WeightedDesign m 3)
    (hprimitive : IsPrimitiveDesign D) (hsize : 3 < m) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hheavy : 1 < leverageOf (D.atom x)) :
    D.weight y * crossNormSq (D.atom x) (D.atom y)
        + D.weight z * crossNormSq (D.atom x) (D.atom z)
      < 2 * leverageOf (D.atom x) := by
  have hclosed := sum_compl_weight_mul_crossNormSq_triple D hxy hxz hyz
  have hpos := sum_compl_weight_mul_crossNormSq_pos D hprimitive hsize hxy hxz hyz hheavy
  linarith

/-! ## 2. The pair producer at a generic dominator -/

/-- **THE PRODUCER BOUND AT ALL THREE PAIRS OF A GENERIC DOMINATOR.**  A generic
dominating triple of an all-heavy tie supplies three admissible heavy pairs at
once, so `Gtz.pairProducer_le_of_isTie` fires at each of them.

The three inequalities read the six weights and the three leverages of the triple
together with its three pair minors.  They are the first constraints the campaign
places on the generic stratum with the weights present. -/
theorem genericStratum_pairProducer_triple (D : WeightedDesign 6 3) (htie : IsTie D)
    (hheavy : AllHeavy D) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hXY : 0 < pairGapMinor (D.atom x) (D.atom y))
    (hXZ : 0 < pairGapMinor (D.atom x) (D.atom z))
    (hYZ : 0 < pairGapMinor (D.atom y) (D.atom z)) :
    (2 * (D.weight x + D.weight y) * pairGapMinor (D.atom x) (D.atom y)
        + D.weight x * (leverageOf (D.atom y) - 1)
        + D.weight y * (leverageOf (D.atom x) - 1)
      ≤ (leverageOf (D.atom x) - 1) + (leverageOf (D.atom y) - 1))
    ∧ (2 * (D.weight x + D.weight z) * pairGapMinor (D.atom x) (D.atom z)
        + D.weight x * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom x) - 1)
      ≤ (leverageOf (D.atom x) - 1) + (leverageOf (D.atom z) - 1))
    ∧ (2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)
      ≤ (leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1)) :=
  ⟨pairProducer_le_of_isTie D (by norm_num) htie hxy (hheavy x) (hheavy y) hXY,
    pairProducer_le_of_isTie D (by norm_num) htie hxz (hheavy x) (hheavy z) hXZ,
    pairProducer_le_of_isTie D (by norm_num) htie hyz (hheavy y) (hheavy z) hYZ⟩

/-- **THE PRODUCER BOUND, TOTALLED OVER THE TRIPLE.**  The three bounds of
`Gtz.genericStratum_pairProducer_triple`, added.  Each pair minor carries the total
of the two weights that own it, and each leverage excess carries the total of the
two weights that do NOT own it. -/
theorem genericStratum_pairProducer_total (D : WeightedDesign 6 3) (htie : IsTie D)
    (hheavy : AllHeavy D) {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hXY : 0 < pairGapMinor (D.atom x) (D.atom y))
    (hXZ : 0 < pairGapMinor (D.atom x) (D.atom z))
    (hYZ : 0 < pairGapMinor (D.atom y) (D.atom z)) :
    2 * ((D.weight x + D.weight y) * pairGapMinor (D.atom x) (D.atom y)
          + (D.weight x + D.weight z) * pairGapMinor (D.atom x) (D.atom z)
          + (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z))
        + D.weight x * ((leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1))
        + D.weight y * ((leverageOf (D.atom x) - 1) + (leverageOf (D.atom z) - 1))
        + D.weight z * ((leverageOf (D.atom x) - 1) + (leverageOf (D.atom y) - 1))
      ≤ 2 * ((leverageOf (D.atom x) - 1) + (leverageOf (D.atom y) - 1)
          + (leverageOf (D.atom z) - 1)) := by
  obtain ⟨hone, htwo, hthree⟩ :=
    genericStratum_pairProducer_triple D htie hheavy hxy hxz hyz hXY hXZ hYZ
  linarith

/-- **THE EQUALITY CASE OF THE PRODUCER BOUND.**  At a tie with an admissible heavy
pair, every triple through the pair has a nonpositive gap determinant, and the
off-pair moment totals those determinants exactly.  So equality in the producer
bound forces every one of them to VANISH.

At `(6,3)` that is four singular triples for one pair, and twelve for the three
pairs of a generic dominator.  The strict positivity of the weights is what turns
the total into a per-label statement.  The weight-boundary witness
`Gtz.cornerFloor_obstruction` attains the equality with two weights at zero, and
there the conclusion fails at those two labels. -/
theorem tripleGapDet_eq_zero_of_pairProducer_eq (D : WeightedDesign m 3)
    (htie : IsTie D) {y z : Fin m} (hyz : y ≠ z)
    (hheavy : 1 < leverageOf (D.atom y))
    (hadmissible : 0 < pairGapMinor (D.atom y) (D.atom z))
    (heq : 2 * (D.weight y + D.weight z) * pairGapMinor (D.atom y) (D.atom z)
        + D.weight y * (leverageOf (D.atom z) - 1)
        + D.weight z * (leverageOf (D.atom y) - 1)
      = (leverageOf (D.atom y) - 1) + (leverageOf (D.atom z) - 1)) :
    ∀ e ∈ ({y, z} : Finset (Fin m))ᶜ,
      tripleGapDet (D.atom y) (D.atom z) (D.atom e) = 0 := by
  classical
  have hmoment := sum_offPair_weight_mul_tripleGapDet D hyz
  have hnonpos : ∀ e ∈ ({y, z} : Finset (Fin m))ᶜ,
      D.weight e * tripleGapDet (D.atom y) (D.atom z) (D.atom e) ≤ 0 := by
    intro e hmem
    have hmemNot := Finset.mem_compl.mp hmem
    have hye : y ≠ e := by intro heqe; exact hmemNot (by rw [← heqe]; simp)
    have hze : z ≠ e := by intro heqe; exact hmemNot (by rw [← heqe]; simp)
    exact mul_nonpos_of_nonneg_of_nonpos (D.weight_pos e).le
      (tripleGapDet_nonpos_of_isTie D htie hyz hye hze hheavy hadmissible)
  have hzero : ∑ e ∈ ({y, z} : Finset (Fin m))ᶜ,
      D.weight e * tripleGapDet (D.atom y) (D.atom z) (D.atom e) = 0 := by
    rw [hmoment]; linarith
  intro e hmem
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hzero e hmem
  rcases mul_eq_zero.mp hterm with hw | hdet
  · exact absurd hw (ne_of_gt (D.weight_pos e))
  · exact hdet

/-! ## 3. The weight-boundary fence, measured -/

/-- The squared pairing of the corner axis atom with a rim atom of the
weight-boundary witness. -/
theorem cornerFloor_pairing_sq_zeroThree :
    (cornerFloorAtom 0 ⬝ᵥ cornerFloorAtom 3) ^ 2 = 5 / 9 := by
  simp only [dotProduct, Fin.sum_univ_three, cornerFloorAtom, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons]
  nlinarith [rootThree_sq_eq, rootFifteen_sq_eq, rootThree_pos, rootFifteen_pos]

/-- The pair minor of the corner axis atom and a rim atom is `5/3`. -/
theorem cornerFloor_pairGapMinor_zeroThree :
    pairGapMinor (cornerFloorAtom 0) (cornerFloorAtom 3) = 5 / 3 := by
  rw [pairGapMinor, cornerFloor_pairing_sq_zeroThree, cornerFloor_leverage 0,
    cornerFloor_leverage 3]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]

/-- **THE PRODUCER BOUND IS ATTAINED AT THE WEIGHT-BOUNDARY WITNESS, RIM PAIR.**
The pair `(3,4)` lies inside the generic dominator `{3,4,5}` of
`Gtz.cornerFloor_obstruction`.  Both leverages are `13/3`, the pair minor is
`25/3`, and both weights are `1/6`.  The two sides of the producer bound are both
`20/3`.

The witness satisfies every clause of a primitive all-heavy `(6,3)` tie with a
generic dominator, and only the two zero weights at labels `1` and `2` keep it
outside the design space.  So the producer bound cannot separate it, and no
constant strengthening of the bound closes the generic stratum. -/
theorem cornerFloor_pairProducer_tight_threeFour :
    2 * (cornerFloorWeight 3 + cornerFloorWeight 4)
          * pairGapMinor (cornerFloorAtom 3) (cornerFloorAtom 4)
        + cornerFloorWeight 3 * (leverageOf (cornerFloorAtom 4) - 1)
        + cornerFloorWeight 4 * (leverageOf (cornerFloorAtom 3) - 1)
      = (leverageOf (cornerFloorAtom 3) - 1) + (leverageOf (cornerFloorAtom 4) - 1) := by
  rw [cornerFloor_pairGapMinor_345.1, cornerFloor_leverage 3, cornerFloor_leverage 4]
  norm_num [cornerFloorWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]

/-- **THE PRODUCER BOUND IS ATTAINED AT THE WEIGHT-BOUNDARY WITNESS, MIXED PAIR.**
The pair `(0,3)` lies inside the generic dominator `{0,3,4}`.  The leverages are
`5/3` and `13/3`, the pair minor is `5/3`, and the weights are `1/2` and `1/6`.
The two sides of the producer bound are both `4`.

The equality holds at a pair that carries the heaviest weight of the witness, so
the tightness is not an artefact of the two zero weights. -/
theorem cornerFloor_pairProducer_tight_zeroThree :
    2 * (cornerFloorWeight 0 + cornerFloorWeight 3)
          * pairGapMinor (cornerFloorAtom 0) (cornerFloorAtom 3)
        + cornerFloorWeight 0 * (leverageOf (cornerFloorAtom 3) - 1)
        + cornerFloorWeight 3 * (leverageOf (cornerFloorAtom 0) - 1)
      = (leverageOf (cornerFloorAtom 0) - 1) + (leverageOf (cornerFloorAtom 3) - 1) := by
  rw [cornerFloor_pairGapMinor_zeroThree, cornerFloor_leverage 0, cornerFloor_leverage 3]
  norm_num [cornerFloorWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]

/-! ## 4. The all-heavy clause is free -/

/-- **THE GENERIC ENTRY WITHOUT THE ALL-HEAVY CLAUSE.**  The same statement as
`Gtz.GenericStratumClosedSixThree` with the leverage hypothesis removed. -/
def GenericStratumClosedSixThreeCore : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      Dominates D ({x, y, z} : Finset (Fin 6)) →
      0 < pairGapMinor (D.atom x) (D.atom y) →
      0 < pairGapMinor (D.atom x) (D.atom z) →
      0 < pairGapMinor (D.atom y) (D.atom z) →
      HasParallelPair D

/-- **THE ALL-HEAVY CLAUSE OF THE GENERIC ENTRY IS REDUNDANT.**  A primitive
`(6,3)` tie is all-heavy by `Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree`,
because a unit atom of a `(6,3)` tie forces a parallel pair. -/
theorem genericStratumClosedSixThree_iff_core :
    GenericStratumClosedSixThree ↔ GenericStratumClosedSixThreeCore := by
  constructor
  · intro hfull D htie hprimitive x y z hxy hxz hyz hdom hXY hXZ hYZ
    exact hfull D htie hprimitive
      (allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie)
      x y z hxy hxz hyz hdom hXY hXZ hYZ
  · intro hcore D htie hprimitive _ x y z hxy hxz hyz hdom hXY hXZ hYZ
    exact hcore D htie hprimitive x y z hxy hxz hyz hdom hXY hXZ hYZ

/-- **THE CELL FROM THE CORE ENTRY AND THE SELECTOR.**  The restatement of
`Gtz.gtzWeighted_six_three_of_generic_of_selector` against the entry without the
all-heavy clause. -/
theorem gtzWeighted_six_three_of_core_of_selector
    (hselect : GenericDominatorSelectorSixThree)
    (hcore : GenericStratumClosedSixThreeCore) :
    GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_generic_of_selector hselect
    (genericStratumClosedSixThree_iff_core.mpr hcore)

end Gtz
