/-
# The uniform split ties of types A, B and D: exact designs and their properties

At uniform weight `1/6` the chart objective of a `WeightedDesign 6 3` has the exact
minimum `1/6`, attained at four types of split tie that the atom shares classify.
`Gtz/Wave/UniformSplitTieDesigns.lean` lands type C.  This module lands the other
three types as exact designs, with the same proof pattern, and it proves at each
one the properties that the record states.

## The three designs

Type A has shares `9/14` three times and `5/14` three times, one parallel pair, `13`
dominators and the class `23`.  Type B has shares `11/18` four times and `5/18` two
times, one parallel pair, `12` dominators and the class `20`.  Type D has shares
`13/18` two times and `7/18` four times, two parallel pairs, `12` dominators and the
class `55`.  Types A and D are new designs.  Type B is ALREADY in the tree as
`Gtz.uniformTieDesign`, the apex-split child of the `(5,3)` parent of
`Gtz/Quantitative/UniformWeightTie.lean`, so this module proves the type B properties
about that design and defines no second copy.  The Gram of type A lives in
`Q(sqrt 2, sqrt 5)` and the Grams of B and D in `Q(sqrt 10)`.  The atom coordinates
need the four radicals `sqrt 2`, `sqrt 3`, `sqrt 5` and `sqrt 7`, because the areas of
atom pairs are basis invariants that carry `sqrt 7` at type A and `sqrt 3` at every
type.

## What each design proves

Each design is an exact tie: a triple dominates, and no triple dominates strictly.
The dominators are the tight triples, each with a vanishing gap determinant and a
positive pair minor, so the landed Sylvester criterion
`Gtz.dominates_of_pairGapMinor_pos_of_gapDet_nonneg` proves domination.  Every other
triple either holds a parallel pair, where `Gtz.not_dominates_of_parallel` applies, or
fails at an explicit probe with a rational negative excess.

## The parallel pairs and the two-graph

A pair is parallel when its cross norm vanishes.  At each design the parallel pairs
are exactly the pairs with a NEGATIVE pair minor, and exactly the edges that are
fully coherent in the two-graph.  The link word of each design is computed from its
sign table, and an explicit relabelling carries it to the class representative and
to the word that the record's labelling reads.

## The proof method

Every identity in the radicals is closed by `split_tie_ring`: normalise, replace the
even powers of the radicals by their values, and normalise again.  This is the one
place where the field enters, and it makes each table lemma a finite computation.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Reduction.RayleighCertificate
import Gtz.Reduction.Reductions
import Gtz.Design.TripleGramSylvester
import Gtz.Wave.UniformSplitTieDesigns
import Gtz.Wave.FourSetPsdLayer
import Gtz.Wave.PlaneShadowPairBridge
import Gtz.Ties.TotalTieCorankOne
import Gtz.Ties.SelectionObstruction
import Gtz.Quantitative.SectorClassWitnesses
import Gtz.Quantitative.EdgeOrbitSectors
import Gtz.Quantitative.SubsetDeterminantBound
import Gtz.Quantitative.ClassRouteCost
import Gtz.Quantitative.UniformWeightTie
import Gtz.Certificates.ResidueDissolution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix

/-! ## The radicals

The squares of `sqrt 2`, `sqrt 3` and `sqrt 5` are `Gtz.sqrt_two_sq`,
`Gtz.splitTieC_root_three_sq` and `Gtz.sqrt_five_sq` in the tree.  The fourth radical
and the higher even powers are new. -/

/-- The square of `sqrt 7`. -/
theorem splitTie_root_seven_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

/-- The fourth power of `sqrt 2`. -/
theorem splitTie_root_two_pow_four : Real.sqrt 2 ^ 4 = 4 := by
  rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, sqrt_two_sq]; norm_num

/-- The fourth power of `sqrt 3`. -/
theorem splitTie_root_three_pow_four : Real.sqrt 3 ^ 4 = 9 := by
  rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, splitTieC_root_three_sq]; norm_num

/-- The fourth power of `sqrt 5`. -/
theorem splitTie_root_five_pow_four : Real.sqrt 5 ^ 4 = 25 := by
  rw [show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, sqrt_five_sq]; norm_num

/-- The fourth power of `sqrt 7`. -/
theorem splitTie_root_seven_pow_four : Real.sqrt 7 ^ 4 = 49 := by
  rw [show Real.sqrt 7 ^ 4 = (Real.sqrt 7 ^ 2) ^ 2 by ring, splitTie_root_seven_sq]; norm_num

/-- The sixth power of `sqrt 2`. -/
theorem splitTie_root_two_pow_six : Real.sqrt 2 ^ 6 = 8 := by
  rw [show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, sqrt_two_sq]; norm_num

/-- The sixth power of `sqrt 3`. -/
theorem splitTie_root_three_pow_six : Real.sqrt 3 ^ 6 = 27 := by
  rw [show Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 by ring, splitTieC_root_three_sq]; norm_num

/-- The sixth power of `sqrt 5`. -/
theorem splitTie_root_five_pow_six : Real.sqrt 5 ^ 6 = 125 := by
  rw [show Real.sqrt 5 ^ 6 = (Real.sqrt 5 ^ 2) ^ 3 by ring, sqrt_five_sq]; norm_num

/-- The sixth power of `sqrt 7`. -/
theorem splitTie_root_seven_pow_six : Real.sqrt 7 ^ 6 = 343 := by
  rw [show Real.sqrt 7 ^ 6 = (Real.sqrt 7 ^ 2) ^ 3 by ring, splitTie_root_seven_sq]; norm_num

/-- Close a polynomial identity, or a numeric comparison, in the four radicals: normalise,
replace the even powers by their values, and normalise again. -/
macro "split_tie_ring" : tactic =>
  `(tactic| (try ring_nf
             try simp only [sqrt_two_sq, splitTieC_root_three_sq, sqrt_five_sq,
               splitTie_root_seven_sq, splitTie_root_two_pow_four, splitTie_root_three_pow_four,
               splitTie_root_five_pow_four, splitTie_root_seven_pow_four, splitTie_root_two_pow_six,
               splitTie_root_three_pow_six, splitTie_root_five_pow_six, splitTie_root_seven_pow_six]
             try ring_nf
             try norm_num))

/-! ## Two edge-sign readers

`Gtz.edgeSign` is an `if` on the sign of the pairing.  The two lemmas below read it from
a sign fact, so a sign table needs no case split on the `if`. -/

/-- A nonnegative pairing has edge sign `+1`. -/
theorem edgeSign_eq_one_of_nonneg {m : ℕ} (D : WeightedDesign m 3) (atomFirst atomSecond : Fin m)
    (hnonneg : 0 ≤ atomPairing D atomFirst atomSecond) : edgeSign D atomFirst atomSecond = 1 := by
  unfold edgeSign; simp [hnonneg]

/-- A negative pairing has edge sign `-1`. -/
theorem edgeSign_eq_neg_one_of_neg {m : ℕ} (D : WeightedDesign m 3) (atomFirst atomSecond : Fin m)
    (hneg : atomPairing D atomFirst atomSecond < 0) : edgeSign D atomFirst atomSecond = -1 := by
  unfold edgeSign; simp [not_le.mpr hneg]

/-! ## The excess form of a triple -/

/-- The excess quadratic form of a triple, written out on its three atoms.  The general
form of the type C lemma of `Gtz/Wave/UniformSplitTieDesigns.lean`. -/
theorem dominationGap_triple {m dim : ℕ} (D : WeightedDesign m dim)
    (first second third : Fin m) (hfs : first ≠ second) (hft : first ≠ third)
    (hst : second ≠ third) (probe : Fin dim → ℝ) :
    probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe)
      = (D.atom first ⬝ᵥ probe) ^ 2 + (D.atom second ⬝ᵥ probe) ^ 2
        + (D.atom third ⬝ᵥ probe) ^ 2 - probe ⬝ᵥ probe := by
  rw [dominationGap_form, Finset.sum_insert (by simp [hfs, hft]),
    Finset.sum_insert (by simp [hst]), Finset.sum_singleton]
  ring


/-! ## The type A tie

The shares are `9/14` at the atoms `[0, 2, 5]` and `5/14`
at the atoms `[1, 3, 4]`.
The Gram lives in `Q(sqrt 2, sqrt 5)`, and the atoms in `Q(sqrt 2, sqrt 3, sqrt 5, sqrt 7)`.
The parallel pair is `{1, 4}`.  The link word of this
labelling is `747`, in the class of the representative `23`, and the relabelling
`[2, 1, 0, 5, 3, 4]` reads the record's word `467`.  The design carries
`13` dominators, `6` coherent and `7` incoherent.
-/

/-- The six atoms of the type A uniform split tie.  Every entry is a product of the
four radicals times a rational number. -/
noncomputable def splitTieAAtom : Fin 6 → Fin 3 → ℝ :=
  ![![-(5 * Real.sqrt 3 * Real.sqrt 7 / 21), 2 * Real.sqrt 2 * Real.sqrt 3 / 3, 0],
    ![-(Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 / 21),
      -(Real.sqrt 3 * Real.sqrt 5 / 3), 0],
    ![Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 7 / 7, 0, Real.sqrt 3],
    ![Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 / 7, 0, 0],
    ![Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 / 21, Real.sqrt 3 * Real.sqrt 5 / 3, 0],
    ![-(Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 7 / 7), 0, Real.sqrt 3]]

/-- The leverage table of the type A tie, as rationals. -/
def splitTieALeverage : Fin 6 → ℚ :=
  ![27/7, 15/7, 27/7, 15/7, 15/7, 27/7]

/-- **The leverage table**: `27/7` at the heavy atoms and
`15/7` at the light ones. -/
theorem splitTieAAtom_leverage (index : Fin 6) :
    leverageOf (splitTieAAtom index) = (splitTieALeverage index : ℝ) := by
  fin_cases index <;>
    simp [splitTieAAtom, splitTieALeverage, leverageOf, Fin.sum_univ_three] <;> split_tie_ring

/-- The parallel pair: atom `4` is the negative of atom `1`. -/
theorem splitTieAAtom_4_eq_neg_1 : splitTieAAtom 4 = -splitTieAAtom 1 := by
  ext coord; fin_cases coord <;> simp [splitTieAAtom]

/-- **The type A uniform split tie** as a weighted `(6,3)` design at the uniform
weight `1/6`.  Parseval is exact in the four radicals. -/
noncomputable def splitTieADesign : WeightedDesign 6 3 where
  atom := splitTieAAtom
  weight := fun _ => (1 : ℝ) / 6
  weight_pos := fun _ => by norm_num
  weight_sum_one := by rw [Fin.sum_univ_six]; norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul]
    fin_cases rowIndex <;> fin_cases colIndex <;> simp [splitTieAAtom] <;> split_tie_ring

@[simp] theorem splitTieADesign_atom : splitTieADesign.atom = splitTieAAtom := rfl

@[simp] theorem splitTieADesign_weight (index : Fin 6) : splitTieADesign.weight index = 1 / 6 := rfl

/-- The share table of the type A tie, as rationals. -/
def splitTieAShare : Fin 6 → ℚ :=
  ![9/14, 5/14, 9/14, 5/14, 5/14, 9/14]

/-- **The share table**: `weight * leverage` is `9/14` at the heavy atoms and
`5/14` at the light ones.  This is the share pattern that names type A. -/
theorem splitTieADesign_share (index : Fin 6) :
    splitTieADesign.weight index * leverageOf (splitTieADesign.atom index)
      = (splitTieAShare index : ℝ) := by
  rw [splitTieADesign_weight, splitTieADesign_atom, splitTieAAtom_leverage]
  fin_cases index <;> simp [splitTieALeverage, splitTieAShare] <;> norm_num

/-- Every atom has leverage above one, so the design is all-heavy. -/
theorem splitTieADesign_allHeavy : AllHeavy splitTieADesign := by
  intro index
  rw [splitTieADesign_atom, splitTieAAtom_leverage]
  fin_cases index <;> simp [splitTieALeverage] <;> norm_num

/-- The inner-product table of the atoms.  The diagonal holds the leverages. -/
noncomputable def splitTieAPairing : Fin 6 → Fin 6 → ℝ :=
  ![![27 / 7, -(3 * Real.sqrt 2 * Real.sqrt 5 / 7), -(5 * Real.sqrt 2 / 7), -(5 * Real.sqrt 5 / 7),
      3 * Real.sqrt 2 * Real.sqrt 5 / 7, 5 * Real.sqrt 2 / 7],
    ![-(3 * Real.sqrt 2 * Real.sqrt 5 / 7), 15 / 7, -(2 * Real.sqrt 5 / 7), -(5 * Real.sqrt 2 / 7),
      -(15 / 7), 2 * Real.sqrt 5 / 7],
    ![-(5 * Real.sqrt 2 / 7), -(2 * Real.sqrt 5 / 7), 27 / 7, 3 * Real.sqrt 2 * Real.sqrt 5 / 7,
      2 * Real.sqrt 5 / 7, 15 / 7],
    ![-(5 * Real.sqrt 5 / 7), -(5 * Real.sqrt 2 / 7), 3 * Real.sqrt 2 * Real.sqrt 5 / 7, 15 / 7,
      5 * Real.sqrt 2 / 7, -(3 * Real.sqrt 2 * Real.sqrt 5 / 7)],
    ![3 * Real.sqrt 2 * Real.sqrt 5 / 7, -(15 / 7), 2 * Real.sqrt 5 / 7, 5 * Real.sqrt 2 / 7,
      15 / 7, -(2 * Real.sqrt 5 / 7)],
    ![5 * Real.sqrt 2 / 7, 2 * Real.sqrt 5 / 7, 15 / 7, -(3 * Real.sqrt 2 * Real.sqrt 5 / 7),
      -(2 * Real.sqrt 5 / 7), 27 / 7]]

/-- **The pairing table** of the type A tie. -/
theorem splitTieAAtom_dot (atomFirst atomSecond : Fin 6) :
    splitTieAAtom atomFirst ⬝ᵥ splitTieAAtom atomSecond
      = splitTieAPairing atomFirst atomSecond := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp [splitTieAAtom, splitTieAPairing, dotProduct, Fin.sum_univ_three] <;>
    split_tie_ring

/-- The pair gap minors, as rationals.  A negative entry marks a parallel pair. -/
def splitTieAPairMinor : Fin 6 → Fin 6 → ℚ :=
  ![![-47/7, 10/7, 50/7, 5/7, 10/7, 50/7],
    ![10/7, -23/7, 20/7, 2/7, -23/7, 20/7],
    ![50/7, 20/7, -47/7, 10/7, 20/7, 25/7],
    ![5/7, 2/7, 10/7, -23/7, 2/7, 10/7],
    ![10/7, -23/7, 20/7, 2/7, -23/7, 20/7],
    ![50/7, 20/7, 25/7, 10/7, 20/7, -47/7]]

/-- **The pair minor table** of the type A tie. -/
theorem splitTieAAtom_pairGapMinor (atomFirst atomSecond : Fin 6) :
    pairGapMinor (splitTieAAtom atomFirst) (splitTieAAtom atomSecond)
      = (splitTieAPairMinor atomFirst atomSecond : ℝ) := by
  rw [pairGapMinor, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAAtom_leverage]
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp [splitTieAPairing, splitTieALeverage, splitTieAPairMinor] <;>
    split_tie_ring

/-- The squared cross norms `|a|^2 |b|^2 - (a . b)^2`, as rationals.  A zero entry off
the diagonal marks a parallel pair. -/
def splitTieACrossNorm : Fin 6 → Fin 6 → ℚ :=
  ![![0, 45/7, 97/7, 40/7, 45/7, 97/7],
    ![45/7, 0, 55/7, 25/7, 0, 55/7],
    ![97/7, 55/7, 0, 45/7, 55/7, 72/7],
    ![40/7, 25/7, 45/7, 0, 25/7, 45/7],
    ![45/7, 0, 55/7, 25/7, 0, 55/7],
    ![97/7, 55/7, 72/7, 45/7, 55/7, 0]]

/-- **The cross norm table** of the type A tie. -/
theorem splitTieAAtom_crossNormSq (atomFirst atomSecond : Fin 6) :
    crossNormSq (splitTieAAtom atomFirst) (splitTieAAtom atomSecond)
      = (splitTieACrossNorm atomFirst atomSecond : ℝ) := by
  rw [crossNormSq_eq_leverage_mul_sub_sq, splitTieAAtom_dot, splitTieAAtom_leverage,
    splitTieAAtom_leverage]
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp [splitTieAPairing, splitTieALeverage, splitTieACrossNorm] <;>
    split_tie_ring

/-- **A pair is parallel exactly when its pair minor is negative.**  The table
comparison is a finite decision. -/
theorem splitTieAAtom_pairGapMinor_neg_iff_parallel (atomFirst atomSecond : Fin 6)
    (hne : atomFirst ≠ atomSecond) :
    pairGapMinor (splitTieAAtom atomFirst) (splitTieAAtom atomSecond) < 0
      ↔ crossNormSq (splitTieAAtom atomFirst) (splitTieAAtom atomSecond) = 0 := by
  rw [splitTieAAtom_pairGapMinor, splitTieAAtom_crossNormSq, Rat.cast_lt_zero, Rat.cast_eq_zero]
  revert hne atomFirst atomSecond
  decide +kernel

/-- The fifteen pairing signs, `true` where the pairing is negative. -/
def splitTieANeg : Fin 6 → Fin 6 → Bool :=
  ![![false, true, true, true, false, false],
    ![true, false, true, true, true, false],
    ![true, true, false, false, false, false],
    ![true, true, false, false, false, true],
    ![false, true, false, false, false, true],
    ![false, false, false, true, true, false]]

/-- **The edge signs** of the type A tie read the pairing table. -/
theorem splitTieADesign_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign splitTieADesign atomFirst atomSecond
      = if splitTieANeg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    first
      | (rw [edgeSign_eq_one_of_nonneg] <;>
          [(simp [splitTieANeg]; done);
           (rw [atomPairing, splitTieADesign_atom, splitTieAAtom_dot]
            simp [splitTieAPairing]
            try positivity)])
      | (rw [edgeSign_eq_neg_one_of_neg] <;>
          [(simp [splitTieANeg]; done);
           (rw [atomPairing, splitTieADesign_atom, splitTieAAtom_dot]
            simp [splitTieAPairing]
            try positivity)])

/-- **The two-graph of the type A tie in this labelling is the word `747`.** -/
theorem splitTieADesign_linkWordOf : linkWordOf splitTieADesign = 747 := by
  rw [linkWordOf_eq_packTenBits_of_negTable splitTieADesign splitTieANeg
    splitTieADesign_edgeSign]
  decide

/-- The relabelling that carries the word `747` to the class representative `23`. -/
def splitTieAToRepresentative : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 1 *
    Equiv.swap (3 : Fin 6) 5 *
    Equiv.swap (5 : Fin 6) 4

/-- **The class of the type A tie is `23`.** -/
theorem splitTieA_relabelLinkWord_representative :
    relabelLinkWord splitTieAToRepresentative 747 = 23 := by
  decide +kernel

/-- The same statement at the level of the design. -/
theorem splitTieADesign_linkWord_class :
    ∃ relabel : Equiv.Perm (Fin 6), relabelLinkWord relabel (linkWordOf splitTieADesign) = 23 :=
  ⟨splitTieAToRepresentative, by
    rw [splitTieADesign_linkWordOf]; exact splitTieA_relabelLinkWord_representative⟩

/-- The relabelling that carries the word `747` to the record's word `467`. -/
def splitTieAToRecord : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 2 *
    Equiv.swap (3 : Fin 6) 5 *
    Equiv.swap (5 : Fin 6) 4

/-- **The record's labelling** of the same tie reads the word `467`. -/
theorem splitTieA_relabelLinkWord_record :
    relabelLinkWord splitTieAToRecord 747 = 467 := by
  decide +kernel

/-- **THE PARALLEL PAIRS ARE EXACTLY THE FULLY COHERENT EDGES.**  A pair is parallel
when its cross norm vanishes.  An edge is fully coherent when every triangle through
it is coherent in the two-graph.  At the type A tie the two sets agree. -/
theorem splitTieADesign_parallel_iff_coherentEdge (atomFirst atomSecond : Fin 6)
    (hne : atomFirst ≠ atomSecond) :
    crossNormSq (splitTieADesign.atom atomFirst) (splitTieADesign.atom atomSecond) = 0
      ↔ ∀ third : Fin 6, third ≠ atomFirst → third ≠ atomSecond →
          sectorIncoherent (linkWordOf splitTieADesign) atomFirst atomSecond third = false := by
  rw [splitTieADesign_atom, splitTieAAtom_crossNormSq, splitTieADesign_linkWordOf,
    Rat.cast_eq_zero]
  revert hne atomFirst atomSecond
  decide +kernel

/-- The squared gap correlations `p^2 / ((l_a - 1)(l_b - 1))`, as rationals, zero on the
diagonal by convention. -/
def splitTieACorrelationSq : Fin 6 → Fin 6 → ℚ :=
  ![![0, 9/16, 1/8, 25/32, 9/16, 1/8],
    ![9/16, 0, 1/8, 25/32, 225/64, 1/8],
    ![1/8, 1/8, 0, 9/16, 1/8, 9/16],
    ![25/32, 25/32, 9/16, 0, 25/32, 9/16],
    ![9/16, 225/64, 1/8, 25/32, 0, 1/8],
    ![1/8, 1/8, 9/16, 9/16, 1/8, 0]]

/-- **The gap correlation table** of the type A tie. -/
theorem splitTieAAtom_gapCorrelationSq (atomFirst atomSecond : Fin 6)
    (hne : atomFirst ≠ atomSecond) :
    (splitTieAAtom atomFirst ⬝ᵥ splitTieAAtom atomSecond) ^ 2
      = (splitTieACorrelationSq atomFirst atomSecond : ℝ)
        * ((leverageOf (splitTieAAtom atomFirst) - 1)
          * (leverageOf (splitTieAAtom atomSecond) - 1)) := by
  rw [splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAAtom_leverage]
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    first
      | exact absurd rfl hne
      | (simp [splitTieAPairing, splitTieALeverage, splitTieACorrelationSq]
         split_tie_ring)

/-! ### The dominators of the type A tie

Each dominator is a TIGHT triple: its gap determinant vanishes, one of its pair minors
is positive, and the landed Sylvester criterion
`Gtz.dominates_of_pairGapMinor_pos_of_gapDet_nonneg` gives domination. -/

/-- The gap determinant of the triple `{0, 1, 2}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_012 :
    tripleGapDet (splitTieAAtom 0) (splitTieAAtom 1) (splitTieAAtom 2) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 1, 2}` dominates. -/
theorem splitTieADesign_dominates_012 : Dominates splitTieADesign {0, 1, 2} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 0) (splitTieADesign_allHeavy 1)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 0 1))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 0)
        (labelTwo := 1) (labelThree := 2) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_012]))

/-- The gap determinant of the triple `{0, 1, 5}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_015 :
    tripleGapDet (splitTieAAtom 0) (splitTieAAtom 1) (splitTieAAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 1, 5}` dominates. -/
theorem splitTieADesign_dominates_015 : Dominates splitTieADesign {0, 1, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 0) (splitTieADesign_allHeavy 1)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 0 1))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 0)
        (labelTwo := 1) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_015]))

/-- The gap determinant of the triple `{0, 2, 3}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_023 :
    tripleGapDet (splitTieAAtom 0) (splitTieAAtom 2) (splitTieAAtom 3) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 2, 3}` dominates. -/
theorem splitTieADesign_dominates_023 : Dominates splitTieADesign {0, 2, 3} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 0) (splitTieADesign_allHeavy 2)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 0 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 0)
        (labelTwo := 2) (labelThree := 3) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_023]))

/-- The gap determinant of the triple `{0, 2, 4}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_024 :
    tripleGapDet (splitTieAAtom 0) (splitTieAAtom 2) (splitTieAAtom 4) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 2, 4}` dominates. -/
theorem splitTieADesign_dominates_024 : Dominates splitTieADesign {0, 2, 4} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 0) (splitTieADesign_allHeavy 2)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 0 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 0)
        (labelTwo := 2) (labelThree := 4) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_024]))

/-- The gap determinant of the triple `{0, 2, 5}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_025 :
    tripleGapDet (splitTieAAtom 0) (splitTieAAtom 2) (splitTieAAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 2, 5}` dominates. -/
theorem splitTieADesign_dominates_025 : Dominates splitTieADesign {0, 2, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 0) (splitTieADesign_allHeavy 2)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 0 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 0)
        (labelTwo := 2) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_025]))

/-- The gap determinant of the triple `{0, 3, 5}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_035 :
    tripleGapDet (splitTieAAtom 0) (splitTieAAtom 3) (splitTieAAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 3, 5}` dominates. -/
theorem splitTieADesign_dominates_035 : Dominates splitTieADesign {0, 3, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 0) (splitTieADesign_allHeavy 3)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 0 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 0)
        (labelTwo := 3) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_035]))

/-- The gap determinant of the triple `{0, 4, 5}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_045 :
    tripleGapDet (splitTieAAtom 0) (splitTieAAtom 4) (splitTieAAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 4, 5}` dominates. -/
theorem splitTieADesign_dominates_045 : Dominates splitTieADesign {0, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 0) (splitTieADesign_allHeavy 4)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 0 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 0)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_045]))

/-- The gap determinant of the triple `{1, 2, 3}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_123 :
    tripleGapDet (splitTieAAtom 1) (splitTieAAtom 2) (splitTieAAtom 3) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 2, 3}` dominates. -/
theorem splitTieADesign_dominates_123 : Dominates splitTieADesign {1, 2, 3} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 1) (splitTieADesign_allHeavy 2)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 1 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 1)
        (labelTwo := 2) (labelThree := 3) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_123]))

/-- The gap determinant of the triple `{1, 2, 5}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_125 :
    tripleGapDet (splitTieAAtom 1) (splitTieAAtom 2) (splitTieAAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 2, 5}` dominates. -/
theorem splitTieADesign_dominates_125 : Dominates splitTieADesign {1, 2, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 1) (splitTieADesign_allHeavy 2)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 1 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 1)
        (labelTwo := 2) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_125]))

/-- The gap determinant of the triple `{1, 3, 5}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_135 :
    tripleGapDet (splitTieAAtom 1) (splitTieAAtom 3) (splitTieAAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 3, 5}` dominates. -/
theorem splitTieADesign_dominates_135 : Dominates splitTieADesign {1, 3, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 1) (splitTieADesign_allHeavy 3)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 1 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 1)
        (labelTwo := 3) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_135]))

/-- The gap determinant of the triple `{2, 3, 4}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_234 :
    tripleGapDet (splitTieAAtom 2) (splitTieAAtom 3) (splitTieAAtom 4) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{2, 3, 4}` dominates. -/
theorem splitTieADesign_dominates_234 : Dominates splitTieADesign {2, 3, 4} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 2) (splitTieADesign_allHeavy 3)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 2 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 2)
        (labelTwo := 3) (labelThree := 4) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_234]))

/-- The gap determinant of the triple `{2, 4, 5}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_245 :
    tripleGapDet (splitTieAAtom 2) (splitTieAAtom 4) (splitTieAAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{2, 4, 5}` dominates. -/
theorem splitTieADesign_dominates_245 : Dominates splitTieADesign {2, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 2) (splitTieADesign_allHeavy 4)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 2 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 2)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_245]))

/-- The gap determinant of the triple `{3, 4, 5}` vanishes. -/
theorem splitTieAAtom_tripleGapDet_345 :
    tripleGapDet (splitTieAAtom 3) (splitTieAAtom 4) (splitTieAAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieAAtom_dot, splitTieAAtom_leverage, splitTieAPairing,
    splitTieALeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{3, 4, 5}` dominates. -/
theorem splitTieADesign_dominates_345 : Dominates splitTieADesign {3, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieADesign
    (by decide) (by simp) (by simp)
    (splitTieADesign_allHeavy 3) (splitTieADesign_allHeavy 4)
    (by rw [splitTieADesign_atom, splitTieAAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieAPairMinor 3 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieADesign (labelOne := 3)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieADesign_atom, splitTieAAtom_tripleGapDet_345]))

/-! ### The triples of the type A tie that do not dominate -/

/-- The triple `{0, 1, 3}` fails at the probe below, whose excess is `-7`. -/
theorem splitTieADesign_not_dominates_013 : ¬ Dominates splitTieADesign {0, 1, 3} :=
  not_dominates_triple_of_negativeDirection splitTieADesign 0 1 3
    (by decide) (by decide) (by decide)
    ![0, 0, Real.sqrt 7] (by
      simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val]
      split_tie_ring)

/-- The triple `{0, 1, 4}` holds the parallel pair `{1, 4}`, so it does not dominate. -/
theorem splitTieADesign_not_dominates_014 : ¬ Dominates splitTieADesign {0, 1, 4} :=
  not_dominates_of_parallel splitTieADesign {0, 1, 4}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieADesign.atom 4 = (-1 : ℝ) • splitTieADesign.atom 1 by
      rw [splitTieADesign_atom, neg_one_smul, splitTieAAtom_4_eq_neg_1])

/-- The triple `{0, 3, 4}` fails at the probe below, whose excess is `-7`. -/
theorem splitTieADesign_not_dominates_034 : ¬ Dominates splitTieADesign {0, 3, 4} :=
  not_dominates_triple_of_negativeDirection splitTieADesign 0 3 4
    (by decide) (by decide) (by decide)
    ![0, 0, Real.sqrt 7] (by
      simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val]
      split_tie_ring)

/-- The triple `{1, 2, 4}` holds the parallel pair `{1, 4}`, so it does not dominate. -/
theorem splitTieADesign_not_dominates_124 : ¬ Dominates splitTieADesign {1, 2, 4} :=
  not_dominates_of_parallel splitTieADesign {1, 2, 4}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieADesign.atom 4 = (-1 : ℝ) • splitTieADesign.atom 1 by
      rw [splitTieADesign_atom, neg_one_smul, splitTieAAtom_4_eq_neg_1])

/-- The triple `{1, 3, 4}` holds the parallel pair `{1, 4}`, so it does not dominate. -/
theorem splitTieADesign_not_dominates_134 : ¬ Dominates splitTieADesign {1, 3, 4} :=
  not_dominates_of_parallel splitTieADesign {1, 3, 4}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieADesign.atom 4 = (-1 : ℝ) • splitTieADesign.atom 1 by
      rw [splitTieADesign_atom, neg_one_smul, splitTieAAtom_4_eq_neg_1])

/-- The triple `{1, 4, 5}` holds the parallel pair `{1, 4}`, so it does not dominate. -/
theorem splitTieADesign_not_dominates_145 : ¬ Dominates splitTieADesign {1, 4, 5} :=
  not_dominates_of_parallel splitTieADesign {1, 4, 5}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieADesign.atom 4 = (-1 : ℝ) • splitTieADesign.atom 1 by
      rw [splitTieADesign_atom, neg_one_smul, splitTieAAtom_4_eq_neg_1])

/-- The triple `{2, 3, 5}` fails at the probe below, whose excess is `-35`. -/
theorem splitTieADesign_not_dominates_235 : ¬ Dominates splitTieADesign {2, 3, 5} :=
  not_dominates_triple_of_negativeDirection splitTieADesign 2 3 5
    (by decide) (by decide) (by decide)
    ![0, -(Real.sqrt 5 * Real.sqrt 7), 0] (by
      simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val]
      split_tie_ring)

/-- The dominator set of the type A tie. -/
def splitTieADominators : Finset (Finset (Fin 6)) :=
  {{0, 1, 2},
    {0, 1, 5},
    {0, 2, 3},
    {0, 2, 4},
    {0, 2, 5},
    {0, 3, 5},
    {0, 4, 5},
    {1, 2, 3},
    {1, 2, 5},
    {1, 3, 5},
    {2, 3, 4},
    {2, 4, 5},
    {3, 4, 5}}

/-- **A triple dominates exactly when it is one of the 13 listed.** -/
theorem splitTieADesign_dominates_iff (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    Dominates splitTieADesign selected ↔ selected ∈ splitTieADominators := by
  rcases splitTieC_triple_cases selected hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_012⟩
  · exact ⟨fun h => absurd h splitTieADesign_not_dominates_013, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h splitTieADesign_not_dominates_014, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_015⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_023⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_024⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_025⟩
  · exact ⟨fun h => absurd h splitTieADesign_not_dominates_034, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_035⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_045⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_123⟩
  · exact ⟨fun h => absurd h splitTieADesign_not_dominates_124, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_125⟩
  · exact ⟨fun h => absurd h splitTieADesign_not_dominates_134, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_135⟩
  · exact ⟨fun h => absurd h splitTieADesign_not_dominates_145, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_234⟩
  · exact ⟨fun h => absurd h splitTieADesign_not_dominates_235, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_245⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieADesign_dominates_345⟩

open Classical in
/-- **The type A tie has exactly `13` dominators.** -/
theorem splitTieADesign_dominator_count :
    ((Finset.univ : Finset (Finset (Fin 6))).filter
      (fun selected => selected.card = 3 ∧ Dominates splitTieADesign selected)).card
      = 13 := by
  have hset : ((Finset.univ : Finset (Finset (Fin 6))).filter
      (fun selected => selected.card = 3 ∧ Dominates splitTieADesign selected))
      = splitTieADominators := by
    ext selected
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcard, hdom⟩
      exact (splitTieADesign_dominates_iff selected hcard).1 hdom
    · intro hmem
      have hcard : selected.card = 3 := by revert hmem selected; decide +kernel
      exact ⟨hcard, (splitTieADesign_dominates_iff selected hcard).2 hmem⟩
  rw [hset]
  decide

/-! ### No triple of the type A tie dominates strictly -/

/-- The triple `{0, 1, 2}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2 * Real.sqrt 7), -(1), 3]`. -/
theorem splitTieADesign_not_posDef_012 :
    ¬ (subsetSum splitTieADesign {0, 1, 2} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2 * Real.sqrt 7), -(1), 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 1 2 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 1, 3}` does not dominate, so it does not dominate strictly. -/
theorem splitTieADesign_not_posDef_013 :
    ¬ (subsetSum splitTieADesign {0, 1, 3} - 1).PosDef :=
  fun hposDef => splitTieADesign_not_dominates_013 hposDef.posSemidef

/-- The triple `{0, 1, 4}` does not dominate, so it does not dominate strictly. -/
theorem splitTieADesign_not_posDef_014 :
    ¬ (subsetSum splitTieADesign {0, 1, 4} - 1).PosDef :=
  fun hposDef => splitTieADesign_not_dominates_014 hposDef.posSemidef

/-- The triple `{0, 1, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2 * Real.sqrt 7, 1, 3]`. -/
theorem splitTieADesign_not_posDef_015 :
    ¬ (subsetSum splitTieADesign {0, 1, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2 * Real.sqrt 7, 1, 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 1 5 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 2, 3}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2 * Real.sqrt 7), -(4), 3]`. -/
theorem splitTieADesign_not_posDef_023 :
    ¬ (subsetSum splitTieADesign {0, 2, 3} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2 * Real.sqrt 7), -(4), 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 2 3 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 2, 4}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2 * Real.sqrt 7), -(1), 3]`. -/
theorem splitTieADesign_not_posDef_024 :
    ¬ (subsetSum splitTieADesign {0, 2, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2 * Real.sqrt 7), -(1), 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 2 4 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 2, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2 * Real.sqrt 7), -(4), 0]`. -/
theorem splitTieADesign_not_posDef_025 :
    ¬ (subsetSum splitTieADesign {0, 2, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2 * Real.sqrt 7), -(4), 0] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 2 5 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 3, 4}` does not dominate, so it does not dominate strictly. -/
theorem splitTieADesign_not_posDef_034 :
    ¬ (subsetSum splitTieADesign {0, 3, 4} - 1).PosDef :=
  fun hposDef => splitTieADesign_not_dominates_034 hposDef.posSemidef

/-- The triple `{0, 3, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2 * Real.sqrt 7, 4, 3]`. -/
theorem splitTieADesign_not_posDef_035 :
    ¬ (subsetSum splitTieADesign {0, 3, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2 * Real.sqrt 7, 4, 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 3 5 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2 * Real.sqrt 7, 1, 3]`. -/
theorem splitTieADesign_not_posDef_045 :
    ¬ (subsetSum splitTieADesign {0, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2 * Real.sqrt 7, 1, 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 4 5 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 2, 3}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2 * Real.sqrt 7), 5, 3]`. -/
theorem splitTieADesign_not_posDef_123 :
    ¬ (subsetSum splitTieADesign {1, 2, 3} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2 * Real.sqrt 7), 5, 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 2 3 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 2, 4}` does not dominate, so it does not dominate strictly. -/
theorem splitTieADesign_not_posDef_124 :
    ¬ (subsetSum splitTieADesign {1, 2, 4} - 1).PosDef :=
  fun hposDef => splitTieADesign_not_dominates_124 hposDef.posSemidef

/-- The triple `{1, 2, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2 * Real.sqrt 7, -(5), 0]`. -/
theorem splitTieADesign_not_posDef_125 :
    ¬ (subsetSum splitTieADesign {1, 2, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2 * Real.sqrt 7, -(5), 0] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 2 5 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 3, 4}` does not dominate, so it does not dominate strictly. -/
theorem splitTieADesign_not_posDef_134 :
    ¬ (subsetSum splitTieADesign {1, 3, 4} - 1).PosDef :=
  fun hposDef => splitTieADesign_not_dominates_134 hposDef.posSemidef

/-- The triple `{1, 3, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2 * Real.sqrt 7, -(5), 3]`. -/
theorem splitTieADesign_not_posDef_135 :
    ¬ (subsetSum splitTieADesign {1, 3, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2 * Real.sqrt 7, -(5), 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 3 5 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 4, 5}` does not dominate, so it does not dominate strictly. -/
theorem splitTieADesign_not_posDef_145 :
    ¬ (subsetSum splitTieADesign {1, 4, 5} - 1).PosDef :=
  fun hposDef => splitTieADesign_not_dominates_145 hposDef.posSemidef

/-- The triple `{2, 3, 4}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2 * Real.sqrt 7), 5, 3]`. -/
theorem splitTieADesign_not_posDef_234 :
    ¬ (subsetSum splitTieADesign {2, 3, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2 * Real.sqrt 7), 5, 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 2 3 4 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{2, 3, 5}` does not dominate, so it does not dominate strictly. -/
theorem splitTieADesign_not_posDef_235 :
    ¬ (subsetSum splitTieADesign {2, 3, 5} - 1).PosDef :=
  fun hposDef => splitTieADesign_not_dominates_235 hposDef.posSemidef

/-- The triple `{2, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2 * Real.sqrt 7, -(5), 0]`. -/
theorem splitTieADesign_not_posDef_245 :
    ¬ (subsetSum splitTieADesign {2, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2 * Real.sqrt 7, -(5), 0] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 2 4 5 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{3, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2 * Real.sqrt 7, -(5), 3]`. -/
theorem splitTieADesign_not_posDef_345 :
    ¬ (subsetSum splitTieADesign {3, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2 * Real.sqrt 7, -(5), 3] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 3 4 5 (by decide) (by decide) (by decide)]
    simp only [splitTieADesign_atom, splitTieAAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- **NO TRIPLE OF THE TYPE A TIE DOMINATES STRICTLY.** -/
theorem splitTieADesign_not_posDef (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    ¬ (subsetSum splitTieADesign selected - 1).PosDef := by
  rcases splitTieC_triple_cases selected hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact splitTieADesign_not_posDef_012
  · exact splitTieADesign_not_posDef_013
  · exact splitTieADesign_not_posDef_014
  · exact splitTieADesign_not_posDef_015
  · exact splitTieADesign_not_posDef_023
  · exact splitTieADesign_not_posDef_024
  · exact splitTieADesign_not_posDef_025
  · exact splitTieADesign_not_posDef_034
  · exact splitTieADesign_not_posDef_035
  · exact splitTieADesign_not_posDef_045
  · exact splitTieADesign_not_posDef_123
  · exact splitTieADesign_not_posDef_124
  · exact splitTieADesign_not_posDef_125
  · exact splitTieADesign_not_posDef_134
  · exact splitTieADesign_not_posDef_135
  · exact splitTieADesign_not_posDef_145
  · exact splitTieADesign_not_posDef_234
  · exact splitTieADesign_not_posDef_235
  · exact splitTieADesign_not_posDef_245
  · exact splitTieADesign_not_posDef_345

/-- **THE TYPE A UNIFORM SPLIT TIE IS AN EXACT TIE.**  A triple dominates, and no triple
dominates strictly.  So the uniform-weight floor `1/6` is attained a second time, at a
share pattern different from type C. -/
theorem splitTieADesign_isTie :
    (∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates splitTieADesign selected)
      ∧ ∀ selected : Finset (Fin 6), selected.card = 3 →
          ¬ (subsetSum splitTieADesign selected - 1).PosDef :=
  ⟨⟨{0, 1, 2}, by decide, splitTieADesign_dominates_012⟩, splitTieADesign_not_posDef⟩

/-- **The spike budget at a heavy pivot.**  At share `9/14` and weight `1/6`
the pivot excess is `K_pp = 10/21`, the spike trace is
`e = 1/8`, the off-pivot mass is `W' = 5/6`, and
`2 e + W' = 13/12`.  In the division-free form of
`Gtz.exists_deflated_pair_of_pivot_budget` the budget quantity is `13/12` times the
pivot excess. -/
theorem splitTieADesign_spikeBudget (index : Fin 6)
    (hheavy : index = 0 ∨ index = 2 ∨ index = 5) :
    (1 - splitTieADesign.weight index)
        * (splitTieADesign.weight index * leverageOf (splitTieADesign.atom index)
          - splitTieADesign.weight index)
      + 2 * splitTieADesign.weight index
          * (1 - splitTieADesign.weight index * leverageOf (splitTieADesign.atom index))
      = (13/12 : ℝ)
        * (splitTieADesign.weight index * leverageOf (splitTieADesign.atom index)
          - splitTieADesign.weight index) := by
  simp only [splitTieADesign_weight, splitTieADesign_atom, splitTieAAtom_leverage]
  rcases hheavy with rfl | rfl | rfl <;>
    simp [splitTieALeverage] <;> norm_num

/-! ## The type B tie

The shares are `11/18` at the atoms `[2, 3, 4, 5]` and `5/18`
at the atoms `[0, 1]`.
The Gram lives in `Q(sqrt 10)`, and the atoms in `Q(sqrt 2, sqrt 3, sqrt 5)`.
The parallel pair is `{0, 1}`.  The link word of this
labelling is `288`, in the class of the representative `20`, and the relabelling
`[2, 0, 3, 5, 1, 4]` reads the record's word `856`.  The design carries
`12` dominators, `8` coherent and `4` incoherent.
The design itself is PRIOR ART: it is `Gtz.uniformTieDesign` of
`Gtz/Quantitative/UniformWeightTie.lean`, the apex-split child of the `(5,3)` parent,
in that module's own labelling.  This section proves its two-graph, its dominator set,
its parallel pair and its spike budget against a literal atom table. -/

/-- The six atoms of the type B uniform split tie.  Every entry is a product of the
four radicals times a rational number. -/
noncomputable def splitTieBAtom : Fin 6 → Fin 3 → ℝ :=
  ![![Real.sqrt 3 * Real.sqrt 5 / 3, 0, 0],
    ![Real.sqrt 3 * Real.sqrt 5 / 3, 0, 0],
    ![-(Real.sqrt 2 * Real.sqrt 3 / 3), Real.sqrt 3, 0],
    ![Real.sqrt 2 * Real.sqrt 3 / 3, 0, Real.sqrt 3],
    ![Real.sqrt 2 * Real.sqrt 3 / 3, Real.sqrt 3, 0],
    ![-(Real.sqrt 2 * Real.sqrt 3 / 3), 0, Real.sqrt 3]]

/-- The leverage table of the type B tie, as rationals. -/
def splitTieBLeverage : Fin 6 → ℚ :=
  ![5/3, 5/3, 11/3, 11/3, 11/3, 11/3]

/-- **The leverage table**: `11/3` at the heavy atoms and
`5/3` at the light ones. -/
theorem splitTieBAtom_leverage (index : Fin 6) :
    leverageOf (splitTieBAtom index) = (splitTieBLeverage index : ℝ) := by
  fin_cases index <;>
    simp [splitTieBAtom, splitTieBLeverage, leverageOf, Fin.sum_univ_three] <;> split_tie_ring

/-- The parallel pair: atom `1` equals atom `0`. -/
theorem splitTieBAtom_1_eq_0 : splitTieBAtom 1 = splitTieBAtom 0 := rfl

/-- The apex length of the parent, in the four radicals. -/
theorem splitTieB_apexLength_eq :
    uniformTieApexLength = Real.sqrt 3 * Real.sqrt 5 / 3 := by
  rw [uniformTieApexLength, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
    div_eq_iff (by positivity)]
  split_tie_ring

/-- The rim axial component of the parent, in the four radicals. -/
theorem splitTieB_rimAxial_eq :
    uniformTieRimAxial = Real.sqrt 2 * Real.sqrt 3 / 3 := by
  rw [uniformTieRimAxial, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
    div_eq_iff (by positivity)]
  split_tie_ring

/-- **The tree's uniform tie is the type B table.**  Its atoms are the parent's atoms
at the class map `![0, 0, 1, 2, 3, 4]`, and the two radicals of the parent are
products of the four radicals of this module. -/
theorem uniformTieDesign_atom_eq : uniformTieDesign.atom = splitTieBAtom := by
  funext index
  fin_cases index <;>
    simp [uniformTieDesign_atom, uniformTieParentAtom, uniformTieClassOf, splitTieBAtom,
      splitTieB_apexLength_eq, splitTieB_rimAxial_eq]

/-- The share table of the type B tie, as rationals. -/
def splitTieBShare : Fin 6 → ℚ :=
  ![5/18, 5/18, 11/18, 11/18, 11/18, 11/18]

/-- **The share table**: `weight * leverage` is `11/18` at the heavy atoms and
`5/18` at the light ones.  This is the share pattern that names type B. -/
theorem uniformTieDesign_share (index : Fin 6) :
    uniformTieDesign.weight index * leverageOf (uniformTieDesign.atom index)
      = (splitTieBShare index : ℝ) := by
  rw [uniformTieDesign_weight, uniformTieDesign_atom_eq, splitTieBAtom_leverage]
  fin_cases index <;> simp [splitTieBLeverage, splitTieBShare] <;> norm_num

/-- The inner-product table of the atoms.  The diagonal holds the leverages. -/
noncomputable def splitTieBPairing : Fin 6 → Fin 6 → ℝ :=
  ![![5 / 3, 5 / 3, -(Real.sqrt 2 * Real.sqrt 5 / 3), Real.sqrt 2 * Real.sqrt 5 / 3,
      Real.sqrt 2 * Real.sqrt 5 / 3, -(Real.sqrt 2 * Real.sqrt 5 / 3)],
    ![5 / 3, 5 / 3, -(Real.sqrt 2 * Real.sqrt 5 / 3), Real.sqrt 2 * Real.sqrt 5 / 3,
      Real.sqrt 2 * Real.sqrt 5 / 3, -(Real.sqrt 2 * Real.sqrt 5 / 3)],
    ![-(Real.sqrt 2 * Real.sqrt 5 / 3), -(Real.sqrt 2 * Real.sqrt 5 / 3), 11 / 3, -(2 / 3), 7 / 3,
      2 / 3],
    ![Real.sqrt 2 * Real.sqrt 5 / 3, Real.sqrt 2 * Real.sqrt 5 / 3, -(2 / 3), 11 / 3, 2 / 3, 7 / 3],
    ![Real.sqrt 2 * Real.sqrt 5 / 3, Real.sqrt 2 * Real.sqrt 5 / 3, 7 / 3, 2 / 3, 11 / 3, -(2 / 3)],
    ![-(Real.sqrt 2 * Real.sqrt 5 / 3), -(Real.sqrt 2 * Real.sqrt 5 / 3), 2 / 3, 7 / 3, -(2 / 3),
      11 / 3]]

/-- **The pairing table** of the type B tie. -/
theorem splitTieBAtom_dot (atomFirst atomSecond : Fin 6) :
    splitTieBAtom atomFirst ⬝ᵥ splitTieBAtom atomSecond
      = splitTieBPairing atomFirst atomSecond := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp [splitTieBAtom, splitTieBPairing, dotProduct, Fin.sum_univ_three] <;>
    split_tie_ring

/-- The pair gap minors, as rationals.  A negative entry marks a parallel pair. -/
def splitTieBPairMinor : Fin 6 → Fin 6 → ℚ :=
  ![![-7/3, -7/3, 2/3, 2/3, 2/3, 2/3],
    ![-7/3, -7/3, 2/3, 2/3, 2/3, 2/3],
    ![2/3, 2/3, -19/3, 20/3, 5/3, 20/3],
    ![2/3, 2/3, 20/3, -19/3, 20/3, 5/3],
    ![2/3, 2/3, 5/3, 20/3, -19/3, 20/3],
    ![2/3, 2/3, 20/3, 5/3, 20/3, -19/3]]

/-- **The pair minor table** of the type B tie. -/
theorem splitTieBAtom_pairGapMinor (atomFirst atomSecond : Fin 6) :
    pairGapMinor (splitTieBAtom atomFirst) (splitTieBAtom atomSecond)
      = (splitTieBPairMinor atomFirst atomSecond : ℝ) := by
  rw [pairGapMinor, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBAtom_leverage]
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp [splitTieBPairing, splitTieBLeverage, splitTieBPairMinor] <;>
    split_tie_ring

/-- The squared cross norms `|a|^2 |b|^2 - (a . b)^2`, as rationals.  A zero entry off
the diagonal marks a parallel pair. -/
def splitTieBCrossNorm : Fin 6 → Fin 6 → ℚ :=
  ![![0, 0, 5, 5, 5, 5],
    ![0, 0, 5, 5, 5, 5],
    ![5, 5, 0, 13, 8, 13],
    ![5, 5, 13, 0, 13, 8],
    ![5, 5, 8, 13, 0, 13],
    ![5, 5, 13, 8, 13, 0]]

/-- **The cross norm table** of the type B tie. -/
theorem splitTieBAtom_crossNormSq (atomFirst atomSecond : Fin 6) :
    crossNormSq (splitTieBAtom atomFirst) (splitTieBAtom atomSecond)
      = (splitTieBCrossNorm atomFirst atomSecond : ℝ) := by
  rw [crossNormSq_eq_leverage_mul_sub_sq, splitTieBAtom_dot, splitTieBAtom_leverage,
    splitTieBAtom_leverage]
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp [splitTieBPairing, splitTieBLeverage, splitTieBCrossNorm] <;>
    split_tie_ring

/-- **A pair is parallel exactly when its pair minor is negative.**  The table
comparison is a finite decision. -/
theorem splitTieBAtom_pairGapMinor_neg_iff_parallel (atomFirst atomSecond : Fin 6)
    (hne : atomFirst ≠ atomSecond) :
    pairGapMinor (splitTieBAtom atomFirst) (splitTieBAtom atomSecond) < 0
      ↔ crossNormSq (splitTieBAtom atomFirst) (splitTieBAtom atomSecond) = 0 := by
  rw [splitTieBAtom_pairGapMinor, splitTieBAtom_crossNormSq, Rat.cast_lt_zero, Rat.cast_eq_zero]
  revert hne atomFirst atomSecond
  decide +kernel

/-- The fifteen pairing signs, `true` where the pairing is negative. -/
def splitTieBNeg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, true, false, false, true],
    ![false, false, true, false, false, true],
    ![true, true, false, true, false, false],
    ![false, false, true, false, false, false],
    ![false, false, false, false, false, true],
    ![true, true, false, false, true, false]]

/-- **The edge signs** of the type B tie read the pairing table. -/
theorem uniformTieDesign_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign uniformTieDesign atomFirst atomSecond
      = if splitTieBNeg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    first
      | (rw [edgeSign_eq_one_of_nonneg] <;>
          [(simp [splitTieBNeg]; done);
           (rw [atomPairing, uniformTieDesign_atom_eq, splitTieBAtom_dot]
            simp [splitTieBPairing]
            try positivity)])
      | (rw [edgeSign_eq_neg_one_of_neg] <;>
          [(simp [splitTieBNeg]; done);
           (rw [atomPairing, uniformTieDesign_atom_eq, splitTieBAtom_dot]
            simp [splitTieBPairing]
            try positivity)])

/-- **The two-graph of the type B tie in this labelling is the word `288`.** -/
theorem uniformTieDesign_linkWordOf : linkWordOf uniformTieDesign = 288 := by
  rw [linkWordOf_eq_packTenBits_of_negTable uniformTieDesign splitTieBNeg
    uniformTieDesign_edgeSign]
  decide

/-- The relabelling that carries the word `288` to the class representative `20`. -/
def splitTieBToRepresentative : Equiv.Perm (Fin 6) :=
  Equiv.swap (1 : Fin 6) 2 *
    Equiv.swap (2 : Fin 6) 3 *
    Equiv.swap (3 : Fin 6) 5

/-- **The class of the type B tie is `20`.** -/
theorem splitTieB_relabelLinkWord_representative :
    relabelLinkWord splitTieBToRepresentative 288 = 20 := by
  decide +kernel

/-- The same statement at the level of the design. -/
theorem uniformTieDesign_linkWord_class :
    ∃ relabel : Equiv.Perm (Fin 6), relabelLinkWord relabel (linkWordOf uniformTieDesign) = 20 :=
  ⟨splitTieBToRepresentative, by
    rw [uniformTieDesign_linkWordOf]; exact splitTieB_relabelLinkWord_representative⟩

/-- The relabelling that carries the word `288` to the record's word `856`. -/
def splitTieBToRecord : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 2 *
    Equiv.swap (2 : Fin 6) 3 *
    Equiv.swap (3 : Fin 6) 5 *
    Equiv.swap (5 : Fin 6) 4 *
    Equiv.swap (4 : Fin 6) 1

/-- **The record's labelling** of the same tie reads the word `856`. -/
theorem splitTieB_relabelLinkWord_record :
    relabelLinkWord splitTieBToRecord 288 = 856 := by
  decide +kernel

/-- **THE PARALLEL PAIRS ARE EXACTLY THE FULLY COHERENT EDGES.**  A pair is parallel
when its cross norm vanishes.  An edge is fully coherent when every triangle through
it is coherent in the two-graph.  At the type B tie the two sets agree. -/
theorem uniformTieDesign_parallel_iff_coherentEdge (atomFirst atomSecond : Fin 6)
    (hne : atomFirst ≠ atomSecond) :
    crossNormSq (uniformTieDesign.atom atomFirst) (uniformTieDesign.atom atomSecond) = 0
      ↔ ∀ third : Fin 6, third ≠ atomFirst → third ≠ atomSecond →
          sectorIncoherent (linkWordOf uniformTieDesign) atomFirst atomSecond third = false := by
  rw [uniformTieDesign_atom_eq, splitTieBAtom_crossNormSq, uniformTieDesign_linkWordOf,
    Rat.cast_eq_zero]
  revert hne atomFirst atomSecond
  decide +kernel

/-- The squared gap correlations `p^2 / ((l_a - 1)(l_b - 1))`, as rationals, zero on the
diagonal by convention. -/
def splitTieBCorrelationSq : Fin 6 → Fin 6 → ℚ :=
  ![![0, 25/4, 5/8, 5/8, 5/8, 5/8],
    ![25/4, 0, 5/8, 5/8, 5/8, 5/8],
    ![5/8, 5/8, 0, 1/16, 49/64, 1/16],
    ![5/8, 5/8, 1/16, 0, 1/16, 49/64],
    ![5/8, 5/8, 49/64, 1/16, 0, 1/16],
    ![5/8, 5/8, 1/16, 49/64, 1/16, 0]]

/-- **The gap correlation table** of the type B tie. -/
theorem splitTieBAtom_gapCorrelationSq (atomFirst atomSecond : Fin 6)
    (hne : atomFirst ≠ atomSecond) :
    (splitTieBAtom atomFirst ⬝ᵥ splitTieBAtom atomSecond) ^ 2
      = (splitTieBCorrelationSq atomFirst atomSecond : ℝ)
        * ((leverageOf (splitTieBAtom atomFirst) - 1)
          * (leverageOf (splitTieBAtom atomSecond) - 1)) := by
  rw [splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBAtom_leverage]
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    first
      | exact absurd rfl hne
      | (simp [splitTieBPairing, splitTieBLeverage, splitTieBCorrelationSq]
         split_tie_ring)

/-! ### The dominators of the type B tie

Each dominator is a TIGHT triple: its gap determinant vanishes, one of its pair minors
is positive, and the landed Sylvester criterion
`Gtz.dominates_of_pairGapMinor_pos_of_gapDet_nonneg` gives domination. -/

/-- The gap determinant of the triple `{0, 2, 3}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_023 :
    tripleGapDet (splitTieBAtom 0) (splitTieBAtom 2) (splitTieBAtom 3) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 2, 3}` dominates. -/
theorem uniformTieDesign_dominates_023 : Dominates uniformTieDesign {0, 2, 3} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 0) (uniformTieDesign_allHeavy 2)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 0 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 0)
        (labelTwo := 2) (labelThree := 3) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_023]))

/-- The gap determinant of the triple `{0, 2, 5}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_025 :
    tripleGapDet (splitTieBAtom 0) (splitTieBAtom 2) (splitTieBAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 2, 5}` dominates. -/
theorem uniformTieDesign_dominates_025 : Dominates uniformTieDesign {0, 2, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 0) (uniformTieDesign_allHeavy 2)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 0 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 0)
        (labelTwo := 2) (labelThree := 5) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_025]))

/-- The gap determinant of the triple `{0, 3, 4}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_034 :
    tripleGapDet (splitTieBAtom 0) (splitTieBAtom 3) (splitTieBAtom 4) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 3, 4}` dominates. -/
theorem uniformTieDesign_dominates_034 : Dominates uniformTieDesign {0, 3, 4} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 0) (uniformTieDesign_allHeavy 3)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 0 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 0)
        (labelTwo := 3) (labelThree := 4) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_034]))

/-- The gap determinant of the triple `{0, 4, 5}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_045 :
    tripleGapDet (splitTieBAtom 0) (splitTieBAtom 4) (splitTieBAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 4, 5}` dominates. -/
theorem uniformTieDesign_dominates_045 : Dominates uniformTieDesign {0, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 0) (uniformTieDesign_allHeavy 4)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 0 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 0)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_045]))

/-- The gap determinant of the triple `{1, 2, 3}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_123 :
    tripleGapDet (splitTieBAtom 1) (splitTieBAtom 2) (splitTieBAtom 3) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 2, 3}` dominates. -/
theorem uniformTieDesign_dominates_123 : Dominates uniformTieDesign {1, 2, 3} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 1) (uniformTieDesign_allHeavy 2)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 1 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 1)
        (labelTwo := 2) (labelThree := 3) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_123]))

/-- The gap determinant of the triple `{1, 2, 5}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_125 :
    tripleGapDet (splitTieBAtom 1) (splitTieBAtom 2) (splitTieBAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 2, 5}` dominates. -/
theorem uniformTieDesign_dominates_125 : Dominates uniformTieDesign {1, 2, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 1) (uniformTieDesign_allHeavy 2)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 1 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 1)
        (labelTwo := 2) (labelThree := 5) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_125]))

/-- The gap determinant of the triple `{1, 3, 4}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_134 :
    tripleGapDet (splitTieBAtom 1) (splitTieBAtom 3) (splitTieBAtom 4) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 3, 4}` dominates. -/
theorem uniformTieDesign_dominates_134 : Dominates uniformTieDesign {1, 3, 4} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 1) (uniformTieDesign_allHeavy 3)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 1 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 1)
        (labelTwo := 3) (labelThree := 4) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_134]))

/-- The gap determinant of the triple `{1, 4, 5}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_145 :
    tripleGapDet (splitTieBAtom 1) (splitTieBAtom 4) (splitTieBAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 4, 5}` dominates. -/
theorem uniformTieDesign_dominates_145 : Dominates uniformTieDesign {1, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 1) (uniformTieDesign_allHeavy 4)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 1 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 1)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_145]))

/-- The gap determinant of the triple `{2, 3, 4}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_234 :
    tripleGapDet (splitTieBAtom 2) (splitTieBAtom 3) (splitTieBAtom 4) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{2, 3, 4}` dominates. -/
theorem uniformTieDesign_dominates_234 : Dominates uniformTieDesign {2, 3, 4} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 2) (uniformTieDesign_allHeavy 3)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 2 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 2)
        (labelTwo := 3) (labelThree := 4) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_234]))

/-- The gap determinant of the triple `{2, 3, 5}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_235 :
    tripleGapDet (splitTieBAtom 2) (splitTieBAtom 3) (splitTieBAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{2, 3, 5}` dominates. -/
theorem uniformTieDesign_dominates_235 : Dominates uniformTieDesign {2, 3, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 2) (uniformTieDesign_allHeavy 3)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 2 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 2)
        (labelTwo := 3) (labelThree := 5) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_235]))

/-- The gap determinant of the triple `{2, 4, 5}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_245 :
    tripleGapDet (splitTieBAtom 2) (splitTieBAtom 4) (splitTieBAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{2, 4, 5}` dominates. -/
theorem uniformTieDesign_dominates_245 : Dominates uniformTieDesign {2, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 2) (uniformTieDesign_allHeavy 4)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 2 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 2)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_245]))

/-- The gap determinant of the triple `{3, 4, 5}` vanishes. -/
theorem splitTieBAtom_tripleGapDet_345 :
    tripleGapDet (splitTieBAtom 3) (splitTieBAtom 4) (splitTieBAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieBAtom_dot, splitTieBAtom_leverage, splitTieBPairing,
    splitTieBLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{3, 4, 5}` dominates. -/
theorem uniformTieDesign_dominates_345 : Dominates uniformTieDesign {3, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg uniformTieDesign
    (by decide) (by simp) (by simp)
    (uniformTieDesign_allHeavy 3) (uniformTieDesign_allHeavy 4)
    (by rw [uniformTieDesign_atom_eq, splitTieBAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieBPairMinor 3 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet uniformTieDesign (labelOne := 3)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        uniformTieDesign_atom_eq, splitTieBAtom_tripleGapDet_345]))

/-! ### The triples of the type B tie that do not dominate -/

/-- The triple `{0, 1, 2}` holds the parallel pair `{0, 1}`, so it does not dominate. -/
theorem uniformTieDesign_not_dominates_012 : ¬ Dominates uniformTieDesign {0, 1, 2} :=
  not_dominates_of_parallel uniformTieDesign {0, 1, 2}
    (by decide) (by simp) (by simp) (by decide)
    (show uniformTieDesign.atom 1 = (1 : ℝ) • uniformTieDesign.atom 0 by
      rw [uniformTieDesign_atom_eq, one_smul, splitTieBAtom_1_eq_0])

/-- The triple `{0, 1, 3}` holds the parallel pair `{0, 1}`, so it does not dominate. -/
theorem uniformTieDesign_not_dominates_013 : ¬ Dominates uniformTieDesign {0, 1, 3} :=
  not_dominates_of_parallel uniformTieDesign {0, 1, 3}
    (by decide) (by simp) (by simp) (by decide)
    (show uniformTieDesign.atom 1 = (1 : ℝ) • uniformTieDesign.atom 0 by
      rw [uniformTieDesign_atom_eq, one_smul, splitTieBAtom_1_eq_0])

/-- The triple `{0, 1, 4}` holds the parallel pair `{0, 1}`, so it does not dominate. -/
theorem uniformTieDesign_not_dominates_014 : ¬ Dominates uniformTieDesign {0, 1, 4} :=
  not_dominates_of_parallel uniformTieDesign {0, 1, 4}
    (by decide) (by simp) (by simp) (by decide)
    (show uniformTieDesign.atom 1 = (1 : ℝ) • uniformTieDesign.atom 0 by
      rw [uniformTieDesign_atom_eq, one_smul, splitTieBAtom_1_eq_0])

/-- The triple `{0, 1, 5}` holds the parallel pair `{0, 1}`, so it does not dominate. -/
theorem uniformTieDesign_not_dominates_015 : ¬ Dominates uniformTieDesign {0, 1, 5} :=
  not_dominates_of_parallel uniformTieDesign {0, 1, 5}
    (by decide) (by simp) (by simp) (by decide)
    (show uniformTieDesign.atom 1 = (1 : ℝ) • uniformTieDesign.atom 0 by
      rw [uniformTieDesign_atom_eq, one_smul, splitTieBAtom_1_eq_0])

/-- The triple `{0, 2, 4}` fails at the probe below, whose excess is `-2`. -/
theorem uniformTieDesign_not_dominates_024 : ¬ Dominates uniformTieDesign {0, 2, 4} :=
  not_dominates_triple_of_negativeDirection uniformTieDesign 0 2 4
    (by decide) (by decide) (by decide)
    ![0, 0, -(Real.sqrt 2)] (by
      simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val]
      split_tie_ring)

/-- The triple `{0, 3, 5}` fails at the probe below, whose excess is `-2`. -/
theorem uniformTieDesign_not_dominates_035 : ¬ Dominates uniformTieDesign {0, 3, 5} :=
  not_dominates_triple_of_negativeDirection uniformTieDesign 0 3 5
    (by decide) (by decide) (by decide)
    ![0, -(Real.sqrt 2), 0] (by
      simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val]
      split_tie_ring)

/-- The triple `{1, 2, 4}` fails at the probe below, whose excess is `-2`. -/
theorem uniformTieDesign_not_dominates_124 : ¬ Dominates uniformTieDesign {1, 2, 4} :=
  not_dominates_triple_of_negativeDirection uniformTieDesign 1 2 4
    (by decide) (by decide) (by decide)
    ![0, 0, -(Real.sqrt 2)] (by
      simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val]
      split_tie_ring)

/-- The triple `{1, 3, 5}` fails at the probe below, whose excess is `-2`. -/
theorem uniformTieDesign_not_dominates_135 : ¬ Dominates uniformTieDesign {1, 3, 5} :=
  not_dominates_triple_of_negativeDirection uniformTieDesign 1 3 5
    (by decide) (by decide) (by decide)
    ![0, -(Real.sqrt 2), 0] (by
      simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val]
      split_tie_ring)

/-- The dominator set of the type B tie. -/
def splitTieBDominators : Finset (Finset (Fin 6)) :=
  {{0, 2, 3},
    {0, 2, 5},
    {0, 3, 4},
    {0, 4, 5},
    {1, 2, 3},
    {1, 2, 5},
    {1, 3, 4},
    {1, 4, 5},
    {2, 3, 4},
    {2, 3, 5},
    {2, 4, 5},
    {3, 4, 5}}

/-- **A triple dominates exactly when it is one of the 12 listed.** -/
theorem uniformTieDesign_dominates_iff (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    Dominates uniformTieDesign selected ↔ selected ∈ splitTieBDominators := by
  rcases splitTieC_triple_cases selected hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact ⟨fun h => absurd h uniformTieDesign_not_dominates_012, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h uniformTieDesign_not_dominates_013, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h uniformTieDesign_not_dominates_014, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h uniformTieDesign_not_dominates_015, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_023⟩
  · exact ⟨fun h => absurd h uniformTieDesign_not_dominates_024, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_025⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_034⟩
  · exact ⟨fun h => absurd h uniformTieDesign_not_dominates_035, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_045⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_123⟩
  · exact ⟨fun h => absurd h uniformTieDesign_not_dominates_124, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_125⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_134⟩
  · exact ⟨fun h => absurd h uniformTieDesign_not_dominates_135, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_145⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_234⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_235⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_245⟩
  · exact ⟨fun _ => by decide, fun _ => uniformTieDesign_dominates_345⟩

open Classical in
/-- **The type B tie has exactly `12` dominators.** -/
theorem uniformTieDesign_dominator_count :
    ((Finset.univ : Finset (Finset (Fin 6))).filter
      (fun selected => selected.card = 3 ∧ Dominates uniformTieDesign selected)).card
      = 12 := by
  have hset : ((Finset.univ : Finset (Finset (Fin 6))).filter
      (fun selected => selected.card = 3 ∧ Dominates uniformTieDesign selected))
      = splitTieBDominators := by
    ext selected
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcard, hdom⟩
      exact (uniformTieDesign_dominates_iff selected hcard).1 hdom
    · intro hmem
      have hcard : selected.card = 3 := by revert hmem selected; decide +kernel
      exact ⟨hcard, (uniformTieDesign_dominates_iff selected hcard).2 hmem⟩
  rw [hset]
  decide

/-! ### No triple of the type B tie dominates strictly -/

/-- The triple `{0, 1, 2}` does not dominate, so it does not dominate strictly. -/
theorem uniformTieDesign_not_posDef_012 :
    ¬ (subsetSum uniformTieDesign {0, 1, 2} - 1).PosDef :=
  fun hposDef => uniformTieDesign_not_dominates_012 hposDef.posSemidef

/-- The triple `{0, 1, 3}` does not dominate, so it does not dominate strictly. -/
theorem uniformTieDesign_not_posDef_013 :
    ¬ (subsetSum uniformTieDesign {0, 1, 3} - 1).PosDef :=
  fun hposDef => uniformTieDesign_not_dominates_013 hposDef.posSemidef

/-- The triple `{0, 1, 4}` does not dominate, so it does not dominate strictly. -/
theorem uniformTieDesign_not_posDef_014 :
    ¬ (subsetSum uniformTieDesign {0, 1, 4} - 1).PosDef :=
  fun hposDef => uniformTieDesign_not_dominates_014 hposDef.posSemidef

/-- The triple `{0, 1, 5}` does not dominate, so it does not dominate strictly. -/
theorem uniformTieDesign_not_posDef_015 :
    ¬ (subsetSum uniformTieDesign {0, 1, 5} - 1).PosDef :=
  fun hposDef => uniformTieDesign_not_dominates_015 hposDef.posSemidef

/-- The triple `{0, 2, 3}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2), -(1), 1]`. -/
theorem uniformTieDesign_not_posDef_023 :
    ¬ (subsetSum uniformTieDesign {0, 2, 3} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2), -(1), 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 2 3 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 2, 4}` does not dominate, so it does not dominate strictly. -/
theorem uniformTieDesign_not_posDef_024 :
    ¬ (subsetSum uniformTieDesign {0, 2, 4} - 1).PosDef :=
  fun hposDef => uniformTieDesign_not_dominates_024 hposDef.posSemidef

/-- The triple `{0, 2, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2, 1, 1]`. -/
theorem uniformTieDesign_not_posDef_025 :
    ¬ (subsetSum uniformTieDesign {0, 2, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2, 1, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 2 5 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 3, 4}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2), 1, 1]`. -/
theorem uniformTieDesign_not_posDef_034 :
    ¬ (subsetSum uniformTieDesign {0, 3, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2), 1, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 3 4 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 3, 5}` does not dominate, so it does not dominate strictly. -/
theorem uniformTieDesign_not_posDef_035 :
    ¬ (subsetSum uniformTieDesign {0, 3, 5} - 1).PosDef :=
  fun hposDef => uniformTieDesign_not_dominates_035 hposDef.posSemidef

/-- The triple `{0, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2, -(1), 1]`. -/
theorem uniformTieDesign_not_posDef_045 :
    ¬ (subsetSum uniformTieDesign {0, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2, -(1), 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 4 5 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 2, 3}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2), -(1), 1]`. -/
theorem uniformTieDesign_not_posDef_123 :
    ¬ (subsetSum uniformTieDesign {1, 2, 3} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2), -(1), 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 2 3 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 2, 4}` does not dominate, so it does not dominate strictly. -/
theorem uniformTieDesign_not_posDef_124 :
    ¬ (subsetSum uniformTieDesign {1, 2, 4} - 1).PosDef :=
  fun hposDef => uniformTieDesign_not_dominates_124 hposDef.posSemidef

/-- The triple `{1, 2, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2, 1, 1]`. -/
theorem uniformTieDesign_not_posDef_125 :
    ¬ (subsetSum uniformTieDesign {1, 2, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2, 1, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 2 5 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 3, 4}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2), 1, 1]`. -/
theorem uniformTieDesign_not_posDef_134 :
    ¬ (subsetSum uniformTieDesign {1, 3, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2), 1, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 3 4 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 3, 5}` does not dominate, so it does not dominate strictly. -/
theorem uniformTieDesign_not_posDef_135 :
    ¬ (subsetSum uniformTieDesign {1, 3, 5} - 1).PosDef :=
  fun hposDef => uniformTieDesign_not_dominates_135 hposDef.posSemidef

/-- The triple `{1, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2, -(1), 1]`. -/
theorem uniformTieDesign_not_posDef_145 :
    ¬ (subsetSum uniformTieDesign {1, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2, -(1), 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 4 5 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{2, 3, 4}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2), 0, 1]`. -/
theorem uniformTieDesign_not_posDef_234 :
    ¬ (subsetSum uniformTieDesign {2, 3, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2), 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 2 3 4 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{2, 3, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 2), -(1), 0]`. -/
theorem uniformTieDesign_not_posDef_235 :
    ¬ (subsetSum uniformTieDesign {2, 3, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 2), -(1), 0] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 2 3 5 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{2, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2, 0, 1]`. -/
theorem uniformTieDesign_not_posDef_245 :
    ¬ (subsetSum uniformTieDesign {2, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2, 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 2 4 5 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{3, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 2, -(1), 0]`. -/
theorem uniformTieDesign_not_posDef_345 :
    ¬ (subsetSum uniformTieDesign {3, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 2, -(1), 0] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 3 4 5 (by decide) (by decide) (by decide)]
    simp only [uniformTieDesign_atom_eq, splitTieBAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- **NO TRIPLE OF THE TYPE B TIE DOMINATES STRICTLY.** -/
theorem uniformTieDesign_not_posDef (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    ¬ (subsetSum uniformTieDesign selected - 1).PosDef := by
  rcases splitTieC_triple_cases selected hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact uniformTieDesign_not_posDef_012
  · exact uniformTieDesign_not_posDef_013
  · exact uniformTieDesign_not_posDef_014
  · exact uniformTieDesign_not_posDef_015
  · exact uniformTieDesign_not_posDef_023
  · exact uniformTieDesign_not_posDef_024
  · exact uniformTieDesign_not_posDef_025
  · exact uniformTieDesign_not_posDef_034
  · exact uniformTieDesign_not_posDef_035
  · exact uniformTieDesign_not_posDef_045
  · exact uniformTieDesign_not_posDef_123
  · exact uniformTieDesign_not_posDef_124
  · exact uniformTieDesign_not_posDef_125
  · exact uniformTieDesign_not_posDef_134
  · exact uniformTieDesign_not_posDef_135
  · exact uniformTieDesign_not_posDef_145
  · exact uniformTieDesign_not_posDef_234
  · exact uniformTieDesign_not_posDef_235
  · exact uniformTieDesign_not_posDef_245
  · exact uniformTieDesign_not_posDef_345

/-- **The tree's tie is an exact tie**, which `Gtz.uniformTieDesign_isTie` already proves
through the splitting law.  The direct proof above agrees with it: the dominators are
the 12 tight triples, and every one of the twenty triples fails strictness. -/
theorem uniformTieDesign_isTie_direct :
    (∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates uniformTieDesign selected)
      ∧ ∀ selected : Finset (Fin 6), selected.card = 3 →
          ¬ (subsetSum uniformTieDesign selected - 1).PosDef :=
  ⟨⟨{0, 2, 3}, by decide, uniformTieDesign_dominates_023⟩, uniformTieDesign_not_posDef⟩

/-- **The spike budget at a heavy pivot.**  At share `11/18` and weight `1/6`
the pivot excess is `K_pp = 4/9`, the spike trace is
`e = 7/48`, the off-pivot mass is `W' = 5/6`, and
`2 e + W' = 9/8`.  In the division-free form of
`Gtz.exists_deflated_pair_of_pivot_budget` the budget quantity is `9/8` times the
pivot excess. -/
theorem uniformTieDesign_spikeBudget (index : Fin 6)
    (hheavy : index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) :
    (1 - uniformTieDesign.weight index)
        * (uniformTieDesign.weight index * leverageOf (uniformTieDesign.atom index)
          - uniformTieDesign.weight index)
      + 2 * uniformTieDesign.weight index
          * (1 - uniformTieDesign.weight index * leverageOf (uniformTieDesign.atom index))
      = (9/8 : ℝ)
        * (uniformTieDesign.weight index * leverageOf (uniformTieDesign.atom index)
          - uniformTieDesign.weight index) := by
  simp only [uniformTieDesign_weight, uniformTieDesign_atom_eq, splitTieBAtom_leverage]
  rcases hheavy with rfl | rfl | rfl | rfl <;>
    simp [splitTieBLeverage] <;> norm_num

/-! ## The type D tie

The shares are `13/18` at the atoms `[4, 5]` and `7/18`
at the atoms `[0, 1, 2, 3]`.
The Gram lives in `Q(sqrt 10)`, and the atoms in `Q(sqrt 2, sqrt 3, sqrt 5)`.
The parallel pairs are `{0, 3}` and `{1, 2}`.  The link word of this
labelling is `620`, in the class of the representative `55`, and the relabelling
`[0, 3, 4, 1, 5, 2]` reads the record's word `752`.  The design carries
`12` dominators, `0` coherent and `12` incoherent.
-/

/-- The six atoms of the type D uniform split tie.  Every entry is a product of the
four radicals times a rational number. -/
noncomputable def splitTieDAtom : Fin 6 → Fin 3 → ℝ :=
  ![![Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 / 6, Real.sqrt 2 * Real.sqrt 3 / 2, 0],
    ![Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 / 6, -(Real.sqrt 2 * Real.sqrt 3 / 2), 0],
    ![Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 / 6, -(Real.sqrt 2 * Real.sqrt 3 / 2), 0],
    ![Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 / 6, Real.sqrt 2 * Real.sqrt 3 / 2, 0],
    ![2 * Real.sqrt 3 / 3, 0, Real.sqrt 3],
    ![2 * Real.sqrt 3 / 3, 0, -(Real.sqrt 3)]]

/-- The leverage table of the type D tie, as rationals. -/
def splitTieDLeverage : Fin 6 → ℚ :=
  ![7/3, 7/3, 7/3, 7/3, 13/3, 13/3]

/-- **The leverage table**: `13/3` at the heavy atoms and
`7/3` at the light ones. -/
theorem splitTieDAtom_leverage (index : Fin 6) :
    leverageOf (splitTieDAtom index) = (splitTieDLeverage index : ℝ) := by
  fin_cases index <;>
    simp [splitTieDAtom, splitTieDLeverage, leverageOf, Fin.sum_univ_three] <;> split_tie_ring

/-- The parallel pair: atom `3` equals atom `0`. -/
theorem splitTieDAtom_3_eq_0 : splitTieDAtom 3 = splitTieDAtom 0 := rfl

/-- The parallel pair: atom `2` equals atom `1`. -/
theorem splitTieDAtom_2_eq_1 : splitTieDAtom 2 = splitTieDAtom 1 := rfl

/-- **The type D uniform split tie** as a weighted `(6,3)` design at the uniform
weight `1/6`.  Parseval is exact in the four radicals. -/
noncomputable def splitTieDDesign : WeightedDesign 6 3 where
  atom := splitTieDAtom
  weight := fun _ => (1 : ℝ) / 6
  weight_pos := fun _ => by norm_num
  weight_sum_one := by rw [Fin.sum_univ_six]; norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul]
    fin_cases rowIndex <;> fin_cases colIndex <;> simp [splitTieDAtom] <;> split_tie_ring

@[simp] theorem splitTieDDesign_atom : splitTieDDesign.atom = splitTieDAtom := rfl

@[simp] theorem splitTieDDesign_weight (index : Fin 6) : splitTieDDesign.weight index = 1 / 6 := rfl

/-- The share table of the type D tie, as rationals. -/
def splitTieDShare : Fin 6 → ℚ :=
  ![7/18, 7/18, 7/18, 7/18, 13/18, 13/18]

/-- **The share table**: `weight * leverage` is `13/18` at the heavy atoms and
`7/18` at the light ones.  This is the share pattern that names type D. -/
theorem splitTieDDesign_share (index : Fin 6) :
    splitTieDDesign.weight index * leverageOf (splitTieDDesign.atom index)
      = (splitTieDShare index : ℝ) := by
  rw [splitTieDDesign_weight, splitTieDDesign_atom, splitTieDAtom_leverage]
  fin_cases index <;> simp [splitTieDLeverage, splitTieDShare] <;> norm_num

/-- Every atom has leverage above one, so the design is all-heavy. -/
theorem splitTieDDesign_allHeavy : AllHeavy splitTieDDesign := by
  intro index
  rw [splitTieDDesign_atom, splitTieDAtom_leverage]
  fin_cases index <;> simp [splitTieDLeverage] <;> norm_num

/-- The inner-product table of the atoms.  The diagonal holds the leverages. -/
noncomputable def splitTieDPairing : Fin 6 → Fin 6 → ℝ :=
  ![![7 / 3, -(2 / 3), -(2 / 3), 7 / 3, Real.sqrt 2 * Real.sqrt 5 / 3,
      Real.sqrt 2 * Real.sqrt 5 / 3],
    ![-(2 / 3), 7 / 3, 7 / 3, -(2 / 3), Real.sqrt 2 * Real.sqrt 5 / 3,
      Real.sqrt 2 * Real.sqrt 5 / 3],
    ![-(2 / 3), 7 / 3, 7 / 3, -(2 / 3), Real.sqrt 2 * Real.sqrt 5 / 3,
      Real.sqrt 2 * Real.sqrt 5 / 3],
    ![7 / 3, -(2 / 3), -(2 / 3), 7 / 3, Real.sqrt 2 * Real.sqrt 5 / 3,
      Real.sqrt 2 * Real.sqrt 5 / 3],
    ![Real.sqrt 2 * Real.sqrt 5 / 3, Real.sqrt 2 * Real.sqrt 5 / 3, Real.sqrt 2 * Real.sqrt 5 / 3,
      Real.sqrt 2 * Real.sqrt 5 / 3, 13 / 3, -(5 / 3)],
    ![Real.sqrt 2 * Real.sqrt 5 / 3, Real.sqrt 2 * Real.sqrt 5 / 3, Real.sqrt 2 * Real.sqrt 5 / 3,
      Real.sqrt 2 * Real.sqrt 5 / 3, -(5 / 3), 13 / 3]]

/-- **The pairing table** of the type D tie. -/
theorem splitTieDAtom_dot (atomFirst atomSecond : Fin 6) :
    splitTieDAtom atomFirst ⬝ᵥ splitTieDAtom atomSecond
      = splitTieDPairing atomFirst atomSecond := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp [splitTieDAtom, splitTieDPairing, dotProduct, Fin.sum_univ_three] <;>
    split_tie_ring

/-- The pair gap minors, as rationals.  A negative entry marks a parallel pair. -/
def splitTieDPairMinor : Fin 6 → Fin 6 → ℚ :=
  ![![-11/3, 4/3, 4/3, -11/3, 10/3, 10/3],
    ![4/3, -11/3, -11/3, 4/3, 10/3, 10/3],
    ![4/3, -11/3, -11/3, 4/3, 10/3, 10/3],
    ![-11/3, 4/3, 4/3, -11/3, 10/3, 10/3],
    ![10/3, 10/3, 10/3, 10/3, -23/3, 25/3],
    ![10/3, 10/3, 10/3, 10/3, 25/3, -23/3]]

/-- **The pair minor table** of the type D tie. -/
theorem splitTieDAtom_pairGapMinor (atomFirst atomSecond : Fin 6) :
    pairGapMinor (splitTieDAtom atomFirst) (splitTieDAtom atomSecond)
      = (splitTieDPairMinor atomFirst atomSecond : ℝ) := by
  rw [pairGapMinor, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDAtom_leverage]
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp [splitTieDPairing, splitTieDLeverage, splitTieDPairMinor] <;>
    split_tie_ring

/-- The squared cross norms `|a|^2 |b|^2 - (a . b)^2`, as rationals.  A zero entry off
the diagonal marks a parallel pair. -/
def splitTieDCrossNorm : Fin 6 → Fin 6 → ℚ :=
  ![![0, 5, 5, 0, 9, 9],
    ![5, 0, 0, 5, 9, 9],
    ![5, 0, 0, 5, 9, 9],
    ![0, 5, 5, 0, 9, 9],
    ![9, 9, 9, 9, 0, 16],
    ![9, 9, 9, 9, 16, 0]]

/-- **The cross norm table** of the type D tie. -/
theorem splitTieDAtom_crossNormSq (atomFirst atomSecond : Fin 6) :
    crossNormSq (splitTieDAtom atomFirst) (splitTieDAtom atomSecond)
      = (splitTieDCrossNorm atomFirst atomSecond : ℝ) := by
  rw [crossNormSq_eq_leverage_mul_sub_sq, splitTieDAtom_dot, splitTieDAtom_leverage,
    splitTieDAtom_leverage]
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp [splitTieDPairing, splitTieDLeverage, splitTieDCrossNorm] <;>
    split_tie_ring

/-- **A pair is parallel exactly when its pair minor is negative.**  The table
comparison is a finite decision. -/
theorem splitTieDAtom_pairGapMinor_neg_iff_parallel (atomFirst atomSecond : Fin 6)
    (hne : atomFirst ≠ atomSecond) :
    pairGapMinor (splitTieDAtom atomFirst) (splitTieDAtom atomSecond) < 0
      ↔ crossNormSq (splitTieDAtom atomFirst) (splitTieDAtom atomSecond) = 0 := by
  rw [splitTieDAtom_pairGapMinor, splitTieDAtom_crossNormSq, Rat.cast_lt_zero, Rat.cast_eq_zero]
  revert hne atomFirst atomSecond
  decide +kernel

/-- The fifteen pairing signs, `true` where the pairing is negative. -/
def splitTieDNeg : Fin 6 → Fin 6 → Bool :=
  ![![false, true, true, false, false, false],
    ![true, false, false, true, false, false],
    ![true, false, false, true, false, false],
    ![false, true, true, false, false, false],
    ![false, false, false, false, false, true],
    ![false, false, false, false, true, false]]

/-- **The edge signs** of the type D tie read the pairing table. -/
theorem splitTieDDesign_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign splitTieDDesign atomFirst atomSecond
      = if splitTieDNeg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    first
      | (rw [edgeSign_eq_one_of_nonneg] <;>
          [(simp [splitTieDNeg]; done);
           (rw [atomPairing, splitTieDDesign_atom, splitTieDAtom_dot]
            simp [splitTieDPairing]
            try positivity)])
      | (rw [edgeSign_eq_neg_one_of_neg] <;>
          [(simp [splitTieDNeg]; done);
           (rw [atomPairing, splitTieDDesign_atom, splitTieDAtom_dot]
            simp [splitTieDPairing]
            try positivity)])

/-- **The two-graph of the type D tie in this labelling is the word `620`.** -/
theorem splitTieDDesign_linkWordOf : linkWordOf splitTieDDesign = 620 := by
  rw [linkWordOf_eq_packTenBits_of_negTable splitTieDDesign splitTieDNeg
    splitTieDDesign_edgeSign]
  decide

/-- The relabelling that carries the word `620` to the class representative `55`. -/
def splitTieDToRepresentative : Equiv.Perm (Fin 6) :=
  Equiv.swap (1 : Fin 6) 4 *
    Equiv.swap (4 : Fin 6) 2 *
    Equiv.swap (2 : Fin 6) 5 *
    Equiv.swap (5 : Fin 6) 3

/-- **The class of the type D tie is `55`.** -/
theorem splitTieD_relabelLinkWord_representative :
    relabelLinkWord splitTieDToRepresentative 620 = 55 := by
  decide +kernel

/-- The same statement at the level of the design. -/
theorem splitTieDDesign_linkWord_class :
    ∃ relabel : Equiv.Perm (Fin 6), relabelLinkWord relabel (linkWordOf splitTieDDesign) = 55 :=
  ⟨splitTieDToRepresentative, by
    rw [splitTieDDesign_linkWordOf]; exact splitTieD_relabelLinkWord_representative⟩

/-- The relabelling that carries the word `620` to the record's word `752`. -/
def splitTieDToRecord : Equiv.Perm (Fin 6) :=
  Equiv.swap (1 : Fin 6) 3 *
    Equiv.swap (2 : Fin 6) 4 *
    Equiv.swap (4 : Fin 6) 5

/-- **The record's labelling** of the same tie reads the word `752`. -/
theorem splitTieD_relabelLinkWord_record :
    relabelLinkWord splitTieDToRecord 620 = 752 := by
  decide +kernel

/-- **THE PARALLEL PAIRS ARE EXACTLY THE FULLY COHERENT EDGES.**  A pair is parallel
when its cross norm vanishes.  An edge is fully coherent when every triangle through
it is coherent in the two-graph.  At the type D tie the two sets agree. -/
theorem splitTieDDesign_parallel_iff_coherentEdge (atomFirst atomSecond : Fin 6)
    (hne : atomFirst ≠ atomSecond) :
    crossNormSq (splitTieDDesign.atom atomFirst) (splitTieDDesign.atom atomSecond) = 0
      ↔ ∀ third : Fin 6, third ≠ atomFirst → third ≠ atomSecond →
          sectorIncoherent (linkWordOf splitTieDDesign) atomFirst atomSecond third = false := by
  rw [splitTieDDesign_atom, splitTieDAtom_crossNormSq, splitTieDDesign_linkWordOf,
    Rat.cast_eq_zero]
  revert hne atomFirst atomSecond
  decide +kernel

/-- The squared gap correlations `p^2 / ((l_a - 1)(l_b - 1))`, as rationals, zero on the
diagonal by convention. -/
def splitTieDCorrelationSq : Fin 6 → Fin 6 → ℚ :=
  ![![0, 1/4, 1/4, 49/16, 1/4, 1/4],
    ![1/4, 0, 49/16, 1/4, 1/4, 1/4],
    ![1/4, 49/16, 0, 1/4, 1/4, 1/4],
    ![49/16, 1/4, 1/4, 0, 1/4, 1/4],
    ![1/4, 1/4, 1/4, 1/4, 0, 1/4],
    ![1/4, 1/4, 1/4, 1/4, 1/4, 0]]

/-- **The gap correlation table** of the type D tie. -/
theorem splitTieDAtom_gapCorrelationSq (atomFirst atomSecond : Fin 6)
    (hne : atomFirst ≠ atomSecond) :
    (splitTieDAtom atomFirst ⬝ᵥ splitTieDAtom atomSecond) ^ 2
      = (splitTieDCorrelationSq atomFirst atomSecond : ℝ)
        * ((leverageOf (splitTieDAtom atomFirst) - 1)
          * (leverageOf (splitTieDAtom atomSecond) - 1)) := by
  rw [splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDAtom_leverage]
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    first
      | exact absurd rfl hne
      | (simp [splitTieDPairing, splitTieDLeverage, splitTieDCorrelationSq]
         split_tie_ring)

/-! ### The dominators of the type D tie

Each dominator is a TIGHT triple: its gap determinant vanishes, one of its pair minors
is positive, and the landed Sylvester criterion
`Gtz.dominates_of_pairGapMinor_pos_of_gapDet_nonneg` gives domination. -/

/-- The gap determinant of the triple `{0, 1, 4}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_014 :
    tripleGapDet (splitTieDAtom 0) (splitTieDAtom 1) (splitTieDAtom 4) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 1, 4}` dominates. -/
theorem splitTieDDesign_dominates_014 : Dominates splitTieDDesign {0, 1, 4} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 0) (splitTieDDesign_allHeavy 1)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 0 1))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 0)
        (labelTwo := 1) (labelThree := 4) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_014]))

/-- The gap determinant of the triple `{0, 1, 5}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_015 :
    tripleGapDet (splitTieDAtom 0) (splitTieDAtom 1) (splitTieDAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 1, 5}` dominates. -/
theorem splitTieDDesign_dominates_015 : Dominates splitTieDDesign {0, 1, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 0) (splitTieDDesign_allHeavy 1)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 0 1))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 0)
        (labelTwo := 1) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_015]))

/-- The gap determinant of the triple `{0, 2, 4}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_024 :
    tripleGapDet (splitTieDAtom 0) (splitTieDAtom 2) (splitTieDAtom 4) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 2, 4}` dominates. -/
theorem splitTieDDesign_dominates_024 : Dominates splitTieDDesign {0, 2, 4} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 0) (splitTieDDesign_allHeavy 2)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 0 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 0)
        (labelTwo := 2) (labelThree := 4) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_024]))

/-- The gap determinant of the triple `{0, 2, 5}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_025 :
    tripleGapDet (splitTieDAtom 0) (splitTieDAtom 2) (splitTieDAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 2, 5}` dominates. -/
theorem splitTieDDesign_dominates_025 : Dominates splitTieDDesign {0, 2, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 0) (splitTieDDesign_allHeavy 2)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 0 2))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 0)
        (labelTwo := 2) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_025]))

/-- The gap determinant of the triple `{0, 4, 5}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_045 :
    tripleGapDet (splitTieDAtom 0) (splitTieDAtom 4) (splitTieDAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{0, 4, 5}` dominates. -/
theorem splitTieDDesign_dominates_045 : Dominates splitTieDDesign {0, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 0) (splitTieDDesign_allHeavy 4)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 0 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 0)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_045]))

/-- The gap determinant of the triple `{1, 3, 4}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_134 :
    tripleGapDet (splitTieDAtom 1) (splitTieDAtom 3) (splitTieDAtom 4) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 3, 4}` dominates. -/
theorem splitTieDDesign_dominates_134 : Dominates splitTieDDesign {1, 3, 4} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 1) (splitTieDDesign_allHeavy 3)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 1 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 1)
        (labelTwo := 3) (labelThree := 4) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_134]))

/-- The gap determinant of the triple `{1, 3, 5}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_135 :
    tripleGapDet (splitTieDAtom 1) (splitTieDAtom 3) (splitTieDAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 3, 5}` dominates. -/
theorem splitTieDDesign_dominates_135 : Dominates splitTieDDesign {1, 3, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 1) (splitTieDDesign_allHeavy 3)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 1 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 1)
        (labelTwo := 3) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_135]))

/-- The gap determinant of the triple `{1, 4, 5}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_145 :
    tripleGapDet (splitTieDAtom 1) (splitTieDAtom 4) (splitTieDAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{1, 4, 5}` dominates. -/
theorem splitTieDDesign_dominates_145 : Dominates splitTieDDesign {1, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 1) (splitTieDDesign_allHeavy 4)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 1 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 1)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_145]))

/-- The gap determinant of the triple `{2, 3, 4}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_234 :
    tripleGapDet (splitTieDAtom 2) (splitTieDAtom 3) (splitTieDAtom 4) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{2, 3, 4}` dominates. -/
theorem splitTieDDesign_dominates_234 : Dominates splitTieDDesign {2, 3, 4} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 2) (splitTieDDesign_allHeavy 3)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 2 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 2)
        (labelTwo := 3) (labelThree := 4) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_234]))

/-- The gap determinant of the triple `{2, 3, 5}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_235 :
    tripleGapDet (splitTieDAtom 2) (splitTieDAtom 3) (splitTieDAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{2, 3, 5}` dominates. -/
theorem splitTieDDesign_dominates_235 : Dominates splitTieDDesign {2, 3, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 2) (splitTieDDesign_allHeavy 3)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 2 3))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 2)
        (labelTwo := 3) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_235]))

/-- The gap determinant of the triple `{2, 4, 5}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_245 :
    tripleGapDet (splitTieDAtom 2) (splitTieDAtom 4) (splitTieDAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{2, 4, 5}` dominates. -/
theorem splitTieDDesign_dominates_245 : Dominates splitTieDDesign {2, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 2) (splitTieDDesign_allHeavy 4)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 2 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 2)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_245]))

/-- The gap determinant of the triple `{3, 4, 5}` vanishes. -/
theorem splitTieDAtom_tripleGapDet_345 :
    tripleGapDet (splitTieDAtom 3) (splitTieDAtom 4) (splitTieDAtom 5) = 0 := by
  simp only [tripleGapDet, splitTieDAtom_dot, splitTieDAtom_leverage, splitTieDPairing,
    splitTieDLeverage, Matrix.cons_val]
  push_cast
  split_tie_ring

/-- The triple `{3, 4, 5}` dominates. -/
theorem splitTieDDesign_dominates_345 : Dominates splitTieDDesign {3, 4, 5} :=
  dominates_of_pairGapMinor_pos_of_gapDet_nonneg splitTieDDesign
    (by decide) (by simp) (by simp)
    (splitTieDDesign_allHeavy 3) (splitTieDDesign_allHeavy 4)
    (by rw [splitTieDDesign_atom, splitTieDAtom_pairGapMinor]
        exact_mod_cast (by decide +kernel : (0 : ℚ) < splitTieDPairMinor 3 4))
    (le_of_eq (by
      rw [det_subsetSum_tripleGap_eq_tripleGapDet splitTieDDesign (labelOne := 3)
        (labelTwo := 4) (labelThree := 5) (by decide) (by decide) (by decide),
        splitTieDDesign_atom, splitTieDAtom_tripleGapDet_345]))

/-! ### The triples of the type D tie that do not dominate -/

/-- The triple `{0, 1, 2}` holds the parallel pair `{1, 2}`, so it does not dominate. -/
theorem splitTieDDesign_not_dominates_012 : ¬ Dominates splitTieDDesign {0, 1, 2} :=
  not_dominates_of_parallel splitTieDDesign {0, 1, 2}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieDDesign.atom 2 = (1 : ℝ) • splitTieDDesign.atom 1 by
      rw [splitTieDDesign_atom, one_smul, splitTieDAtom_2_eq_1])

/-- The triple `{0, 1, 3}` holds the parallel pair `{0, 3}`, so it does not dominate. -/
theorem splitTieDDesign_not_dominates_013 : ¬ Dominates splitTieDDesign {0, 1, 3} :=
  not_dominates_of_parallel splitTieDDesign {0, 1, 3}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieDDesign.atom 3 = (1 : ℝ) • splitTieDDesign.atom 0 by
      rw [splitTieDDesign_atom, one_smul, splitTieDAtom_3_eq_0])

/-- The triple `{0, 2, 3}` holds the parallel pair `{0, 3}`, so it does not dominate. -/
theorem splitTieDDesign_not_dominates_023 : ¬ Dominates splitTieDDesign {0, 2, 3} :=
  not_dominates_of_parallel splitTieDDesign {0, 2, 3}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieDDesign.atom 3 = (1 : ℝ) • splitTieDDesign.atom 0 by
      rw [splitTieDDesign_atom, one_smul, splitTieDAtom_3_eq_0])

/-- The triple `{0, 3, 4}` holds the parallel pair `{0, 3}`, so it does not dominate. -/
theorem splitTieDDesign_not_dominates_034 : ¬ Dominates splitTieDDesign {0, 3, 4} :=
  not_dominates_of_parallel splitTieDDesign {0, 3, 4}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieDDesign.atom 3 = (1 : ℝ) • splitTieDDesign.atom 0 by
      rw [splitTieDDesign_atom, one_smul, splitTieDAtom_3_eq_0])

/-- The triple `{0, 3, 5}` holds the parallel pair `{0, 3}`, so it does not dominate. -/
theorem splitTieDDesign_not_dominates_035 : ¬ Dominates splitTieDDesign {0, 3, 5} :=
  not_dominates_of_parallel splitTieDDesign {0, 3, 5}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieDDesign.atom 3 = (1 : ℝ) • splitTieDDesign.atom 0 by
      rw [splitTieDDesign_atom, one_smul, splitTieDAtom_3_eq_0])

/-- The triple `{1, 2, 3}` holds the parallel pair `{1, 2}`, so it does not dominate. -/
theorem splitTieDDesign_not_dominates_123 : ¬ Dominates splitTieDDesign {1, 2, 3} :=
  not_dominates_of_parallel splitTieDDesign {1, 2, 3}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieDDesign.atom 2 = (1 : ℝ) • splitTieDDesign.atom 1 by
      rw [splitTieDDesign_atom, one_smul, splitTieDAtom_2_eq_1])

/-- The triple `{1, 2, 4}` holds the parallel pair `{1, 2}`, so it does not dominate. -/
theorem splitTieDDesign_not_dominates_124 : ¬ Dominates splitTieDDesign {1, 2, 4} :=
  not_dominates_of_parallel splitTieDDesign {1, 2, 4}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieDDesign.atom 2 = (1 : ℝ) • splitTieDDesign.atom 1 by
      rw [splitTieDDesign_atom, one_smul, splitTieDAtom_2_eq_1])

/-- The triple `{1, 2, 5}` holds the parallel pair `{1, 2}`, so it does not dominate. -/
theorem splitTieDDesign_not_dominates_125 : ¬ Dominates splitTieDDesign {1, 2, 5} :=
  not_dominates_of_parallel splitTieDDesign {1, 2, 5}
    (by decide) (by simp) (by simp) (by decide)
    (show splitTieDDesign.atom 2 = (1 : ℝ) • splitTieDDesign.atom 1 by
      rw [splitTieDDesign_atom, one_smul, splitTieDAtom_2_eq_1])

/-- The dominator set of the type D tie. -/
def splitTieDDominators : Finset (Finset (Fin 6)) :=
  {{0, 1, 4},
    {0, 1, 5},
    {0, 2, 4},
    {0, 2, 5},
    {0, 4, 5},
    {1, 3, 4},
    {1, 3, 5},
    {1, 4, 5},
    {2, 3, 4},
    {2, 3, 5},
    {2, 4, 5},
    {3, 4, 5}}

/-- **A triple dominates exactly when it is one of the 12 listed.** -/
theorem splitTieDDesign_dominates_iff (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    Dominates splitTieDDesign selected ↔ selected ∈ splitTieDDominators := by
  rcases splitTieC_triple_cases selected hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact ⟨fun h => absurd h splitTieDDesign_not_dominates_012, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h splitTieDDesign_not_dominates_013, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_014⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_015⟩
  · exact ⟨fun h => absurd h splitTieDDesign_not_dominates_023, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_024⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_025⟩
  · exact ⟨fun h => absurd h splitTieDDesign_not_dominates_034, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h splitTieDDesign_not_dominates_035, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_045⟩
  · exact ⟨fun h => absurd h splitTieDDesign_not_dominates_123, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h splitTieDDesign_not_dominates_124, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h splitTieDDesign_not_dominates_125, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_134⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_135⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_145⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_234⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_235⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_245⟩
  · exact ⟨fun _ => by decide, fun _ => splitTieDDesign_dominates_345⟩

open Classical in
/-- **The type D tie has exactly `12` dominators.** -/
theorem splitTieDDesign_dominator_count :
    ((Finset.univ : Finset (Finset (Fin 6))).filter
      (fun selected => selected.card = 3 ∧ Dominates splitTieDDesign selected)).card
      = 12 := by
  have hset : ((Finset.univ : Finset (Finset (Fin 6))).filter
      (fun selected => selected.card = 3 ∧ Dominates splitTieDDesign selected))
      = splitTieDDominators := by
    ext selected
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcard, hdom⟩
      exact (splitTieDDesign_dominates_iff selected hcard).1 hdom
    · intro hmem
      have hcard : selected.card = 3 := by revert hmem selected; decide +kernel
      exact ⟨hcard, (splitTieDDesign_dominates_iff selected hcard).2 hmem⟩
  rw [hset]
  decide

/-! ### No triple of the type D tie dominates strictly -/

/-- The triple `{0, 1, 2}` does not dominate, so it does not dominate strictly. -/
theorem splitTieDDesign_not_posDef_012 :
    ¬ (subsetSum splitTieDDesign {0, 1, 2} - 1).PosDef :=
  fun hposDef => splitTieDDesign_not_dominates_012 hposDef.posSemidef

/-- The triple `{0, 1, 3}` does not dominate, so it does not dominate strictly. -/
theorem splitTieDDesign_not_posDef_013 :
    ¬ (subsetSum splitTieDDesign {0, 1, 3} - 1).PosDef :=
  fun hposDef => splitTieDDesign_not_dominates_013 hposDef.posSemidef

/-- The triple `{0, 1, 4}` does not dominate strictly.  Its excess vanishes at the
probe `![-(1), 0, 1]`. -/
theorem splitTieDDesign_not_posDef_014 :
    ¬ (subsetSum splitTieDDesign {0, 1, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(1), 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 1 4 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 1, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![1, 0, 1]`. -/
theorem splitTieDDesign_not_posDef_015 :
    ¬ (subsetSum splitTieDDesign {0, 1, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![1, 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 1 5 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 2, 3}` does not dominate, so it does not dominate strictly. -/
theorem splitTieDDesign_not_posDef_023 :
    ¬ (subsetSum splitTieDDesign {0, 2, 3} - 1).PosDef :=
  fun hposDef => splitTieDDesign_not_dominates_023 hposDef.posSemidef

/-- The triple `{0, 2, 4}` does not dominate strictly.  Its excess vanishes at the
probe `![-(1), 0, 1]`. -/
theorem splitTieDDesign_not_posDef_024 :
    ¬ (subsetSum splitTieDDesign {0, 2, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(1), 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 2 4 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 2, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![1, 0, 1]`. -/
theorem splitTieDDesign_not_posDef_025 :
    ¬ (subsetSum splitTieDDesign {0, 2, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![1, 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 2 5 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{0, 3, 4}` does not dominate, so it does not dominate strictly. -/
theorem splitTieDDesign_not_posDef_034 :
    ¬ (subsetSum splitTieDDesign {0, 3, 4} - 1).PosDef :=
  fun hposDef => splitTieDDesign_not_dominates_034 hposDef.posSemidef

/-- The triple `{0, 3, 5}` does not dominate, so it does not dominate strictly. -/
theorem splitTieDDesign_not_posDef_035 :
    ¬ (subsetSum splitTieDDesign {0, 3, 5} - 1).PosDef :=
  fun hposDef => splitTieDDesign_not_dominates_035 hposDef.posSemidef

/-- The triple `{0, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 5, -(5), 0]`. -/
theorem splitTieDDesign_not_posDef_045 :
    ¬ (subsetSum splitTieDDesign {0, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 5, -(5), 0] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 0 4 5 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 2, 3}` does not dominate, so it does not dominate strictly. -/
theorem splitTieDDesign_not_posDef_123 :
    ¬ (subsetSum splitTieDDesign {1, 2, 3} - 1).PosDef :=
  fun hposDef => splitTieDDesign_not_dominates_123 hposDef.posSemidef

/-- The triple `{1, 2, 4}` does not dominate, so it does not dominate strictly. -/
theorem splitTieDDesign_not_posDef_124 :
    ¬ (subsetSum splitTieDDesign {1, 2, 4} - 1).PosDef :=
  fun hposDef => splitTieDDesign_not_dominates_124 hposDef.posSemidef

/-- The triple `{1, 2, 5}` does not dominate, so it does not dominate strictly. -/
theorem splitTieDDesign_not_posDef_125 :
    ¬ (subsetSum splitTieDDesign {1, 2, 5} - 1).PosDef :=
  fun hposDef => splitTieDDesign_not_dominates_125 hposDef.posSemidef

/-- The triple `{1, 3, 4}` does not dominate strictly.  Its excess vanishes at the
probe `![-(1), 0, 1]`. -/
theorem splitTieDDesign_not_posDef_134 :
    ¬ (subsetSum splitTieDDesign {1, 3, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(1), 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 3 4 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 3, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![1, 0, 1]`. -/
theorem splitTieDDesign_not_posDef_135 :
    ¬ (subsetSum splitTieDDesign {1, 3, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![1, 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 3 5 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{1, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 5), -(5), 0]`. -/
theorem splitTieDDesign_not_posDef_145 :
    ¬ (subsetSum splitTieDDesign {1, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 5), -(5), 0] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 1 4 5 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{2, 3, 4}` does not dominate strictly.  Its excess vanishes at the
probe `![-(1), 0, 1]`. -/
theorem splitTieDDesign_not_posDef_234 :
    ¬ (subsetSum splitTieDDesign {2, 3, 4} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(1), 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 2 3 4 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{2, 3, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![1, 0, 1]`. -/
theorem splitTieDDesign_not_posDef_235 :
    ¬ (subsetSum splitTieDDesign {2, 3, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![1, 0, 1] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 2 3 5 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{2, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![-(Real.sqrt 5), -(5), 0]`. -/
theorem splitTieDDesign_not_posDef_245 :
    ¬ (subsetSum splitTieDDesign {2, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![-(Real.sqrt 5), -(5), 0] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 2 4 5 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- The triple `{3, 4, 5}` does not dominate strictly.  Its excess vanishes at the
probe `![Real.sqrt 5, -(5), 0]`. -/
theorem splitTieDDesign_not_posDef_345 :
    ¬ (subsetSum splitTieDDesign {3, 4, 5} - 1).PosDef := by
  refine not_posDef_of_gap_nonpos _ _ ![Real.sqrt 5, -(5), 0] ?_ ?_
  · intro hzero
    have hcoord := congrFun hzero 0
    norm_num at hcoord
  · rw [dominationGap_triple _ 3 4 5 (by decide) (by decide) (by decide)]
    simp only [splitTieDDesign_atom, splitTieDAtom, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    split_tie_ring

/-- **NO TRIPLE OF THE TYPE D TIE DOMINATES STRICTLY.** -/
theorem splitTieDDesign_not_posDef (selected : Finset (Fin 6)) (hcard : selected.card = 3) :
    ¬ (subsetSum splitTieDDesign selected - 1).PosDef := by
  rcases splitTieC_triple_cases selected hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact splitTieDDesign_not_posDef_012
  · exact splitTieDDesign_not_posDef_013
  · exact splitTieDDesign_not_posDef_014
  · exact splitTieDDesign_not_posDef_015
  · exact splitTieDDesign_not_posDef_023
  · exact splitTieDDesign_not_posDef_024
  · exact splitTieDDesign_not_posDef_025
  · exact splitTieDDesign_not_posDef_034
  · exact splitTieDDesign_not_posDef_035
  · exact splitTieDDesign_not_posDef_045
  · exact splitTieDDesign_not_posDef_123
  · exact splitTieDDesign_not_posDef_124
  · exact splitTieDDesign_not_posDef_125
  · exact splitTieDDesign_not_posDef_134
  · exact splitTieDDesign_not_posDef_135
  · exact splitTieDDesign_not_posDef_145
  · exact splitTieDDesign_not_posDef_234
  · exact splitTieDDesign_not_posDef_235
  · exact splitTieDDesign_not_posDef_245
  · exact splitTieDDesign_not_posDef_345

/-- **THE TYPE D UNIFORM SPLIT TIE IS AN EXACT TIE.**  A triple dominates, and no triple
dominates strictly.  So the uniform-weight floor `1/6` is attained a second time, at a
share pattern different from type C. -/
theorem splitTieDDesign_isTie :
    (∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates splitTieDDesign selected)
      ∧ ∀ selected : Finset (Fin 6), selected.card = 3 →
          ¬ (subsetSum splitTieDDesign selected - 1).PosDef :=
  ⟨⟨{0, 1, 4}, by decide, splitTieDDesign_dominates_014⟩, splitTieDDesign_not_posDef⟩

/-- **The spike budget at a heavy pivot.**  At share `13/18` and weight `1/6`
the pivot excess is `K_pp = 5/9`, the spike trace is
`e = 1/12`, the off-pivot mass is `W' = 5/6`, and
`2 e + W' = 1`.  In the division-free form of
`Gtz.exists_deflated_pair_of_pivot_budget` the budget quantity is `1` times the
pivot excess. -/
theorem splitTieDDesign_spikeBudget (index : Fin 6)
    (hheavy : index = 4 ∨ index = 5) :
    (1 - splitTieDDesign.weight index)
        * (splitTieDDesign.weight index * leverageOf (splitTieDDesign.atom index)
          - splitTieDDesign.weight index)
      + 2 * splitTieDDesign.weight index
          * (1 - splitTieDDesign.weight index * leverageOf (splitTieDDesign.atom index))
      = (1 : ℝ)
        * (splitTieDDesign.weight index * leverageOf (splitTieDDesign.atom index)
          - splitTieDDesign.weight index) := by
  simp only [splitTieDDesign_weight, splitTieDDesign_atom, splitTieDAtom_leverage]
  rcases hheavy with rfl | rfl <;>
    simp [splitTieDLeverage] <;> norm_num

/-! ## The three ties side by side

The three designs, with type C, exhaust the four share patterns of the uniform-weight
floor.  Their dominator counts are `13`, `12`, `10` and `12`, their parallel pairs number
`1`, `1`, `3` and `2`, and their classes are `23`, `20`, `19` and `55`. -/

/-- **The three ties are exact ties**, in one statement.  Type B is the tree's
`Gtz.uniformTieDesign`, and its tie statement is `Gtz.uniformTieDesign_isTie`. -/
theorem splitTieABD_isTie :
    ((∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates splitTieADesign selected)
      ∧ ∀ selected : Finset (Fin 6), selected.card = 3 →
          ¬ (subsetSum splitTieADesign selected - 1).PosDef)
    ∧ IsTie uniformTieDesign
    ∧ ((∃ selected : Finset (Fin 6), selected.card = 3 ∧ Dominates splitTieDDesign selected)
      ∧ ∀ selected : Finset (Fin 6), selected.card = 3 →
          ¬ (subsetSum splitTieDDesign selected - 1).PosDef) :=
  ⟨splitTieADesign_isTie, uniformTieDesign_isTie, splitTieDDesign_isTie⟩

/-- **The four classes of the split ties are pairwise distinct**, so the four share
patterns realise four different two-graphs. -/
theorem splitTie_classes_distinct :
    (23 : Nat) ≠ 20 ∧ (23 : Nat) ≠ 19 ∧ (23 : Nat) ≠ 55 ∧ (20 : Nat) ≠ 19
      ∧ (20 : Nat) ≠ 55 ∧ (19 : Nat) ≠ 55 := by
  decide

end Gtz
