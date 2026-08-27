/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The anchored endgame assembly: curve selection, arc exclusion, one minimiser

`Gtz.closedPackage_zero_pattern` splits the closed anchored packages into the
full-support stratum and the live-zero stratum.  The live-zero stratum is the
shape that `Gtz.anchoredPackageEmpty_of_liveWeightVanishes` consumes.  So the
anchored emptiness is EQUIVALENT to one sentence: no full-support closed
package exists (`Gtz.anchoredPackageEmptySixThree_iff_no_fullSupport_package`).
This module assembles that sentence from named open pieces.

## 1. The topology: which clauses pass to a limit

`Gtz.anchoredPackageSet` is the anchored package class with UNIFORM constants:
a leverage cap, a separation floor on the pair areas, and a heavy floor on the
leverage excess.  The point carries the axis.  Every clause is closed:

* Parseval, the weight signs, the weight sum, the cap (`Gtz.cappedSet`)
* the heavy floor `1 + heavyFloor <= leverage`
* the separation floor `separation <= crossNormSq`
* the twenty refusals, read as `lambdaMinMat <= 1`
* the weak domination of the anchored triple, read as `1 <= lambdaMinMat`
* the unit axis, the blind reading, and the anchor equation.

Two package clauses are OPEN and do not pass to a limit: strict heaviness and
primitivity.  The two floors repair them: at `0 < separation` and
`0 < heavyFloor` every member of the class IS a closed package
(`Gtz.anchoredPackageOfMem`), and every closed package supplies its own floors
(`Gtz.closedPackage_mem_anchoredPackageSet`, with
`Gtz.closedPackage_exists_heavyFloor`).  One clause is open and has NO repair:
strict weight positivity.  Its failure at a limit is exactly the dichotomy of
`Gtz.closedPackage_zero_pattern`.  The class is compact
(`Gtz.isCompact_anchoredPackageSet`), and a limit of members is a member, so a
limit of packages with uniform constants is a package
(`Gtz.closedPackage_of_tendsto_anchoredPackageSet`).

## 2. The semialgebraic presentation

Every clause of `Gtz.anchoredPackageSet` and of `Gtz.fullSupportSlice` is a
polynomial condition in the 27 coordinates.  The two spectral clauses are the
only ones that need a translation.  For the refusals the translation is landed:
`Gtz.anchoredRefusal_iff_tripleInvariants` reads `lambdaMinMat <= 1` at a
card-three set as the negation of three strict polynomial inequalities, through
the three-invariant criterion of `Gtz.Design.LineClassObstructions`.  For the
weak domination clause the translation is the standard one: a symmetric
3-matrix is positive semidefinite exactly when the three coefficients of its
characteristic polynomial have the alternating signs, which is three non-strict
polynomial inequalities.  So the full-support slice is a semialgebraic set.
Mathlib carries no semialgebraic geometry (checked 2026-08: no occurrence of
`Semialgebraic` in the pinned Mathlib), so the curve selection below is a
NAMED import from the literature, not a Mathlib citation.

## 3. The three named pieces, and the assembly

* `Gtz.CurveSelectionForPackagesSixThree` — curve selection at the closure of
  the full-support slice.  Milnor, Singular Points of Complex Hypersurfaces,
  Lemma 3.1, and Bochnak, Coste, Roy, Real Algebraic Geometry, Theorem 2.5.5:
  a point of the closure of a semialgebraic set is the endpoint of a
  real-analytic arc inside the set.  The Prop states the continuous
  consequence, which is the part the wiring consumes.
* `Gtz.NoTieArcIntoEscapeSixThree` — arc exclusion: no continuous arc of
  full-support members ends on a member with the two live weights at zero.
  This is the exact target shape of the third-order induction.  The pointwise
  sliver is STRONGER: `Gtz.noTieArcIntoEscapeSixThree_of_sliverEmpty` derives
  the arc exclusion from `Gtz.EscapeSliverEmpty` alone, with no collar
  (`Gtz.not_isTie_near_escapeMember_of_sliverEmpty`, Part 5 below).
* `Gtz.AnchoredMinimiserMarginPositiveSixThree` — the residue: on the closure
  of a full-support slice, cut at a live-mass floor that serves the WHOLE
  slice, every minimiser of `Gtz.kOneMargin` has a positive margin.

The dichotomy of the assembly, at the constants the package itself supplies:
the live mass on the full-support slice collapses to zero, or it carries a
positive floor.  If it collapses, the compact closure attains live mass zero
(`Gtz.exists_escapeLimit_of_liveMass_collapse`), the limit is an ESCAPE member
— the SUM of the live weights vanishes, so BOTH vanish — and the arc (or the
metric closure) hands a genuine tie to the sliver.  If a floor exists, the
margin minimiser of the cut closure exists by compactness, the residue makes
its margin positive, and the package's own margin is nonpositive
(`Gtz.closedPackage_kOneMargin_nonpos`).  Both horns close.

* `Gtz.anchoredPackageEmptySixThree_of_curveSelection_of_noTieArc_of_minimiserMargin`
  — the arc-form assembly: (b) + (c) + (d).
* `Gtz.anchoredPackageEmptySixThree_of_sliverEmpty_of_minimiserMargin` — the
  assembly of record: sliver + residue.  Curve selection drops out, because
  the metric closure already supplies points of the slice near the limit, and
  the pointwise sliver kills them.
* `Gtz.anchoredPackageEmptySixThree_of_curveSelection_of_sliver_of_minimiserMargin`
  — the four-piece chain, as the hand session stated it.

## 4. The exact residual of the full-support horn, mapped

The margin law `Gtz.KOneLivePairMarginLinearSixThree` RESTRICTED to genuine
ties is SELF-FLOORED and reduces nothing: a genuine anchored tie supplies its
own live floor, so that restriction is verbatim the emptiness of the K1-type
full-support stratum.  The repair is the floor hypothesis of the residue: the
floor must serve the WHOLE slice, and one tie cannot supply it.  Only the
collapse dichotomy manufactures such a floor, and the sliver eats the collapse
horn.  The pair statement `Gtz.PairMinorNeZeroSixThree` kills every
full-support package outright — the anchor forces the live minor to zero
(`Gtz.anchoredPackageEmptySixThree_of_pairMinorNeZero`, landed elsewhere) — so
this assembly is the strictly weaker route: it asks positivity at ONE
minimiser per class in place of a sign at every pair of every tie.

Two traps the residue statement dodges, found in this audit.  FIRST, the
mass-floored cut must be taken inside the CLOSURE of the full-support slice.
The ambient class also contains free-floating boundary packages — the census
measured the live-with-blind two-zero pattern inhabited — whose margin is
nonpositive at a positive live mass, and positivity over the ambient cut is
FALSE against them.  SECOND, the residue stays REAL-ONLY in the sense of the
margin-law audit: the transported complex hinge point satisfies the four
capped-class hypotheses at margin zero, so a proof of the residue must consume
a real ingredient, or an anchored clause the transport lacks, or the closure
clause itself.

## 5. What stays open after this module

`Gtz.EscapeSliverEmpty` with its two constants, and
`Gtz.AnchoredMinimiserMarginPositiveSixThree`.  Nothing else: the zero
pattern, the compactness, the escape-limit step, the collar-free boundary
exclusion and the wiring to `Gtz.AnchoredPackageEmptySixThree` are all
unconditional here.  `Gtz.CurveSelectionForPackagesSixThree` is needed only
for the arc-form route, and the assembly of record does not consume it.
-/
import Gtz.Ties.RankTwoTieStructure
import Gtz.Design.KOneLivePairFloor
import Gtz.Design.LineClassObstructions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset Filter

/-- The ambient point of the anchored class: a configuration with an axis. -/
abbrev AnchoredPoint : Type := ((Fin 6 → Fin 3 → ℝ) × (Fin 6 → ℝ)) × (Fin 3 → ℝ)

/-! ## Part 0 — small bricks -/

private theorem sum_triple_atomMatrix (g : Fin 6 → Fin 3 → ℝ) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (g l)
      = atomMatrix (g a) + atomMatrix (g b) + atomMatrix (g c) := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  exact (add_assoc _ _ _).symm

/-- A pair on one line spans no area.  This is the brick that turns the
separation floor of the class into primitivity. -/
theorem crossNormSq_smul_self (v : Fin 3 → ℝ) (r : ℝ) :
    crossNormSq v (r • v) = 0 := by
  have hdot : v ⬝ᵥ (r • v) = r * leverageOf v := by
    rw [leverageOf_eq_dotProduct]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [crossNormSq_eq_leverage_mul_sub_sq, leverageOf_smul, hdot]
  ring

/-- A distance bound on the product space caps every atom entry and every
weight difference.  The metric of the product is the maximum metric. -/
theorem entry_close_of_dist_le {p q : AnchoredPoint} {d : ℝ} (h : dist p q ≤ d) :
    (∀ c i, |p.1.1 c i - q.1.1 c i| ≤ d) ∧ ∀ c, |p.1.2 c - q.1.2 c| ≤ d := by
  have h1 : dist p.1 q.1 ≤ d :=
    le_trans ((le_max_left _ _).trans_eq Prod.dist_eq.symm) h
  have hatoms : dist p.1.1 q.1.1 ≤ d :=
    le_trans ((le_max_left _ _).trans_eq Prod.dist_eq.symm) h1
  have hweights : dist p.1.2 q.1.2 ≤ d :=
    le_trans ((le_max_right _ _).trans_eq Prod.dist_eq.symm) h1
  constructor
  · intro c i
    have hstep := le_trans (dist_le_pi_dist (p.1.1 c) (q.1.1 c) i)
      (le_trans (dist_le_pi_dist p.1.1 q.1.1 c) hatoms)
    rwa [Real.dist_eq] at hstep
  · intro c
    have hstep := le_trans (dist_le_pi_dist p.1.2 q.1.2 c) hweights
    rwa [Real.dist_eq] at hstep

/-- **An early point of a continuous arc sits near its start.**  The wiring
consumes exactly this part of an analytic arc. -/
theorem exists_arc_point_close {arc : ℝ → AnchoredPoint}
    (hcont : ContinuousOn arc (Set.Icc 0 1)) {eps : ℝ} (heps : 0 < eps) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ dist (arc t) (arc 0) ≤ eps := by
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have hwithin : Tendsto arc (nhdsWithin 0 (Set.Icc 0 1)) (nhds (arc 0)) :=
    hcont 0 h0mem
  have hmem : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop
      (nhdsWithin 0 (Set.Icc 0 1)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall hmem⟩
  have hcomp : Tendsto (arc ∘ fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds (arc 0)) :=
    hwithin.comp hseq
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hcomp eps heps).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, (hmem n).2, le_of_lt hn⟩

/-! ## Part 1 — the closed anchored class with uniform constants -/

/-- **THE ANCHORED PACKAGE CLASS.**  Every clause of
`Gtz.ClosedAnchoredPackageSixThree` that is closed, with the two open clauses
replaced by their floored companions: the heavy floor stands in for strict
heaviness, and the separation floor stands in for primitivity.  Strict weight
positivity has no floored companion, and its absence at a limit is the
dichotomy of the zero pattern. -/
def anchoredPackageSet (leverageCap separation heavyFloor : ℝ)
    (blind liveFirst liveSecond : Fin 6) : Set AnchoredPoint :=
  { q | q.1 ∈ cappedSet 6 3 leverageCap
      ∧ (∀ c, 1 + heavyFloor ≤ leverageOf (q.1.1 c))
      ∧ (∀ i j : Fin 6, i ≠ j → separation ≤ crossNormSq (q.1.1 i) (q.1.1 j))
      ∧ (∀ T : Finset (Fin 6), T.card = 3 → lambdaMinMat (subsetSumRaw q.1 T) ≤ 1)
      ∧ 1 ≤ lambdaMinMat
          (subsetSumRaw q.1 ({blind, liveFirst, liveSecond} : Finset (Fin 6)))
      ∧ q.2 ⬝ᵥ q.2 = 1
      ∧ q.1.1 blind ⬝ᵥ q.2 = 0
      ∧ (atomMatrix (q.1.1 liveFirst) + atomMatrix (q.1.1 liveSecond)) *ᵥ q.2 = q.2 }

/-- **THE FULL-SUPPORT SLICE.**  The members with every weight positive.  These
are exactly the genuine anchored ties of the class.  The positivity clause is
open, so the slice is not closed, and its closure is where the endgame lives. -/
def fullSupportSlice (leverageCap separation heavyFloor : ℝ)
    (blind liveFirst liveSecond : Fin 6) : Set AnchoredPoint :=
  anchoredPackageSet leverageCap separation heavyFloor blind liveFirst liveSecond
    ∩ { q | ∀ c, 0 < q.1.2 c }

/-- **THE CLASS IS CLOSED.**  Every clause is a non-strict polynomial condition
or an equation, composed with continuous coordinate functions. -/
theorem isClosed_anchoredPackageSet (leverageCap separation heavyFloor : ℝ)
    (blind liveFirst liveSecond : Fin 6) :
    IsClosed (anchoredPackageSet leverageCap separation heavyFloor
      blind liveFirst liveSecond) := by
  have hcapped : IsClosed {q : AnchoredPoint | q.1 ∈ cappedSet 6 3 leverageCap} :=
    (isClosed_cappedSet 6 3 leverageCap).preimage continuous_fst
  have hheavy : IsClosed {q : AnchoredPoint |
      ∀ c, 1 + heavyFloor ≤ leverageOf (q.1.1 c)} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun c => isClosed_le continuous_const
      ((continuous_configLeverage c).comp continuous_fst)
  have hsep : IsClosed {q : AnchoredPoint |
      ∀ i j : Fin 6, i ≠ j → separation ≤ crossNormSq (q.1.1 i) (q.1.1 j)} := by
    rw [Set.setOf_forall]
    refine isClosed_iInter fun i => ?_
    rw [Set.setOf_forall]
    refine isClosed_iInter fun j => ?_
    by_cases hij : i = j
    · have hall : {q : AnchoredPoint |
          i ≠ j → separation ≤ crossNormSq (q.1.1 i) (q.1.1 j)} = Set.univ := by
        ext q; simp [hij]
      rw [hall]; exact isClosed_univ
    · have hplain : {q : AnchoredPoint |
          i ≠ j → separation ≤ crossNormSq (q.1.1 i) (q.1.1 j)}
          = {q : AnchoredPoint | separation ≤ crossNormSq (q.1.1 i) (q.1.1 j)} := by
        ext q; simp [hij]
      rw [hplain]
      exact isClosed_le continuous_const
        ((continuous_configCrossNormSq i j).comp continuous_fst)
  have hrefuse : IsClosed {q : AnchoredPoint |
      ∀ T : Finset (Fin 6), T.card = 3 → lambdaMinMat (subsetSumRaw q.1 T) ≤ 1} := by
    rw [Set.setOf_forall]
    refine isClosed_iInter fun T => ?_
    by_cases hT : T.card = 3
    · have hplain : {q : AnchoredPoint |
          T.card = 3 → lambdaMinMat (subsetSumRaw q.1 T) ≤ 1}
          = {q : AnchoredPoint | lambdaMinMat (subsetSumRaw q.1 T) ≤ 1} := by
        ext q; simp [hT]
      rw [hplain]
      exact isClosed_le
        ((continuous_lambdaMinMat.comp (continuous_subsetSumRaw T)).comp continuous_fst)
        continuous_const
    · have hall : {q : AnchoredPoint |
          T.card = 3 → lambdaMinMat (subsetSumRaw q.1 T) ≤ 1} = Set.univ := by
        ext q; simp [hT]
      rw [hall]; exact isClosed_univ
  have hdom : IsClosed {q : AnchoredPoint | 1 ≤ lambdaMinMat
      (subsetSumRaw q.1 ({blind, liveFirst, liveSecond} : Finset (Fin 6)))} :=
    isClosed_le continuous_const
      ((continuous_lambdaMinMat.comp (continuous_subsetSumRaw _)).comp continuous_fst)
  have haxis : IsClosed {q : AnchoredPoint | q.2 ⬝ᵥ q.2 = 1} := by
    refine isClosed_eq ?_ continuous_const
    simp only [dotProduct]
    exact continuous_finsetSum _ fun i _ => by fun_prop
  have hread : IsClosed {q : AnchoredPoint | q.1.1 blind ⬝ᵥ q.2 = 0} := by
    refine isClosed_eq ?_ continuous_const
    simp only [dotProduct]
    exact continuous_finsetSum _ fun i _ => by fun_prop
  have hanchor : IsClosed {q : AnchoredPoint |
      (atomMatrix (q.1.1 liveFirst) + atomMatrix (q.1.1 liveSecond)) *ᵥ q.2 = q.2} := by
    have hcoord : {q : AnchoredPoint |
        (atomMatrix (q.1.1 liveFirst) + atomMatrix (q.1.1 liveSecond)) *ᵥ q.2 = q.2}
        = ⋂ i : Fin 3, {q : AnchoredPoint |
            ((atomMatrix (q.1.1 liveFirst) + atomMatrix (q.1.1 liveSecond)) *ᵥ q.2) i
              = q.2 i} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff]
    rw [hcoord]
    refine isClosed_iInter fun i => ?_
    refine isClosed_eq ?_ (by fun_prop)
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, atomMatrix,
      Matrix.vecMulVec_apply]
    exact continuous_finsetSum _ fun j _ => by fun_prop
  exact hcapped.inter (hheavy.inter (hsep.inter (hrefuse.inter (hdom.inter
    (haxis.inter (hread.inter hanchor))))))

/-- The unit axis set is compact: it is closed and it sits in the unit ball. -/
theorem isCompact_unitAxisSet : IsCompact {w : Fin 3 → ℝ | w ⬝ᵥ w = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine isClosed_eq ?_ continuous_const
    simp only [dotProduct]
    exact continuous_finsetSum _ fun i _ => by fun_prop
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun w hw => ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hterm : w i * w i ≤ 1 := by
      have hsingle : w i * w i ≤ ∑ j, w j * w j :=
        Finset.single_le_sum (f := fun j => w j * w j)
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      have hsum : (∑ j, w j * w j) = 1 := hw
      linarith
    rw [Real.norm_eq_abs]
    by_contra hgt
    push Not at hgt
    nlinarith [abs_mul_abs_self (w i)]

/-- **THE CLASS IS COMPACT.**  It is a closed subset of the product of the
capped class and the unit axis set. -/
theorem isCompact_anchoredPackageSet (leverageCap separation heavyFloor : ℝ)
    (blind liveFirst liveSecond : Fin 6) :
    IsCompact (anchoredPackageSet leverageCap separation heavyFloor
      blind liveFirst liveSecond) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_cappedSet 6 3 leverageCap).prod isCompact_unitAxisSet)
    (isClosed_anchoredPackageSet leverageCap separation heavyFloor
      blind liveFirst liveSecond) ?_
  intro q hq
  exact Set.mem_prod.mpr ⟨hq.1, hq.2.2.2.2.2.1⟩

/-- **THE REFUSAL CLAUSE IS A POLYNOMIAL CONDITION.**  At a card-three set the
clause `lambdaMinMat <= 1` is the negation of three strict polynomial
inequalities in the leverages, the pair areas and the bracket.  This is the
semialgebraic presentation of the one clause family that is not manifestly
polynomial, through the landed three-invariant criterion. -/
theorem anchoredRefusal_iff_tripleInvariants (q : AnchoredPoint) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    lambdaMinMat (subsetSumRaw q.1 ({a, b, c} : Finset (Fin 6))) ≤ 1
      ↔ ¬ (0 < tripleLeverageSum (q.1.1 a) (q.1.1 b) (q.1.1 c) - 3
          ∧ 0 < triplePairAreaSum (q.1.1 a) (q.1.1 b) (q.1.1 c)
              - 2 * tripleLeverageSum (q.1.1 a) (q.1.1 b) (q.1.1 c) + 3
          ∧ 0 < tripleBracket (q.1.1 a) (q.1.1 b) (q.1.1 c) ^ 2
              - triplePairAreaSum (q.1.1 a) (q.1.1 b) (q.1.1 c)
              + tripleLeverageSum (q.1.1 a) (q.1.1 b) (q.1.1 c) - 1) := by
  have hgap : subsetSumRaw q.1 ({a, b, c} : Finset (Fin 6)) - 1
      = gapOfDirectionTriple (q.1.1 a) (q.1.1 b) (q.1.1 c) := by
    show (∑ l ∈ ({a, b, c} : Finset (Fin 6)), atomMatrix (q.1.1 l)) - 1 = _
    rw [sum_triple_atomMatrix q.1.1 hab hac hbc, gapOfDirectionTriple]
  rw [← not_lt]
  apply not_congr
  rw [one_lt_lambdaMinMat_iff_posDef _ (isHermitian_subsetSumRaw q.1 _), hgap]
  exact gapOfDirectionTriple_posDef_iff_tripleInvariants _ _ _

/-! ## Part 2 — the class and the packages are the same objects -/

/-- **A MEMBER AT POSITIVE FLOORS IS A CLOSED PACKAGE.**  The heavy floor gives
strict heaviness, and the separation floor gives primitivity through
`Gtz.crossNormSq_smul_self`.  Every other field is a clause of the class. -/
def anchoredPackageOfMem {leverageCap separation heavyFloor : ℝ}
    {blind liveFirst liveSecond : Fin 6} {q : AnchoredPoint}
    (hmem : q ∈ anchoredPackageSet leverageCap separation heavyFloor
      blind liveFirst liveSecond)
    (hsepPos : 0 < separation) (hheavyPos : 0 < heavyFloor)
    (hbf : blind ≠ liveFirst) (hbs : blind ≠ liveSecond)
    (hfs : liveFirst ≠ liveSecond) :
    ClosedAnchoredPackageSixThree where
  atom := q.1.1
  weight := q.1.2
  axis := q.2
  blind := blind
  liveFirst := liveFirst
  liveSecond := liveSecond
  weight_nonneg := hmem.1.2.1
  weight_sum_one := hmem.1.2.2.1
  isParseval := hmem.1.1
  allHeavy := fun c =>
    lt_of_lt_of_le (lt_add_of_pos_right 1 hheavyPos) (hmem.2.1 c)
  primitive := by
    intro kept drop ratio hne heq
    have hfloor := hmem.2.2.1 kept drop hne
    rw [heq, crossNormSq_smul_self] at hfloor
    exact absurd hfloor (not_le.mpr hsepPos)
  noStrictDominator := by
    intro T hT hpd
    exact absurd ((one_lt_lambdaMinMat_iff_posDef (subsetSumRaw q.1 T)
      (isHermitian_subsetSumRaw q.1 T)).mpr hpd)
      (not_lt.mpr (hmem.2.2.2.1 T hT))
  blind_ne_first := hbf
  blind_ne_second := hbs
  live_ne := hfs
  dominates := (one_le_lambdaMinMat_iff_posSemidef
    (subsetSumRaw q.1 ({blind, liveFirst, liveSecond} : Finset (Fin 6)))
    (isHermitian_subsetSumRaw q.1 _)).mp hmem.2.2.2.2.1
  axis_unit := hmem.2.2.2.2.2.1
  blind_reading := hmem.2.2.2.2.2.2.1
  anchor := hmem.2.2.2.2.2.2.2

/-- Every closed package supplies its own heavy floor: the least leverage
excess over the six labels. -/
theorem closedPackage_exists_heavyFloor (P : ClosedAnchoredPackageSixThree) :
    ∃ heavyFloor : ℝ, 0 < heavyFloor
      ∧ ∀ c, 1 + heavyFloor ≤ leverageOf (P.atom c) := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty
    (fun c => leverageOf (P.atom c) - 1), ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro c _
    linarith [P.allHeavy c]
  · intro c
    have hle := Finset.inf'_le (fun c => leverageOf (P.atom c) - 1) (Finset.mem_univ c)
    linarith

/-- **A CLOSED PACKAGE IS A MEMBER**, at every triple of constants it
respects.  The refusals become the `lambdaMinMat` ceiling through the strict
connector, and the domination becomes the `lambdaMinMat` floor. -/
theorem closedPackage_mem_anchoredPackageSet (P : ClosedAnchoredPackageSixThree)
    {leverageCap separation heavyFloor : ℝ}
    (hcap : ∀ c, leverageOf (P.atom c) ≤ leverageCap)
    (hsep : ∀ i j : Fin 6, i ≠ j → separation ≤ crossNormSq (P.atom i) (P.atom j))
    (hheavy : ∀ c, 1 + heavyFloor ≤ leverageOf (P.atom c)) :
    ((P.atom, P.weight), P.axis) ∈ anchoredPackageSet leverageCap separation heavyFloor
      P.blind P.liveFirst P.liveSecond := by
  refine ⟨⟨P.isParseval, P.weight_nonneg, P.weight_sum_one, hcap⟩, hheavy, hsep,
    ?_, ?_, P.axis_unit, P.blind_reading, P.anchor⟩
  · intro T hT
    by_contra hlt
    push Not at hlt
    exact P.noStrictDominator T hT
      ((one_lt_lambdaMinMat_iff_posDef _ (isHermitian_subsetSumRaw _ T)).mp hlt)
  · exact (one_le_lambdaMinMat_iff_posSemidef _
      (isHermitian_subsetSumRaw _ _)).mpr P.dominates

/-- A full-support closed package sits in the full-support slice. -/
theorem closedPackage_mem_fullSupportSlice (P : ClosedAnchoredPackageSixThree)
    (hpos : ∀ c, 0 < P.weight c)
    {leverageCap separation heavyFloor : ℝ}
    (hcap : ∀ c, leverageOf (P.atom c) ≤ leverageCap)
    (hsep : ∀ i j : Fin 6, i ≠ j → separation ≤ crossNormSq (P.atom i) (P.atom j))
    (hheavy : ∀ c, 1 + heavyFloor ≤ leverageOf (P.atom c)) :
    ((P.atom, P.weight), P.axis) ∈ fullSupportSlice leverageCap separation heavyFloor
      P.blind P.liveFirst P.liveSecond :=
  ⟨closedPackage_mem_anchoredPackageSet P hcap hsep hheavy, hpos⟩

/-- **A LIMIT OF PACKAGES WITH UNIFORM CONSTANTS IS A PACKAGE.**  The class is
closed, so the limit is a member, and a member at positive floors is a
package.  This is the limit lemma of the endgame: Parseval, the weight ledger,
the refusals, the domination and the anchor clauses all pass to the limit, and
the two floors return strict heaviness and primitivity. -/
theorem closedPackage_of_tendsto_anchoredPackageSet
    {leverageCap separation heavyFloor : ℝ}
    (hsepPos : 0 < separation) (hheavyPos : 0 < heavyFloor)
    {blind liveFirst liveSecond : Fin 6}
    (hbf : blind ≠ liveFirst) (hbs : blind ≠ liveSecond)
    (hfs : liveFirst ≠ liveSecond)
    {f : ℕ → AnchoredPoint} {a : AnchoredPoint}
    (hmem : ∀ n, f n ∈ anchoredPackageSet leverageCap separation heavyFloor
      blind liveFirst liveSecond)
    (hlim : Tendsto f atTop (nhds a)) :
    ∃ P : ClosedAnchoredPackageSixThree,
      P.atom = a.1.1 ∧ P.weight = a.1.2 ∧ P.axis = a.2
        ∧ P.blind = blind ∧ P.liveFirst = liveFirst ∧ P.liveSecond = liveSecond := by
  have haMem : a ∈ anchoredPackageSet leverageCap separation heavyFloor
      blind liveFirst liveSecond :=
    (isClosed_anchoredPackageSet leverageCap separation heavyFloor
      blind liveFirst liveSecond).mem_of_tendsto hlim
      (Filter.Eventually.of_forall hmem)
  exact ⟨anchoredPackageOfMem haMem hsepPos hheavyPos hbf hbs hfs,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The design of a full-support closed package. -/
def fullSupportDesign (P : ClosedAnchoredPackageSixThree)
    (hpos : ∀ c, 0 < P.weight c) : WeightedDesign 6 3 where
  atom := P.atom
  weight := P.weight
  weight_pos := hpos
  weight_sum_one := P.weight_sum_one
  isParseval := P.isParseval

/-- **A full-support closed package is a genuine tie.**  The anchored triple
dominates weakly, and the package refuses every strict dominator. -/
theorem fullSupportDesign_isTie (P : ClosedAnchoredPackageSixThree)
    (hpos : ∀ c, 0 < P.weight c) : IsTie (fullSupportDesign P hpos) :=
  ⟨⟨{P.blind, P.liveFirst, P.liveSecond}, P.triple_card, P.dominates⟩,
    fun T hcard => P.noStrictDominator T hcard⟩

/-! ## Part 3 — the collar-free boundary exclusion at an escape member -/

/-- **NO TIE NEAR AN ESCAPE MEMBER, FROM THE SLIVER ALONE.**  The landed
exclusion `Gtz.not_isTie_near_escapeFamily` spends the collar to refuse live
mass at or above the quadratic threshold.  Near an ESCAPE member the collar is
free: the two live weights of the member vanish, so the closeness itself caps
the live mass of the tie at `2 * d1`.  Read the sliver at the outer radius
`d0`: when `2 * d1 < c0 * d0 ^ 2`, the live mass sits below the threshold, and
the sliver refuses the tie.  One open piece: `Gtz.EscapeSliverEmpty d0 c0`. -/
theorem not_isTie_near_escapeMember_of_sliverEmpty {d0 c0 d1 : ℝ}
    (hsliver : EscapeSliverEmpty d0 c0) (hd0 : 0 < d0)
    (hd1 : d1 ≤ d0) (hpinch : 2 * d1 < c0 * d0 ^ 2)
    (Q : ClosedAnchoredPackageSixThree) (hmem : IsEscapeMember Q)
    (D : WeightedDesign 6 3)
    (hclose : ∀ c i, |D.atom c i - Q.atom c i| ≤ d1)
    (hwclose : ∀ c, |D.weight c - Q.weight c| ≤ d1) :
    ¬ IsTie D := by
  intro htie
  have hfirst : D.weight Q.liveFirst ≤ d1 := by
    have hbound := hwclose Q.liveFirst
    rw [hmem.1, sub_zero] at hbound
    exact (abs_le.mp hbound).2
  have hsecond : D.weight Q.liveSecond ≤ d1 := by
    have hbound := hwclose Q.liveSecond
    rw [hmem.2, sub_zero] at hbound
    exact (abs_le.mp hbound).2
  exact hsliver Q hmem D htie d0 hd0 le_rfl
    (fun c i => le_trans (hclose c i) hd1)
    (fun c => le_trans (hwclose c) hd1)
    (by linarith)

/-- **THE PACKAGE FORM OF THE COLLAR-FREE EXCLUSION.**  Every closed package
near an escape member has a live weight at zero, from the sliver alone.  This
strengthens the landed
`Gtz.closedPackage_liveZero_near_escapeFamily_of_collar_of_sliver` on the
small collar: the collar hypothesis drops. -/
theorem closedPackage_liveZero_near_escapeMember_of_sliver {d0 c0 d1 : ℝ}
    (hsliver : EscapeSliverEmpty d0 c0) (hd0 : 0 < d0)
    (hd1 : d1 ≤ d0) (hpinch : 2 * d1 < c0 * d0 ^ 2)
    (Q : ClosedAnchoredPackageSixThree) (hmem : IsEscapeMember Q)
    (R : ClosedAnchoredPackageSixThree)
    (hclose : ∀ c i, |R.atom c i - Q.atom c i| ≤ d1)
    (hwclose : ∀ c, |R.weight c - Q.weight c| ≤ d1) :
    R.weight R.liveFirst = 0 ∨ R.weight R.liveSecond = 0 := by
  by_cases hall : ∀ c, 0 < R.weight c
  · exact absurd (fullSupportDesign_isTie R hall)
      (not_isTie_near_escapeMember_of_sliverEmpty hsliver hd0 hd1 hpinch Q hmem
        (fullSupportDesign R hall) hclose hwclose)
  · push Not at hall
    obtain ⟨e, he⟩ := hall
    exact closedPackage_liveWeight_eq_zero_of_zero_weight_unconditional R
      (le_antisymm he (R.weight_nonneg e))

/-- **A SLICE POINT NEAR AN ESCAPE LIMIT DIES.**  A full-support member of the
class near a member with the two live weights at zero is a genuine tie near an
escape member, and the collar-free exclusion refuses it.  This is the shared
engine of the arc exclusion and of the assembly of record. -/
theorem slicePoint_near_escapeLimit_dies {d0 c0 d1 : ℝ}
    (hd0 : 0 < d0) (hsliver : EscapeSliverEmpty d0 c0)
    {leverageCap separation heavyFloor : ℝ}
    (hsepPos : 0 < separation) (hheavyPos : 0 < heavyFloor)
    {blind liveFirst liveSecond : Fin 6}
    (hbf : blind ≠ liveFirst) (hbs : blind ≠ liveSecond)
    (hfs : liveFirst ≠ liveSecond)
    {a q : AnchoredPoint}
    (haSet : a ∈ anchoredPackageSet leverageCap separation heavyFloor
      blind liveFirst liveSecond)
    (hay : a.1.2 liveFirst = 0) (haz : a.1.2 liveSecond = 0)
    (hq : q ∈ fullSupportSlice leverageCap separation heavyFloor
      blind liveFirst liveSecond)
    (hd1 : d1 ≤ d0) (hpinch : 2 * d1 < c0 * d0 ^ 2)
    (hclose : ∀ c i, |q.1.1 c i - a.1.1 c i| ≤ d1)
    (hwclose : ∀ c, |q.1.2 c - a.1.2 c| ≤ d1) : False := by
  have hpos1 : ∀ c, 0 < (anchoredPackageOfMem hq.1 hsepPos hheavyPos
      hbf hbs hfs).weight c := hq.2
  exact not_isTie_near_escapeMember_of_sliverEmpty hsliver hd0 hd1 hpinch
    (anchoredPackageOfMem haSet hsepPos hheavyPos hbf hbs hfs) ⟨hay, haz⟩
    (fullSupportDesign _ hpos1) hclose hwclose
    (fullSupportDesign_isTie _ hpos1)

/-! ## Part 4 — the escape limit of a live-mass collapse -/

/-- **A LIVE-MASS COLLAPSE ATTAINS AN ESCAPE LIMIT.**  If the full-support
slice carries points of arbitrarily small live mass, then the closure of the
slice — compact inside the class — attains live mass ZERO.  The live mass is
the SUM of the two live weights, so at the minimiser BOTH vanish: the limit is
an escape member of the class, not a one-zero stray.  This is the reason the
dichotomy of the assembly runs on the sum and not on the smaller live
weight. -/
theorem exists_escapeLimit_of_liveMass_collapse
    {leverageCap separation heavyFloor : ℝ} {blind liveFirst liveSecond : Fin 6}
    (hcollapse : ∀ tau : ℝ, 0 < tau →
      ∃ q ∈ fullSupportSlice leverageCap separation heavyFloor
        blind liveFirst liveSecond, q.1.2 liveFirst + q.1.2 liveSecond < tau) :
    ∃ a ∈ closure (fullSupportSlice leverageCap separation heavyFloor
      blind liveFirst liveSecond),
      a ∈ anchoredPackageSet leverageCap separation heavyFloor
          blind liveFirst liveSecond
        ∧ a.1.2 liveFirst = 0 ∧ a.1.2 liveSecond = 0 := by
  have hsub : closure (fullSupportSlice leverageCap separation heavyFloor
      blind liveFirst liveSecond)
      ⊆ anchoredPackageSet leverageCap separation heavyFloor
        blind liveFirst liveSecond :=
    closure_minimal Set.inter_subset_left
      (isClosed_anchoredPackageSet leverageCap separation heavyFloor
        blind liveFirst liveSecond)
  have hK : IsCompact (closure (fullSupportSlice leverageCap separation heavyFloor
      blind liveFirst liveSecond)) :=
    IsCompact.of_isClosed_subset
      (isCompact_anchoredPackageSet leverageCap separation heavyFloor
        blind liveFirst liveSecond)
      isClosed_closure hsub
  obtain ⟨q1, hq1, -⟩ := hcollapse 1 one_pos
  have hcontMass : Continuous fun q : AnchoredPoint =>
      q.1.2 liveFirst + q.1.2 liveSecond := by fun_prop
  obtain ⟨a, haK, hamin⟩ := hK.exists_isMinOn ⟨q1, subset_closure hq1⟩
    hcontMass.continuousOn
  have haSet := hsub haK
  have hmass : a.1.2 liveFirst + a.1.2 liveSecond ≤ 0 := by
    by_contra hposMass
    push Not at hposMass
    obtain ⟨q, hqM, hqlt⟩ := hcollapse _ hposMass
    exact absurd (isMinOn_iff.mp hamin q (subset_closure hqM)) (not_le.mpr hqlt)
  have hys : 0 ≤ a.1.2 liveFirst := haSet.1.2.1 liveFirst
  have hzs : 0 ≤ a.1.2 liveSecond := haSet.1.2.1 liveSecond
  exact ⟨a, haK, haSet, by linarith, by linarith⟩

/-! ## Part 5 — the three named pieces -/

/-- **CURVE SELECTION AT THE FULL-SUPPORT SLICE.**  A point of the closure of
the slice is the endpoint of an arc that stays inside the slice at positive
time.  The slice is a semialgebraic set — every clause is polynomial, with the
spectral clauses read through `Gtz.anchoredRefusal_iff_tripleInvariants` and
the characteristic-coefficient signs — so this is the curve selection lemma of
real algebraic geometry: Milnor, Singular Points of Complex Hypersurfaces,
Lemma 3.1, and Bochnak, Coste, Roy, Real Algebraic Geometry, Theorem 2.5.5.
The literature gives a real-analytic arc, and the wiring consumes only its
continuity, so the Prop states the continuous form.  Mathlib carries no
semialgebraic geometry, so this Prop is a named import, not a citation. -/
def CurveSelectionForPackagesSixThree : Prop :=
  ∀ (leverageCap separation heavyFloor : ℝ) (blind liveFirst liveSecond : Fin 6),
    ∀ a ∈ closure (fullSupportSlice leverageCap separation heavyFloor
      blind liveFirst liveSecond),
      ∃ arc : ℝ → AnchoredPoint,
        ContinuousOn arc (Set.Icc 0 1) ∧ arc 0 = a
          ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
              arc t ∈ fullSupportSlice leverageCap separation heavyFloor
                blind liveFirst liveSecond

/-- **THE ARC EXCLUSION.**  No continuous arc of full-support members of a
floored class ends on a member with the two live weights at zero.  At positive
time the arc point is a genuine anchored tie, and the endpoint is an escape
member of the class.  This is the exact statement shape the third-order
induction of `Gtz.Wave.ThirdOrderSelector` attacks: a formal tie curve into
the escape family.  The pointwise sliver is stronger and implies it
(`Gtz.noTieArcIntoEscapeSixThree_of_sliverEmpty`). -/
def NoTieArcIntoEscapeSixThree : Prop :=
  ∀ (leverageCap separation heavyFloor : ℝ),
    0 < separation → 0 < heavyFloor →
    ∀ (blind liveFirst liveSecond : Fin 6),
      blind ≠ liveFirst → blind ≠ liveSecond → liveFirst ≠ liveSecond →
      ∀ arc : ℝ → AnchoredPoint, ContinuousOn arc (Set.Icc 0 1) →
        (∀ t : ℝ, 0 < t → t ≤ 1 →
          arc t ∈ fullSupportSlice leverageCap separation heavyFloor
            blind liveFirst liveSecond) →
        (arc 0).1.2 liveFirst = 0 → (arc 0).1.2 liveSecond = 0 →
        arc 0 ∈ anchoredPackageSet leverageCap separation heavyFloor
          blind liveFirst liveSecond →
        False

/-- **THE RESIDUE: MARGIN POSITIVITY AT ONE MINIMISER PER CLASS.**  Take the
closure of a full-support slice, cut at a live-mass floor that serves the
WHOLE slice.  The Prop: every minimiser of `Gtz.kOneMargin` on that compact
cut has a strictly positive margin.

Three calibrations.  FIRST, the floor hypothesis is load-bearing: a genuine
anchored tie supplies its own live mass but not a floor for the whole slice,
so the Prop is NOT self-consumed by a package, and the margin law restricted
to genuine ties reduces to nothing for exactly that reason.  Only the collapse
dichotomy manufactures a slice-wide floor, and the sliver eats the collapse
horn.  SECOND, the cut must sit inside the CLOSURE of the slice: the ambient
class contains free-floating boundary packages — the measured live-with-blind
two-zero pattern — with nonpositive margin at positive live mass, and
positivity over the ambient cut is false against them.  THIRD, the residue
inherits the real-only status of the margin law: the transported complex hinge
point meets the four capped-class hypotheses at margin zero, so a proof must
spend a real ingredient, an anchored clause the transport lacks, or the
closure clause. -/
def AnchoredMinimiserMarginPositiveSixThree : Prop :=
  ∀ (leverageCap separation heavyFloor liveTau : ℝ)
    (blind liveFirst liveSecond : Fin 6),
    blind ≠ liveFirst → blind ≠ liveSecond → liveFirst ≠ liveSecond →
    0 < separation → 0 < heavyFloor → 0 < liveTau →
    (∀ q ∈ fullSupportSlice leverageCap separation heavyFloor
      blind liveFirst liveSecond,
      liveTau ≤ q.1.2 liveFirst + q.1.2 liveSecond) →
    ∀ minimiser ∈ closure (fullSupportSlice leverageCap separation heavyFloor
        blind liveFirst liveSecond)
        ∩ { q : AnchoredPoint | liveTau ≤ q.1.2 liveFirst + q.1.2 liveSecond },
      (∀ other ∈ closure (fullSupportSlice leverageCap separation heavyFloor
          blind liveFirst liveSecond)
          ∩ { q : AnchoredPoint | liveTau ≤ q.1.2 liveFirst + q.1.2 liveSecond },
        kOneMargin liveFirst liveSecond
            (avoidingGates_nonempty (by norm_num) liveFirst liveSecond) minimiser.1
          ≤ kOneMargin liveFirst liveSecond
              (avoidingGates_nonempty (by norm_num) liveFirst liveSecond) other.1) →
      0 < kOneMargin liveFirst liveSecond
          (avoidingGates_nonempty (by norm_num) liveFirst liveSecond) minimiser.1

/-- **THE SLIVER IMPLIES THE ARC EXCLUSION.**  An early arc point is a genuine
tie near the endpoint, the endpoint is an escape member, and the collar-free
exclusion kills the tie.  So the arc exclusion is the weaker face of the
sliver, and a proof of the sliver discharges (c) of the assembly at once. -/
theorem noTieArcIntoEscapeSixThree_of_sliverEmpty {d0 c0 : ℝ}
    (hd0 : 0 < d0) (hc0 : 0 < c0) (hsliver : EscapeSliverEmpty d0 c0) :
    NoTieArcIntoEscapeSixThree := by
  intro leverageCap separation heavyFloor hsepPos hheavyPos
    blind liveFirst liveSecond hbf hbs hfs arc hcont hin hy0 hz0 hmem0
  have hd1pos : 0 < min d0 (c0 * d0 ^ 2 / 3) := lt_min hd0 (by positivity)
  obtain ⟨t, htpos, htle, htdist⟩ := exists_arc_point_close hcont hd1pos
  have hclose := entry_close_of_dist_le htdist
  refine slicePoint_near_escapeLimit_dies hd0 hsliver hsepPos hheavyPos hbf hbs hfs
    hmem0 hy0 hz0 (hin t htpos htle) (min_le_left _ _) ?_ hclose.1 hclose.2
  have hcut : min d0 (c0 * d0 ^ 2 / 3) ≤ c0 * d0 ^ 2 / 3 := min_le_right _ _
  have hposq : 0 < c0 * d0 ^ 2 := by positivity
  linarith

/-! ## Part 6 — the assembly -/

private theorem no_fullSupport_of_escapeKill_of_minimiserMargin
    (hkill : ∀ (leverageCap separation heavyFloor : ℝ),
      0 < separation → 0 < heavyFloor →
      ∀ (blind liveFirst liveSecond : Fin 6),
        blind ≠ liveFirst → blind ≠ liveSecond → liveFirst ≠ liveSecond →
        ∀ a ∈ closure (fullSupportSlice leverageCap separation heavyFloor
          blind liveFirst liveSecond),
          a.1.2 liveFirst = 0 → a.1.2 liveSecond = 0 → False)
    (hmargin : AnchoredMinimiserMarginPositiveSixThree)
    (P : ClosedAnchoredPackageSixThree) (hfull : ∀ c, 0 < P.weight c) : False := by
  obtain ⟨separation, hsepPos, hsep⟩ := closedPackage_exists_separation P
  obtain ⟨heavyFloor, hheavyPos, hheavy⟩ := closedPackage_exists_heavyFloor P
  have hmemSlice : ((P.atom, P.weight), P.axis)
      ∈ fullSupportSlice (closedPackageCap P) separation heavyFloor
        P.blind P.liveFirst P.liveSecond :=
    closedPackage_mem_fullSupportSlice P hfull (leverage_le_closedPackageCap P)
      hsep hheavy
  by_cases hcollapse : ∀ tau : ℝ, 0 < tau →
      ∃ q ∈ fullSupportSlice (closedPackageCap P) separation heavyFloor
        P.blind P.liveFirst P.liveSecond,
        q.1.2 P.liveFirst + q.1.2 P.liveSecond < tau
  · obtain ⟨a, haCl, -, hay, haz⟩ :=
      exists_escapeLimit_of_liveMass_collapse hcollapse
    exact hkill _ _ _ hsepPos hheavyPos _ _ _ P.blind_ne_first P.blind_ne_second
      P.live_ne a haCl hay haz
  · push Not at hcollapse
    obtain ⟨tau, htauPos, hfloor⟩ := hcollapse
    have hcontMass : Continuous fun q : AnchoredPoint =>
        q.1.2 P.liveFirst + q.1.2 P.liveSecond := by fun_prop
    have hKcompact : IsCompact (closure (fullSupportSlice (closedPackageCap P)
        separation heavyFloor P.blind P.liveFirst P.liveSecond)
        ∩ { q : AnchoredPoint |
            tau ≤ q.1.2 P.liveFirst + q.1.2 P.liveSecond }) := by
      refine IsCompact.inter_right ?_ (isClosed_le continuous_const hcontMass)
      refine IsCompact.of_isClosed_subset
        (isCompact_anchoredPackageSet (closedPackageCap P) separation heavyFloor
          P.blind P.liveFirst P.liveSecond) isClosed_closure ?_
      exact closure_minimal Set.inter_subset_left
        (isClosed_anchoredPackageSet (closedPackageCap P) separation heavyFloor
          P.blind P.liveFirst P.liveSecond)
    have hmemK : ((P.atom, P.weight), P.axis)
        ∈ closure (fullSupportSlice (closedPackageCap P) separation heavyFloor
          P.blind P.liveFirst P.liveSecond)
          ∩ { q : AnchoredPoint |
              tau ≤ q.1.2 P.liveFirst + q.1.2 P.liveSecond } :=
      ⟨subset_closure hmemSlice, hfloor _ hmemSlice⟩
    have hNe := avoidingGates_nonempty (by norm_num : (4 : ℕ) ≤ 6)
      P.liveFirst P.liveSecond
    have hcontMargin : Continuous fun q : AnchoredPoint =>
        kOneMargin P.liveFirst P.liveSecond hNe q.1 :=
      (continuous_kOneMargin P.liveFirst P.liveSecond hNe).comp continuous_fst
    obtain ⟨mu, hmuK, hmuMin⟩ := hKcompact.exists_isMinOn ⟨_, hmemK⟩
      hcontMargin.continuousOn
    have hpos := hmargin (closedPackageCap P) separation heavyFloor tau
      P.blind P.liveFirst P.liveSecond P.blind_ne_first P.blind_ne_second P.live_ne
      hsepPos hheavyPos htauPos hfloor mu hmuK
      (fun other hother => isMinOn_iff.mp hmuMin other hother)
    have hle : kOneMargin P.liveFirst P.liveSecond hNe mu.1
        ≤ kOneMargin P.liveFirst P.liveSecond hNe (P.atom, P.weight) :=
      isMinOn_iff.mp hmuMin ((P.atom, P.weight), P.axis) hmemK
    exact absurd (closedPackage_kOneMargin_nonpos P hNe)
      (not_le.mpr (lt_of_lt_of_le hpos hle))

/-- **THE ASSEMBLY OF RECORD.**  The sliver and the minimiser residue give the
anchored emptiness.  Two named open pieces: `Gtz.EscapeSliverEmpty d0 c0` and
`Gtz.AnchoredMinimiserMarginPositiveSixThree`.  Curve selection is not
consumed: the metric closure supplies points of the slice near the escape
limit, and the collar-free exclusion kills them pointwise. -/
theorem anchoredPackageEmptySixThree_of_sliverEmpty_of_minimiserMargin
    {d0 c0 : ℝ} (hd0 : 0 < d0) (hc0 : 0 < c0)
    (hsliver : EscapeSliverEmpty d0 c0)
    (hmargin : AnchoredMinimiserMarginPositiveSixThree) :
    AnchoredPackageEmptySixThree := by
  refine anchoredPackageEmpty_of_liveWeightVanishes fun P => ?_
  rcases closedPackage_zero_pattern P with hfull | hzero
  · exfalso
    refine no_fullSupport_of_escapeKill_of_minimiserMargin ?_ hmargin P hfull
    intro leverageCap separation heavyFloor hsepPos hheavyPos
      blind liveFirst liveSecond hbf hbs hfs a haCl hay haz
    have haSet : a ∈ anchoredPackageSet leverageCap separation heavyFloor
        blind liveFirst liveSecond :=
      closure_minimal Set.inter_subset_left
        (isClosed_anchoredPackageSet leverageCap separation heavyFloor
          blind liveFirst liveSecond) haCl
    have hd1pos : 0 < min d0 (c0 * d0 ^ 2 / 3) := lt_min hd0 (by positivity)
    obtain ⟨q, hqM, hqdist⟩ := Metric.mem_closure_iff.mp haCl _ hd1pos
    have hclose := entry_close_of_dist_le (le_of_lt (by rwa [dist_comm] at hqdist))
    refine slicePoint_near_escapeLimit_dies hd0 hsliver hsepPos hheavyPos hbf hbs hfs
      haSet hay haz hqM (min_le_left _ _) ?_ hclose.1 hclose.2
    have hcut : min d0 (c0 * d0 ^ 2 / 3) ≤ c0 * d0 ^ 2 / 3 := min_le_right _ _
    have hposq : 0 < c0 * d0 ^ 2 := by positivity
    linarith
  · exact hzero

/-- **THE ARC-FORM ASSEMBLY.**  Curve selection, the arc exclusion and the
minimiser residue give the anchored emptiness.  This is the wiring for the day
the third-order induction lands the exclusion in arc form only: the sliver
does not appear.  Three named open pieces. -/
theorem anchoredPackageEmptySixThree_of_curveSelection_of_noTieArc_of_minimiserMargin
    (hcurve : CurveSelectionForPackagesSixThree)
    (harc : NoTieArcIntoEscapeSixThree)
    (hmargin : AnchoredMinimiserMarginPositiveSixThree) :
    AnchoredPackageEmptySixThree := by
  refine anchoredPackageEmpty_of_liveWeightVanishes fun P => ?_
  rcases closedPackage_zero_pattern P with hfull | hzero
  · exfalso
    refine no_fullSupport_of_escapeKill_of_minimiserMargin ?_ hmargin P hfull
    intro leverageCap separation heavyFloor hsepPos hheavyPos
      blind liveFirst liveSecond hbf hbs hfs a haCl hay haz
    obtain ⟨arc, hcont, h0, hin⟩ := hcurve leverageCap separation heavyFloor
      blind liveFirst liveSecond a haCl
    have haSet : a ∈ anchoredPackageSet leverageCap separation heavyFloor
        blind liveFirst liveSecond :=
      closure_minimal Set.inter_subset_left
        (isClosed_anchoredPackageSet leverageCap separation heavyFloor
          blind liveFirst liveSecond) haCl
    exact harc leverageCap separation heavyFloor hsepPos hheavyPos
      blind liveFirst liveSecond hbf hbs hfs arc hcont hin
      (by rw [h0]; exact hay) (by rw [h0]; exact haz) (by rw [h0]; exact haSet)
  · exact hzero

/-- **THE FOUR-PIECE CHAIN.**  Curve selection, the sliver and the minimiser
residue, composed through the arc exclusion.  This is the architecture of the
hand session, verbatim: semialgebraicity carries the curve selection, the
sliver kills the arcs, and the residue is margin positivity at one minimiser
of one compact class. -/
theorem anchoredPackageEmptySixThree_of_curveSelection_of_sliver_of_minimiserMargin
    {d0 c0 : ℝ} (hd0 : 0 < d0) (hc0 : 0 < c0)
    (hcurve : CurveSelectionForPackagesSixThree)
    (hsliver : EscapeSliverEmpty d0 c0)
    (hmargin : AnchoredMinimiserMarginPositiveSixThree) :
    AnchoredPackageEmptySixThree :=
  anchoredPackageEmptySixThree_of_curveSelection_of_noTieArc_of_minimiserMargin hcurve
    (noTieArcIntoEscapeSixThree_of_sliverEmpty hd0 hc0 hsliver) hmargin

/-- **THE ENDGAME IN ONE SENTENCE.**  The anchored emptiness holds exactly when
no closed package has full support.  The zero pattern strips the escape
stratum, so the whole question sits on the full-support packages, which are
the genuine anchored ties. -/
theorem anchoredPackageEmptySixThree_iff_no_fullSupport_package :
    AnchoredPackageEmptySixThree
      ↔ ∀ P : ClosedAnchoredPackageSixThree, ¬ ∀ c, 0 < P.weight c := by
  constructor
  · intro hempty P hpos
    obtain ⟨c, hc⟩ := weightVanishes_of_anchoredPackageEmpty hempty P
    exact absurd hc (ne_of_gt (hpos c))
  · intro hno
    refine anchoredPackageEmpty_of_liveWeightVanishes fun P => ?_
    rcases closedPackage_zero_pattern P with hfull | hzero
    · exact absurd hfull (hno P)
    · exact hzero

end Gtz
