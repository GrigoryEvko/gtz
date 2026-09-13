import Gtz.Quantitative.SectorMagnitudes
import Gtz.Quantitative.EdgeStarMass
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The vanishing-branch edge law, and the sixteen classes decided

The edge law `Gtz.sum_erasePair_weight_mul_atomPairing` reads the frame identity at one
off-diagonal entry.  Its magnitude form `Gtz.sum_erasePair_weight_mul_tripleParity_mul_absPairing`
gives the two shares of a sign-saturated nonzero edge EXACTLY,
`Gtz.atomShare_add_atomShare_eq_one_add_of_incoherentEdge` and its coherent twin, with no
nonvanishing hypothesis beyond the edge pairing.  This module reads those identities at
their equality case, reads the edge law at a ZERO edge, and then decides the unconditional
form of target two, `Gtz.SectorWordUnrealisable`, at all sixteen isomorphism classes.

## The law at a nonzero edge, and its equality case

At a nonzero edge whose four completions are all incoherent, the share sum is at least one
(`Gtz.one_le_atomShare_add_of_incoherentEdge`), and it is exactly one if and only if
every cross product through the edge vanishes
(`Gtz.atomShare_add_eq_one_iff_of_incoherentEdge`).  The coherent side is at most one,
with the same equality case.  The strict forms of the tree,
`Gtz.one_lt_atomShare_add_atomShare_of_incoherentEdge` and
`Gtz.one_lt_atomShare_add_of_incoherentStar`, need the star pairings nonzero.  Here the
star is free, and the equality case is attained by `Gtz.axisAntiparallelDesign`.

## The law at a zero edge: the zero pattern

At a zero edge the right-hand side of the edge law is zero.  If the four completions are
incoherent, every other atom has exactly one negative pairing to the edge, and its other
pairing to the edge is zero (`Gtz.zeroPattern_of_incoherentEdge`).  If the four
completions are coherent, both pairings are nonnegative and at least one is zero
(`Gtz.zeroPattern_of_coherentEdge`).  The tree proves that a zero edge with a nonzero
star is never saturated.  The zero pattern is the sharp form: a saturated zero edge
forces one zero pairing from each other atom.  A saturated zero edge is NOT impossible.

## The sixteen classes, decided

`Gtz.sectorWordUnrealisable_iff_of_representative`: of the sixteen class
representatives, exactly one word is unrealisable, `1023`.  The eight surviving classes
are realised by the tree's `Gtz.sectorTriangleDesign` and its seven siblings.  The word
`0` is realised by the tree's `Gtz.axisPairDesign`.  The six words `1`, `3`, `54`, `183`,
`184` and `207` are realised here, each by an exact rational design with zero pairings:

* `Gtz.vanishingWitness1`, `Gtz.vanishingWitness3`, `Gtz.vanishingWitness54` and
  `Gtz.axisAntiparallelDesign` (word `207`) put every atom on a coordinate axis, and the
  signs along one axis carry the two-graph.
* `Gtz.vanishingWitness184` and `Gtz.vanishingWitness183` contain a five-atom set with all
  ten triples incoherent, which the first lever forbids under nonvanishing.

`Gtz.sectorWordUnrealisable_1023`: no `(6,3)` design has all twenty triples incoherent.
With all pairings nonzero this is the first lever.  With a zero pairing, the zero pattern
splits the four other atoms into two sides.  Each side is orthogonal to one edge atom, is
pairwise obtuse, and is obtuse to the other edge atom.  One scalar identity,
`Gtz.crossProduct_dotProduct_identity`, shows that such a side has at most two members
(`Gtz.three_obtuse_orth_false`), and that two members on each side contradict the signs of
the cross pairings (`Gtz.two_two_cross_false`).  A zero edge atom leaves five pairwise
obtuse vectors, which the tree's obtuse cap forbids.

## What this settles, and what it does not

Every sign-only lever of the tree needs nonvanishing pairings, and this module shows that
none of the three can drop that hypothesis: the words each lever kills are realised on the
vanishing branch.  The one sign-only fact that holds unconditionally is the kill of
`1023`.  Every statement here is about the sign layer.  Nothing here produces a dominating
triple.
-/

namespace Gtz

open Matrix

variable {sizeIndex : ℕ}

/-! ## 1. The equality case of the edge-mass law -/

/-- Membership in the summation range of the edge law. -/
theorem mem_erasePair_iff {edgeFirst edgeSecond other : Fin sizeIndex} :
    other ∈ (Finset.univ.erase edgeFirst).erase edgeSecond
      ↔ other ≠ edgeSecond ∧ other ≠ edgeFirst := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- The star mass of an edge vanishes if and only if every cross product through the edge
vanishes. -/
theorem edgeStarMass_eq_zero_iff (D : WeightedDesign sizeIndex 3)
    {edgeFirst edgeSecond : Fin sizeIndex} :
    edgeStarMass D edgeFirst edgeSecond = 0
      ↔ ∀ other : Fin sizeIndex, other ≠ edgeFirst → other ≠ edgeSecond →
          atomPairing D edgeFirst other * atomPairing D edgeSecond other = 0 := by
  rw [edgeStarMass, Finset.sum_eq_zero_iff_of_nonneg
    (fun other _ => mul_nonneg (D.weight_pos other).le (abs_nonneg _))]
  constructor
  · intro hzero other hfirst hsecond
    have hterm := hzero other (mem_erasePair_iff.2 ⟨hsecond, hfirst⟩)
    rcases mul_eq_zero.mp hterm with hweight | habs
    · exact absurd hweight (D.weight_pos other).ne'
    · exact abs_eq_zero.mp habs
  · intro hvanish other hother
    rw [mem_erasePair_iff] at hother
    rw [hvanish other hother.2 hother.1, abs_zero, mul_zero]

/-- **THE INCOHERENT EDGE LAW WITHOUT A STAR HYPOTHESIS.**  A nonzero edge whose
completions are all incoherent has share sum at least one.  One line from the tree's
`Gtz.atomShare_add_atomShare_eq_one_add_of_incoherentEdge`. -/
theorem one_le_atomShare_add_of_incoherentEdge (D : WeightedDesign sizeIndex 3)
    {edgeFirst edgeSecond : Fin sizeIndex} (hedge : edgeFirst ≠ edgeSecond)
    (hnonzero : atomPairing D edgeFirst edgeSecond ≠ 0)
    (hincoherent : ∀ other : Fin sizeIndex, other ≠ edgeFirst → other ≠ edgeSecond →
      tripleParity D edgeFirst edgeSecond other = -1) :
    1 ≤ atomShare D edgeFirst + atomShare D edgeSecond := by
  rw [atomShare_add_atomShare_eq_one_add_of_incoherentEdge D hedge hnonzero hincoherent]
  have hmass := edgeStarMass_nonneg D edgeFirst edgeSecond
  have habs : 0 < |atomPairing D edgeFirst edgeSecond| := abs_pos.2 hnonzero
  have hdiv := div_nonneg hmass habs.le
  linarith

/-- **THE EQUALITY CASE, INCOHERENT SIDE.**  The share sum is exactly one if and only if
every cross product through the edge vanishes. -/
theorem atomShare_add_eq_one_iff_of_incoherentEdge (D : WeightedDesign sizeIndex 3)
    {edgeFirst edgeSecond : Fin sizeIndex} (hedge : edgeFirst ≠ edgeSecond)
    (hnonzero : atomPairing D edgeFirst edgeSecond ≠ 0)
    (hincoherent : ∀ other : Fin sizeIndex, other ≠ edgeFirst → other ≠ edgeSecond →
      tripleParity D edgeFirst edgeSecond other = -1) :
    atomShare D edgeFirst + atomShare D edgeSecond = 1
      ↔ ∀ other : Fin sizeIndex, other ≠ edgeFirst → other ≠ edgeSecond →
          atomPairing D edgeFirst other * atomPairing D edgeSecond other = 0 := by
  refine Iff.trans ?_ (edgeStarMass_eq_zero_iff D)
  rw [atomShare_add_atomShare_eq_one_add_of_incoherentEdge D hedge hnonzero hincoherent]
  have habs : 0 < |atomPairing D edgeFirst edgeSecond| := abs_pos.2 hnonzero
  constructor
  · intro hone
    have hdiv : edgeStarMass D edgeFirst edgeSecond
        / |atomPairing D edgeFirst edgeSecond| = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv with hmass | hden
    · exact hmass
    · exact absurd hden habs.ne'
  · intro hmass
    rw [hmass, zero_div, add_zero]

/-- **THE COHERENT EDGE LAW WITHOUT A STAR HYPOTHESIS.**  A nonzero edge whose completions
are all coherent has share sum at most one. -/
theorem atomShare_add_le_one_of_coherentEdge (D : WeightedDesign sizeIndex 3)
    {edgeFirst edgeSecond : Fin sizeIndex} (hedge : edgeFirst ≠ edgeSecond)
    (hnonzero : atomPairing D edgeFirst edgeSecond ≠ 0)
    (hcoherent : ∀ other : Fin sizeIndex, other ≠ edgeFirst → other ≠ edgeSecond →
      tripleParity D edgeFirst edgeSecond other = 1) :
    atomShare D edgeFirst + atomShare D edgeSecond ≤ 1 := by
  rw [atomShare_add_atomShare_eq_one_sub_of_coherentEdge D hedge hnonzero hcoherent]
  have hmass := edgeStarMass_nonneg D edgeFirst edgeSecond
  have habs : 0 < |atomPairing D edgeFirst edgeSecond| := abs_pos.2 hnonzero
  have hdiv := div_nonneg hmass habs.le
  linarith

/-- **THE EQUALITY CASE, COHERENT SIDE.** -/
theorem atomShare_add_eq_one_iff_of_coherentEdge (D : WeightedDesign sizeIndex 3)
    {edgeFirst edgeSecond : Fin sizeIndex} (hedge : edgeFirst ≠ edgeSecond)
    (hnonzero : atomPairing D edgeFirst edgeSecond ≠ 0)
    (hcoherent : ∀ other : Fin sizeIndex, other ≠ edgeFirst → other ≠ edgeSecond →
      tripleParity D edgeFirst edgeSecond other = 1) :
    atomShare D edgeFirst + atomShare D edgeSecond = 1
      ↔ ∀ other : Fin sizeIndex, other ≠ edgeFirst → other ≠ edgeSecond →
          atomPairing D edgeFirst other * atomPairing D edgeSecond other = 0 := by
  refine Iff.trans ?_ (edgeStarMass_eq_zero_iff D)
  rw [atomShare_add_atomShare_eq_one_sub_of_coherentEdge D hedge hnonzero hcoherent]
  have habs : 0 < |atomPairing D edgeFirst edgeSecond| := abs_pos.2 hnonzero
  constructor
  · intro hone
    have hdiv : edgeStarMass D edgeFirst edgeSecond
        / |atomPairing D edgeFirst edgeSecond| = 0 := by linarith
    rcases div_eq_zero_iff.mp hdiv with hmass | hden
    · exact hmass
    · exact absurd hden habs.ne'
  · intro hmass
    rw [hmass, zero_div, sub_zero]

/-! ## 2. The law at a zero edge: the zero pattern

At a zero edge the parity reads the two star pairings directly, because the edge sign is
`+1` by convention.  The edge law then says that the weighted star products sum to zero,
and a sum of terms of one sign vanishes termwise. -/

/-- At a zero edge an incoherent completion has exactly one negative star pairing. -/
theorem star_split_of_incoherent_of_atomPairing_eq_zero (D : WeightedDesign sizeIndex 3)
    {edgeFirst edgeSecond other : Fin sizeIndex}
    (hzero : atomPairing D edgeFirst edgeSecond = 0)
    (hparity : tripleParity D edgeFirst edgeSecond other = -1) :
    (atomPairing D edgeFirst other < 0 ∧ 0 ≤ atomPairing D edgeSecond other)
      ∨ (0 ≤ atomPairing D edgeFirst other ∧ atomPairing D edgeSecond other < 0) := by
  rw [tripleParity, edgeSign_eq_one_of_atomPairing_eq_zero D hzero, one_mul] at hparity
  by_cases hfirst : 0 ≤ atomPairing D edgeFirst other <;>
    by_cases hsecond : 0 ≤ atomPairing D edgeSecond other
  · norm_num [edgeSign, hfirst, hsecond] at hparity
  · exact Or.inr ⟨hfirst, not_le.mp hsecond⟩
  · exact Or.inl ⟨not_le.mp hfirst, hsecond⟩
  · norm_num [edgeSign, hfirst, hsecond] at hparity

/-- At a zero edge a coherent completion has two star pairings of one sign. -/
theorem star_same_sign_of_coherent_of_atomPairing_eq_zero (D : WeightedDesign sizeIndex 3)
    {edgeFirst edgeSecond other : Fin sizeIndex}
    (hzero : atomPairing D edgeFirst edgeSecond = 0)
    (hparity : tripleParity D edgeFirst edgeSecond other = 1) :
    (0 ≤ atomPairing D edgeFirst other ∧ 0 ≤ atomPairing D edgeSecond other)
      ∨ (atomPairing D edgeFirst other < 0 ∧ atomPairing D edgeSecond other < 0) := by
  rw [tripleParity, edgeSign_eq_one_of_atomPairing_eq_zero D hzero, one_mul] at hparity
  by_cases hfirst : 0 ≤ atomPairing D edgeFirst other <;>
    by_cases hsecond : 0 ≤ atomPairing D edgeSecond other
  · exact Or.inl ⟨hfirst, hsecond⟩
  · norm_num [edgeSign, hfirst, hsecond] at hparity
  · norm_num [edgeSign, hfirst, hsecond] at hparity
  · exact Or.inr ⟨not_le.mp hfirst, not_le.mp hsecond⟩

/-- **THE ZERO PATTERN, INCOHERENT SIDE.**  At a zero edge whose completions are all
incoherent, every other atom has exactly one negative pairing to the edge, and its other
pairing to the edge is zero.  No star hypothesis. -/
theorem zeroPattern_of_incoherentEdge (D : WeightedDesign sizeIndex 3)
    {edgeFirst edgeSecond : Fin sizeIndex} (hedge : edgeFirst ≠ edgeSecond)
    (hzero : atomPairing D edgeFirst edgeSecond = 0)
    (hincoherent : ∀ other : Fin sizeIndex, other ≠ edgeFirst → other ≠ edgeSecond →
      tripleParity D edgeFirst edgeSecond other = -1)
    (other : Fin sizeIndex) (hfirst : other ≠ edgeFirst) (hsecond : other ≠ edgeSecond) :
    (atomPairing D edgeFirst other < 0 ∧ atomPairing D edgeSecond other = 0)
      ∨ (atomPairing D edgeFirst other = 0 ∧ atomPairing D edgeSecond other < 0) := by
  have hlaw := sum_erasePair_eq_zero_of_atomPairing_eq_zero D hedge hzero
  have hterm : ∀ index ∈ (Finset.univ.erase edgeFirst).erase edgeSecond,
      D.weight index * (atomPairing D edgeFirst index * atomPairing D index edgeSecond) ≤ 0 := by
    intro index hindex
    rw [mem_erasePair_iff] at hindex
    refine mul_nonpos_of_nonneg_of_nonpos (D.weight_pos index).le ?_
    rw [atomPairing_comm D index edgeSecond]
    rcases star_split_of_incoherent_of_atomPairing_eq_zero D hzero
      (hincoherent index hindex.2 hindex.1) with ⟨hneg, hnonneg⟩ | ⟨hnonneg, hneg⟩
    · exact mul_nonpos_of_nonpos_of_nonneg hneg.le hnonneg
    · exact mul_nonpos_of_nonneg_of_nonpos hnonneg hneg.le
  rw [Finset.sum_eq_zero_iff_of_nonpos hterm] at hlaw
  have hvanish := hlaw other (mem_erasePair_iff.2 ⟨hsecond, hfirst⟩)
  have hproduct : atomPairing D edgeFirst other * atomPairing D edgeSecond other = 0 := by
    rw [← atomPairing_comm D other edgeSecond]
    rcases mul_eq_zero.mp hvanish with hweight | hproduct
    · exact absurd hweight (D.weight_pos other).ne'
    · exact hproduct
  rcases star_split_of_incoherent_of_atomPairing_eq_zero D hzero
    (hincoherent other hfirst hsecond) with ⟨hneg, _⟩ | ⟨_, hneg⟩
  · refine Or.inl ⟨hneg, ?_⟩
    rcases mul_eq_zero.mp hproduct with hleft | hright
    · exact absurd hleft hneg.ne
    · exact hright
  · refine Or.inr ⟨?_, hneg⟩
    rcases mul_eq_zero.mp hproduct with hleft | hright
    · exact hleft
    · exact absurd hright hneg.ne

/-- **THE ZERO PATTERN, COHERENT SIDE.**  At a zero edge whose completions are all
coherent, every other atom has two nonnegative pairings to the edge, and at least one of
them is zero. -/
theorem zeroPattern_of_coherentEdge (D : WeightedDesign sizeIndex 3)
    {edgeFirst edgeSecond : Fin sizeIndex} (hedge : edgeFirst ≠ edgeSecond)
    (hzero : atomPairing D edgeFirst edgeSecond = 0)
    (hcoherent : ∀ other : Fin sizeIndex, other ≠ edgeFirst → other ≠ edgeSecond →
      tripleParity D edgeFirst edgeSecond other = 1)
    (other : Fin sizeIndex) (hfirst : other ≠ edgeFirst) (hsecond : other ≠ edgeSecond) :
    0 ≤ atomPairing D edgeFirst other ∧ 0 ≤ atomPairing D edgeSecond other
      ∧ (atomPairing D edgeFirst other = 0 ∨ atomPairing D edgeSecond other = 0) := by
  have hlaw := sum_erasePair_eq_zero_of_atomPairing_eq_zero D hedge hzero
  have hterm : ∀ index ∈ (Finset.univ.erase edgeFirst).erase edgeSecond,
      0 ≤ D.weight index * (atomPairing D edgeFirst index * atomPairing D index edgeSecond) := by
    intro index hindex
    rw [mem_erasePair_iff] at hindex
    refine mul_nonneg (D.weight_pos index).le ?_
    rw [atomPairing_comm D index edgeSecond]
    rcases star_same_sign_of_coherent_of_atomPairing_eq_zero D hzero
      (hcoherent index hindex.2 hindex.1) with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
    · exact mul_nonneg hleft hright
    · exact (mul_pos_of_neg_of_neg hleft hright).le
  rw [Finset.sum_eq_zero_iff_of_nonneg hterm] at hlaw
  have hvanish := hlaw other (mem_erasePair_iff.2 ⟨hsecond, hfirst⟩)
  have hproduct : atomPairing D edgeFirst other * atomPairing D edgeSecond other = 0 := by
    rw [← atomPairing_comm D other edgeSecond]
    rcases mul_eq_zero.mp hvanish with hweight | hproduct
    · exact absurd hweight (D.weight_pos other).ne'
    · exact hproduct
  rcases star_same_sign_of_coherent_of_atomPairing_eq_zero D hzero
    (hcoherent other hfirst hsecond) with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · exact ⟨hleft, hright, mul_eq_zero.mp hproduct⟩
  · exact absurd hproduct (mul_pos_of_neg_of_neg hleft hright).ne'

/-! ## 3. The matching law at `(6,3)`, without a star hypothesis

Three disjoint edges of a perfect matching, each fully incoherent and each with a nonzero
pairing, have share sums at least one each.  The six shares sum to three, so every sum is
exactly one, and every cross product through every matching edge vanishes.  The tree's
`Gtz.incoherentMatching_eq_false` reaches a contradiction from the same data, but only
under all fifteen nonvanishing hypotheses. -/

/-- The six shares of a `(6,3)` design, read along a permutation, sum to three. -/
theorem sum_atomShare_perm_eq_three (D : WeightedDesign 6 3) (matching : Equiv.Perm (Fin 6)) :
    atomShare D (matching 0) + atomShare D (matching 1) + atomShare D (matching 2)
      + atomShare D (matching 3) + atomShare D (matching 4) + atomShare D (matching 5) = 3 := by
  have htotal := sum_atomShare_eq_rank D
  rw [← Equiv.sum_comp matching (atomShare D), Fin.sum_univ_six] at htotal
  push_cast at htotal
  linarith

/-- **THE MATCHING LAW, INCOHERENT SIDE.**  Three fully incoherent nonzero edges of a
perfect matching have share sum exactly one each. -/
theorem atomShare_add_eq_one_of_incoherentMatching (D : WeightedDesign 6 3)
    (matching : Equiv.Perm (Fin 6))
    (hnonzeroOne : atomPairing D (matching 0) (matching 1) ≠ 0)
    (hnonzeroTwo : atomPairing D (matching 2) (matching 3) ≠ 0)
    (hnonzeroThree : atomPairing D (matching 4) (matching 5) ≠ 0)
    (hincoherentOne : ∀ other : Fin 6, other ≠ matching 0 → other ≠ matching 1 →
      tripleParity D (matching 0) (matching 1) other = -1)
    (hincoherentTwo : ∀ other : Fin 6, other ≠ matching 2 → other ≠ matching 3 →
      tripleParity D (matching 2) (matching 3) other = -1)
    (hincoherentThree : ∀ other : Fin 6, other ≠ matching 4 → other ≠ matching 5 →
      tripleParity D (matching 4) (matching 5) other = -1) :
    atomShare D (matching 0) + atomShare D (matching 1) = 1
      ∧ atomShare D (matching 2) + atomShare D (matching 3) = 1
      ∧ atomShare D (matching 4) + atomShare D (matching 5) = 1 := by
  have hone := one_le_atomShare_add_of_incoherentEdge D
    (matching.injective.ne (by decide)) hnonzeroOne hincoherentOne
  have htwo := one_le_atomShare_add_of_incoherentEdge D
    (matching.injective.ne (by decide)) hnonzeroTwo hincoherentTwo
  have hthree := one_le_atomShare_add_of_incoherentEdge D
    (matching.injective.ne (by decide)) hnonzeroThree hincoherentThree
  have htotal := sum_atomShare_perm_eq_three D matching
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **THE MATCHING LAW, EQUALITY CASE.**  Under the same data every cross product through
every matching edge vanishes.  `Gtz.axisAntiparallelDesign` attains this case. -/
theorem atomPairing_mul_eq_zero_of_incoherentMatching (D : WeightedDesign 6 3)
    (matching : Equiv.Perm (Fin 6))
    (hnonzeroOne : atomPairing D (matching 0) (matching 1) ≠ 0)
    (hnonzeroTwo : atomPairing D (matching 2) (matching 3) ≠ 0)
    (hnonzeroThree : atomPairing D (matching 4) (matching 5) ≠ 0)
    (hincoherentOne : ∀ other : Fin 6, other ≠ matching 0 → other ≠ matching 1 →
      tripleParity D (matching 0) (matching 1) other = -1)
    (hincoherentTwo : ∀ other : Fin 6, other ≠ matching 2 → other ≠ matching 3 →
      tripleParity D (matching 2) (matching 3) other = -1)
    (hincoherentThree : ∀ other : Fin 6, other ≠ matching 4 → other ≠ matching 5 →
      tripleParity D (matching 4) (matching 5) other = -1) :
    (∀ other : Fin 6, other ≠ matching 0 → other ≠ matching 1 →
        atomPairing D (matching 0) other * atomPairing D (matching 1) other = 0)
      ∧ (∀ other : Fin 6, other ≠ matching 2 → other ≠ matching 3 →
        atomPairing D (matching 2) other * atomPairing D (matching 3) other = 0)
      ∧ (∀ other : Fin 6, other ≠ matching 4 → other ≠ matching 5 →
        atomPairing D (matching 4) other * atomPairing D (matching 5) other = 0) := by
  obtain ⟨hone, htwo, hthree⟩ := atomShare_add_eq_one_of_incoherentMatching D matching
    hnonzeroOne hnonzeroTwo hnonzeroThree hincoherentOne hincoherentTwo hincoherentThree
  exact ⟨(atomShare_add_eq_one_iff_of_incoherentEdge D (matching.injective.ne (by decide))
      hnonzeroOne hincoherentOne).1 hone,
    (atomShare_add_eq_one_iff_of_incoherentEdge D (matching.injective.ne (by decide))
      hnonzeroTwo hincoherentTwo).1 htwo,
    (atomShare_add_eq_one_iff_of_incoherentEdge D (matching.injective.ne (by decide))
      hnonzeroThree hincoherentThree).1 hthree⟩

/-- **THE MATCHING LAW, COHERENT SIDE.**  Three fully coherent nonzero edges of a perfect
matching have share sum exactly one each. -/
theorem atomShare_add_eq_one_of_coherentMatching (D : WeightedDesign 6 3)
    (matching : Equiv.Perm (Fin 6))
    (hnonzeroOne : atomPairing D (matching 0) (matching 1) ≠ 0)
    (hnonzeroTwo : atomPairing D (matching 2) (matching 3) ≠ 0)
    (hnonzeroThree : atomPairing D (matching 4) (matching 5) ≠ 0)
    (hcoherentOne : ∀ other : Fin 6, other ≠ matching 0 → other ≠ matching 1 →
      tripleParity D (matching 0) (matching 1) other = 1)
    (hcoherentTwo : ∀ other : Fin 6, other ≠ matching 2 → other ≠ matching 3 →
      tripleParity D (matching 2) (matching 3) other = 1)
    (hcoherentThree : ∀ other : Fin 6, other ≠ matching 4 → other ≠ matching 5 →
      tripleParity D (matching 4) (matching 5) other = 1) :
    atomShare D (matching 0) + atomShare D (matching 1) = 1
      ∧ atomShare D (matching 2) + atomShare D (matching 3) = 1
      ∧ atomShare D (matching 4) + atomShare D (matching 5) = 1 := by
  have hone := atomShare_add_le_one_of_coherentEdge D
    (matching.injective.ne (by decide)) hnonzeroOne hcoherentOne
  have htwo := atomShare_add_le_one_of_coherentEdge D
    (matching.injective.ne (by decide)) hnonzeroTwo hcoherentTwo
  have hthree := atomShare_add_le_one_of_coherentEdge D
    (matching.injective.ne (by decide)) hnonzeroThree hcoherentThree
  have htotal := sum_atomShare_perm_eq_three D matching
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## 4. Six words realised on the vanishing branch

A design whose link word is known has the parity the word decodes.  The six designs below
are exact rational designs with zero pairings, and their link words are the six killed
words other than `0` and `1023`. -/

/-- A design whose link word is known has the parity the word decodes. -/
theorem tripleParity_eq_neg_one_of_linkWordOf_eq (D : WeightedDesign 6 3) {word : Nat}
    (hword : linkWordOf D = word) {first second third : Fin 6}
    (hsector : sectorIncoherent word first second third = true) :
    tripleParity D first second third = -1 := by
  have hdict := sectorIncoherent_linkWordOf D first second third
  rw [hword, hsector] at hdict
  exact of_decide_eq_true hdict.symm

/-! ### The word `207`, the class `Delta(bowtie)`

Two antiparallel atoms on each coordinate axis.  The matching edges `{0, 1}`, `{2, 5}` and
`{3, 4}` carry the negative pairings, the twelve cross pairings vanish, and every triple
that contains a matching edge is incoherent. -/

/-- Three coordinate axes, each one with an atom and an antiparallel atom of twice the
length. -/
noncomputable def axisAntiparallelAtom : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-2, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, -2], ![0, -2, 0]]

/-- A rational `(6,3)` design with an antiparallel pair on each coordinate axis. -/
noncomputable def axisAntiparallelDesign : WeightedDesign 6 3 where
  atom := axisAntiparallelAtom
  weight := ![1/9, 2/9, 1/9, 1/9, 2/9, 2/9]
  weight_pos := by intro atomIndex; fin_cases atomIndex <;> norm_num
  weight_sum_one := by
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
    norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul, axisAntiparallelAtom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.tail_cons]
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- The negative pairings of the design: the three axis pairs. -/
def axisAntiparallelNeg : Fin 6 → Fin 6 → Bool :=
  ![![false, true, false, false, false, false],
    ![true, false, false, false, false, false],
    ![false, false, false, false, false, true],
    ![false, false, false, false, true, false],
    ![false, false, false, true, false, false],
    ![false, false, true, false, false, false]]

/-- The edge signs of the design read the table `Gtz.axisAntiparallelNeg`. -/
theorem axisAntiparallelDesign_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign axisAntiparallelDesign atomFirst atomSecond
      = if axisAntiparallelNeg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    norm_num [edgeSign, atomPairing, axisAntiparallelDesign, axisAntiparallelAtom,
      axisAntiparallelNeg, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]

/-- **THE TWO-GRAPH OF THE DESIGN IS THE KILLED WORD `207`.** -/
theorem axisAntiparallelDesign_linkWordOf : linkWordOf axisAntiparallelDesign = 207 := by
  rw [linkWordOf_eq_packTenBits_of_negTable axisAntiparallelDesign axisAntiparallelNeg
    axisAntiparallelDesign_edgeSign]
  decide

/-- **CLASS `207` IS REALISABLE.**  The third lever kills `207` on the nonvanishing branch,
and it cannot drop that hypothesis. -/
theorem not_sectorWordUnrealisable_207 : ¬ SectorWordUnrealisable 207 :=
  fun hall => hall axisAntiparallelDesign axisAntiparallelDesign_linkWordOf

/-- The three axis pairings of the design are `-2`. -/
theorem axisAntiparallelDesign_atomPairing_axis :
    atomPairing axisAntiparallelDesign 0 1 = -2
      ∧ atomPairing axisAntiparallelDesign 2 5 = -2
      ∧ atomPairing axisAntiparallelDesign 3 4 = -2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [atomPairing, axisAntiparallelDesign, axisAntiparallelAtom, dotProduct,
      Fin.sum_univ_three]

/-- **THE EQUALITY CASE IS ATTAINED.**  Each axis pair of the design has share sum exactly
one: shares `1/9` and `8/9`. -/
theorem axisAntiparallelDesign_atomShare_add :
    atomShare axisAntiparallelDesign 0 + atomShare axisAntiparallelDesign 1 = 1
      ∧ atomShare axisAntiparallelDesign 2 + atomShare axisAntiparallelDesign 5 = 1
      ∧ atomShare axisAntiparallelDesign 3 + atomShare axisAntiparallelDesign 4 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [atomShare, leverageOf, axisAntiparallelDesign, axisAntiparallelAtom,
      Fin.sum_univ_three] <;>
    norm_num

/-- The three axis pairs of the design are fully incoherent edges.  So the design meets
every hypothesis of `Gtz.atomShare_add_eq_one_of_incoherentMatching` at the matching
`{0, 1}`, `{2, 5}`, `{3, 4}`, and `Gtz.axisAntiparallelDesign_atomShare_add` is that
law's conclusion at this design. -/
theorem axisAntiparallelDesign_incoherentEdges :
    (∀ other : Fin 6, other ≠ 0 → other ≠ 1 →
        tripleParity axisAntiparallelDesign 0 1 other = -1)
      ∧ (∀ other : Fin 6, other ≠ 2 → other ≠ 5 →
        tripleParity axisAntiparallelDesign 2 5 other = -1)
      ∧ (∀ other : Fin 6, other ≠ 3 → other ≠ 4 →
        tripleParity axisAntiparallelDesign 3 4 other = -1) := by
  refine ⟨fun other hfirst hsecond => ?_, fun other hfirst hsecond => ?_,
    fun other hfirst hsecond => ?_⟩ <;>
    refine tripleParity_eq_neg_one_of_linkWordOf_eq axisAntiparallelDesign
      axisAntiparallelDesign_linkWordOf ?_ <;>
    fin_cases other <;> first | exact absurd rfl hfirst | exact absurd rfl hsecond | decide

/-! ### The word `1`, the class `Delta(K2)`

One antiparallel pair, atoms `1` and `2`, on the first axis.  The other two axes carry
parallel pairs, so the only incoherent triples are the four through the edge `{1, 2}`. -/

/-- The six atoms of the `1` witness. -/
noncomputable def vanishingWitness1Atom : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![1, 0, 0], ![-2, 0, 0], ![0, 2, 0], ![0, 0, 1], ![0, 0, 2]]

/-- A rational `(6,3)` design with link word `1`. -/
noncomputable def vanishingWitness1 : WeightedDesign 6 3 where
  atom := vanishingWitness1Atom
  weight := ![1/9, 1/9, 2/9, 2/9, 1/9, 2/9]
  weight_pos := by intro atomIndex; fin_cases atomIndex <;> norm_num
  weight_sum_one := by
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
    norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul, vanishingWitness1Atom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.tail_cons]
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- The negative pairings of the `1` witness: the edge `{1, 2}`. -/
def vanishingWitness1Neg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, false, false, false],
    ![false, false, true, false, false, false],
    ![false, true, false, false, false, false],
    ![false, false, false, false, false, false],
    ![false, false, false, false, false, false],
    ![false, false, false, false, false, false]]

/-- The edge signs of the `1` witness read its table. -/
theorem vanishingWitness1_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign vanishingWitness1 atomFirst atomSecond
      = if vanishingWitness1Neg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    norm_num [edgeSign, atomPairing, vanishingWitness1, vanishingWitness1Atom,
      vanishingWitness1Neg, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]

/-- **THE TWO-GRAPH OF THE WITNESS IS THE KILLED WORD `1`.** -/
theorem vanishingWitness1_linkWordOf : linkWordOf vanishingWitness1 = 1 := by
  rw [linkWordOf_eq_packTenBits_of_negTable vanishingWitness1 vanishingWitness1Neg
    vanishingWitness1_edgeSign]
  decide

/-- **CLASS `1` IS REALISABLE.** -/
theorem not_sectorWordUnrealisable_1 : ¬ SectorWordUnrealisable 1 :=
  fun hall => hall vanishingWitness1 vanishingWitness1_linkWordOf

/-! ### The word `3`, the class `Delta(P3)`

Three atoms on the first axis, atom `1` against atoms `2` and `3`.  Atom `0` is alone on
the second axis, and atoms `4` and `5` are a parallel pair on the third.  The incoherent
triples are the six that contain exactly one of the edges `{1, 2}` and `{1, 3}`. -/

/-- The six atoms of the `3` witness. -/
noncomputable def vanishingWitness3Atom : Fin 6 → Fin 3 → ℝ :=
  ![![0, 2, 0], ![1, 0, 0], ![-2, 0, 0], ![-3, 0, 0], ![0, 0, 1], ![0, 0, 3]]

/-- A rational `(6,3)` design with link word `3`. -/
noncomputable def vanishingWitness3 : WeightedDesign 6 3 where
  atom := vanishingWitness3Atom
  weight := ![1/4, 37/96, 1/12, 1/32, 5/32, 3/32]
  weight_pos := by intro atomIndex; fin_cases atomIndex <;> norm_num
  weight_sum_one := by
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
    norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul, vanishingWitness3Atom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.tail_cons]
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- The negative pairings of the `3` witness: the edges `{1, 2}` and `{1, 3}`. -/
def vanishingWitness3Neg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, false, false, false],
    ![false, false, true, true, false, false],
    ![false, true, false, false, false, false],
    ![false, true, false, false, false, false],
    ![false, false, false, false, false, false],
    ![false, false, false, false, false, false]]

/-- The edge signs of the `3` witness read its table. -/
theorem vanishingWitness3_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign vanishingWitness3 atomFirst atomSecond
      = if vanishingWitness3Neg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    norm_num [edgeSign, atomPairing, vanishingWitness3, vanishingWitness3Atom,
      vanishingWitness3Neg, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]

/-- **THE TWO-GRAPH OF THE WITNESS IS THE KILLED WORD `3`.** -/
theorem vanishingWitness3_linkWordOf : linkWordOf vanishingWitness3 = 3 := by
  rw [linkWordOf_eq_packTenBits_of_negTable vanishingWitness3 vanishingWitness3Neg
    vanishingWitness3_edgeSign]
  decide

/-- **CLASS `3` IS REALISABLE.** -/
theorem not_sectorWordUnrealisable_3 : ¬ SectorWordUnrealisable 3 :=
  fun hall => hall vanishingWitness3 vanishingWitness3_linkWordOf

/-! ### The word `54`, the class `Delta(C4)`

Four atoms on the first axis, atoms `1` and `2` against atoms `3` and `4`.  Atoms `0` and
`5` are alone on the other two axes.  The incoherent triples are the eight that contain
exactly one edge of the four-cycle `1, 3, 2, 4`. -/

/-- The six atoms of the `54` witness. -/
noncomputable def vanishingWitness54Atom : Fin 6 → Fin 3 → ℝ :=
  ![![0, 2, 0], ![1, 0, 0], ![2, 0, 0], ![-1, 0, 0], ![-2, 0, 0], ![0, 0, 2]]

/-- A rational `(6,3)` design with link word `54`. -/
noncomputable def vanishingWitness54 : WeightedDesign 6 3 where
  atom := vanishingWitness54Atom
  weight := ![1/4, 1/6, 1/12, 1/6, 1/12, 1/4]
  weight_pos := by intro atomIndex; fin_cases atomIndex <;> norm_num
  weight_sum_one := by
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
    norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul, vanishingWitness54Atom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.tail_cons]
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- The negative pairings of the `54` witness: the four-cycle `1, 3, 2, 4`. -/
def vanishingWitness54Neg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, false, false, false],
    ![false, false, false, true, true, false],
    ![false, false, false, true, true, false],
    ![false, true, true, false, false, false],
    ![false, true, true, false, false, false],
    ![false, false, false, false, false, false]]

/-- The edge signs of the `54` witness read its table. -/
theorem vanishingWitness54_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign vanishingWitness54 atomFirst atomSecond
      = if vanishingWitness54Neg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    norm_num [edgeSign, atomPairing, vanishingWitness54, vanishingWitness54Atom,
      vanishingWitness54Neg, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]

/-- **THE TWO-GRAPH OF THE WITNESS IS THE KILLED WORD `54`.** -/
theorem vanishingWitness54_linkWordOf : linkWordOf vanishingWitness54 = 54 := by
  rw [linkWordOf_eq_packTenBits_of_negTable vanishingWitness54 vanishingWitness54Neg
    vanishingWitness54_edgeSign]
  decide

/-- **CLASS `54` IS REALISABLE.** -/
theorem not_sectorWordUnrealisable_54 : ¬ SectorWordUnrealisable 54 :=
  fun hall => hall vanishingWitness54 vanishingWitness54_linkWordOf

/-! ### The word `184`, the class `Delta(K3 + K2)`

Atoms `1` and `2` are orthogonal, atom `3` is antiparallel to atom `2`, atoms `4` and `5`
are orthogonal to atom `2`, obtuse to atom `1` and obtuse to each other.  Every triple of
the five atoms `1` thru `5` is incoherent.  Atom `0` is orthogonal to atoms `1`, `2` and
`3`. -/

/-- The six atoms of the `184` witness. -/
noncomputable def vanishingWitness184Atom : Fin 6 → Fin 3 → ℝ :=
  ![![0, 0, 2], ![2, 0, 0], ![0, 2, 0], ![0, -2, 0], ![-1/2, 0, -1], ![-1/2, 0, 1]]

/-- A rational `(6,3)` design with link word `184`. -/
noncomputable def vanishingWitness184 : WeightedDesign 6 3 where
  atom := vanishingWitness184Atom
  weight := ![7/44, 5/22, 1/8, 1/8, 2/11, 2/11]
  weight_pos := by intro atomIndex; fin_cases atomIndex <;> norm_num
  weight_sum_one := by
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
    norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul, vanishingWitness184Atom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.tail_cons]
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- The negative pairings of the `184` witness. -/
def vanishingWitness184Neg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, false, true, false],
    ![false, false, false, false, true, true],
    ![false, false, false, true, false, false],
    ![false, false, true, false, false, false],
    ![true, true, false, false, false, true],
    ![false, true, false, false, true, false]]

/-- The edge signs of the `184` witness read its table. -/
theorem vanishingWitness184_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign vanishingWitness184 atomFirst atomSecond
      = if vanishingWitness184Neg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    norm_num [edgeSign, atomPairing, vanishingWitness184, vanishingWitness184Atom,
      vanishingWitness184Neg, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]

/-- **THE TWO-GRAPH OF THE WITNESS IS THE KILLED WORD `184`.** -/
theorem vanishingWitness184_linkWordOf : linkWordOf vanishingWitness184 = 184 := by
  rw [linkWordOf_eq_packTenBits_of_negTable vanishingWitness184 vanishingWitness184Neg
    vanishingWitness184_edgeSign]
  decide

/-- **CLASS `184` IS REALISABLE.** -/
theorem not_sectorWordUnrealisable_184 : ¬ SectorWordUnrealisable 184 :=
  fun hall => hall vanishingWitness184 vanishingWitness184_linkWordOf

/-- The witness lies on the vanishing branch: atoms `0` and `1` are orthogonal. -/
theorem vanishingWitness184_atomPairing_zero_one : atomPairing vanishingWitness184 0 1 = 0 := by
  simp [atomPairing, vanishingWitness184, vanishingWitness184Atom, dotProduct,
    Fin.sum_univ_three]

/-- The witness is all-heavy: its leverages are `4`, `4`, `4`, `4`, `5/4` and `5/4`.  So
the first lever does not kill `184` on the vanishing branch even at all-heavy designs. -/
theorem vanishingWitness184_allHeavy : AllHeavy vanishingWitness184 := by
  intro atomIndex
  fin_cases atomIndex <;>
    simp [leverageOf, vanishingWitness184, vanishingWitness184Atom, Fin.sum_univ_three] <;>
    norm_num

/-- **A TOTALLY INCOHERENT FIVE-SET EXISTS.**  Every triple of the atoms `1` thru `5` of
the `184` witness is incoherent.  The tree's `Gtz.exists_tripleParity_eq_one_of_five_atoms`
forbids this under nonvanishing at every size.  With zero pairings it occurs. -/
theorem vanishingWitness184_fiveSet_incoherent :
    ∀ first second third : Fin 6, first ≠ 0 → second ≠ 0 → third ≠ 0 →
      first ≠ second → first ≠ third → second ≠ third →
      tripleParity vanishingWitness184 first second third = -1 := by
  have hdecode : ∀ first second third : Fin 6, first ≠ 0 → second ≠ 0 → third ≠ 0 →
      first ≠ second → first ≠ third → second ≠ third →
      sectorIncoherent 184 first second third = true := by decide
  intro first second third hfirst hsecond hthird hfs hft hst
  exact tripleParity_eq_neg_one_of_linkWordOf_eq vanishingWitness184
    vanishingWitness184_linkWordOf (hdecode first second third hfirst hsecond hthird hfs hft hst)

/-! ### The word `183`, the class `Delta(K4)`

The same five-atom set as at `184`, and a sixth atom parallel to the antiparallel atom.
Atoms `0` and `5` are the two antiparallel copies. -/

/-- The six atoms of the `183` witness. -/
noncomputable def vanishingWitness183Atom : Fin 6 → Fin 3 → ℝ :=
  ![![0, -4/3, 0], ![2, 0, 0], ![0, 4/3, 0], ![-1, 0, 2], ![-1, 0, -2], ![0, -4/3, 0]]

/-- A rational `(6,3)` design with link word `183`. -/
noncomputable def vanishingWitness183 : WeightedDesign 6 3 where
  atom := vanishingWitness183Atom
  weight := ![9/64, 3/16, 9/32, 1/8, 1/8, 9/64]
  weight_pos := by intro atomIndex; fin_cases atomIndex <;> norm_num
  weight_sum_one := by
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
    norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul, vanishingWitness183Atom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.tail_cons]
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- The negative pairings of the `183` witness. -/
def vanishingWitness183Neg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, true, false, false, false],
    ![false, false, false, true, true, false],
    ![true, false, false, false, false, true],
    ![false, true, false, false, true, false],
    ![false, true, false, true, false, false],
    ![false, false, true, false, false, false]]

/-- The edge signs of the `183` witness read its table. -/
theorem vanishingWitness183_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign vanishingWitness183 atomFirst atomSecond
      = if vanishingWitness183Neg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    norm_num [edgeSign, atomPairing, vanishingWitness183, vanishingWitness183Atom,
      vanishingWitness183Neg, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]

/-- **THE TWO-GRAPH OF THE WITNESS IS THE KILLED WORD `183`.** -/
theorem vanishingWitness183_linkWordOf : linkWordOf vanishingWitness183 = 183 := by
  rw [linkWordOf_eq_packTenBits_of_negTable vanishingWitness183 vanishingWitness183Neg
    vanishingWitness183_edgeSign]
  decide

/-- **CLASS `183` IS REALISABLE.** -/
theorem not_sectorWordUnrealisable_183 : ¬ SectorWordUnrealisable 183 :=
  fun hall => hall vanishingWitness183 vanishingWitness183_linkWordOf

/-- The witness lies on the vanishing branch: atoms `0` and `1` are orthogonal. -/
theorem vanishingWitness183_atomPairing_zero_one : atomPairing vanishingWitness183 0 1 = 0 := by
  simp [atomPairing, vanishingWitness183, vanishingWitness183Atom, dotProduct,
    Fin.sum_univ_three]

/-- The witness is all-heavy: its leverages are `16/9`, `4`, `16/9`, `5`, `5` and `16/9`.
So the first lever does not kill `183` on the vanishing branch even at all-heavy
designs. -/
theorem vanishingWitness183_allHeavy : AllHeavy vanishingWitness183 := by
  intro atomIndex
  fin_cases atomIndex <;>
    simp [leverageOf, vanishingWitness183, vanishingWitness183Atom, Fin.sum_univ_three] <;>
    norm_num

/-! ## 5. Three vector lemmas in `R^3`

One scalar identity carries the whole `1023` argument.  For any four vectors, the squared
length of `c × d` times `x ⬝ y` equals the product of the two cross-product components plus
the products of the components along `c` and along `d`, with a correction that vanishes
when `c` and `d` are orthogonal. -/

/-- **THE CROSS-PRODUCT DOT IDENTITY.**  A polynomial identity in twelve coordinates. -/
theorem crossProduct_dotProduct_identity (c d x y : Fin 3 → ℝ) :
    (crossProduct c d ⬝ᵥ crossProduct c d) * (x ⬝ᵥ y)
      = (crossProduct c d ⬝ᵥ x) * (crossProduct c d ⬝ᵥ y)
        + (c ⬝ᵥ x) * (c ⬝ᵥ y) * (d ⬝ᵥ d) + (d ⬝ᵥ x) * (d ⬝ᵥ y) * (c ⬝ᵥ c)
        - (c ⬝ᵥ d) * ((c ⬝ᵥ x) * (d ⬝ᵥ y) + (d ⬝ᵥ x) * (c ⬝ᵥ y)) := by
  simp only [cross_apply, vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- **AT MOST TWO ON A SIDE.**  Three vectors orthogonal to a nonzero `c`, each obtuse to a
vector `d` orthogonal to `c`, cannot be pairwise obtuse.  In the plane orthogonal to `c`
the three would be obtuse to each other and to `d`, four vectors in a plane. -/
theorem three_obtuse_orth_false {c d x y z : Fin 3 → ℝ} (hc : 0 < c ⬝ᵥ c)
    (hcd : c ⬝ᵥ d = 0) (hxc : c ⬝ᵥ x = 0) (hyc : c ⬝ᵥ y = 0) (hzc : c ⬝ᵥ z = 0)
    (hxd : d ⬝ᵥ x < 0) (hyd : d ⬝ᵥ y < 0) (hzd : d ⬝ᵥ z < 0)
    (hxy : x ⬝ᵥ y < 0) (hxz : x ⬝ᵥ z < 0) (hyz : y ⬝ᵥ z < 0) : False := by
  have hnn := dotProduct_self_nonneg (crossProduct c d)
  have hxy' := crossProduct_dotProduct_identity c d x y
  have hxz' := crossProduct_dotProduct_identity c d x z
  have hyz' := crossProduct_dotProduct_identity c d y z
  rw [hxc, hyc, hcd] at hxy'
  rw [hxc, hzc, hcd] at hxz'
  rw [hyc, hzc, hcd] at hyz'
  simp only [zero_mul, mul_zero, add_zero, sub_zero] at hxy' hxz' hyz'
  have huxy : (crossProduct c d ⬝ᵥ x) * (crossProduct c d ⬝ᵥ y) < 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hnn hxy.le,
      mul_pos (mul_pos_of_neg_of_neg hxd hyd) hc]
  have huxz : (crossProduct c d ⬝ᵥ x) * (crossProduct c d ⬝ᵥ z) < 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hnn hxz.le,
      mul_pos (mul_pos_of_neg_of_neg hxd hzd) hc]
  have huyz : (crossProduct c d ⬝ᵥ y) * (crossProduct c d ⬝ᵥ z) < 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hnn hyz.le,
      mul_pos (mul_pos_of_neg_of_neg hyd hzd) hc]
  nlinarith [mul_pos_of_neg_of_neg huxy huxz,
    mul_nonneg (mul_self_nonneg (crossProduct c d ⬝ᵥ x)) (neg_pos.2 huyz).le]

/-- **TWO ON EACH SIDE IS IMPOSSIBLE.**  Two vectors orthogonal to `c` and obtuse to `d`,
two vectors orthogonal to `d` and obtuse to `c`, each pair obtuse, cannot have the two
cross pairings of one member nonnegative.  The cross-product components of one side have
opposite signs, and a cross pairing is a product of one component from each side. -/
theorem two_two_cross_false {c d x₁ x₂ y₁ y₂ : Fin 3 → ℝ} (hc : 0 < c ⬝ᵥ c) (hd : 0 < d ⬝ᵥ d)
    (hcd : c ⬝ᵥ d = 0) (hx₁c : c ⬝ᵥ x₁ = 0) (hx₂c : c ⬝ᵥ x₂ = 0)
    (hy₁d : d ⬝ᵥ y₁ = 0) (hy₂d : d ⬝ᵥ y₂ = 0)
    (hx₁d : d ⬝ᵥ x₁ < 0) (hx₂d : d ⬝ᵥ x₂ < 0) (hy₁c : c ⬝ᵥ y₁ < 0) (hy₂c : c ⬝ᵥ y₂ < 0)
    (hxx : x₁ ⬝ᵥ x₂ < 0) (hyy : y₁ ⬝ᵥ y₂ < 0)
    (h₁₁ : 0 ≤ x₁ ⬝ᵥ y₁) (h₁₂ : 0 ≤ x₁ ⬝ᵥ y₂) : False := by
  have hnn := dotProduct_self_nonneg (crossProduct c d)
  have hxx' := crossProduct_dotProduct_identity c d x₁ x₂
  have hyy' := crossProduct_dotProduct_identity c d y₁ y₂
  have h₁₁' := crossProduct_dotProduct_identity c d x₁ y₁
  have h₁₂' := crossProduct_dotProduct_identity c d x₁ y₂
  rw [hx₁c, hx₂c, hcd] at hxx'
  rw [hy₁d, hy₂d, hcd] at hyy'
  rw [hx₁c, hy₁d, hcd] at h₁₁'
  rw [hx₁c, hy₂d, hcd] at h₁₂'
  simp only [zero_mul, mul_zero, add_zero, sub_zero] at hxx' hyy' h₁₁' h₁₂'
  have hu : (crossProduct c d ⬝ᵥ x₁) * (crossProduct c d ⬝ᵥ x₂) < 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hnn hxx.le,
      mul_pos (mul_pos_of_neg_of_neg hx₁d hx₂d) hc]
  have hv : (crossProduct c d ⬝ᵥ y₁) * (crossProduct c d ⬝ᵥ y₂) < 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hnn hyy.le,
      mul_pos (mul_pos_of_neg_of_neg hy₁c hy₂c) hd]
  have hw₁₁ : 0 ≤ (crossProduct c d ⬝ᵥ x₁) * (crossProduct c d ⬝ᵥ y₁) := by
    rw [← h₁₁']; exact mul_nonneg hnn h₁₁
  have hw₁₂ : 0 ≤ (crossProduct c d ⬝ᵥ x₁) * (crossProduct c d ⬝ᵥ y₂) := by
    rw [← h₁₂']; exact mul_nonneg hnn h₁₂
  have hx₁ne : crossProduct c d ⬝ᵥ x₁ ≠ 0 := by
    intro hvanish
    rw [hvanish, zero_mul] at hu
    exact lt_irrefl 0 hu
  have hsq : 0 < (crossProduct c d ⬝ᵥ x₁) * (crossProduct c d ⬝ᵥ x₁) := mul_self_pos.2 hx₁ne
  nlinarith [mul_nonneg hw₁₁ hw₁₂, mul_pos hsq (neg_pos.2 hv)]

/-- **FIVE PAIRWISE OBTUSE VECTORS DO NOT FIT IN `R^3`.**  The tree's obtuse cap
`Gtz.card_le_succ_of_isPairwiseObtuse` allows at most four. -/
theorem five_obtuse_false {w a b c d : Fin 3 → ℝ}
    (hwa : w ⬝ᵥ a < 0) (hwb : w ⬝ᵥ b < 0) (hwc : w ⬝ᵥ c < 0) (hwd : w ⬝ᵥ d < 0)
    (hab : a ⬝ᵥ b < 0) (hac : a ⬝ᵥ c < 0) (had : a ⬝ᵥ d < 0) (hbc : b ⬝ᵥ c < 0)
    (hbd : b ⬝ᵥ d < 0) (hcd : c ⬝ᵥ d < 0) : False := by
  have haw : a ⬝ᵥ w < 0 := by rw [dotProduct_comm]; exact hwa
  have hbw : b ⬝ᵥ w < 0 := by rw [dotProduct_comm]; exact hwb
  have hcw : c ⬝ᵥ w < 0 := by rw [dotProduct_comm]; exact hwc
  have hdw : d ⬝ᵥ w < 0 := by rw [dotProduct_comm]; exact hwd
  have hba : b ⬝ᵥ a < 0 := by rw [dotProduct_comm]; exact hab
  have hca : c ⬝ᵥ a < 0 := by rw [dotProduct_comm]; exact hac
  have hda : d ⬝ᵥ a < 0 := by rw [dotProduct_comm]; exact had
  have hcb : c ⬝ᵥ b < 0 := by rw [dotProduct_comm]; exact hbc
  have hdb : d ⬝ᵥ b < 0 := by rw [dotProduct_comm]; exact hbd
  have hdc : d ⬝ᵥ c < 0 := by rw [dotProduct_comm]; exact hcd
  have hobtuse : IsPairwiseObtuse ![w, a, b, c, d] := by
    intro first second hne
    fin_cases first <;> fin_cases second <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
        | exact absurd rfl hne
        | exact hwa | exact hwb | exact hwc | exact hwd
        | exact hab | exact hac | exact had | exact hbc | exact hbd | exact hcd
        | exact haw | exact hbw | exact hcw | exact hdw
        | exact hba | exact hca | exact hda | exact hcb | exact hdb | exact hdc
  have hcap := card_le_succ_of_isPairwiseObtuse hobtuse
  simp only [Fintype.card_fin] at hcap
  omega

/-! ## 6. The sign rules of an incoherent triangle through a base atom -/

/-- Two nonnegative pairings to the base of an incoherent triangle force a negative third
pairing. -/
theorem atomPairing_neg_of_incoherent_of_nonneg_of_nonneg (D : WeightedDesign sizeIndex 3)
    {base first second : Fin sizeIndex} (hparity : tripleParity D base first second = -1)
    (hfirst : 0 ≤ atomPairing D base first) (hsecond : 0 ≤ atomPairing D base second) :
    atomPairing D first second < 0 := by
  by_contra hcontra
  push Not at hcontra
  norm_num [tripleParity, edgeSign, hfirst, hsecond, hcontra] at hparity

/-- One nonnegative and one negative pairing to the base of an incoherent triangle force a
nonnegative third pairing. -/
theorem atomPairing_nonneg_of_incoherent_of_nonneg_of_neg (D : WeightedDesign sizeIndex 3)
    {base first second : Fin sizeIndex} (hparity : tripleParity D base first second = -1)
    (hfirst : 0 ≤ atomPairing D base first) (hsecond : atomPairing D base second < 0) :
    0 ≤ atomPairing D first second := by
  by_contra hcontra
  push Not at hcontra
  norm_num [tripleParity, edgeSign, hfirst, not_le.mpr hsecond, not_le.mpr hcontra] at hparity

/-- Two negative pairings to the base of an incoherent triangle force a negative third
pairing. -/
theorem atomPairing_neg_of_incoherent_of_neg_of_neg (D : WeightedDesign sizeIndex 3)
    {base first second : Fin sizeIndex} (hparity : tripleParity D base first second = -1)
    (hfirst : atomPairing D base first < 0) (hsecond : atomPairing D base second < 0) :
    atomPairing D first second < 0 := by
  by_contra hcontra
  push Not at hcontra
  norm_num [tripleParity, edgeSign, not_le.mpr hfirst, not_le.mpr hsecond, hcontra] at hparity

/-! ## 7. Class `1023` is unrealisable -/

/-- Every triple of three distinct atoms is incoherent.  This is the two-graph of link
word `1023`, the class `Delta(K5)`. -/
def AllIncoherent (D : WeightedDesign 6 3) : Prop :=
  ∀ first second third : Fin 6, first ≠ second → first ≠ third → second ≠ third →
    tripleParity D first second third = -1

/-- The word `1023` decodes to `true` at every triple of distinct atoms. -/
theorem sectorIncoherent_1023_of_distinct :
    ∀ first second third : Fin 6, first ≠ second → first ≠ third → second ≠ third →
      sectorIncoherent 1023 first second third = true := by
  decide

/-- A design with link word `1023` has every triple incoherent. -/
theorem allIncoherent_of_linkWordOf_eq_1023 (D : WeightedDesign 6 3)
    (hword : linkWordOf D = 1023) : AllIncoherent D :=
  fun first second third hfs hft hst =>
    tripleParity_eq_neg_one_of_linkWordOf_eq D hword
      (sectorIncoherent_1023_of_distinct first second third hfs hft hst)

/-- Total incoherence is a relabelling invariant. -/
theorem allIncoherent_relabelDesign (D : WeightedDesign 6 3) (relabel : Equiv.Perm (Fin 6))
    (hall : AllIncoherent D) : AllIncoherent (relabelDesign D relabel) := by
  intro first second third hfs hft hst
  rw [tripleParity_relabelDesign]
  exact hall _ _ _ (relabel.injective.ne hfs) (relabel.injective.ne hft)
    (relabel.injective.ne hst)

/-- **THE CORE.**  A totally incoherent design cannot have a zero pairing at `{0, 1}`.  The
zero pattern puts each of the four other atoms on the side of `0` or on the side of `1`.
Each side is orthogonal to its edge atom, obtuse to the other edge atom, and pairwise
obtuse, so it has at most two members unless its edge atom is the zero vector.  A zero
edge atom leaves five pairwise obtuse vectors.  Two members on each side contradict the
nonnegative cross pairings. -/
theorem not_allIncoherent_of_atomPairing_zero_one_eq_zero (D : WeightedDesign 6 3)
    (hzero : atomPairing D 0 1 = 0) (hall : AllIncoherent D) : False := by
  have hedge : ∀ other : Fin 6, other ≠ 0 → other ≠ 1 → tripleParity D 0 1 other = -1 :=
    fun other hfirst hsecond => hall 0 1 other (by decide) (Ne.symm hfirst) (Ne.symm hsecond)
  have hpattern : ∀ other : Fin 6, other ≠ 0 → other ≠ 1 →
      (atomPairing D 0 other < 0 ∧ atomPairing D 1 other = 0)
        ∨ (atomPairing D 0 other = 0 ∧ atomPairing D 1 other < 0) :=
    fun other hfirst hsecond =>
      zeroPattern_of_incoherentEdge D (by decide) hzero hedge other hfirst hsecond
  have hside : ∀ other : Fin 6, other ≠ 0 → other ≠ 1 →
      atomPairing D 0 other = 0 ∨ atomPairing D 0 other < 0 := by
    intro other hfirst hsecond
    rcases hpattern other hfirst hsecond with ⟨hneg, _⟩ | ⟨hvanish, _⟩
    · exact Or.inr hneg
    · exact Or.inl hvanish
  have hzeroSide : ∀ other : Fin 6, other ≠ 0 → other ≠ 1 → atomPairing D 0 other = 0 →
      atomPairing D 1 other < 0 := by
    intro other hfirst hsecond hvanish
    rcases hpattern other hfirst hsecond with ⟨hneg, _⟩ | ⟨_, hneg⟩
    · exact absurd hvanish hneg.ne
    · exact hneg
  have hnegSide : ∀ other : Fin 6, other ≠ 0 → other ≠ 1 → atomPairing D 0 other < 0 →
      atomPairing D 1 other = 0 := by
    intro other hfirst hsecond hneg
    rcases hpattern other hfirst hsecond with ⟨_, hvanish⟩ | ⟨hvanish, _⟩
    · exact hvanish
    · exact absurd hvanish hneg.ne
  have hpair : ∀ first second : Fin 6, first ≠ 0 → second ≠ 0 → first ≠ second →
      tripleParity D 0 first second = -1 :=
    fun first second hfirst hsecond hne => hall 0 first second (Ne.symm hfirst)
      (Ne.symm hsecond) hne
  by_cases hatomZero : D.atom 0 = 0
  · have hvanish : ∀ other : Fin 6, atomPairing D 0 other = 0 := by
      intro other
      rw [atomPairing, hatomZero, zero_dotProduct]
    have hobtuse : ∀ first second : Fin 6, first ≠ 0 → second ≠ 0 → first ≠ second →
        atomPairing D first second < 0 :=
      fun first second hfirst hsecond hne =>
        atomPairing_neg_of_incoherent_of_nonneg_of_nonneg D (hpair first second hfirst hsecond hne)
          (hvanish first).ge (hvanish second).ge
    exact five_obtuse_false (w := D.atom 1) (a := D.atom 2) (b := D.atom 3) (c := D.atom 4)
      (d := D.atom 5)
      (hzeroSide 2 (by decide) (by decide) (hvanish 2))
      (hzeroSide 3 (by decide) (by decide) (hvanish 3))
      (hzeroSide 4 (by decide) (by decide) (hvanish 4))
      (hzeroSide 5 (by decide) (by decide) (hvanish 5))
      (hobtuse 2 3 (by decide) (by decide) (by decide))
      (hobtuse 2 4 (by decide) (by decide) (by decide))
      (hobtuse 2 5 (by decide) (by decide) (by decide))
      (hobtuse 3 4 (by decide) (by decide) (by decide))
      (hobtuse 3 5 (by decide) (by decide) (by decide))
      (hobtuse 4 5 (by decide) (by decide) (by decide))
  by_cases hatomOne : D.atom 1 = 0
  · have hvanish : ∀ other : Fin 6, atomPairing D 1 other = 0 := by
      intro other
      rw [atomPairing, hatomOne, zero_dotProduct]
    have hneg : ∀ other : Fin 6, other ≠ 0 → other ≠ 1 → atomPairing D 0 other < 0 := by
      intro other hfirst hsecond
      rcases hside other hfirst hsecond with hvanishes | hnegative
      · exact absurd (hzeroSide other hfirst hsecond hvanishes) (hvanish other).not_lt
      · exact hnegative
    have hobtuse : ∀ first second : Fin 6, first ≠ 0 → first ≠ 1 → second ≠ 0 → second ≠ 1 →
        first ≠ second → atomPairing D first second < 0 :=
      fun first second hf0 hf1 hs0 hs1 hne =>
        atomPairing_neg_of_incoherent_of_neg_of_neg D (hpair first second hf0 hs0 hne)
          (hneg first hf0 hf1) (hneg second hs0 hs1)
    exact five_obtuse_false (w := D.atom 0) (a := D.atom 2) (b := D.atom 3) (c := D.atom 4)
      (d := D.atom 5)
      (hneg 2 (by decide) (by decide)) (hneg 3 (by decide) (by decide))
      (hneg 4 (by decide) (by decide)) (hneg 5 (by decide) (by decide))
      (hobtuse 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hobtuse 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hobtuse 2 5 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hobtuse 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hobtuse 3 5 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hobtuse 4 5 (by decide) (by decide) (by decide) (by decide) (by decide))
  have hc : 0 < D.atom 0 ⬝ᵥ D.atom 0 := dotProduct_self_pos hatomZero
  have hd : 0 < D.atom 1 ⬝ᵥ D.atom 1 := dotProduct_self_pos hatomOne
  have hcd : D.atom 0 ⬝ᵥ D.atom 1 = 0 := hzero
  have hdc : D.atom 1 ⬝ᵥ D.atom 0 = 0 := by rw [dotProduct_comm]; exact hzero
  -- Three atoms on the side of `0`.
  have hP : ∀ x y z : Fin 6,
      (x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ z ≠ 0 ∧ z ≠ 1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) →
      atomPairing D 0 x = 0 → atomPairing D 0 y = 0 → atomPairing D 0 z = 0 → False := by
    rintro x y z ⟨hx0, hx1, hy0, hy1, hz0, hz1, hxy, hxz, hyz⟩ hx hy hz
    exact three_obtuse_orth_false hc hcd hx hy hz (hzeroSide x hx0 hx1 hx)
      (hzeroSide y hy0 hy1 hy) (hzeroSide z hz0 hz1 hz)
      (atomPairing_neg_of_incoherent_of_nonneg_of_nonneg D (hpair x y hx0 hy0 hxy) hx.ge hy.ge)
      (atomPairing_neg_of_incoherent_of_nonneg_of_nonneg D (hpair x z hx0 hz0 hxz) hx.ge hz.ge)
      (atomPairing_neg_of_incoherent_of_nonneg_of_nonneg D (hpair y z hy0 hz0 hyz) hy.ge hz.ge)
  -- Three atoms on the side of `1`.
  have hP' : ∀ x y z : Fin 6,
      (x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ z ≠ 0 ∧ z ≠ 1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) →
      atomPairing D 0 x < 0 → atomPairing D 0 y < 0 → atomPairing D 0 z < 0 → False := by
    rintro x y z ⟨hx0, hx1, hy0, hy1, hz0, hz1, hxy, hxz, hyz⟩ hx hy hz
    exact three_obtuse_orth_false hd hdc (hnegSide x hx0 hx1 hx) (hnegSide y hy0 hy1 hy)
      (hnegSide z hz0 hz1 hz) hx hy hz
      (atomPairing_neg_of_incoherent_of_neg_of_neg D (hpair x y hx0 hy0 hxy) hx hy)
      (atomPairing_neg_of_incoherent_of_neg_of_neg D (hpair x z hx0 hz0 hxz) hx hz)
      (atomPairing_neg_of_incoherent_of_neg_of_neg D (hpair y z hy0 hz0 hyz) hy hz)
  -- Two atoms on each side.
  have hQ : ∀ x y z w : Fin 6,
      (x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ z ≠ 0 ∧ z ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1
        ∧ x ≠ y ∧ z ≠ w ∧ x ≠ z ∧ x ≠ w) →
      atomPairing D 0 x = 0 → atomPairing D 0 y = 0 →
      atomPairing D 0 z < 0 → atomPairing D 0 w < 0 → False := by
    rintro x y z w ⟨hx0, hx1, hy0, hy1, hz0, hz1, hw0, hw1, hxy, hzw, hxz, hxw⟩ hx hy hz hw
    exact two_two_cross_false hc hd hcd hx hy (hnegSide z hz0 hz1 hz) (hnegSide w hw0 hw1 hw)
      (hzeroSide x hx0 hx1 hx) (hzeroSide y hy0 hy1 hy) hz hw
      (atomPairing_neg_of_incoherent_of_nonneg_of_nonneg D (hpair x y hx0 hy0 hxy) hx.ge hy.ge)
      (atomPairing_neg_of_incoherent_of_neg_of_neg D (hpair z w hz0 hw0 hzw) hz hw)
      (atomPairing_nonneg_of_incoherent_of_nonneg_of_neg D (hpair x z hx0 hz0 hxz) hx.ge hz)
      (atomPairing_nonneg_of_incoherent_of_nonneg_of_neg D (hpair x w hx0 hw0 hxw) hx.ge hw)
  rcases hside 2 (by decide) (by decide) with h2 | h2 <;>
    rcases hside 3 (by decide) (by decide) with h3 | h3 <;>
    rcases hside 4 (by decide) (by decide) with h4 | h4 <;>
    rcases hside 5 (by decide) (by decide) with h5 | h5
  all_goals first
    | exact hP 2 3 4 (by decide) h2 h3 h4
    | exact hP 2 3 5 (by decide) h2 h3 h5
    | exact hP 2 4 5 (by decide) h2 h4 h5
    | exact hP 3 4 5 (by decide) h3 h4 h5
    | exact hP' 2 3 4 (by decide) h2 h3 h4
    | exact hP' 2 3 5 (by decide) h2 h3 h5
    | exact hP' 2 4 5 (by decide) h2 h4 h5
    | exact hP' 3 4 5 (by decide) h3 h4 h5
    | exact hQ 2 3 4 5 (by decide) h2 h3 h4 h5
    | exact hQ 2 4 3 5 (by decide) h2 h4 h3 h5
    | exact hQ 2 5 3 4 (by decide) h2 h5 h3 h4
    | exact hQ 3 4 2 5 (by decide) h3 h4 h2 h5
    | exact hQ 3 5 2 4 (by decide) h3 h5 h2 h4
    | exact hQ 4 5 2 3 (by decide) h4 h5 h2 h3

/-- **NO `(6,3)` DESIGN IS TOTALLY INCOHERENT.**  With all pairings nonzero this is the
first lever at base `0`.  With a zero pairing, a relabelling moves it to `{0, 1}`. -/
theorem not_allIncoherent (D : WeightedDesign 6 3) : ¬ AllIncoherent D := by
  intro hall
  by_cases hnonzero : ∀ first second : Fin 6, first ≠ second →
      atomPairing D first second ≠ 0
  · have hcap := card_le_three_of_forall_incoherent_through_base D 0
      ({1, 2, 3, 4, 5} : Finset (Fin 6)) (by decide)
      (fun index hmem => hnonzero 0 index (by rintro rfl; simp at hmem))
      (fun first _ second _ hne => hnonzero first second hne)
      (fun first hfirst second hsecond hne => hall 0 first second
        (by rintro rfl; simp at hfirst) (by rintro rfl; simp at hsecond) hne)
    have hcard : ({1, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 := by decide
    omega
  · push Not at hnonzero
    obtain ⟨edgeFirst, edgeSecond, hne, hzero⟩ := hnonzero
    exact not_allIncoherent_of_atomPairing_zero_one_eq_zero
      (relabelDesign D (pairPerm edgeFirst edgeSecond))
      ((atomPairing_relabelDesign_pairPerm hne).trans hzero)
      (allIncoherent_relabelDesign D (pairPerm edgeFirst edgeSecond) hall)

/-- **CLASS `1023` IS UNREALISABLE, UNCONDITIONALLY.**  The one word of the sixteen at
which the unconditional form of target two is true. -/
theorem sectorWordUnrealisable_1023 : SectorWordUnrealisable 1023 :=
  fun D hword => not_allIncoherent D (allIncoherent_of_linkWordOf_eq_1023 D hword)

/-! ## 8. The sixteen classes, decided -/

/-- Realisability is a class property: every relabelling of a realised word is realised,
because `Gtz.linkWordOf_relabelDesign` carries the design along. -/
theorem not_sectorWordUnrealisable_relabelLinkWord {word : Nat}
    (hword : ¬ SectorWordUnrealisable word) (relabel : Equiv.Perm (Fin 6)) :
    ¬ SectorWordUnrealisable (relabelLinkWord relabel word) := by
  intro hall
  apply hword
  intro D hD
  exact hall (relabelDesign D relabel) (by rw [linkWordOf_relabelDesign, hD])

/-- **THE UNCONDITIONAL TARGET TWO, DECIDED AT ALL SIXTEEN CLASSES.**  Of the sixteen
class representatives, exactly `1023` is unrealisable.  The eight surviving classes are the
tree's witnesses, the word `0` is the tree's `Gtz.axisPairDesign`, and the six other killed
words are the designs of section 4. -/
theorem sectorWordUnrealisable_iff_of_representative :
    ∀ representative ∈ ({0, 1, 3, 19, 20, 21, 23, 54, 55, 58, 183, 184, 185, 207, 220, 1023} :
        Finset Nat),
      SectorWordUnrealisable representative ↔ representative = 1023 := by
  intro representative hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  · exact iff_of_false not_sectorWordUnrealisable_zero (by norm_num)
  · exact iff_of_false not_sectorWordUnrealisable_1 (by norm_num)
  · exact iff_of_false not_sectorWordUnrealisable_3 (by norm_num)
  · exact iff_of_false (fun hall => hall sectorTriangleDesign sectorTriangleDesign_linkWordOf)
      (by norm_num)
  · exact iff_of_false (fun hall => hall sectorTwoKTwoDesign sectorTwoKTwoDesign_linkWordOf)
      (by norm_num)
  · exact iff_of_false (fun hall => hall sectorPathFourDesign sectorPathFourDesign_linkWordOf)
      (by norm_num)
  · exact iff_of_false (fun hall => hall sectorPawDesign sectorPawDesign_linkWordOf)
      (by norm_num)
  · exact iff_of_false not_sectorWordUnrealisable_54 (by norm_num)
  · exact iff_of_false (fun hall => hall sectorDiamondDesign sectorDiamondDesign_linkWordOf)
      (by norm_num)
  · exact iff_of_false (fun hall => hall sectorPathFiveDesign sectorPathFiveDesign_linkWordOf)
      (by norm_num)
  · exact iff_of_false not_sectorWordUnrealisable_183 (by norm_num)
  · exact iff_of_false not_sectorWordUnrealisable_184 (by norm_num)
  · exact iff_of_false (fun hall => hall sectorTadpoleDesign sectorTadpoleDesign_linkWordOf)
      (by norm_num)
  · exact iff_of_false not_sectorWordUnrealisable_207 (by norm_num)
  · exact iff_of_false
      (fun hall => hall sectorIcosahedralDesign sectorIcosahedralDesign_linkWordOf)
      (by norm_num)
  · exact iff_of_true sectorWordUnrealisable_1023 rfl

end Gtz
