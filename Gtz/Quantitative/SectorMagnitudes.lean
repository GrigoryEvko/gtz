import Gtz.Quantitative.SectorClassWitnesses
import Gtz.Quantitative.CocycleRigidity
import Gtz.Wave.FourBlockOrientation
import Gtz.Wave.CorankStratumCollapse
import Gtz.Wave.FourSetPsdLayer
import Gtz.Wave.ElliptopeGapBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The sector and the magnitudes

The sign layer of a `(6,3)` design is a two-graph, a natural number below `1024`.
`Gtz.card_residualSectors` says that `842` of the `1024` survive every proved
lever, and `Gtz.sectorClassWitness` realises all eight surviving isomorphism
classes.  The layer is exhausted AS A SIGN LAYER.  This module asks the next
question: what does the sector force the MAGNITUDES to do?  It lands the four
places where the answer is unconditional.  It records, with signatures, the two
places where the answer is now known to be NO.

## The decode is a cocycle, as a function of the bare word

`Gtz.sectorIncoherent_linkWordOf` proves that the decode agrees with
`Gtz.tripleParity` at every triple OF A DESIGN.  Nothing said what the decode is
as a function of a `Nat`.  `Gtz.sectorIncoherent_eq_xor_through_base` says it.
The exclusive-or of the three triples through ANY base is the triple, at every
word and every four atoms, with no hypothesis.  Every link bit through the base
occurs two times and cancels.  From it, `Gtz.sectorIncoherent_relabelLinkWord`
says that the relabelling action reads through the decode, and
`Gtz.relabelLinkWord_mul` says that the action is a RIGHT action:
`relabelLinkWord q (relabelLinkWord p w) = relabelLinkWord (p * q) w`, because
`Gtz.relabelDesign` sets `atom i = D.atom (relabel i)`.  With those,
`Gtz.sectorSurvives_relabelLinkWord` makes survival a property of the
ISOMORPHISM CLASS, which the sector files state only in prose.

## The sector picks the obtuse gauge

`Gtz.exists_pos_dependency_of_isPairwiseObtuse_fin_four` needs four pairwise
obtuse vectors.  `Gtz.isPairwiseObtuse_baseSwitchedDesign_of_incoherent` makes
them from the SIGN DATA alone.  In the gauge of a base atom, the three triples
through that base are incoherent, and that makes the four atoms pairwise obtuse.
The fourth triple is free, because it is the product of the three.  So
`Gtz.exists_pos_dependency_of_incoherent_fourSet` turns a sector condition into a
strictly positive vanishing combination of four atoms, with no new geometry.

## The sector fixes the four-cycle sign

`Gtz.gramFour_read_vanishes` is the four-set relation.  Its sign-carrying terms
are four triangle products and three four-cycle products.
`Gtz.atomPairingProduct_mul_atomPairingProduct_eq_sq_mul_atomFourCycle` is one
`ring` call.  It says that each four-cycle is a triangle product times a triangle
product divided by one squared pairing.  So the SECTOR determines every sign of
the four-set relation.  The relation rebuilt from four leverages, six pairing
moduli and four triangle parities is an identity at every four-set of every real
design.  It fails over the complex numbers, where the parities are not a
two-graph.

## The centrepiece: one polynomial inequality at an incoherent triple

At an ALL-HEAVY design a triple whose oriented product is nonpositive dominates
IF AND ONLY IF `Gtz.tripleGapDet` is nonnegative.  The three pair minors are a
CONSEQUENCE, and not a hypothesis.  The reason is one line: a negative pair minor
times the third surplus already exceeds the whole determinant when the triangle
product does not help.  `Gtz.dominates_iff_tripleGapDet_nonneg_of_sectorIncoherent`
is the sector form, and it carries no nonvanishing hypothesis, because
`Gtz.tripleParity_mul_abs_atomPairingProduct` is unconditional.

THE SIGN HYPOTHESIS IS LOAD-BEARING.  The sign-blind statement is false.
`Gtz.not_forall_pairMinorForm_pos_of_tripleDetForm_pos` refutes it at
`p = q = r = 8` and `u = v = w = 11`, whose triangle product is `1331`, so that
witness is COHERENT.  Of a random sample of the six entries with positive surpluses,
a nonnegative determinant and a POSITIVE triangle product, the gap fails to be positive
semidefinite at 64 percent of the points.  At the coherent triples of random all-heavy
designs with a nonnegative gap determinant the rate is 12.66 percent, over 441116
triples of 142611 designs (audit of 2026-09-12).  The rate depends on the sampling
distribution and the qualitative claim does not.

## The vanishing branch, and what target two really leaves

`Gtz.linkWordOf_mem_residualSectors` proves emptiness for all `182` killed words,
under the hypothesis that all fifteen pairings are nonzero.  That hypothesis is
LOAD-BEARING, and `Gtz.not_forall_linkWordOf_mem_residualSectors` proves it.
`Gtz.axisPairDesign` is an exact rational `(6,3)` design on three coordinate axes.
Twelve of its fifteen pairings vanish, every edge sign is `+1`, and its link word
is `0`, the representative of a KILLED class.  So the unconditional statement
"no design has this link word" is FALSE at `0`.  `Gtz.SectorWordUnrealisable`
states the question, and `Gtz.not_sectorWordUnrealisable_zero` answers it in the
negative at the one word this module settles.

## Where each statement is tight, and where it fails

* `Gtz.dominates_iff_tripleGapDet_nonneg_of_sectorIncoherent` is an equivalence,
  so it is tight everywhere.  It supplies NO dominator at the icosahedron, whose
  link word is `220` by `Gtz.linkWordOf_icosaDesign`, because every dominating
  triple of `Gtz.icosaDesign` is COHERENT by
  `Gtz.icosaDesign_dominates_iff_tripleParity`.  There it says only that the ten
  incoherent triples have a negative gap determinant.  It supplies every dominator
  at the tetrahedral four-set, where every dominator is incoherent.
* `Gtz.isPairwiseObtuse_baseSwitchedDesign_of_incoherent` is sharp.  The four
  tetrahedron directions attain it, by `Gtz.isPairwiseObtuse_tetraAtom`.  It is
  FALSE over the complex numbers, where
  `Gtz.card_le_two_mul_add_one_of_isPairwiseObtuseComplex` caps at seven and the
  cap is vacuous at six atoms.
* `Gtz.sectorSurvives_relabelLinkWord` is exact.  Survival is constant on each of
  the sixteen orbits of the `1024` words.
* The four-cycle law is an identity, so it holds in either field.  The REBUILD of
  the four-set relation from moduli and parities is the real-only part.
* `Gtz.hasNoIncoherentQuadruple_iff_no_monochromaticFive` and its sibling collapse
  the sixty conjuncts of the first two levers into twelve conditions: six
  five-subsets on two signs.

## The reading of the third lever

`Gtz.hasNoSaturatedMatching` tests, for each of the fifteen perfect matchings,
whether the TWELVE triples of the matching all carry one parity.  It is a
MONOCHROMATIC condition across the whole matching.  It is NOT the condition
"each of the three edges is fully signed".
`Gtz.exists_survivingLink_with_mixedSaturatedMatching` proves the difference in
the kernel.  Link word `20` survives every lever, and it carries the perfect
matching `{0,5}`, `{1,4}`, `{2,3}` whose three edges are fully COHERENT, fully
INCOHERENT and fully INCOHERENT.

## What this module does NOT claim

IT DOES NOT LAND A PER-CLASS DOMINATOR FAMILY.  The campaign candidate, that
every design has a dominating triple which contains no fully coherent pair, is
FALSE.  Two independent exact rational counterexamples exist, both in the class of
link word `21`.  The per-class minimal families are refuted at the classes of
`20`, `21`, `23` and `185`, and the classes of `58` and `220` admit no proper
family named by the sign data.  What survives every attack is the classes of `19`
and `55`.  `Gtz.SectorIncoherentDominatorOnClass` states that case as an OPEN
`Prop`, and `Gtz.dominates_iff_tripleGapDet_nonneg_of_sectorIncoherent` reduces it
to one polynomial inequality for each triple.

IT DOES NOT PROVE ANY CLASS EMPTY UNCONDITIONALLY.  The strictness of
`Gtz.IsPairwiseObtuse` is the reason.  The non-strict obtuse cap in `R^3` is six.
-/

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. The sector decode is a cocycle

The tree reads the decode only through a design.  These eight statements describe
it as a function of a bare natural number, with no design and no hypothesis
beyond `link < 1024` where a junk bit is involved. -/

/-- The ten-bit index of a pair does not read the order of the pair. -/
theorem linkIndexOfPair_comm (atomFirst atomSecond : Fin 6) :
    linkIndexOfPair atomFirst atomSecond = linkIndexOfPair atomSecond atomFirst := by
  fin_cases atomFirst <;> fin_cases atomSecond <;> rfl

/-- A link bit does not read the order of its pair. -/
theorem linkBitOf_comm (link : Nat) (atomFirst atomSecond : Fin 6) :
    linkBitOf link atomFirst atomSecond = linkBitOf link atomSecond atomFirst := by
  rw [linkBitOf, linkBitOf, linkIndexOfPair_comm]

/-- A repeated pair reads the junk index, whose bit is zero below `1024`. -/
theorem linkBitOf_self {link : Nat} (hlt : link < 1024) (atomIndex : Fin 6) :
    linkBitOf link atomIndex atomIndex = false := by
  have hindex : linkIndexOfPair atomIndex atomIndex = 10 := by fin_cases atomIndex <;> rfl
  rw [linkBitOf, hindex]
  exact Nat.testBit_lt_two_pow (by norm_num; omega)

/-- A pair that meets the base atom reads the junk index. -/
theorem linkBitOf_base_zero {link : Nat} (hlt : link < 1024) (atomIndex : Fin 6) :
    linkBitOf link 0 atomIndex = false := by
  have hindex : linkIndexOfPair 0 atomIndex = 10 := by fin_cases atomIndex <;> rfl
  rw [linkBitOf, hindex]
  exact Nat.testBit_lt_two_pow (by norm_num; omega)

/-- **THE LINK COCYCLE.**  The exclusive-or of the three triples through any base
is the triple itself, at every word and every four atoms.  Each link bit through
the base occurs two times in the exclusive-or and cancels.  This is the
pure-combinatorial mirror of `Gtz.tripleParity_eq_product_through_base`.  The tree
proves the same law only through a design, in
`Gtz.sectorIncoherent_linkWordOf`. -/
theorem sectorIncoherent_eq_xor_through_base (link : Nat)
    (base first second third : Fin 6) :
    xor (xor (sectorIncoherent link base first second)
             (sectorIncoherent link base first third))
        (sectorIncoherent link base second third)
      = sectorIncoherent link first second third := by
  simp only [sectorIncoherent]
  cases linkBitOf link base first <;> cases linkBitOf link base second <;>
    cases linkBitOf link base third <;> cases linkBitOf link first second <;>
    cases linkBitOf link first third <;> cases linkBitOf link second third <;> rfl

/-- A triple that repeats an atom is coherent. -/
theorem sectorIncoherent_degenerate {link : Nat} (hlt : link < 1024)
    {first second third : Fin 6}
    (hdegenerate : first = second ∨ first = third ∨ second = third) :
    sectorIncoherent link first second third = false := by
  rcases hdegenerate with rfl | rfl | rfl
  · rw [sectorIncoherent, linkBitOf_self hlt]
    cases linkBitOf link first third <;> rfl
  · rw [sectorIncoherent, linkBitOf_self hlt, linkBitOf_comm link second first]
    cases linkBitOf link first second <;> rfl
  · rw [sectorIncoherent, linkBitOf_self hlt]
    cases linkBitOf link first second <;> rfl

/-- The decode does not read the order of its first two atoms. -/
theorem sectorIncoherent_comm_left (link : Nat) (first second third : Fin 6) :
    sectorIncoherent link first second third
      = sectorIncoherent link second first third := by
  simp only [sectorIncoherent, linkBitOf_comm link second first]
  cases linkBitOf link first second <;> cases linkBitOf link first third <;>
    cases linkBitOf link second third <;> rfl

/-- The decode does not read the order of its last two atoms. -/
theorem sectorIncoherent_comm_right (link : Nat) (first second third : Fin 6) :
    sectorIncoherent link first second third
      = sectorIncoherent link first third second := by
  simp only [sectorIncoherent, linkBitOf_comm link third second]
  cases linkBitOf link first second <;> cases linkBitOf link first third <;>
    cases linkBitOf link second third <;> rfl

/-! ## 2. The relabelling action reads through the decode

`Gtz.relabelLinkWord` is the shipped action of a permutation on a link word, and
`Gtz.linkWordOf_relabelDesign` says that it agrees with the action on designs.
The tree has no word-level reading of the decode under that action.  These six
statements supply one. -/

/-- The action lands below `1024`. -/
theorem relabelLinkWord_lt (relabel : Equiv.Perm (Fin 6)) (link : Nat) :
    relabelLinkWord relabel link < 1024 := packTenBits_lt _ _ _ _ _ _ _ _ _ _

/-- A link bit of the relabelled word is a decoded triple of the original word.
This is the mirror of `Gtz.linkBitOf_linkWordOf`. -/
theorem linkBitOf_relabelLinkWord {link : Nat} (hlt : link < 1024)
    (relabel : Equiv.Perm (Fin 6)) (atomFirst atomSecond : Fin 6) :
    linkBitOf (relabelLinkWord relabel link) atomFirst atomSecond
      = sectorIncoherent link (relabel 0) (relabel atomFirst) (relabel atomSecond) := by
  have hdeg : ∀ first second : Fin 6, first = second ∨ first = 0 ∨ second = 0 →
      sectorIncoherent link (relabel 0) (relabel first) (relabel second) = false := by
    intro first second hcase
    refine sectorIncoherent_degenerate hlt ?_
    rcases hcase with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hswap : ∀ first second : Fin 6,
      sectorIncoherent link (relabel 0) (relabel first) (relabel second)
        = sectorIncoherent link (relabel 0) (relabel second) (relabel first) := by
    intro first second
    exact sectorIncoherent_comm_right link (relabel 0) (relabel first) (relabel second)
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    simp only [linkBitOf, linkIndexOfPair, linkIndexOfValues, relabelLinkWord,
      testBit_packTenBits_zero, testBit_packTenBits_one, testBit_packTenBits_two,
      testBit_packTenBits_three, testBit_packTenBits_four, testBit_packTenBits_five,
      testBit_packTenBits_six, testBit_packTenBits_seven, testBit_packTenBits_eight,
      testBit_packTenBits_nine, testBit_packTenBits_ten] <;>
    first
      | rfl
      | exact (hdeg _ _ (by decide)).symm
      | (rw [hswap]; rfl)

/-- **THE ACTION READS THROUGH THE DECODE.**  The decode of a relabelled word at a
triple is the decode of the word at the relabelled triple.  The tree has this only
at the level of designs, in `Gtz.sectorIncoherent_linkWordOf_relabelDesign`. -/
theorem sectorIncoherent_relabelLinkWord {link : Nat} (hlt : link < 1024)
    (relabel : Equiv.Perm (Fin 6)) (first second third : Fin 6) :
    sectorIncoherent (relabelLinkWord relabel link) first second third
      = sectorIncoherent link (relabel first) (relabel second) (relabel third) := by
  rw [sectorIncoherent, linkBitOf_relabelLinkWord hlt,
    linkBitOf_relabelLinkWord hlt, linkBitOf_relabelLinkWord hlt]
  exact sectorIncoherent_eq_xor_through_base link (relabel 0) (relabel first)
    (relabel second) (relabel third)

/-- The identity permutation fixes every word below `1024`. -/
theorem relabelLinkWord_one : ∀ link < 1024, relabelLinkWord 1 link = link := by
  decide +kernel

/-- **THE COMPOSITION LAW.  THE ACTION IS A RIGHT ACTION.**  The order is
load-bearing, because `Gtz.relabelDesign` sets `atom i = D.atom (relabel i)` and
that map is an anti-homomorphism.  The left-hand reading is false. -/
theorem relabelLinkWord_mul (relabelFirst relabelSecond : Equiv.Perm (Fin 6))
    {link : Nat} (hlt : link < 1024) :
    relabelLinkWord relabelSecond (relabelLinkWord relabelFirst link)
      = relabelLinkWord (relabelFirst * relabelSecond) link := by
  conv_lhs => rw [relabelLinkWord]
  conv_rhs => rw [relabelLinkWord]
  simp only [sectorIncoherent_relabelLinkWord hlt, Equiv.Perm.mul_apply]

/-- The inverse permutation undoes the action. -/
theorem relabelLinkWord_inv_relabelLinkWord (relabel : Equiv.Perm (Fin 6))
    {link : Nat} (hlt : link < 1024) :
    relabelLinkWord relabel⁻¹ (relabelLinkWord relabel link) = link := by
  rw [relabelLinkWord_mul relabel relabel⁻¹ hlt, mul_inv_cancel]
  exact relabelLinkWord_one link hlt

/-! ## 3. Survival is a property of the isomorphism class

`Gtz.card_residualSectors` counts `842` WORDS.  The sector files say in prose that
the residue is a union of eight isomorphism classes, and they prove it nowhere.
These six statements prove it. -/

/-- The permutations that carry survival to survival.  It is a subgroup, so two
generators settle it. -/
def sectorSurvivalStabilizer : Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {relabel | ∀ link < 1024,
    sectorSurvives (relabelLinkWord relabel link) = sectorSurvives link}
  one_mem' := by intro link hlt; rw [relabelLinkWord_one link hlt]
  mul_mem' := by
    intro relabelFirst relabelSecond hfirst hsecond link hlt
    rw [← relabelLinkWord_mul relabelFirst relabelSecond hlt,
      hsecond _ (relabelLinkWord_lt relabelFirst link), hfirst link hlt]
  inv_mem' := by
    intro relabel hmem link hlt
    have hback := hmem (relabelLinkWord relabel⁻¹ link)
      (relabelLinkWord_lt relabel⁻¹ link)
    rw [relabelLinkWord_mul relabel⁻¹ relabel hlt, inv_mul_cancel,
      relabelLinkWord_one link hlt] at hback
    exact hback.symm

/-- The sweep of the first generator over all `1024` words. -/
theorem sectorSurvives_relabelLinkWord_swap :
    ∀ link < 1024,
      sectorSurvives (relabelLinkWord (Equiv.swap (0 : Fin 6) 1) link)
        = sectorSurvives link := by
  decide +kernel

/-- The transposition of the first two atoms is in the stabilizer. -/
theorem swap_zero_one_mem_sectorSurvivalStabilizer :
    Equiv.swap (0 : Fin 6) 1 ∈ sectorSurvivalStabilizer := by
  intro link hlt
  exact sectorSurvives_relabelLinkWord_swap link hlt

/-- The sweep of the second generator over all `1024` words. -/
theorem sectorSurvives_relabelLinkWord_finRotate :
    ∀ link < 1024,
      sectorSurvives (relabelLinkWord (finRotate 6) link) = sectorSurvives link := by
  decide +kernel

/-- The six-cycle is in the stabilizer. -/
theorem finRotate_mem_sectorSurvivalStabilizer :
    finRotate 6 ∈ sectorSurvivalStabilizer := by
  intro link hlt
  exact sectorSurvives_relabelLinkWord_finRotate link hlt

/-- A cycle of full support and one adjacent transposition generate the symmetric
group, so the stabilizer is everything. -/
theorem sectorSurvivalStabilizer_eq_top : sectorSurvivalStabilizer = ⊤ := by
  have hclosure := Equiv.Perm.closure_cycle_adjacent_swap
    (σ := finRotate 6) (isCycle_finRotate_of_le (by norm_num))
    (support_finRotate_of_le (by norm_num)) (0 : Fin 6)
  have hpoint : (finRotate 6) (0 : Fin 6) = 1 := by decide
  rw [hpoint] at hclosure
  rw [eq_top_iff, ← hclosure, Subgroup.closure_le]
  rintro relabel (rfl | rfl)
  · exact finRotate_mem_sectorSurvivalStabilizer
  · exact swap_zero_one_mem_sectorSurvivalStabilizer

/-- **SURVIVAL IS A CLASS PROPERTY.**  Every relabelling carries a surviving word
to a surviving word.  So `Gtz.card_residualSectors` counts eight whole
isomorphism classes. -/
theorem sectorSurvives_relabelLinkWord (relabel : Equiv.Perm (Fin 6))
    {link : Nat} (hlt : link < 1024) :
    sectorSurvives (relabelLinkWord relabel link) = sectorSurvives link := by
  have hmem : relabel ∈ sectorSurvivalStabilizer := by
    rw [sectorSurvivalStabilizer_eq_top]; trivial
  exact hmem link hlt

/-- The residue is closed under relabelling, in both directions. -/
theorem relabelLinkWord_mem_residualSectors_iff (relabel : Equiv.Perm (Fin 6))
    {link : Nat} (hlt : link < 1024) :
    relabelLinkWord relabel link ∈ residualSectors ↔ link ∈ residualSectors := by
  rw [mem_residualSectors_iff, mem_residualSectors_iff,
    sectorSurvives_relabelLinkWord relabel hlt]
  exact ⟨fun hmem => ⟨hlt, hmem.2⟩,
    fun hmem => ⟨relabelLinkWord_lt relabel link, hmem.2⟩⟩

/-! ## 4. The sector picks the obtuse gauge

`Gtz.exists_pos_dependency_of_isPairwiseObtuse_fin_four` is shipped, and it needs
four pairwise obtuse vectors.  The tree builds that gauge inside the proof of
`Gtz.card_le_three_of_forall_incoherent_through_base`, and it never names the
obtuse family.  These three statements name it and feed the shipped lemma. -/

/-- **THE CIRCUIT READING.**  In the gauge of a base atom, three incoherent
triples through that base make the four atoms pairwise obtuse.  The fourth
triangle is free, because `Gtz.tripleParity_eq_product_through_base` makes it the
product of the three, and the product of three copies of `-1` is `-1`.

The three non-base atoms need NO distinctness hypothesis.  A parity of `-1`
already forces the two atoms distinct, because `Gtz.tripleParity D base x x` is
`1`. -/
theorem isPairwiseObtuse_baseSwitchedDesign_of_incoherent (D : WeightedDesign m 3)
    {base first second third : Fin m}
    (hbaseFirst : base ≠ first) (hbaseSecond : base ≠ second)
    (hbaseThird : base ≠ third)
    (hedgeFirst : atomPairing D base first ≠ 0)
    (hedgeSecond : atomPairing D base second ≠ 0)
    (hedgeThird : atomPairing D base third ≠ 0)
    (hinnerFirst : atomPairing D first second ≠ 0)
    (hinnerSecond : atomPairing D first third ≠ 0)
    (hinnerThird : atomPairing D second third ≠ 0)
    (hparityFirst : tripleParity D base first second = -1)
    (hparitySecond : tripleParity D base first third = -1)
    (hparityThird : tripleParity D base second third = -1) :
    IsPairwiseObtuse (fun index : Fin 4 =>
      (baseSwitchedDesign D base).atom (![base, first, second, third] index)) := by
  have hbaseEdge : ∀ other : Fin m, other ≠ base → atomPairing D base other ≠ 0 →
      atomPairing (baseSwitchedDesign D base) base other < 0 := by
    intro other hne hnonzero
    exact (edgeSign_eq_neg_one_iff (baseSwitchedDesign D base) base other).mp
      (edgeSign_baseSwitchedDesign_base D base hne hnonzero)
  have hinner : ∀ leftAtom rightAtom : Fin m, leftAtom ≠ base → rightAtom ≠ base →
      atomPairing D leftAtom rightAtom ≠ 0 →
      tripleParity D base leftAtom rightAtom = -1 →
      atomPairing (baseSwitchedDesign D base) leftAtom rightAtom < 0 := by
    intro leftAtom rightAtom hleft hright hnonzero hparity
    refine (edgeSign_eq_neg_one_iff (baseSwitchedDesign D base) leftAtom rightAtom).mp ?_
    rw [edgeSign_baseSwitchedDesign D base hleft hright hnonzero]; exact hparity
  intro indexLeft indexRight hne
  fin_cases indexLeft <;> fin_cases indexRight <;> simp_all [atomPairing] <;>
  first
    | exact hbaseEdge _ (Ne.symm hbaseFirst) hedgeFirst
    | exact hbaseEdge _ (Ne.symm hbaseSecond) hedgeSecond
    | exact hbaseEdge _ (Ne.symm hbaseThird) hedgeThird
    | (rw [dotProduct_comm]; exact hbaseEdge _ (Ne.symm hbaseFirst) hedgeFirst)
    | (rw [dotProduct_comm]; exact hbaseEdge _ (Ne.symm hbaseSecond) hedgeSecond)
    | (rw [dotProduct_comm]; exact hbaseEdge _ (Ne.symm hbaseThird) hedgeThird)
    | exact hinner _ _ (Ne.symm hbaseFirst) (Ne.symm hbaseSecond) hinnerFirst hparityFirst
    | exact hinner _ _ (Ne.symm hbaseFirst) (Ne.symm hbaseThird) hinnerSecond hparitySecond
    | exact hinner _ _ (Ne.symm hbaseSecond) (Ne.symm hbaseThird) hinnerThird hparityThird
    | (rw [dotProduct_comm];
        exact hinner _ _ (Ne.symm hbaseFirst) (Ne.symm hbaseSecond) hinnerFirst hparityFirst)
    | (rw [dotProduct_comm];
        exact hinner _ _ (Ne.symm hbaseFirst) (Ne.symm hbaseThird) hinnerSecond hparitySecond)
    | (rw [dotProduct_comm];
        exact hinner _ _ (Ne.symm hbaseSecond) (Ne.symm hbaseThird) hinnerThird hparityThird)

/-- **THE SECTOR CIRCUIT.**  A four-set that is incoherent at one base carries a
strictly positive vanishing combination of its four atoms, in the switching gauge
of that base.  It consumes the shipped
`Gtz.exists_pos_dependency_of_isPairwiseObtuse_fin_four` and adds no geometry. -/
theorem exists_pos_dependency_of_incoherent_fourSet (D : WeightedDesign m 3)
    {base first second third : Fin m}
    (hbaseFirst : base ≠ first) (hbaseSecond : base ≠ second)
    (hbaseThird : base ≠ third)
    (hedgeFirst : atomPairing D base first ≠ 0)
    (hedgeSecond : atomPairing D base second ≠ 0)
    (hedgeThird : atomPairing D base third ≠ 0)
    (hinnerFirst : atomPairing D first second ≠ 0)
    (hinnerSecond : atomPairing D first third ≠ 0)
    (hinnerThird : atomPairing D second third ≠ 0)
    (hparityFirst : tripleParity D base first second = -1)
    (hparitySecond : tripleParity D base first third = -1)
    (hparityThird : tripleParity D base second third = -1) :
    ∃ dependency : Fin 4 → ℝ, (∀ index, 0 < dependency index)
      ∧ ∑ index : Fin 4,
          (dependency index
            * switchSign D.atom base (![base, first, second, third] index))
            • D.atom (![base, first, second, third] index) = 0 := by
  obtain ⟨dependency, hpos, hblend⟩ :=
    exists_pos_dependency_of_isPairwiseObtuse_fin_four _
      (isPairwiseObtuse_baseSwitchedDesign_of_incoherent D hbaseFirst hbaseSecond
        hbaseThird hedgeFirst hedgeSecond hedgeThird hinnerFirst hinnerSecond
        hinnerThird hparityFirst hparitySecond hparityThird)
  refine ⟨dependency, hpos, ?_⟩
  funext coord
  have hcoord := congrFun hblend coord
  simp only [atomBlend, baseSwitchedDesign_atom, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hcoord
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_assoc]
  exact hcoord

/-- The `(6,3)` sector form of the circuit: the three parities are read off the
link word by `Gtz.sectorIncoherent_linkWordOf`. -/
theorem exists_pos_dependency_of_sectorIncoherent_fourSet (D : WeightedDesign 6 3)
    {base first second third : Fin 6}
    (hbaseFirst : base ≠ first) (hbaseSecond : base ≠ second)
    (hbaseThird : base ≠ third)
    (hedgeFirst : atomPairing D base first ≠ 0)
    (hedgeSecond : atomPairing D base second ≠ 0)
    (hedgeThird : atomPairing D base third ≠ 0)
    (hinnerFirst : atomPairing D first second ≠ 0)
    (hinnerSecond : atomPairing D first third ≠ 0)
    (hinnerThird : atomPairing D second third ≠ 0)
    (hsectorFirst : sectorIncoherent (linkWordOf D) base first second = true)
    (hsectorSecond : sectorIncoherent (linkWordOf D) base first third = true)
    (hsectorThird : sectorIncoherent (linkWordOf D) base second third = true) :
    ∃ dependency : Fin 4 → ℝ, (∀ index, 0 < dependency index)
      ∧ ∑ index : Fin 4,
          (dependency index
            * switchSign D.atom base (![base, first, second, third] index))
            • D.atom (![base, first, second, third] index) = 0 := by
  have hread : ∀ leftAtom rightAtom : Fin 6,
      sectorIncoherent (linkWordOf D) base leftAtom rightAtom = true →
      tripleParity D base leftAtom rightAtom = -1 := by
    intro leftAtom rightAtom hsector
    have hdict := sectorIncoherent_linkWordOf D base leftAtom rightAtom
    rw [hsector] at hdict
    exact of_decide_eq_true hdict.symm
  exact exists_pos_dependency_of_incoherent_fourSet D hbaseFirst hbaseSecond hbaseThird
    hedgeFirst hedgeSecond hedgeThird hinnerFirst hinnerSecond hinnerThird
    (hread first second hsectorFirst) (hread first third hsectorSecond)
    (hread second third hsectorThird)

/-! ## 5. The sector fixes the four-cycle sign

`Gtz.gramFour_read_vanishes` carries four triangle products and three four-cycle
products.  The two statements below make every four-cycle a product of two
triangle parities and a modulus, so the sector determines every sign in that
relation. -/

/-- The four-cycle product of a four-set, in the cyclic order of its atoms. -/
def atomFourCycle (D : WeightedDesign m 3) (first second third fourth : Fin m) : ℝ :=
  atomPairing D first second * atomPairing D second third
    * atomPairing D third fourth * atomPairing D fourth first

/-- **THE FOUR-CYCLE LAW.**  Two triangle products through one common edge make
that edge squared times the four-cycle.  It needs no rank, no field and no design
property, and it is absent from the tree. -/
theorem atomPairingProduct_mul_atomPairingProduct_eq_sq_mul_atomFourCycle
    (D : WeightedDesign m 3) (first second third fourth : Fin m) :
    (atomPairing D first second * atomPairing D second third
        * atomPairing D third first)
      * (atomPairing D first third * atomPairing D third fourth
        * atomPairing D fourth first)
      = atomPairing D first third ^ 2
        * atomFourCycle D first second third fourth := by
  simp only [atomFourCycle, atomPairing_comm D third first]
  ring

/-- **THE SECTOR FIXES THE SIGN.**  The four-cycle, weighted by the squared shared
pairing, is the product of the two triangle parities times a modulus.  So the
two-graph alone determines the sign of every four-cycle term of the four-set
relation. -/
theorem sq_atomPairing_mul_atomFourCycle_eq_parity_mul_abs
    (D : WeightedDesign m 3) (first second third fourth : Fin m) :
    atomPairing D first third ^ 2 * atomFourCycle D first second third fourth
      = tripleParity D first second third * tripleParity D first third fourth
        * (|atomPairing D first second * atomPairing D first third
             * atomPairing D second third|
           * |atomPairing D first third * atomPairing D first fourth
             * atomPairing D third fourth|) := by
  have hfirstTriangle := tripleParity_mul_abs_atomPairingProduct D first second third
  have hsecondTriangle := tripleParity_mul_abs_atomPairingProduct D first third fourth
  have hsplit : tripleParity D first second third * tripleParity D first third fourth
      * (|atomPairing D first second * atomPairing D first third
           * atomPairing D second third|
         * |atomPairing D first third * atomPairing D first fourth
           * atomPairing D third fourth|)
      = (tripleParity D first second third
          * |atomPairing D first second * atomPairing D first third
              * atomPairing D second third|)
        * (tripleParity D first third fourth
          * |atomPairing D first third * atomPairing D first fourth
              * atomPairing D third fourth|) := by ring
  rw [hsplit, hfirstTriangle, hsecondTriangle, atomFourCycle,
    atomPairing_comm D fourth first, atomPairing_comm D second third,
    atomPairing_comm D third fourth]
  ring

/-! ## 6. The five-set collapse, and the reading of the third lever

The first two levers carry thirty conjuncts each.  The link cocycle collapses
them into six five-subsets on two signs.  The third lever has no such collapse,
and its reading is not the one a reader expects. -/

/-- The ten triples of a five-set all carry one sign. -/
def sectorMonochromaticFive (link : Nat) (sign : Bool)
    (atomA atomB atomC atomD atomE : Fin 6) : Bool :=
  (sectorIncoherent link atomA atomB atomC == sign)
    && (sectorIncoherent link atomA atomB atomD == sign)
    && (sectorIncoherent link atomA atomB atomE == sign)
    && (sectorIncoherent link atomA atomC atomD == sign)
    && (sectorIncoherent link atomA atomC atomE == sign)
    && (sectorIncoherent link atomA atomD atomE == sign)
    && (sectorIncoherent link atomB atomC atomD == sign)
    && (sectorIncoherent link atomB atomC atomE == sign)
    && (sectorIncoherent link atomB atomD atomE == sign)
    && (sectorIncoherent link atomC atomD atomE == sign)

/-- No five-subset of the six atoms is monochromatic at the given sign. -/
def hasNoMonochromaticFive (link : Nat) (sign : Bool) : Bool :=
  !(sectorMonochromaticFive link sign 1 2 3 4 5)
    && !(sectorMonochromaticFive link sign 0 2 3 4 5)
    && !(sectorMonochromaticFive link sign 0 1 3 4 5)
    && !(sectorMonochromaticFive link sign 0 1 2 4 5)
    && !(sectorMonochromaticFive link sign 0 1 2 3 5)
    && !(sectorMonochromaticFive link sign 0 1 2 3 4)

/-- **THE FIRST LEVER IS A FIVE-SET TEST.**  Its thirty conjuncts are six
conditions.  The reason is the link cocycle: inside a five-set the six triples
through one atom force the other four. -/
theorem hasNoIncoherentQuadruple_iff_no_monochromaticFive :
    ∀ link < 1024, hasNoIncoherentQuadruple link = hasNoMonochromaticFive link true := by
  decide +kernel

/-- **THE SECOND LEVER IS THE SAME TEST AT THE OTHER SIGN.** -/
theorem hasNoCoherentQuadruple_iff_no_monochromaticFive :
    ∀ link < 1024, hasNoCoherentQuadruple link = hasNoMonochromaticFive link false := by
  decide +kernel

/-- **THE READING OF THE THIRD LEVER.**  `Gtz.hasNoSaturatedMatching` is a
MONOCHROMATIC test across the twelve triples of a perfect matching.  It is not the
test "each of the three edges is fully signed".  Link word `20` survives every
lever, and it carries the matching `{0,5}`, `{1,4}`, `{2,3}` whose three edges are
fully COHERENT, fully INCOHERENT and fully INCOHERENT. -/
theorem exists_survivingLink_with_mixedSaturatedMatching :
    sectorSurvives 20 = true
      ∧ (sectorIncoherent 20 0 5 1 = false ∧ sectorIncoherent 20 0 5 2 = false
        ∧ sectorIncoherent 20 0 5 3 = false ∧ sectorIncoherent 20 0 5 4 = false)
      ∧ (sectorIncoherent 20 1 4 0 = true ∧ sectorIncoherent 20 1 4 2 = true
        ∧ sectorIncoherent 20 1 4 3 = true ∧ sectorIncoherent 20 1 4 5 = true)
      ∧ (sectorIncoherent 20 2 3 0 = true ∧ sectorIncoherent 20 2 3 1 = true
        ∧ sectorIncoherent 20 2 3 4 = true ∧ sectorIncoherent 20 2 3 5 = true) := by
  decide +kernel

/-! ## 7. The vanishing branch

`Gtz.linkWordOf_mem_residualSectors` proves emptiness for every killed word, under
the hypothesis that all fifteen pairings are nonzero.  The design below shows that
the hypothesis carries the whole statement. -/

/-- Three coordinate axes, each one carrying two parallel atoms. -/
noncomputable def axisPairAtom : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![2, 0, 0], ![0, 1, 0], ![0, 2, 0], ![0, 0, 1], ![0, 0, 2]]

/-- A genuine rational `(6,3)` design on three coordinate axes.  Twelve of its
fifteen pairings vanish, and the other three are positive. -/
noncomputable def axisPairDesign : WeightedDesign 6 3 where
  atom := axisPairAtom
  weight := ![1/9, 2/9, 1/9, 2/9, 1/9, 2/9]
  weight_pos := by intro atomIndex; fin_cases atomIndex <;> norm_num
  weight_sum_one := by
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
    norm_num
  isParseval := by
    ext rowIndex colIndex
    simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix,
      Matrix.vecMulVec_apply, Fin.sum_univ_six, smul_eq_mul, axisPairAtom,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val, Matrix.tail_cons]
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- The design lives on the vanishing branch: the first and the third atom are
orthogonal. -/
theorem axisPairDesign_atomPairing_eq_zero : atomPairing axisPairDesign 0 2 = 0 := by
  norm_num [atomPairing, axisPairDesign, axisPairAtom, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]

/-- Its fifteen pairing signs.  No pairing is negative. -/
def axisPairNeg : Fin 6 → Fin 6 → Bool := fun _ _ => false

/-- Every edge sign of the design is `+1`, including at the twelve vanishing
pairings, where `Gtz.edgeSign` reads `+1` by convention. -/
theorem axisPairDesign_edgeSign (atomFirst atomSecond : Fin 6) :
    edgeSign axisPairDesign atomFirst atomSecond
      = if axisPairNeg atomFirst atomSecond then -1 else 1 := by
  fin_cases atomFirst <;> fin_cases atomSecond <;>
    norm_num [edgeSign, atomPairing, axisPairDesign, axisPairAtom, axisPairNeg,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]

/-- **ITS TWO-GRAPH IS A KILLED WORD.**  Every triple is coherent, so the link
word is `0`, the representative of `Delta(empty)`. -/
theorem axisPairDesign_linkWordOf : linkWordOf axisPairDesign = 0 := by
  rw [linkWordOf_eq_packTenBits_of_negTable axisPairDesign axisPairNeg
    axisPairDesign_edgeSign]
  decide

/-- **THE NONVANISHING HYPOTHESIS IS LOAD-BEARING.**  The link word of a design
does not always lie in the residue.  `Gtz.linkWordOf_mem_residualSectors` needs
all fifteen pairings nonzero, and the axis design shows that it cannot drop
that. -/
theorem not_forall_linkWordOf_mem_residualSectors :
    ¬ (∀ D : WeightedDesign 6 3, linkWordOf D ∈ residualSectors) := by
  intro hall
  have hmem := hall axisPairDesign
  rw [axisPairDesign_linkWordOf, mem_residualSectors_iff] at hmem
  rw [not_sectorSurvives_killedClassRepresentatives.1] at hmem
  exact Bool.false_ne_true hmem.2

/-- A link word is UNREALISABLE when no `(6,3)` design carries it.  This is the
unconditional form of target two, and it is open at `183`, `184`, `207` and
`1023`. -/
def SectorWordUnrealisable (link : Nat) : Prop :=
  ∀ D : WeightedDesign 6 3, linkWordOf D ≠ link

/-- The all-coherent word is REALISABLE, so the unconditional form of target two
is false there. -/
theorem not_sectorWordUnrealisable_zero : ¬ SectorWordUnrealisable 0 :=
  fun hall => hall axisPairDesign axisPairDesign_linkWordOf

/-! ## 8. The centrepiece: one polynomial inequality at an incoherent triple

The sign-blind pair-minor claim is false, and the tree refutes it at a COHERENT
witness.  Under a nonpositive triangle product the claim is true, and it removes
the pair minors from the domination criterion altogether. -/

/-- A negative pair minor times the third surplus already exceeds the whole
determinant when the triangle product does not help.  So a nonnegative
determinant forces every pair minor nonnegative. -/
theorem pairMinorForm_nonneg_of_tripleDetForm_nonneg_of_product_nonpos
    {surplusFirst surplusSecond surplusThird pairOne pairTwo pairThree : ℝ}
    (hFirst : 0 < surplusFirst) (hSecond : 0 < surplusSecond)
    (hThird : 0 < surplusThird)
    (hproduct : pairOne * pairTwo * pairThree ≤ 0)
    (hdet : 0 ≤ tripleDetForm surplusFirst surplusSecond surplusThird
        pairOne pairTwo pairThree) :
    0 ≤ pairMinorForm surplusFirst surplusSecond pairOne := by
  by_contra hneg
  rw [not_le, pairMinorForm] at hneg
  rw [tripleDetForm] at hdet
  nlinarith [mul_pos hThird (neg_pos.mpr hneg), sq_nonneg pairThree, sq_nonneg pairTwo,
    mul_nonneg hFirst.le (sq_nonneg pairThree), mul_nonneg hSecond.le (sq_nonneg pairTwo)]

/-- At least one pair minor is STRICTLY positive.  If all three vanished, the
three surpluses would multiply to the negative of the triangle product, and the
determinant would be `-4` times a positive number. -/
theorem exists_pairMinorForm_pos_of_tripleDetForm_nonneg_of_product_nonpos
    {surplusFirst surplusSecond surplusThird pairOne pairTwo pairThree : ℝ}
    (hFirst : 0 < surplusFirst) (hSecond : 0 < surplusSecond)
    (hThird : 0 < surplusThird)
    (hproduct : pairOne * pairTwo * pairThree ≤ 0)
    (hdet : 0 ≤ tripleDetForm surplusFirst surplusSecond surplusThird
        pairOne pairTwo pairThree) :
    0 < pairMinorForm surplusFirst surplusSecond pairOne
      ∨ 0 < pairMinorForm surplusFirst surplusThird pairTwo
      ∨ 0 < pairMinorForm surplusSecond surplusThird pairThree := by
  have hone : 0 ≤ pairMinorForm surplusFirst surplusSecond pairOne :=
    pairMinorForm_nonneg_of_tripleDetForm_nonneg_of_product_nonpos hFirst hSecond hThird
      hproduct hdet
  have htwo : 0 ≤ pairMinorForm surplusFirst surplusThird pairTwo := by
    refine pairMinorForm_nonneg_of_tripleDetForm_nonneg_of_product_nonpos
      (pairOne := pairTwo) (pairTwo := pairOne) (pairThree := pairThree)
      hFirst hThird hSecond ?_ ?_
    · nlinarith [hproduct]
    · rw [tripleDetForm_swap_second_third]; exact hdet
  have hthree : 0 ≤ pairMinorForm surplusSecond surplusThird pairThree := by
    refine pairMinorForm_nonneg_of_tripleDetForm_nonneg_of_product_nonpos
      (pairOne := pairThree) (pairTwo := pairOne) (pairThree := pairTwo)
      hSecond hThird hFirst ?_ ?_
    · nlinarith [hproduct]
    · rw [tripleDetForm_rotate]; exact hdet
  rcases hone.lt_or_eq with hcase | hcase
  · exact Or.inl hcase
  rcases htwo.lt_or_eq with hsecondCase | hsecondCase
  · exact Or.inr (Or.inl hsecondCase)
  rcases hthree.lt_or_eq with hthirdCase | hthirdCase
  · exact Or.inr (Or.inr hthirdCase)
  exfalso
  rw [pairMinorForm] at hcase hsecondCase hthirdCase
  rw [tripleDetForm] at hdet
  nlinarith [hdet, hproduct, mul_pos (mul_pos hFirst hSecond) hThird,
    sq_nonneg (pairOne * pairTwo * pairThree
      + surplusFirst * surplusSecond * surplusThird)]

/-- **THE INCOHERENT CRITERION.**  At an all-heavy design a triple whose oriented
product is nonpositive dominates IF AND ONLY IF the gap determinant is
nonnegative.  The three pair minors are a consequence, and not a hypothesis. -/
theorem dominates_iff_tripleGapDet_nonneg_of_product_nonpos
    (D : WeightedDesign m 3) (hheavy : AllHeavy D) {first second third : Fin m}
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third)
    (hproduct : atomPairing D first second * atomPairing D first third
        * atomPairing D second third ≤ 0) :
    Dominates D ({first, second, third} : Finset (Fin m))
      ↔ 0 ≤ tripleGapDet (D.atom first) (D.atom second) (D.atom third) := by
  refine ⟨tripleGapDet_nonneg_of_dominates D hfirstSecond hfirstThird hsecondThird,
    fun hdet => ?_⟩
  have hfirstMem : first ∈ ({first, second, third} : Finset (Fin m)) := by simp
  have hsecondMem : second ∈ ({first, second, third} : Finset (Fin m)) := by simp
  have hthirdMem : third ∈ ({first, second, third} : Finset (Fin m)) := by simp
  have hdetMatrix : 0 ≤ (subsetSum D ({first, second, third} : Finset (Fin m)) - 1).det := by
    rw [det_subsetSum_tripleGap_eq_tripleGapDet D hfirstSecond hfirstThird hsecondThird]
    exact hdet
  have hFirst : 0 < leverageOf (D.atom first) - 1 := by linarith [hheavy first]
  have hSecond : 0 < leverageOf (D.atom second) - 1 := by linarith [hheavy second]
  have hThird : 0 < leverageOf (D.atom third) - 1 := by linarith [hheavy third]
  have hform : 0 ≤ tripleDetForm (leverageOf (D.atom first) - 1)
      (leverageOf (D.atom second) - 1) (leverageOf (D.atom third) - 1)
      (D.atom first ⬝ᵥ D.atom second) (D.atom first ⬝ᵥ D.atom third)
      (D.atom second ⬝ᵥ D.atom third) := by
    rw [← tripleGapDet_eq_tripleDetForm]; exact hdet
  rcases exists_pairMinorForm_pos_of_tripleDetForm_nonneg_of_product_nonpos
    hFirst hSecond hThird hproduct hform with hcase | hcase | hcase
  · exact dominates_of_pairGapMinor_pos_of_gapDet_nonneg D hfirstSecond hfirstMem hsecondMem
      (hheavy first) (hheavy second) (by rw [pairGapMinor_eq_sub_sq]; exact hcase) hdetMatrix
  · exact dominates_of_pairGapMinor_pos_of_gapDet_nonneg D hfirstThird hfirstMem hthirdMem
      (hheavy first) (hheavy third) (by rw [pairGapMinor_eq_sub_sq]; exact hcase) hdetMatrix
  · exact dominates_of_pairGapMinor_pos_of_gapDet_nonneg D hsecondThird hsecondMem hthirdMem
      (hheavy second) (hheavy third) (by rw [pairGapMinor_eq_sub_sq]; exact hcase) hdetMatrix

/-- **THE SECTOR FORM.**  At an all-heavy `(6,3)` design an INCOHERENT triple of
the two-graph dominates IF AND ONLY IF the gap determinant is nonnegative.  There
is no nonvanishing hypothesis, because
`Gtz.tripleParity_mul_abs_atomPairingProduct` is unconditional and a vanishing
pairing sends both sides to zero.  This is the one place where the sector alone
removes a hypothesis from a magnitude criterion. -/
theorem dominates_iff_tripleGapDet_nonneg_of_sectorIncoherent
    (D : WeightedDesign 6 3) (hheavy : AllHeavy D) {first second third : Fin 6}
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third)
    (hsector : sectorIncoherent (linkWordOf D) first second third = true) :
    Dominates D ({first, second, third} : Finset (Fin 6))
      ↔ 0 ≤ tripleGapDet (D.atom first) (D.atom second) (D.atom third) := by
  have hdict := sectorIncoherent_linkWordOf D first second third
  rw [hsector] at hdict
  have hparity : tripleParity D first second third = -1 := of_decide_eq_true hdict.symm
  have hcarry := tripleParity_mul_abs_atomPairingProduct D first second third
  rw [hparity] at hcarry
  have hmodulus := abs_nonneg (atomPairing D first second * atomPairing D first third
    * atomPairing D second third)
  exact dominates_iff_tripleGapDet_nonneg_of_product_nonpos D hheavy hfirstSecond
    hfirstThird hsecondThird (by linarith)

/-! ## 9. What target three leaves open

Every per-class dominator family that the campaign proposed is refuted by an exact
rational counterexample, except at the classes of `19` and `55`.  There the family
is exactly the set of incoherent triples.  The statement below is that case, and
it is OPEN. -/

/-- **THE ONE SURVIVING TARGET-THREE STATEMENT, AS AN OPEN `Prop`.**  On the
isomorphism class of a representative word, every all-heavy design carries a
dominating triple that the two-graph reads as INCOHERENT.  It is OPEN at the
representatives `19` and `55`.  It is REFUTED at `20`, `21`, `23` and `185`, and
it carries no content at `58` and `220`.  By
`Gtz.dominates_iff_tripleGapDet_nonneg_of_sectorIncoherent` the last clause is one
polynomial inequality. -/
def SectorIncoherentDominatorOnClass (representative : Nat) : Prop :=
  ∀ D : WeightedDesign 6 3, AllHeavy D →
    (∃ relabel : Equiv.Perm (Fin 6),
        linkWordOf (relabelDesign D relabel) = representative) →
    ∃ first second third : Fin 6, first ≠ second ∧ first ≠ third ∧ second ≠ third
      ∧ sectorIncoherent (linkWordOf D) first second third = true
      ∧ Dominates D ({first, second, third} : Finset (Fin 6))

end Gtz
