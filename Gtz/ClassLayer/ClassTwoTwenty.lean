/-
# The class `220`: the regular two-graph

The class `220` is the orbit of the link word `220` under relabelling. Its twelve words are
`Gtz.classTwoTwentyWords`. The word `220` is the regular two-graph `Δ(C₅)` on six points. Each of
the fifteen pairs is in two of its ten incoherent triangles.

## The class has no parallel pair

Each edge of the word `220` is in an incoherent triangle (`Gtz.exists_incoherent_completion_220`).
At a design of the class, each edge is in an incoherent triangle
(`Gtz.exists_incoherent_completion_of_classTwoTwenty`). At fifteen nonzero pairings, a parallel
pair makes each triangle through it coherent. A design of the class with fifteen nonzero pairings
is then primitive (`Gtz.isPrimitiveDesign_of_inLinkClass_220`).

## The four-set law

A four-set of a word is mixed when its four triangles do not all have the same parity
(`Gtz.fourSetMixed`). The class `220` is the only class with all fifteen four-sets mixed
(`Gtz.mem_classTwoTwentyWords_of_fourSetsMixed` and `Gtz.fourSetsMixed_of_mem_classTwoTwentyWords`).
One kernel computation checks each direction.

## The equal-share stratum

At an equal-share design, the sum of the four pairing products of a four-set is zero
(`Gtz.sum_pairingProduct_fourSet_eq_zero_of_isEqualShare`). The cubic block trace law of the
hollow involution gives this identity. Four nonzero numbers with the sum zero do not all have the
same sign. Each four-set is then mixed. An equal-share design with fifteen nonzero pairings is in
the class `220` (`Gtz.classTwoTwenty_of_isEqualShare`).

A design with fifteen nonzero pairings and each share `1/2` is in the class `220` at all weights
(`Gtz.classTwoTwenty_of_atomShare_eq_half`). The nonzero pairings are necessary
(`Gtz.edgeTetraDesign_isEqualShare_and_linkWordOf_not_mem_classTwoTwentyWords`). The tetrahedral
edge frame is an equal-share design with three zero pairings. It is in the class `58`
(`Gtz.edgeTetraDesign_relabel_linkWordOf`).

## The class statement

The per-class reduction `Gtz.classDominatorStatement_of_noPrimitivePinnedTieOnClass` at `220`
gives the class statement if no primitive tie of the class is pinned. In the class `220` each
design with fifteen nonzero pairings is primitive. The hypothesis then excludes all pinned ties of
the class with fifteen nonzero pairings.
`Gtz.blockedClassDominatorStatement_220_of_noPrimitivePinnedTieOnClass` is the blocked form. Under
the hinge `Gtz.HingeHoldsAtSize 6 3`, no tie of the class has fifteen nonzero pairings
(`Gtz.not_isTie_classTwoTwenty_of_hinge`).

## The real-only step

The parity of a triangle is the sign of a real product of three pairings. The four-set step reads
these signs. It is not applicable over `ℂ`.
-/
import Mathlib
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Quantitative.HollowInvolution
import Gtz.Quantitative.GTransformGate
import Gtz.Wave.TetrahedralEdgeFrame

namespace Gtz

open Matrix

/-! ## 1. The twelve words of the class `220` -/

/-- **THE CLASS `220`.**  The twelve words of the orbit of `220` under `Gtz.relabelLinkWord`. -/
def classTwoTwentyWords : List ℕ :=
  [220, 234, 316, 358, 425, 453, 570, 598, 665, 707, 789, 803]

/-- Each word of the list has a relabelling onto `220`. -/
theorem exists_relabel_eq_220_of_mem_classTwoTwentyWords {w : ℕ}
    (hw : w ∈ classTwoTwentyWords) :
    ∃ relabel : Equiv.Perm (Fin 6), relabelLinkWord relabel w = 220 := by
  simp only [classTwoTwentyWords, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨Equiv.swap 0 5, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 3, by decide⟩
  · exact ⟨Equiv.swap 0 4, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 5, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide⟩
  · exact ⟨Equiv.swap 0 3, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 4, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 4, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 4, by decide⟩

/-- If the link word of a design is in the list, then the design is in the class `220`. -/
theorem classTwoTwenty_of_linkWordOf_mem (D : WeightedDesign 6 3)
    (hmem : linkWordOf D ∈ classTwoTwentyWords) : InLinkClass 220 D := by
  obtain ⟨relabel, hrelabel⟩ := exists_relabel_eq_220_of_mem_classTwoTwentyWords hmem
  exact ⟨relabel, by rw [linkWordOf_relabelDesign, hrelabel]⟩

/-! ## 2. Each edge of the class `220` is in an incoherent triangle -/

/-- **EACH EDGE OF THE WORD `220` IS IN AN INCOHERENT TRIANGLE.**  The word has no fully
coherent edge. -/
theorem exists_incoherent_completion_220 :
    ∀ a b : Fin 6, a ≠ b → ∃ x : Fin 6, x ≠ a ∧ x ≠ b ∧ sectorIncoherent 220 a b x = true := by
  decide

/-- **AT A DESIGN OF THE CLASS `220`, EACH EDGE IS IN AN INCOHERENT TRIANGLE.**  A third atom
gives the edge a triangle with parity `-1`. -/
theorem exists_incoherent_completion_of_classTwoTwenty (D : WeightedDesign 6 3)
    (hclass : InLinkClass 220 D) {c d : Fin 6} (hcd : c ≠ d) :
    ∃ y : Fin 6, y ≠ c ∧ y ≠ d ∧ tripleParity D c d y = -1 := by
  obtain ⟨relabel, hrelabel⟩ := hclass
  obtain ⟨x, hxc, hxd, hinc⟩ := exists_incoherent_completion_220 (relabel.symm c)
    (relabel.symm d) (fun h => hcd (relabel.symm.injective h))
  refine ⟨relabel x, fun h => hxc ?_, fun h => hxd ?_, ?_⟩
  · rw [← h, Equiv.symm_apply_apply]
  · rw [← h, Equiv.symm_apply_apply]
  · have hread := sectorIncoherent_linkWordOf_relabelDesign D relabel (relabel.symm c)
      (relabel.symm d) x
    rw [hrelabel, hinc, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      sectorIncoherent_linkWordOf] at hread
    exact of_decide_eq_true hread.symm

/-! ## 3. The four-set law of a word -/

/-- A four-set of the word `w` is MIXED when its four triangles do not all have the same
parity. -/
def fourSetMixed (w : ℕ) (a b c d : Fin 6) : Bool :=
  !(sectorIncoherent w a b c && sectorIncoherent w a b d && sectorIncoherent w a c d
      && sectorIncoherent w b c d)
    && (sectorIncoherent w a b c || sectorIncoherent w a b d || sectorIncoherent w a c d
      || sectorIncoherent w b c d)

/-- **THE FOUR-SET LAW OF A WORD.**  All fifteen four-sets of the word are mixed. -/
def fourSetsMixed (w : ℕ) : Bool :=
  fourSetMixed w 0 1 2 3 && fourSetMixed w 0 1 2 4 && fourSetMixed w 0 1 2 5
    && fourSetMixed w 0 1 3 4 && fourSetMixed w 0 1 3 5 && fourSetMixed w 0 1 4 5
    && fourSetMixed w 0 2 3 4 && fourSetMixed w 0 2 3 5 && fourSetMixed w 0 2 4 5
    && fourSetMixed w 0 3 4 5 && fourSetMixed w 1 2 3 4 && fourSetMixed w 1 2 3 5
    && fourSetMixed w 1 2 4 5 && fourSetMixed w 1 3 4 5 && fourSetMixed w 2 3 4 5

/-- **ONLY THE CLASS `220` HAS ALL FOUR-SETS MIXED.**  One kernel computation checks the `1024`
words. -/
theorem mem_classTwoTwentyWords_of_fourSetsMixed :
    ∀ w : Fin 1024, fourSetsMixed w.val = true → w.val ∈ classTwoTwentyWords := by
  decide +kernel

/-- **THE CONVERSE.**  Each word of the class `220` has all four-sets mixed. -/
theorem fourSetsMixed_of_mem_classTwoTwentyWords :
    ∀ w ∈ classTwoTwentyWords, fourSetsMixed w = true := by
  decide +kernel

/-! ## 4. The equal-share stratum is in the class `220` -/

/-- The product of the three pairings of a triple. -/
private noncomputable def pairingProduct (D : WeightedDesign 6 3) (x y z : Fin 6) : ℝ :=
  atomPairing D x y * atomPairing D x z * atomPairing D y z

/-- The pairing product of a triple of distinct atoms is nonzero at fifteen nonzero
pairings. -/
private theorem pairingProduct_ne_zero (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : pairingProduct D x y z ≠ 0 := by
  unfold pairingProduct
  exact mul_ne_zero (mul_ne_zero (hnonzero x y hxy) (hnonzero x z hxz)) (hnonzero y z hyz)

/-- At fifteen nonzero pairings, a triple is incoherent if and only if its pairing product is
negative. -/
private theorem tripleParity_eq_neg_one_iff (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    tripleParity D x y z = -1 ↔ pairingProduct D x y z < 0 := by
  have hne := pairingProduct_ne_zero D hnonzero hxy hxz hyz
  have hcarry := tripleParity_mul_abs_atomPairingProduct D x y z
  change tripleParity D x y z * |pairingProduct D x y z| = pairingProduct D x y z at hcarry
  rcases tripleParity_eq_one_or_neg_one D x y z with hone | hone
  · rw [hone, one_mul] at hcarry
    constructor
    · intro h
      rw [hone] at h
      norm_num at h
    · intro hneg
      have := abs_nonneg (pairingProduct D x y z)
      linarith
  · rw [hone] at hcarry
    constructor
    · intro _
      have habs : 0 < |pairingProduct D x y z| := abs_pos.mpr hne
      linarith
    · intro _
      exact hone

/-- **A FOUR-SET WITH A PRODUCT SUM OF ZERO IS MIXED.**  Four nonzero products with the sum zero
do not all have the same sign. -/
private theorem fourSetMixed_of_sum_eq_zero (D : WeightedDesign 6 3)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) {a b c d : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hsum : pairingProduct D a b c + pairingProduct D a b d + pairingProduct D a c d
      + pairingProduct D b c d = 0) :
    fourSetMixed (linkWordOf D) a b c d = true := by
  have h1 := pairingProduct_ne_zero D hnonzero hab hac hbc
  have h2 := pairingProduct_ne_zero D hnonzero hab had hbd
  have h3 := pairingProduct_ne_zero D hnonzero hac had hcd
  have h4 := pairingProduct_ne_zero D hnonzero hbc hbd hcd
  unfold fourSetMixed
  simp only [sectorIncoherent_linkWordOf, tripleParity_eq_neg_one_iff D hnonzero hab hac hbc,
    tripleParity_eq_neg_one_iff D hnonzero hab had hbd,
    tripleParity_eq_neg_one_iff D hnonzero hac had hcd,
    tripleParity_eq_neg_one_iff D hnonzero hbc hbd hcd]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  refine ⟨?_, ?_⟩
  · by_contra hall
    push Not at hall
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hall
    linarith
  · by_contra hall
    push Not at hall
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hall
    have p1 : 0 < pairingProduct D a b c := lt_of_le_of_ne g1 (Ne.symm h1)
    have p2 : 0 < pairingProduct D a b d := lt_of_le_of_ne g2 (Ne.symm h2)
    have p3 : 0 < pairingProduct D a c d := lt_of_le_of_ne g3 (Ne.symm h3)
    have p4 : 0 < pairingProduct D b c d := lt_of_le_of_ne g4 (Ne.symm h4)
    linarith

/-- **THE FOUR-SET LAW AT AN EQUAL-SHARE DESIGN.**  The sum of the four pairing products of a
four-set is zero.  The cubic block trace law of the hollow involution gives this identity. -/
theorem sum_pairingProduct_fourSet_eq_zero_of_isEqualShare (D : WeightedDesign 6 3)
    (hequal : IsEqualShare D) {a b c d e f : Fin 6}
    (hbijective : Function.Bijective ![a, b, c, d, e, f]) :
    atomPairing D a b * atomPairing D a c * atomPairing D b c
      + atomPairing D a b * atomPairing D a d * atomPairing D b d
      + atomPairing D a c * atomPairing D a d * atomPairing D c d
      + atomPairing D b c * atomPairing D b d * atomPairing D c d = 0 := by
  have hinvol := isHollowInvolution_correlationInvolution_six D hequal
  have hid := hinvol.sum_tripleProduct_fourSet_eq_zero hbijective
  have hinj := hbijective.1
  have hne : ∀ i j : Fin 6, i ≠ j → ![a, b, c, d, e, f] i ≠ ![a, b, c, d, e, f] j :=
    fun i j hij h => hij (hinj h)
  have hab : a ≠ b := hne 0 1 (by decide)
  have hac : a ≠ c := hne 0 2 (by decide)
  have had : a ≠ d := hne 0 3 (by decide)
  have hbc : b ≠ c := hne 1 2 (by decide)
  have hbd : b ≠ d := hne 1 3 (by decide)
  have hcd : c ≠ d := hne 2 3 (by decide)
  have hentry : ∀ {x y : Fin 6}, x ≠ y →
      correlationInvolution D x y = atomPairing D x y / 3 := by
    intro x y hxy
    rw [correlationInvolution_apply_of_ne D hxy, atomPairing,
      hequal.dotProduct_atom_eq (by norm_num) x y]
    push_cast
    ring
  rw [hentry hab, hentry hac, hentry had, hentry hbc, hentry hbd, hentry hcd] at hid
  linarith

/-- **THE EQUAL-SHARE STRATUM IS IN THE CLASS `220`.**  The link word of an equal-share `(6,3)`
design with fifteen nonzero pairings is in the orbit of `220`.  Each four-set is mixed, because
four nonzero numbers with the sum zero do not all have the same sign. -/
theorem linkWordOf_mem_classTwoTwentyWords_of_isEqualShare (D : WeightedDesign 6 3)
    (hequal : IsEqualShare D) (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) :
    linkWordOf D ∈ classTwoTwentyWords := by
  have hmix : ∀ {a b c d e f : Fin 6}, Function.Bijective ![a, b, c, d, e, f] →
      fourSetMixed (linkWordOf D) a b c d = true := by
    intro a b c d e f hbijective
    have hinj := hbijective.1
    have hne : ∀ i j : Fin 6, i ≠ j → ![a, b, c, d, e, f] i ≠ ![a, b, c, d, e, f] j :=
      fun i j hij h => hij (hinj h)
    exact fourSetMixed_of_sum_eq_zero D hnonzero (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 0 3 (by decide)) (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
      (sum_pairingProduct_fourSet_eq_zero_of_isEqualShare D hequal hbijective)
  have hall : fourSetsMixed (linkWordOf D) = true := by
    unfold fourSetsMixed
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact hmix (e := 4) (f := 5) (by decide)
    · exact hmix (e := 3) (f := 5) (by decide)
    · exact hmix (e := 3) (f := 4) (by decide)
    · exact hmix (e := 2) (f := 5) (by decide)
    · exact hmix (e := 2) (f := 4) (by decide)
    · exact hmix (e := 2) (f := 3) (by decide)
    · exact hmix (e := 1) (f := 5) (by decide)
    · exact hmix (e := 1) (f := 4) (by decide)
    · exact hmix (e := 1) (f := 3) (by decide)
    · exact hmix (e := 1) (f := 2) (by decide)
    · exact hmix (e := 0) (f := 5) (by decide)
    · exact hmix (e := 0) (f := 4) (by decide)
    · exact hmix (e := 0) (f := 3) (by decide)
    · exact hmix (e := 0) (f := 2) (by decide)
    · exact hmix (e := 0) (f := 1) (by decide)
  exact mem_classTwoTwentyWords_of_fourSetsMixed ⟨linkWordOf D, linkWordOf_lt D⟩ hall

/-- **THE EQUAL-SHARE STRATUM IS IN THE CLASS `220`.**  This is
`Gtz.linkWordOf_mem_classTwoTwentyWords_of_isEqualShare` in the form `Gtz.InLinkClass`. -/
theorem classTwoTwenty_of_isEqualShare (D : WeightedDesign 6 3) (hequal : IsEqualShare D)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) : InLinkClass 220 D :=
  classTwoTwenty_of_linkWordOf_mem D
    (linkWordOf_mem_classTwoTwentyWords_of_isEqualShare D hequal hnonzero)

/-- **THE NONZERO PAIRINGS ARE NECESSARY.**  The regular tetrahedral edge frame
`Gtz.edgeTetraDesign` is an equal-share design with three zero pairings.  Its link word `574`
(a zero pairing reads as `+1`) is not in the class `220`.  The design is in the class `58`
(`Gtz.edgeTetraDesign_relabel_linkWordOf`). -/
theorem edgeTetraDesign_isEqualShare_and_linkWordOf_not_mem_classTwoTwentyWords :
    IsEqualShare edgeTetraDesign ∧ linkWordOf edgeTetraDesign ∉ classTwoTwentyWords := by
  refine ⟨edgeTetraDesign_isEqualShare, ?_⟩
  rw [edgeTetraDesign_linkWordOf]
  decide

/-- **THE STRATUM OF SHARE `1/2` IS IN THE CLASS `220` AT ALL WEIGHTS.**  A design with all
shares `1/2` and fifteen nonzero pairings is in the class `220`.  The reweighting to the uniform
weight keeps the chart, the link word and the nonzero pairings.  It gives an equal-share design
(`Gtz.IsEqualShare`). -/
theorem classTwoTwenty_of_atomShare_eq_half (D : WeightedDesign 6 3)
    (hshare : ∀ c, atomShare D c = 1 / 2)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) : InLinkClass 220 D := by
  have hpos : ∀ c : Fin 6, (0 : ℝ) < (fun _ => (1 : ℝ) / 6) c := fun _ => by norm_num
  have hsum : ∑ c : Fin 6, (fun _ => (1 : ℝ) / 6) c = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  set E := reweight D (fun _ => (1 : ℝ) / 6) hpos hsum with hE
  have hequal : IsEqualShare E := by
    refine ⟨fun c => by rw [hE]; norm_num [reweight], fun c => ?_⟩
    rw [hE, reweight_atom, leverageOf_smul, Real.sq_sqrt
      (div_pos (D.weight_pos c) (by norm_num)).le]
    have hs := hshare c
    rw [atomShare] at hs
    push_cast
    field_simp
    linarith
  have hclass := classTwoTwenty_of_isEqualShare E hequal
    (fun c d hcd => atomPairing_reweight_ne_zero D (fun _ => (1 : ℝ) / 6) hpos hsum
      (hnonzero c d hcd))
  rw [hE] at hclass
  exact (inLinkClass_reweight 220 D (fun _ => (1 : ℝ) / 6) hpos hsum).mp hclass

/-! ## 5. The class statement of `220`, and the hinge -/

/-- **THE BLOCKED CLASS STATEMENT OF `220`.**  If no primitive tie of the class `220` with fifteen
nonzero pairings is pinned, then the blocked class statement of `220` holds.  In the class `220`
each design with fifteen nonzero pairings is primitive (`Gtz.isPrimitiveDesign_of_inLinkClass_220`).
The hypothesis then excludes all pinned ties of the class with fifteen nonzero pairings. -/
theorem blockedClassDominatorStatement_220_of_noPrimitivePinnedTieOnClass
    (hpin : NoPrimitivePinnedTieOnClass 220) : BlockedClassDominatorStatement 220 :=
  (classDominatorStatement_iff_blocked 220).mp
    (classDominatorStatement_of_noPrimitivePinnedTieOnClass 220 hpin)

/-- **THE HINGE CLOSES THE CLASS `220`.**  Under `Gtz.HingeHoldsAtSize 6 3` each tie has a
parallel pair.  A design of the class `220` with fifteen nonzero pairings has no parallel pair.
The hinge then excludes all ties of the class with fifteen nonzero pairings, pinned or not. -/
theorem not_isTie_classTwoTwenty_of_hinge (hhinge : HingeHoldsAtSize 6 3)
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hnonzero : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) (hclass : InLinkClass 220 D) :
    False := by
  obtain ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩ := hhinge D htie
  exact isPrimitiveDesign_of_inLinkClass_220 D hnonzero hclass keptLabel dropLabel ratio
    hdistinct hparallel

end Gtz
