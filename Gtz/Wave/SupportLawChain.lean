/-
# The support-law chain: two weak minor families force the strict pair statement

This module lands one reduction chain with three stations.

**The law.**  `Gtz.SupportLawSixThree` says: at a primitive `(6,3)` tie, a triple
with a nonzero `Gtz.tripleBracket` dominates.  In contrapositive form, a triple
that does not dominate is linearly dependent.  The bracket form and the
dependence form are the same statement, through
`Gtz.linearIndependent_iff_tripleBracket_ne_zero`.

**Station one, the algebra.**  The three invariants of a triple gap decide weak
domination.  The trace is nonnegative at every tie
(`Gtz.sixThree_trace_gap_nonneg_of_isTie`, landed).  The second invariant is the
SUM of the three pair minors
(`Gtz.secondInvariantOfThree_gap_eq_pairGapMinor_sum`, from the landed
conservation identity).  The landed cubic criterion
`Gtz.posSemidef_three_of_elementarySymmetric` then upgrades three nonnegative
invariants to a positive semidefinite gap.  So a tie, three nonnegative pair
minors, and a nonnegative gap determinant give `Gtz.Dominates`
(`Gtz.dominates_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg`).  The tie
also caps the determinant from above
(`Gtz.gapDet_nonpos_of_isTie_of_pairGapMinor_nonneg`), so at the chain's
designs the gap determinant is EXACTLY zero.

**Station two, the geometry.**  A pair of labels lies in at most ONE dependent
triple (`Gtz.false_of_two_vanishing_brackets_on_pair`): two vanishing brackets
on one pair put four atoms in one plane, and the landed coplanar cap
`Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie` forbids that.  The
packing count follows: at most FOUR dependent triples exist
(`Gtz.card_dependentTripleFamily_le_four`), by a double count through the six
labels with a per-label cap of two.

**Station three, the pincer.**  Under the law each pair carries at least THREE
dominating triples, because at most one of its four completions is dependent
(`Gtz.three_le_card_dominators_on_pair`).  A vanishing pair minor caps the
dominators through the pair at TWO
(`Gtz.card_dominators_on_anchorPair_le_two`, landed).  Three beats two, so
EVERY pair minor is strictly positive
(`Gtz.pairGapMinor_pos_of_supportLawAt`).  The law also forces at least
SIXTEEN dominating triples of the twenty
(`Gtz.sixteen_le_card_dominatingFamily_of_supportLawAt`).

**The headline.**  `Gtz.CoMinorNonnegSixThree` is the second weak family: the
gap determinant of an independent triple of a primitive tie is nonnegative.
Station one gives `Gtz.supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg`,
and the pincer turns the two WEAK nonnegativity families into the STRICT
target: `Gtz.pairMinorPositiveSixThree_of_pairMinorNonneg_of_coMinorNonneg`.
Weak nonnegativity goes in, strict positivity comes out.  The selector and the
cell follow through the landed reduction chain of `Gtz/Wave/PairMinorTarget.lean`.

## Fences

The law is REAL-ONLY and weight-interior.  The two complex ties refute the
complex analogue of the law: at `Gtz.complexHingeSixDesign` and at
`Gtz.cornerDesign` the support-law mass `pi(dominators)` is `8768/15125` and
`163/1029`, so a non-dominating independent triple exists at each.  The
weight-boundary configuration on `Gtz.cornerFloorAtom` satisfies the law's
dependence form only through its two zero weights.  The law here is the
post-division form, and this chain quantifies over `Gtz.WeightedDesign`, whose
weights are strictly positive.  So that fence blocks the corner-lane analogues
and does not touch this chain.

Both hypothesis families are OPEN.  This module lands the reduction, not the
families.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Reduction.CertificateBall
import Gtz.Quantitative.TripleCubicCriterion
import Gtz.Design.ConservationCalculus
import Gtz.Design.StressFreeStratum
import Gtz.Wave.TieStratumClassification
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.TripleGramChart
import Gtz.Wave.TripleDeterminantCells
import Gtz.Wave.PairMinorTarget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix

/-! ## 1. Vocabulary bridges -/

/-- **Independence is one bracket sign.**  Three vectors of `ℝ³` are linearly
independent exactly when their `Gtz.tripleBracket` is nonzero.  This bridge
lets the support law speak in the dependence form and in the bracket form at
the same time. -/
theorem linearIndependent_iff_tripleBracket_ne_zero (a b c : Fin 3 → ℝ) :
    LinearIndependent ℝ ![a, b, c] ↔ tripleBracket a b c ≠ 0 := by
  show LinearIndependent ℝ (Matrix.of ![a, b, c]).row
    ↔ (Matrix.of ![a, b, c]).det ≠ 0
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- The two generations of the second-invariant vocabulary name one scalar. -/
theorem secondInvariantThree_eq_secondInvariantOfThree
    (form : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvariantThree form = secondInvariantOfThree form := rfl

/-- **The second invariant of a triple gap is the pair-minor sum.**  The landed
conservation identity reads the invariant in `Gtz.pairGapExcessOf`, and the
landed vocabulary bridge carries it to `Gtz.pairGapMinor`.  This is the exact
matrix form of the scalar identity `e₂(S_T − 1) = Σ_pairs pgm`. -/
theorem secondInvariantOfThree_gap_eq_pairGapMinor_sum {m : ℕ}
    (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    secondInvariantOfThree (subsetSum D ({x, y, z} : Finset (Fin m)) - 1)
      = pairGapMinor (D.atom x) (D.atom y)
        + pairGapMinor (D.atom x) (D.atom z)
        + pairGapMinor (D.atom y) (D.atom z) := by
  have hbase := secondInvariantOfThree_tripleGap_eq_sum_pairGapExcessOf D hxy hxz hyz
  simp only [pairGapExcessOf_eq_pairGapMinor] at hbase
  linarith [hbase]

/-! ## 2. The positive semidefinite upgrade, and the determinant cap -/

/-- **THE UPGRADE (Lemma B at the design).**  At a `(6,3)` tie, a triple whose
three pair minors are nonnegative and whose gap determinant is nonnegative
DOMINATES.  The trace is free at a tie, the second invariant is the pair-minor
sum, and the landed cubic criterion reads the three signs. -/
theorem dominates_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg
    (D : WeightedDesign 6 3) (htie : IsTie D) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hminorXY : 0 ≤ pairGapMinor (D.atom x) (D.atom y))
    (hminorXZ : 0 ≤ pairGapMinor (D.atom x) (D.atom z))
    (hminorYZ : 0 ≤ pairGapMinor (D.atom y) (D.atom z))
    (hdet : 0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det) :
    Dominates D ({x, y, z} : Finset (Fin 6)) := by
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have htrace := sixThree_trace_gap_nonneg_of_isTie D htie hcard
  have hsecond : 0 ≤ secondInvariantOfThree
      (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1) := by
    rw [secondInvariantOfThree_gap_eq_pairGapMinor_sum D hxy hxz hyz]
    linarith
  rw [Matrix.trace_fin_three] at htrace
  simp only [secondInvariantOfThree] at hsecond
  exact posSemidef_three_of_elementarySymmetric
    (subsetSum_sub_one_transpose D ({x, y, z} : Finset (Fin 6))) htrace hsecond hdet

/-- **THE DETERMINANT CAP (Lemma DESC at the tie).**  At a `(6,3)` tie, a
triple whose three pair minors are nonnegative has a NONPOSITIVE gap
determinant.  A positive one would dominate strictly through the landed
inertia bridge, and the tie forbids that.  Heaviness is not necessary. -/
theorem gapDet_nonpos_of_isTie_of_pairGapMinor_nonneg
    (D : WeightedDesign 6 3) (htie : IsTie D) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hminorXY : 0 ≤ pairGapMinor (D.atom x) (D.atom y))
    (hminorXZ : 0 ≤ pairGapMinor (D.atom x) (D.atom z))
    (hminorYZ : 0 ≤ pairGapMinor (D.atom y) (D.atom z)) :
    (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det ≤ 0 := by
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  rcases secondInvariant_neg_or_det_nonpos_of_isTie_sixThree D htie hcard with
    hneg | hnonpos
  · exfalso
    rw [secondInvariantThree_eq_secondInvariantOfThree,
      secondInvariantOfThree_gap_eq_pairGapMinor_sum D hxy hxz hyz] at hneg
    linarith
  · exact hnonpos

/-- **THE EXACT ZERO.**  At a `(6,3)` tie, nonnegative pair minors and a
nonnegative gap determinant pin the determinant to zero.  The two hypothesis
families of this module therefore live on the hypersurface
`tripleGapDet = 0`, triple by triple. -/
theorem gapDet_eq_zero_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg
    (D : WeightedDesign 6 3) (htie : IsTie D) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hminorXY : 0 ≤ pairGapMinor (D.atom x) (D.atom y))
    (hminorXZ : 0 ≤ pairGapMinor (D.atom x) (D.atom z))
    (hminorYZ : 0 ≤ pairGapMinor (D.atom y) (D.atom z))
    (hdet : 0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det) :
    (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det = 0 :=
  le_antisymm
    (gapDet_nonpos_of_isTie_of_pairGapMinor_nonneg D htie hxy hxz hyz
      hminorXY hminorXZ hminorYZ) hdet

/-- The exact zero, in the pair vocabulary of `Gtz.tripleGapDet`. -/
theorem tripleGapDet_eq_zero_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg
    (D : WeightedDesign 6 3) (htie : IsTie D) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hminorXY : 0 ≤ pairGapMinor (D.atom x) (D.atom y))
    (hminorXZ : 0 ≤ pairGapMinor (D.atom x) (D.atom z))
    (hminorYZ : 0 ≤ pairGapMinor (D.atom y) (D.atom z))
    (hdet : 0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det) :
    tripleGapDet (D.atom x) (D.atom y) (D.atom z) = 0 := by
  rw [← subsetSum_gapDet_eq_tripleGapDet D x y z hxy hxz hyz]
  exact gapDet_eq_zero_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg
    D htie hxy hxz hyz hminorXY hminorXZ hminorYZ hdet

/-! ## 3. Lemma A, the dependent family, and the packing count -/

/-- **A PAIR LIES IN AT MOST ONE DEPENDENT TRIPLE (Lemma A).**  Two vanishing
brackets on one pair read four atoms against the nonzero cross normal of the
pair, and the landed coplanar cap forbids four coplanar atoms at a primitive
tie. -/
theorem false_of_two_vanishing_brackets_on_pair (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) {a b c d : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (habc : tripleBracket (D.atom a) (D.atom b) (D.atom c) = 0)
    (habd : tripleBracket (D.atom a) (D.atom b) (D.atom d) = 0) : False := by
  classical
  set normalVec := bracketNormal (D.atom a) (D.atom b) with hnormalVec
  have hnormalNe : normalVec ≠ 0 :=
    bracketNormal_atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprimitive a b hab
  have hcoplanar : ∀ label ∈ ({a, b, c, d} : Finset (Fin 6)),
      D.atom label ⬝ᵥ normalVec = 0 := by
    intro label hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl | rfl
    · rw [dotProduct_comm, hnormalVec]; exact bracketNormal_dotProduct_left _ _
    · rw [dotProduct_comm, hnormalVec]; exact bracketNormal_dotProduct_right _ _
    · rw [dotProduct_comm, hnormalVec, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact habc
    · rw [dotProduct_comm, hnormalVec, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact habd
  have hcard : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have hbound := card_coplanar_le_three_of_isPrimitiveDesign_of_isTie D hprimitive htie
    ({a, b, c, d} : Finset (Fin 6)) hnormalNe hcoplanar
  omega

open scoped Classical in
/-- The family of DEPENDENT triples: the card-three subsets on which every
ordered enumeration has a vanishing bracket.  The universal form makes the
family order-blind with no bracket permutation lemma. -/
noncomputable def dependentTripleFamily (D : WeightedDesign 6 3) :
    Finset (Finset (Fin 6)) :=
  (Finset.univ.powersetCard 3).filter fun T =>
    ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0

open scoped Classical in
theorem mem_dependentTripleFamily_iff (D : WeightedDesign 6 3)
    (T : Finset (Fin 6)) :
    T ∈ dependentTripleFamily D
      ↔ T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
          tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 := by
  rw [dependentTripleFamily, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨-, hcard⟩, hdep⟩
    exact ⟨hcard, hdep⟩
  · rintro ⟨hcard, hdep⟩
    exact ⟨⟨Finset.subset_univ _, hcard⟩, hdep⟩

open scoped Classical in
/-- **DEPENDENT TRIPLES ARE PAIR-DISJOINT.**  Two distinct members of the
dependent family share at most one label.  A shared pair would give Lemma A its
two vanishing brackets. -/
theorem dependentTripleFamily_inter_card_le_one (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {T₁ T₂ : Finset (Fin 6)} (h₁ : T₁ ∈ dependentTripleFamily D)
    (h₂ : T₂ ∈ dependentTripleFamily D) (hne : T₁ ≠ T₂) :
    (T₁ ∩ T₂).card ≤ 1 := by
  by_contra hbig
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (not_le.mp hbig)
  obtain ⟨hcard₁, hdep₁⟩ := (mem_dependentTripleFamily_iff D T₁).mp h₁
  obtain ⟨hcard₂, hdep₂⟩ := (mem_dependentTripleFamily_iff D T₂).mp h₂
  have haT₁ : a ∈ T₁ := (Finset.mem_inter.mp ha).1
  have haT₂ : a ∈ T₂ := (Finset.mem_inter.mp ha).2
  have hbT₁ : b ∈ T₁ := (Finset.mem_inter.mp hb).1
  have hbT₂ : b ∈ T₂ := (Finset.mem_inter.mp hb).2
  have hpair₁ : ({a, b} : Finset (Fin 6)) ⊆ T₁ := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact haT₁
    · rw [Finset.mem_singleton.mp he]; exact hbT₁
  have hpair₂ : ({a, b} : Finset (Fin 6)) ⊆ T₂ := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact haT₂
    · rw [Finset.mem_singleton.mp he]; exact hbT₂
  have hsd₁ : (T₁ \ ({a, b} : Finset (Fin 6))).card = 1 := by
    rw [Finset.card_sdiff_of_subset hpair₁, hcard₁, Finset.card_pair hab]
  have hsd₂ : (T₂ \ ({a, b} : Finset (Fin 6))).card = 1 := by
    rw [Finset.card_sdiff_of_subset hpair₂, hcard₂, Finset.card_pair hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsd₁
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hsd₂
  have hcmem : c ∈ T₁ \ ({a, b} : Finset (Fin 6)) := by
    rw [hc]; exact Finset.mem_singleton_self c
  have hdmem : d ∈ T₂ \ ({a, b} : Finset (Fin 6)) := by
    rw [hd]; exact Finset.mem_singleton_self d
  have hcT₁ : c ∈ T₁ := (Finset.mem_sdiff.mp hcmem).1
  have hdT₂ : d ∈ T₂ := (Finset.mem_sdiff.mp hdmem).1
  have hcab : c ∉ ({a, b} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hcmem).2
  have hdab : d ∉ ({a, b} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hdmem).2
  have hac : a ≠ c := fun h => hcab (by rw [← h]; exact Finset.mem_insert_self a {b})
  have hbc : b ≠ c := fun h =>
    hcab (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have had : a ≠ d := fun h => hdab (by rw [← h]; exact Finset.mem_insert_self a {b})
  have hbd : b ≠ d := fun h =>
    hdab (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hcardABC : ({a, b, c} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hcardABD : ({a, b, d} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, had]),
      Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
  have hT₁ : T₁ = ({a, b, c} : Finset (Fin 6)) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact haT₁
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact hbT₁
        · rw [Finset.mem_singleton.mp he]; exact hcT₁
    · rw [hcard₁, hcardABC]
  have hT₂ : T₂ = ({a, b, d} : Finset (Fin 6)) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact haT₂
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact hbT₂
        · rw [Finset.mem_singleton.mp he]; exact hdT₂
    · rw [hcard₂, hcardABD]
  have hcd : c ≠ d := by
    intro h
    apply hne
    rw [hT₁, hT₂, h]
  exact false_of_two_vanishing_brackets_on_pair D hprimitive htie hab hac had hbc hbd hcd
    (hdep₁ a haT₁ b hbT₁ c hcT₁ hab hac hbc)
    (hdep₂ a haT₂ b hbT₂ d hdT₂ hab had hbd)

open scoped Classical in
/-- **THE PER-LABEL CAP.**  Each label lies in at most TWO dependent triples.
Three of them through one label put six pairwise different labels in the five
slots away from it. -/
theorem card_filter_mem_dependentTripleFamily_le_two (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) (x : Fin 6) :
    ((dependentTripleFamily D).filter fun T => x ∈ T).card ≤ 2 := by
  by_contra hbig
  obtain ⟨T₁, T₂, T₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card_iff.mp (not_le.mp hbig)
  obtain ⟨hm₁, hx₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hm₂, hx₂⟩ := Finset.mem_filter.mp h₂
  obtain ⟨hm₃, hx₃⟩ := Finset.mem_filter.mp h₃
  have hcardOf : ∀ {T : Finset (Fin 6)}, T ∈ dependentTripleFamily D → T.card = 3 :=
    fun hT => ((mem_dependentTripleFamily_iff D _).mp hT).1
  have hdisj : ∀ {S₁ S₂ : Finset (Fin 6)}, S₁ ∈ dependentTripleFamily D →
      S₂ ∈ dependentTripleFamily D → S₁ ≠ S₂ → x ∈ S₁ → x ∈ S₂ →
      Disjoint (S₁.erase x) (S₂.erase x) := by
    intro S₁ S₂ hS₁ hS₂ hSne hxS₁ hxS₂
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have heNe : e ≠ x := Finset.ne_of_mem_erase he₁
    have hsub : ({e, x} : Finset (Fin 6)) ⊆ S₁ ∩ S₂ := by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact Finset.mem_inter.mpr
          ⟨Finset.mem_of_mem_erase he₁, Finset.mem_of_mem_erase he₂⟩
      · rw [Finset.mem_singleton.mp hf]
        exact Finset.mem_inter.mpr ⟨hxS₁, hxS₂⟩
    have htwo : 2 ≤ (S₁ ∩ S₂).card := by
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair heNe] at hle
    have hone := dependentTripleFamily_inter_card_le_one D hprimitive htie hS₁ hS₂ hSne
    omega
  have hd₁₂ := hdisj hm₁ hm₂ h₁₂ hx₁ hx₂
  have hd₁₃ := hdisj hm₁ hm₃ h₁₃ hx₁ hx₃
  have hd₂₃ := hdisj hm₂ hm₃ h₂₃ hx₂ hx₃
  have hOuter : Disjoint (T₁.erase x ∪ T₂.erase x) (T₃.erase x) :=
    Finset.disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩
  have hcardE : ∀ {T : Finset (Fin 6)}, T ∈ dependentTripleFamily D → x ∈ T →
      (T.erase x).card = 2 := by
    intro T hT hxT
    rw [Finset.card_erase_of_mem hxT, hcardOf hT]
  have hunionCard : (T₁.erase x ∪ T₂.erase x ∪ T₃.erase x).card = 6 := by
    rw [Finset.card_union_of_disjoint hOuter, Finset.card_union_of_disjoint hd₁₂,
      hcardE hm₁ hx₁, hcardE hm₂ hx₂, hcardE hm₃ hx₃]
  have hsubUnion : T₁.erase x ∪ T₂.erase x ∪ T₃.erase x ⊆ Finset.univ.erase x := by
    intro e he
    rcases Finset.mem_union.mp he with he | he₃
    · rcases Finset.mem_union.mp he with he₁ | he₂
      · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase he₁, Finset.mem_univ e⟩
      · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase he₂, Finset.mem_univ e⟩
    · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase he₃, Finset.mem_univ e⟩
  have hle := Finset.card_le_card hsubUnion
  rw [hunionCard] at hle
  have hfive : (Finset.univ.erase x).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  omega

/-- The double count: the total of the member cardinalities is the total of the
per-label incidence counts. -/
theorem sum_card_eq_sum_card_filter_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) :
    ∑ T ∈ F, T.card = ∑ x : ι, (F.filter fun T => x ∈ T).card := by
  have hswap : ∑ T ∈ F, T.card
      = ∑ T ∈ F, ∑ x : ι, (if x ∈ T then 1 else 0) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    conv_lhs => rw [← Finset.filter_univ_mem T]
    rw [Finset.card_filter]
  rw [hswap, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm

open scoped Classical in
/-- **THE PACKING COUNT.**  At most FOUR dependent triples exist at a primitive
`(6,3)` tie.  Each triple spends three label slots, each label carries at most
two triples, and six labels supply twelve slots. -/
theorem card_dependentTripleFamily_le_four (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    (dependentTripleFamily D).card ≤ 4 := by
  have hconst : ∑ T ∈ dependentTripleFamily D, T.card
      = 3 * (dependentTripleFamily D).card := by
    rw [Finset.sum_congr rfl fun T hT => ((mem_dependentTripleFamily_iff D T).mp hT).1,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hchain : 3 * (dependentTripleFamily D).card ≤ 12 := by
    calc 3 * (dependentTripleFamily D).card
        = ∑ T ∈ dependentTripleFamily D, T.card := hconst.symm
      _ = ∑ x : Fin 6, ((dependentTripleFamily D).filter fun T => x ∈ T).card :=
          sum_card_eq_sum_card_filter_mem (dependentTripleFamily D)
      _ ≤ ∑ _x : Fin 6, 2 :=
          Finset.sum_le_sum fun x _ =>
            card_filter_mem_dependentTripleFamily_le_two D hprimitive htie x
      _ = 12 := by simp
  omega

/-! ## 4. The support law and the pincer -/

/-- **THE SUPPORT LAW.**  At a primitive `(6,3)` tie, every INDEPENDENT triple
dominates.  Independence is one nonzero bracket, through
`Gtz.linearIndependent_iff_tripleBracket_ne_zero`.  In contrapositive form: a
triple that does not dominate is dependent — support demands volume.

REAL-ONLY and OPEN.  The two complex ties refute the complex analogue with
support-law masses `8768/15125` and `163/1029`.  The weight-boundary
configuration on `Gtz.cornerFloorAtom` is outside this quantifier, because a
`Gtz.WeightedDesign` has strictly positive weights. -/
def SupportLawSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6))

/-- The dependence reading of the law: a non-dominating triple of a primitive
tie is linearly dependent. -/
theorem not_linearIndependent_of_not_dominates_of_supportLaw
    (hlaw : SupportLawSixThree) (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnot : ¬ Dominates D ({x, y, z} : Finset (Fin 6))) :
    ¬ LinearIndependent ℝ ![D.atom x, D.atom y, D.atom z] := by
  intro hli
  exact hnot (hlaw D htie hprimitive x y z hxy hxz hyz
    ((linearIndependent_iff_tripleBracket_ne_zero _ _ _).mp hli))

open scoped Classical in
/-- **THREE DOMINATORS ON EVERY PAIR.**  Under the law's conclusion at one
design, each pair lies in at least three dominating triples: the pair has four
completions, Lemma A spares at most one dependent completion, and the law
converts each independent completion into a dominator. -/
theorem three_le_card_dominators_on_pair (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {a b : Fin 6} (hab : a ≠ b) :
    3 ≤ ((dominatingFamily D 3).filter
      fun T => ({a, b} : Finset (Fin 6)) ⊆ T).card := by
  set badSet := (Finset.univ \ ({a, b} : Finset (Fin 6))).filter
    (fun v => tripleBracket (D.atom a) (D.atom b) (D.atom v) = 0) with hbadSet
  have hbadCard : badSet.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro c hc d hd
    by_contra hcd
    obtain ⟨hcmem, hcbr⟩ := Finset.mem_filter.mp hc
    obtain ⟨hdmem, hdbr⟩ := Finset.mem_filter.mp hd
    have hcab : c ∉ ({a, b} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hcmem).2
    have hdab : d ∉ ({a, b} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hdmem).2
    have hac : a ≠ c := fun h => hcab (by rw [← h]; exact Finset.mem_insert_self a {b})
    have hbc : b ≠ c := fun h =>
      hcab (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have had : a ≠ d := fun h => hdab (by rw [← h]; exact Finset.mem_insert_self a {b})
    have hbd : b ≠ d := fun h =>
      hdab (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact false_of_two_vanishing_brackets_on_pair D hprimitive htie
      hab hac had hbc hbd hcd hcbr hdbr
  have hbase : (Finset.univ \ ({a, b} : Finset (Fin 6))).card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab,
      Finset.card_univ, Fintype.card_fin]
  have hgood : 3 ≤ ((Finset.univ \ ({a, b} : Finset (Fin 6))) \ badSet).card := by
    rw [Finset.card_sdiff_of_subset (by rw [hbadSet]; exact Finset.filter_subset _ _)]
    omega
  have hmaps : ∀ v ∈ (Finset.univ \ ({a, b} : Finset (Fin 6))) \ badSet,
      ({a, b, v} : Finset (Fin 6)) ∈ (dominatingFamily D 3).filter
        (fun T => ({a, b} : Finset (Fin 6)) ⊆ T) := by
    intro v hv
    obtain ⟨hvbase, hvgood⟩ := Finset.mem_sdiff.mp hv
    have hvab : v ∉ ({a, b} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hvbase).2
    have hav : a ≠ v := fun h => hvab (by rw [← h]; exact Finset.mem_insert_self a {b})
    have hbv : b ≠ v := fun h =>
      hvab (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hbr : tripleBracket (D.atom a) (D.atom b) (D.atom v) ≠ 0 := by
      intro h0
      exact hvgood (by rw [hbadSet]; exact Finset.mem_filter.mpr ⟨hvbase, h0⟩)
    have hcardT : ({a, b, v} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hav]),
        Finset.card_insert_of_notMem (by simp [hbv]), Finset.card_singleton]
    refine Finset.mem_filter.mpr
      ⟨(mem_dominatingFamily_iff D 3 _).mpr ⟨hcardT, hlaw a b v hab hav hbv hbr⟩, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp he]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hinj : Set.InjOn (fun v => ({a, b, v} : Finset (Fin 6)))
      (↑((Finset.univ \ ({a, b} : Finset (Fin 6))) \ badSet) : Set (Fin 6)) := by
    intro v hv w hw hvw
    have hvab : v ∉ ({a, b} : Finset (Fin 6)) :=
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)).1).2
    have hvw' : ({a, b, v} : Finset (Fin 6)) = ({a, b, w} : Finset (Fin 6)) := hvw
    have hvmem : v ∈ ({a, b, w} : Finset (Fin 6)) := by
      rw [← hvw']; simp
    rcases Finset.mem_insert.mp hvmem with rfl | hvmem
    · exact absurd (Finset.mem_insert_self _ _) hvab
    · rcases Finset.mem_insert.mp hvmem with rfl | hvmem
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvab
      · exact Finset.mem_singleton.mp hvmem
  exact hgood.trans (Finset.card_le_card_of_injOn _ hmaps hinj)

open scoped Classical in
/-- **THE PINCER.**  Under the law's conclusion at one primitive tie, EVERY
pair minor is strictly positive.  One dominator through the pair gives the
weak sign.  A vanishing minor would cap the dominators through the pair at
two, and the law supplies three. -/
theorem pairGapMinor_pos_of_supportLawAt (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {a b : Fin 6} (hab : a ≠ b) :
    0 < pairGapMinor (D.atom a) (D.atom b) := by
  have hthree := three_le_card_dominators_on_pair D hprimitive htie hlaw hab
  have hnonneg : 0 ≤ pairGapMinor (D.atom a) (D.atom b) := by
    have hne : ((dominatingFamily D 3).filter
        fun T => ({a, b} : Finset (Fin 6)) ⊆ T).Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨T, hT⟩ := hne
    obtain ⟨hTmem, hTsub⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTcard, hTdom⟩ := (mem_dominatingFamily_iff D 3 T).mp hTmem
    have hsd : (T \ ({a, b} : Finset (Fin 6))).card = 1 := by
      rw [Finset.card_sdiff_of_subset hTsub, hTcard, Finset.card_pair hab]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hsd
    have hvmem : v ∈ T \ ({a, b} : Finset (Fin 6)) := by
      rw [hv]; exact Finset.mem_singleton_self v
    have hvT : v ∈ T := (Finset.mem_sdiff.mp hvmem).1
    have hvab : v ∉ ({a, b} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hvmem).2
    have hav : a ≠ v := fun h => hvab (by rw [← h]; exact Finset.mem_insert_self a {b})
    have hbv : b ≠ v := fun h =>
      hvab (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hcardT : ({a, b, v} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hav]),
        Finset.card_insert_of_notMem (by simp [hbv]), Finset.card_singleton]
    have hTeq : T = ({a, b, v} : Finset (Fin 6)) := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hTsub (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp he with rfl | he
          · exact hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · rw [Finset.mem_singleton.mp he]; exact hvT
      · rw [hTcard, hcardT]
    rw [hTeq] at hTdom
    exact (pairGapMinor_nonneg_triple D hab hav hbv hTdom).1
  rcases eq_or_lt_of_le hnonneg with heq | hpos
  · exfalso
    have hmem : ({a, b} : Finset (Fin 6)) ∈ vanishingMinorPairs D :=
      (pair_mem_vanishingMinorPairs_iff D hab).mpr heq.symm
    have hcap := card_dominators_on_anchorPair_le_two D htie hprimitive hmem
    omega
  · exact hpos

/-- **THE LAW GIVES THE STRICT PAIR TARGET.**  The support law forces the
tree's official target `Gtz.PairMinorPositiveSixThree` in full. -/
theorem pairMinorPositiveSixThree_of_supportLaw (hlaw : SupportLawSixThree) :
    PairMinorPositiveSixThree :=
  fun D htie hprimitive _a _b hab =>
    pairGapMinor_pos_of_supportLawAt D htie hprimitive (hlaw D htie hprimitive) hab

/-- The law gives the selector, through the landed pair-minor route. -/
theorem genericDominatorSelectorSixThree_of_supportLaw (hlaw : SupportLawSixThree) :
    GenericDominatorSelectorSixThree :=
  genericDominatorSelectorSixThree_of_pairMinorPositive
    (pairMinorPositiveSixThree_of_supportLaw hlaw)

open scoped Classical in
/-- **SIXTEEN DOMINATORS.**  Under the law's conclusion at one primitive tie,
at least sixteen of the twenty triples dominate: the packing count spares at
most four dependent triples, and the law converts every other triple. -/
theorem sixteen_le_card_dominatingFamily_of_supportLawAt (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6))) :
    16 ≤ (dominatingFamily D 3).card := by
  have hsub : (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6)))
      \ dependentTripleFamily D ⊆ dominatingFamily D 3 := by
    intro T hT
    obtain ⟨hTmem, hTdep⟩ := Finset.mem_sdiff.mp hT
    obtain ⟨-, hTcard⟩ := Finset.mem_powersetCard.mp hTmem
    have hnotall : ¬ ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
        tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 := by
      intro hall
      exact hTdep ((mem_dependentTripleFamily_iff D T).mpr ⟨hTcard, hall⟩)
    push Not at hnotall
    obtain ⟨x, hxT, y, hyT, z, hzT, hxy, hxz, hyz, hbr⟩ := hnotall
    have hcardXYZ : ({x, y, z} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hTeq : T = ({x, y, z} : Finset (Fin 6)) := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hxT
        · rcases Finset.mem_insert.mp he with rfl | he
          · exact hyT
          · rw [Finset.mem_singleton.mp he]; exact hzT
      · rw [hTcard, hcardXYZ]
    have hdom := hlaw x y z hxy hxz hyz hbr
    rw [← hTeq] at hdom
    exact (mem_dominatingFamily_iff D 3 T).mpr ⟨hTcard, hdom⟩
  have htwenty : ((Finset.univ : Finset (Fin 6)).powersetCard 3).card = 20 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hdepSub : dependentTripleFamily D
      ⊆ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6))) := by
    rw [dependentTripleFamily]
    exact Finset.filter_subset _ _
  have hsdCard : ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 6)))
      \ dependentTripleFamily D).card
      = 20 - (dependentTripleFamily D).card := by
    rw [Finset.card_sdiff_of_subset hdepSub, htwenty]
  have hdep := card_dependentTripleFamily_le_four D hprimitive htie
  have hle := Finset.card_le_card hsub
  omega

/-! ## 5. Theorem D and the composition -/

/-- **THE CO-MINOR FAMILY (I′).**  The gap determinant of every INDEPENDENT
triple of a primitive `(6,3)` tie is nonnegative.  The determinant form of the
whitened co-minor family: the landed bridge
`Gtz.subsetSum_gapDet_eq_tripleGapDet` reads the same scalar as
`Gtz.tripleGapDet`.  OPEN. -/
def CoMinorNonnegSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det

/-- **THEOREM D.**  The two weak minor families give the support law.  An
independent triple has a nonnegative gap determinant by the co-minor family,
nonnegative pair minors by the pair family, and a free trace at the tie.  The
cubic criterion upgrades the three signs to domination. -/
theorem supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree) :
    SupportLawSixThree := by
  intro D htie hprimitive x y z hxy hxz hyz hbr
  exact dominates_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg D htie hxy hxz hyz
    (hminor D htie hprimitive x y hxy) (hminor D htie hprimitive x z hxz)
    (hminor D htie hprimitive y z hyz)
    (hco D htie hprimitive x y z hxy hxz hyz hbr)

/-- **THE HEADLINE.**  Weak nonnegativity in, strict positivity out: the two
nonnegative minor families force the tree's official strict target
`Gtz.PairMinorPositiveSixThree`.  Theorem D turns the families into the
support law, and the pincer turns the law into the strict pair statement. -/
theorem pairMinorPositiveSixThree_of_pairMinorNonneg_of_coMinorNonneg
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree) :
    PairMinorPositiveSixThree :=
  pairMinorPositiveSixThree_of_supportLaw
    (supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg hminor hco)

/-- The two weak families give the selector. -/
theorem genericDominatorSelectorSixThree_of_pairMinorNonneg_of_coMinorNonneg
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree) :
    GenericDominatorSelectorSixThree :=
  genericDominatorSelectorSixThree_of_supportLaw
    (supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg hminor hco)

/-- The two weak families, with the generic stratum, give the cell. -/
theorem gtzWeighted_six_three_of_pairMinorNonneg_of_coMinorNonneg_of_generic
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree)
    (hgeneric : GenericStratumClosedSixThree) : GtzWeighted 6 3 :=
  gtzWeighted_six_three_of_pairMinorNeZero_of_generic
    (pairMinorNeZeroSixThree_of_positive
      (pairMinorPositiveSixThree_of_pairMinorNonneg_of_coMinorNonneg hminor hco))
    hgeneric

end Gtz
