/-
# The totally singular variety: the equality locus of the co-minor family

**The object.**  Call a `(6,3)` design TOTALLY SINGULAR when every linearly
independent triple has gap determinant exactly zero:
`det (S_T − 1) = 0` whenever the triple bracket does not vanish
(`Gtz.TotallySingularSixThree`).  The rigidity ledger of the campaign says a
hypothetical primitive `(6,3)` tie under the support law IS such an object,
with at least sixteen of its twenty triples on the hypersurface.  This module
gives the object a name and lands its structure theory.

**The tie mechanism.**  At a tie a dominating triple has a positive
semidefinite gap that is not positive definite, so its determinant is zero
(`Gtz.det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates`, landed).  The
support law converts every independent triple into a dominator.  So the law's
conclusion at one primitive tie makes the design totally singular
(`Gtz.totallySingularSixThree_of_isTie_of_supportLawAt`), and the two open
weak minor families force total singularity at every primitive tie
(`Gtz.totallySingularSixThree_of_pairMinorNonneg_of_coMinorNonneg`).

**The converse.**  At a tie with nonnegative pair minors, total singularity
gives the law's conclusion back
(`Gtz.supportLawAt_of_isTie_of_totallySingular_of_pairGapMinor_nonneg`):
the equalities plus the weak pair signs recover domination.  On the tie
stratum the two descriptions coincide.

**No strict dominator, unconditionally.**  A totally singular design has NO
positively definite triple gap (`Gtz.not_posDef_gap_of_totallySingular`): a
strict dominator is independent by the landed bracket law, and independence
forces its determinant to zero.  So total singularity alone carries the
second tie clause, and ONE weakly dominating triple completes a tie
(`Gtz.isTie_of_totallySingular_of_dominates`).  Under the `(6,3)` cell every
totally singular design is a tie
(`Gtz.isTie_of_totallySingular_of_gtzWeighted`): on this variety, existence
of a dominator and the tie condition are the same question.

**The inhabitants.**  Both landed primitive `(5,3)` ties are totally singular
in the `(5,3)` sense (landed in `Gtz/Ties/FiveThreeMinorFamilies.lean`), and
parallel splitting transports the property up
(`Gtz.totallySingularSixThree_parallelSplitDesign`): an independent triple
upstairs is class-injective, its moment is the base moment, and the base
equality applies.  The two shipped `(6,3)` fixtures
`Gtz.uniformTieDesign_totallySingular` and
`Gtz.sixSplitDiamondDesign_totallySingular` are the instances.  EVERY known
totally singular `(6,3)` design is such a split.

**The volume-weighted dependency.**  At a totally singular design the mixed
characteristic polynomial vanishes at one
(`Gtz.mixedCharPoly_eval_one_eq_zero_of_totallySingular`): a dependent triple
has zero shadow mass, an independent one has zero gap determinant.  Through
the landed closed form `q(1) = 1 − A + B − C` this is the moment relation
`A − B + C = 1` (`Gtz.mixedMomentRelation_of_totallySingular`) — the
support-law shadow `Gtz.TieMixedRootOneSixThree` holds on the whole variety,
and the twenty defining equations carry one shadow-weighted syzygy.

**The field fence.**  The complex transport fails at the landed primitive
complex tie: the outside triple of `Gtz.cornerDesign` is independent with gap
determinant `−49/16` (`Gtz.not_complexTotallySingular_cornerDesign`).  Total
singularity at a positive-weight primitive tie is a REAL-ONLY phenomenon —
the same realness carrier the co-minor fence isolated, now in equality form.

## The measured geometry (256-bit census, 2026-08-27, this lane)

All seven owned fixtures pass `Σ tℓ = 3` and Parseval at `1e-77`; at every one
the independent-triple gap determinants vanish to `1e-75` while dependent
triples read `−8` and `−10` — the fixtures inhabit the variety exactly.  The
Jacobian of the vanishing-determinant system restricted to the Parseval
manifold (tangent dimension `17 = 24 − 7`, of which `3` are `O(3)` gauge, so
`14` moduli) has rank:

  * `9` at EVERY `(6,3)` fixture over its independent triples (out of 12, 12,
    10, 10, 12 equations at the five fixtures) — exactly the codimension of
    the tie stratum, with pivot gaps above `1e74`;
  * `12`–`13` over all twenty equations at the fixtures;
  * `14` (the full moduli dimension) over all twenty at generic Parseval
    points off the variety.

So at the split inhabitants the ≥ sixteen equations of the rigid object
collapse to NINE independent constraints, and the variety locally has the
dimension of the tie stratum itself.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Ties.FiveThreeMinorFamilies
import Gtz.Wave.SupportLawChain
import Gtz.Wave.PivotFourDominatingTriples
import Gtz.Wave.DependencyAtomCap
import Gtz.Wave.MixedPolyClosedForm
import Gtz.Wave.CoMinorFences
import Gtz.Quantitative.CauchyBinetLayerSum
import Gtz.Quantitative.UniformWeightTie
import Gtz.Quantitative.ExtremalBasisActivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix

/-! ## 1. The object -/

/-- **THE TOTALLY SINGULAR PREDICATE.**  Every linearly independent triple of
the design sits on the gap hypersurface: `det (S_T − 1) = 0` whenever the
triple bracket is nonzero.  The rigid object of the campaign's endgame — a
primitive `(6,3)` tie under the support law — satisfies this predicate, and
every landed real tie fixture satisfies it exactly. -/
def TotallySingularSixThree (D : WeightedDesign 6 3) : Prop :=
  ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
    tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
      (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det = 0

/-! ## 2. Repeated-slot brackets vanish -/

/-- A bracket with equal first and second slots is zero. -/
theorem tripleBracket_left_eq_mid (v w : Fin 3 → ℝ) : tripleBracket v v w = 0 := by
  rw [tripleBracket_eq]
  ring

/-- A bracket with equal first and third slots is zero. -/
theorem tripleBracket_left_eq_right (v w : Fin 3 → ℝ) : tripleBracket v w v = 0 := by
  rw [tripleBracket_eq]
  ring

/-- A bracket with equal second and third slots is zero. -/
theorem tripleBracket_mid_eq_right (v w : Fin 3 → ℝ) : tripleBracket w v v = 0 := by
  rw [tripleBracket_eq]
  ring

/-! ## 3. The tie mechanism: the support law forces total singularity -/

/-- **THE LAW'S CONCLUSION AT A TIE IS TOTAL SINGULARITY.**  A dominating
triple of a tie has a singular gap, and the law dominates every independent
triple.  Primitivity is not consumed: the law's conclusion at the single
design suffices. -/
theorem totallySingularSixThree_of_isTie_of_supportLawAt
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6))) :
    TotallySingularSixThree D := by
  intro x y z hxy hxz hyz hbr
  have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  exact det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie hcard
    (hlaw x y z hxy hxz hyz hbr)

/-- **THE SUPPORT LAW MAKES EVERY PRIMITIVE TIE TOTALLY SINGULAR.** -/
theorem totallySingularSixThree_of_supportLaw (hlaw : SupportLawSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    TotallySingularSixThree D :=
  totallySingularSixThree_of_isTie_of_supportLawAt D htie (hlaw D htie hprimitive)

/-- **THE TWO WEAK FAMILIES MAKE EVERY PRIMITIVE TIE TOTALLY SINGULAR.**  The
open inputs of the support-law chain land here: weak nonnegativity in, the
exact equality locus out. -/
theorem totallySingularSixThree_of_pairMinorNonneg_of_coMinorNonneg
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D) :
    TotallySingularSixThree D :=
  totallySingularSixThree_of_supportLaw
    (supportLawSixThree_of_pairMinorNonneg_of_coMinorNonneg hminor hco)
    D htie hprimitive

/-! ## 4. The converse at a tie, and the sixteen-fold equality -/

/-- **TOTAL SINGULARITY GIVES THE LAW BACK AT A TIE.**  With nonnegative pair
minors, an independent triple has zero determinant by total singularity, and
the landed cubic upgrade converts the three weak signs into domination.  On
the tie stratum with the weak pair family, the law's conclusion and total
singularity are the same predicate. -/
theorem supportLawAt_of_isTie_of_totallySingular_of_pairGapMinor_nonneg
    (D : WeightedDesign 6 3) (htie : IsTie D) (hts : TotallySingularSixThree D)
    (hminor : ∀ a b : Fin 6, a ≠ b → 0 ≤ pairGapMinor (D.atom a) (D.atom b)) :
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)) := by
  intro x y z hxy hxz hyz hbr
  exact dominates_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg D htie hxy hxz hyz
    (hminor x y hxy) (hminor x z hxz) (hminor y z hyz)
    (le_of_eq (hts x y z hxy hxz hyz hbr).symm)

open scoped Classical in
/-- **SIXTEEN TRIPLES ON THE HYPERSURFACE.**  At a primitive tie under the
law's conclusion, at least sixteen of the twenty triples have gap determinant
exactly zero: the landed dominator count supplies sixteen dominators, and the
tie makes each singular. -/
theorem sixteen_le_card_singularTriples_of_isTie_of_supportLawAt
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6))) :
    16 ≤ (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
      fun T => (subsetSum D T - 1).det = 0).card := by
  refine le_trans
    (sixteen_le_card_dominatingFamily_of_supportLawAt D htie hprimitive hlaw)
    (Finset.card_le_card ?_)
  intro T hT
  obtain ⟨hcard, hdom⟩ := (mem_dominatingFamily_iff D 3 T).mp hT
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
      det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie hcard hdom⟩

/-! ## 5. No strict dominator, and the tie completion -/

/-- **A TOTALLY SINGULAR DESIGN HAS NO STRICT TRIPLE DOMINATOR.**  A positive
definite gap dominates, a dominator has a nonzero bracket by the landed
bracket law, and then total singularity pins its determinant to zero against
positivity.  Total singularity alone carries the second tie clause. -/
theorem not_posDef_gap_of_totallySingular (D : WeightedDesign 6 3)
    (hts : TotallySingularSixThree D) {T : Finset (Fin 6)} (hcard : T.card = 3) :
    ¬ (subsetSum D T - 1).PosDef := by
  intro hpd
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hdom : Dominates D ({x, y, z} : Finset (Fin 6)) := hpd.posSemidef
  have hbr := tripleBracket_ne_zero_of_dominates D hxy hxz hyz hdom
  have hzero := hts x y z hxy hxz hyz hbr
  have hpos : (0 : ℝ) < (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det :=
    hpd.det_pos
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

/-- **ONE WEAK DOMINATOR COMPLETES A TIE.**  On the totally singular variety
the tie condition degenerates to bare existence of a dominating triple. -/
theorem isTie_of_totallySingular_of_dominates (D : WeightedDesign 6 3)
    (hts : TotallySingularSixThree D) {C : Finset (Fin 6)} (hcard : C.card = 3)
    (hdom : Dominates D C) : IsTie D :=
  ⟨⟨C, hcard, hdom⟩, fun _T hTcard => not_posDef_gap_of_totallySingular D hts hTcard⟩

/-- **UNDER THE CELL, EVERY TOTALLY SINGULAR DESIGN IS A TIE.**  The `(6,3)`
statement supplies the dominator, and total singularity refuses it strictness.
So the search for a primitive member of this variety and the search for a
primitive `(6,3)` tie are conditionally the same search. -/
theorem isTie_of_totallySingular_of_gtzWeighted (hgtz : GtzWeighted 6 3)
    (D : WeightedDesign 6 3) (hts : TotallySingularSixThree D) : IsTie D := by
  obtain ⟨C, hcard, hdom⟩ := hgtz D
  exact isTie_of_totallySingular_of_dominates D hts hcard hdom

/-! ## 6. Parallel splitting transports total singularity -/

/-- **THE SPLIT LIFT.**  If every independent triple of a base rank-three
design has a singular gap, then every parallel splitting of it into six labels
is totally singular: an independent triple upstairs cannot repeat a class, so
its moment is the base moment over the image classes. -/
theorem totallySingularSixThree_parallelSplitDesign {baseSize : ℕ}
    (base : WeightedDesign baseSize 3) (classOf : Fin 6 → Fin baseSize)
    (weight : Fin 6 → ℝ) (hsplit : IsParallelSplitting base classOf weight)
    (hbase : ∀ x y z : Fin baseSize, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (base.atom x) (base.atom y) (base.atom z) ≠ 0 →
        (subsetSum base ({x, y, z} : Finset (Fin baseSize)) - 1).det = 0) :
    TotallySingularSixThree (parallelSplitDesign base classOf weight hsplit) := by
  intro x y z hxy hxz hyz hbr
  have hcxy : classOf x ≠ classOf y := by
    intro heq
    apply hbr
    show tripleBracket (base.atom (classOf x)) (base.atom (classOf y))
      (base.atom (classOf z)) = 0
    rw [heq]
    exact tripleBracket_left_eq_mid _ _
  have hcxz : classOf x ≠ classOf z := by
    intro heq
    apply hbr
    show tripleBracket (base.atom (classOf x)) (base.atom (classOf y))
      (base.atom (classOf z)) = 0
    rw [heq]
    exact tripleBracket_left_eq_right _ _
  have hcyz : classOf y ≠ classOf z := by
    intro heq
    apply hbr
    show tripleBracket (base.atom (classOf x)) (base.atom (classOf y))
      (base.atom (classOf z)) = 0
    rw [heq]
    exact tripleBracket_mid_eq_right _ _
  have hinj : Set.InjOn classOf (({x, y, z} : Finset (Fin 6)) : Set (Fin 6)) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd hab hcxy
        | exact absurd hab.symm hcxy
        | exact absurd hab hcxz
        | exact absurd hab.symm hcxz
        | exact absurd hab hcyz
        | exact absurd hab.symm hcyz
  have himage : ({x, y, z} : Finset (Fin 6)).image classOf
      = ({classOf x, classOf y, classOf z} : Finset (Fin baseSize)) := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [subsetSum_parallelSplitDesign_of_injOn base classOf weight hsplit hinj, himage]
  exact hbase (classOf x) (classOf y) (classOf z) hcxy hcxz hcyz hbr

/-- **THE UNIFORM-WEIGHT FIXTURE IS TOTALLY SINGULAR.**  The split lift over
the `(5,3)` parent, whose independent-triple equality is landed. -/
theorem uniformTieDesign_totallySingular :
    TotallySingularSixThree uniformTieDesign :=
  totallySingularSixThree_parallelSplitDesign uniformTieParentDesign
    uniformTieClassOf uniformTieWeight uniformTie_isParallelSplitting
    fun _x _y _z hxy hxz hyz hbr =>
      uniformTieParent_gapDet_eq_zero_of_tripleBracket_ne_zero hxy hxz hyz hbr

/-- **THE SPLIT DIAMOND IS TOTALLY SINGULAR.**  The split lift over the
diamond primitive, whose independent-triple equality is landed. -/
theorem sixSplitDiamondDesign_totallySingular :
    TotallySingularSixThree sixSplitDiamondDesign :=
  totallySingularSixThree_parallelSplitDesign diamondDesign
    sixIntoFiveDiamond sixSplitDiamondWeight sixSplitDiamond_isParallelSplitting
    fun _x _y _z hxy hxz hyz hbr =>
      diamondDesign_gapDet_eq_zero_of_tripleBracket_ne_zero hxy hxz hyz hbr

/-! ## 7. The shadow-weighted syzygy: `q(1) = 0` on the variety -/

/-- **THE MIXTURE VANISHES AT ONE.**  Each of the twenty terms of
`Gtz.mixedCharPoly` dies at a totally singular design: a dependent triple has
zero shadow determinant, an independent one has zero gap determinant.  This is
the one volume-weighted linear dependency among the twenty defining equations
of the variety, in kernel form. -/
theorem mixedCharPoly_eval_one_eq_zero_of_totallySingular (D : WeightedDesign 6 3)
    (hts : TotallySingularSixThree D) : (mixedCharPoly D).eval 1 = 0 := by
  rw [mixedCharPoly_eval D 1]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hcard : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  by_cases hbr : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0
  · rw [shadowDeterminant_eq_weightProduct_mul_detSubsetSum D hcard,
      det_subsetSum_triple D hxy hxz hyz, hbr]
    ring
  · have hzero := hts x y z hxy hxz hyz hbr
    have hneg : Matrix.scalar (Fin 3) (1 : ℝ)
        - subsetSum D ({x, y, z} : Finset (Fin 6))
        = -(subsetSum D ({x, y, z} : Finset (Fin 6)) - 1) := by
      rw [map_one, neg_sub]
    rw [hneg, Matrix.det_neg, hzero, mul_zero, mul_zero]

/-- **THE MOMENT RELATION HOLDS ON THE VARIETY**: `A − B + C = 1` at every
totally singular design, by the landed closed form `q(1) = 1 − A + B − C`.
The support-law shadow `Gtz.TieMixedRootOneSixThree` is therefore a theorem on
the totally singular locus — its open content is exactly the ties OFF the
variety. -/
theorem mixedMomentRelation_of_totallySingular (D : WeightedDesign 6 3)
    (hts : TotallySingularSixThree D) :
    mixedTraceMoment D - mixedAreaMoment D + mixedVolumeMoment D = 1 := by
  have hclosed := mixedCharPoly_eval_one_closedForm D
  rw [mixedCharPoly_eval_one_eq_zero_of_totallySingular D hts] at hclosed
  linarith

/-! ## 8. The field fence: total singularity is real-only -/

/-- **THE COMPLEX TRANSPORT** of total singularity: every independent triple
of a complex `(6,3)` design has a singular Hermitian gap (the determinant of a
Hermitian matrix is real, so the real part carries the value). -/
def ComplexTotallySingularSixThree (D : ComplexWeightedDesign 6 3) : Prop :=
  ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
    (Matrix.of ![D.atom x, D.atom y, D.atom z]).det ≠ 0 →
      (((∑ c ∈ ({x, y, z} : Finset (Fin 6)), complexAtom (D.atom c)) - 1).det).re = 0

/-- **THE FENCE.**  The landed primitive complex tie is NOT totally singular:
its outside triple is independent with gap determinant `−49/16`.  The weights
of `Gtz.cornerDesign` are strictly positive, so total singularity at a
positive-weight primitive tie separates the fields on its own — realness in
equality form, sharper than the inequality fence of the co-minor family. -/
theorem not_complexTotallySingular_cornerDesign :
    ¬ ComplexTotallySingularSixThree cornerDesign := by
  intro hts
  have hdet := hts 3 4 5 (by decide) (by decide) (by decide)
    (by rw [cornerDesign_atom]; exact cornerOutside_bracket_ne_zero)
  rw [cornerDesign_atom, cornerOutside_gap_det] at hdet
  norm_num at hdet

/-! ## 9. The splits-only conjecture, with the measured numbers -/

/-- **THE SPLITS-ONLY CONJECTURE (OPEN).**  Every totally singular `(6,3)`
design carries a parallel pair: the totally singular variety has NO primitive
member.  This is the dimension-count endgame of the campaign as one Prop, and
by `Gtz.hingeHoldsAtSize_six_three_of_pairMinorNonneg_of_coMinorNonneg_of_splitsOnly`
it upgrades the two weak minor families to the hinge itself.

MEASUREMENT (this lane, 2026-08-27, 256-bit `BigFloat` Levenberg–Marquardt on
the residual systems, about 2600 descents; every number below is a
measurement, not a theorem).  The vanishing-determinant system puts 16 to 20
equations on the 14-dimensional `(6,3)` moduli (24 coordinates, Parseval 6
plus weight-sum 1, minus the 3-dimensional gauge), and its measured Jacobian
rank on the Parseval tangent is:

  * `14` — FULL — at random Parseval points (3 of 3 trials, pivot gaps
    above `1e74`), so the system is overdetermined by two or more equations
    wherever the Jacobian stays generic;
  * `9` at all five owned split fixtures — exactly the tie-stratum
    codimension, so the variety there is locally the 5-dimensional split-tie
    stratum and nothing more;
  * `6` of 8 equations at both primitive `(5,3)` inhabitants (10-dim moduli),
    where the variety IS inhabited and 4-dimensional.

The syzygy count behind those ranks: the shadow vector
`T ↦ (∏_{c ∈ T} t_c) · det S_T` annihilates the restricted Jacobian at EVERY
fixture (`|shadowᵀ·J·N|∞ ≤ 6e-75`, exactly zero at the antipodal tetrahedron)
— the tangential form of the landed
`Gtz.mixedCharPoly_eval_one_eq_zero_of_totallySingular` — and at the two
fixtures with exactly one dependency that dependency IS the shadow vector.
The extra dependencies at the doubled-class fixtures are copy alternations of
the split, and both `(5,3)` primitives carry one further alternating syzygy
through the label holding the two circuits.

The search verdict: mode A (all twenty determinants) found NO zero in 780
runs, barrier or not, best stall `3.4e-1`; mode B (the definition's system)
found zeros ONLY at parallel collapses (`minX ≤ 1e-13`, most at `1e-76`);
seeded a distance `0.01` from `Gtz.uniformTieDesign` the descent returns to
the split variety at residual `5e-63`; and seeded beside all three split
fixtures with the non-parallel barrier active, every descent sits back on the
split and pays the FULL barrier price (`|r|∞ = κδ` exactly, `minX ≈ 1e-76`,
24 seeds per fixture-δ, three fixtures, two δ) — no primitive branch attaches at any split fixture. -/
def TotallySingularSplitsOnlySixThree : Prop :=
  ∀ D : WeightedDesign 6 3, TotallySingularSixThree D → HasParallelPair D

/-- **THE CONJECTURE CLOSES THE HINGE.**  The two weak minor families make a
primitive tie totally singular, and the splits-only conjecture then hands it a
parallel pair against its own primitivity.  So `(I) + (I′) + splits-only`
produce `Gtz.HingeHoldsAtSize 6 3` — every `(6,3)` tie carries a parallel
pair — which is the campaign's live endgame under the honesty gate. -/
theorem hingeHoldsAtSize_six_three_of_pairMinorNonneg_of_coMinorNonneg_of_splitsOnly
    (hminor : PairMinorNonnegSixThree) (hco : CoMinorNonnegSixThree)
    (honly : TotallySingularSplitsOnlySixThree) : HingeHoldsAtSize 6 3 := by
  intro D htie
  by_cases hprimitive : IsPrimitiveDesign D
  · exact honly D (totallySingularSixThree_of_pairMinorNonneg_of_coMinorNonneg
      hminor hco D htie hprimitive)
  · rw [isPrimitiveDesign_iff_not_hasParallelPair] at hprimitive
    exact not_not.mp hprimitive

end Gtz
