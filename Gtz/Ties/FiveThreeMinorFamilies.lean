/-
# The two minor families at `(5,3)`: the chain, the bridge, and the inhabited ground truth

The `(6,3)` support-law chain (`Gtz/Wave/SupportLawChain.lean`) reduces the cell
to two weak nonnegativity families at primitive ties.  At `(6,3)` primitive ties
are conjecturally nonexistent, so every statement there is vacuous-or-killing.
At `(5,3)` primitive ties EXIST: `Gtz.diamondDesign` and
`Gtz.uniformTieParentDesign` are landed, exact, primitive `(5,3)` ties.  This
module states the two `(5,3)` families, lands the full reduction chain one size
down, reads the co-minor family through the landed complement bridge, proves the
`(5,3)` defect dichotomy, and evaluates EVERYTHING exactly at the two fixtures.

## The chain (station one, one size down)

* `Gtz.fiveThree_trace_gap_nonneg_of_isTie` — the trace of every triple gap of a
  `(5,3)` tie is nonnegative, from the landed unconditional leverage floor
  `Gtz.leverage_one_le_of_isTie_fiveThree`.
* `Gtz.fiveThree_dominates_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg` —
  the upgrade: three nonnegative pair minors and a nonnegative gap determinant
  give domination at a tie.
* `Gtz.fiveThree_gapDet_nonpos_of_isTie_of_pairGapMinor_nonneg` and
  `Gtz.fiveThree_gapDet_eq_zero_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg`
  — the determinant cap and the exact zero: the two hypothesis families live on
  the hypersurface `det(S_T − 1) = 0`, triple by triple.
* `Gtz.supportLawFiveThree_of_pairMinorNonneg_of_coMinorNonneg` — Theorem D at
  `(5,3)`: the two weak families give the support law.

## The bridge (the complement of a triple is a PAIR)

At `(5,3)` the landed size-generic bridge `Gtz.det_totalGap_mul_coPairMinor`
reads the gap determinant of a triple as `det(totalGap) · coPairMinor` of the
complementary pair.  `Gtz.fiveThree_gapDet_nonneg_iff_coPairMinor_nonneg` turns
the co-minor family `(I′)₅₃` into a sign statement about WHITENED PAIR MINORS,
with no matrix inverse in the statement.

## The defect dichotomy (the `(5,3)` shape of the coplanar cap)

The `(6,3)` strict defect law consumes the coplanar cap.  At `(5,3)` the sharp
statement needs NO tie and NO primitivity:

* `Gtz.pairDefect_eq_of_forall_orthogonal` — the CONVERSE of the landed
  equality case: a common orthogonal for the complement forces equality.  With
  the landed forward half this makes the equality case an exact dichotomy.
* `Gtz.fiveThree_pairDefect_eq_iff_tripleBracket_eq_zero` — at `(5,3)`,
  equality in the pair defect law holds at a pair EXACTLY when the
  complementary triple is dependent.
* `Gtz.fiveThree_pairDefect_lt_of_tripleBracket_ne_zero` — the strict `(5,3)`
  defect law at independent complements, free of any tie hypothesis.

## The ground truth at the two fixtures (exact, kernel-checked)

Both landed primitive `(5,3)` ties satisfy BOTH families, and they saturate the
co-minor family:

* every pair minor is strictly positive — `2/3, 5/3, 20/3` at the parent,
  `3/4, 2, 9/2` at the diamond;
* every INDEPENDENT triple has gap determinant EXACTLY zero — the co-minor
  family holds with equality at every inhabitant, so no strict co-minor route
  can exist;
* both dependent triples of each fixture have gap determinant EXACTLY `−10`;
* both fixtures satisfy the support law's conclusion —
  `Gtz.uniformTieParent_supportLawAt`, `Gtz.diamondDesign_supportLawAt` — the
  first inhabited instances of a support law at primitive ties of any size;
* the shares obey `s_c + t_c < 1` (the `(5,3)` reading of
  `Gtz.ShareWeightLawSixThree`) and the five-set share floor
  `t_c < 1 − s_p` at every label pair.

## The named obstruction

The `(6,3)` pincer converts the weak families into STRICT pair-minor positivity
by counting: three dominators through every pair against a cap of two at a
vanishing minor.  At `(5,3)` a pair has only THREE completions, so the same
count gives two dominators against the same cap of two — NOT decisive.  The
strict positivity measured at both fixtures is therefore invisible to the
counting pincer at `(5,3)`; only the weak families and the support law
transport.  CLOSED: both `(5,3)` families and the support law are theorems —
`Gtz.pairMinorNonnegFiveThree_holds`, `Gtz.coMinorNonnegFiveThree_holds` and
`Gtz.supportLawFiveThree_holds` in `Gtz.Ties.RankTwoTieStructure`, through the
rank-two descent of `Gtz.Ties.FiveThreeRankTwoDescent`.  What this module adds
is that at `(5,3)` they are statements about inhabited objects.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Design.LeverageBound
import Gtz.Design.StratumEmptinessLedger
import Gtz.Ties.CorankOneTieCriterion
import Gtz.Quantitative.ExpectedCharPolynomial
import Gtz.Quantitative.UniformWeightTie
import Gtz.Quantitative.ExtremalBasisActivity
import Gtz.Wave.SupportLawChain
import Gtz.Wave.ComplementGapChain
import Gtz.Wave.PairDefectLaw
import Gtz.Wave.DependencyAtomCap
import Gtz.Wave.DiamondStratumCensus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. Station one of the chain, one size down -/

/-- **The trace law at `(5,3)`.**  Every triple gap of a `(5,3)` tie has
nonnegative trace: the landed unconditional leverage floor puts every atom at
leverage at least one, so a triple's leverages sum to at least three. -/
theorem fiveThree_trace_gap_nonneg_of_isTie (D : WeightedDesign 5 3) (htie : IsTie D)
    {selected : Finset (Fin 5)} (hcard : selected.card = 3) :
    0 ≤ Matrix.trace (subsetSum D selected - 1) := by
  have hfloor := leverage_one_le_of_isTie_fiveThree D htie
  have hsum : (3 : ℝ) ≤ ∑ atomLabel ∈ selected, leverageOf (D.atom atomLabel) := by
    have hconst : ∑ _atomLabel ∈ selected, (1 : ℝ) = 3 := by
      rw [Finset.sum_const, hcard]; norm_num
    rw [← hconst]
    exact Finset.sum_le_sum fun atomLabel _ => hfloor atomLabel
  rw [Matrix.trace_sub, trace_subsetSum, Matrix.trace_one, Fintype.card_fin]
  push_cast
  linarith

/-- **The upgrade at `(5,3)`.**  At a `(5,3)` tie, a triple whose three pair
minors are nonnegative and whose gap determinant is nonnegative DOMINATES.  The
trace is free at the tie, the second invariant is the pair-minor sum, and the
landed cubic criterion reads the three signs. -/
theorem fiveThree_dominates_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg
    (D : WeightedDesign 5 3) (htie : IsTie D) {x y z : Fin 5}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hminorXY : 0 ≤ pairGapMinor (D.atom x) (D.atom y))
    (hminorXZ : 0 ≤ pairGapMinor (D.atom x) (D.atom z))
    (hminorYZ : 0 ≤ pairGapMinor (D.atom y) (D.atom z))
    (hdet : 0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1).det) :
    Dominates D ({x, y, z} : Finset (Fin 5)) := by
  have hcard : ({x, y, z} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have htrace := fiveThree_trace_gap_nonneg_of_isTie D htie hcard
  have hsecond : 0 ≤ secondInvariantOfThree
      (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1) := by
    rw [secondInvariantOfThree_gap_eq_pairGapMinor_sum D hxy hxz hyz]
    linarith
  rw [Matrix.trace_fin_three] at htrace
  simp only [secondInvariantOfThree] at hsecond
  exact posSemidef_three_of_elementarySymmetric
    (subsetSum_sub_one_transpose D ({x, y, z} : Finset (Fin 5))) htrace hsecond hdet

/-- **The disjunction at `(5,3)`.**  At a tie each of the ten gaps has a
strictly negative second invariant or a nonpositive determinant: the third
possibility is a positive definite gap, which the tie forbids. -/
theorem fiveThree_secondInvariant_neg_or_det_nonpos_of_isTie (D : WeightedDesign 5 3)
    (htie : IsTie D) {selected : Finset (Fin 5)} (hcard : selected.card = 3) :
    secondInvariantThree (subsetSum D selected - 1) < 0
      ∨ (subsetSum D selected - 1).det ≤ 0 := by
  by_contra hboth
  push Not at hboth
  exact htie.2 selected hcard
    (posDef_gap_of_positiveInvariants D selected
      (fiveThree_trace_gap_nonneg_of_isTie D htie hcard) hboth.1 hboth.2)

/-- **The determinant cap at `(5,3)`.**  A triple of a `(5,3)` tie whose three
pair minors are nonnegative has a NONPOSITIVE gap determinant. -/
theorem fiveThree_gapDet_nonpos_of_isTie_of_pairGapMinor_nonneg
    (D : WeightedDesign 5 3) (htie : IsTie D) {x y z : Fin 5}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hminorXY : 0 ≤ pairGapMinor (D.atom x) (D.atom y))
    (hminorXZ : 0 ≤ pairGapMinor (D.atom x) (D.atom z))
    (hminorYZ : 0 ≤ pairGapMinor (D.atom y) (D.atom z)) :
    (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1).det ≤ 0 := by
  have hcard : ({x, y, z} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  rcases fiveThree_secondInvariant_neg_or_det_nonpos_of_isTie D htie hcard with
    hneg | hnonpos
  · exfalso
    rw [secondInvariantThree_eq_secondInvariantOfThree,
      secondInvariantOfThree_gap_eq_pairGapMinor_sum D hxy hxz hyz] at hneg
    linarith
  · exact hnonpos

/-- **The exact zero at `(5,3)`.**  Nonnegative pair minors and a nonnegative
gap determinant pin the determinant to zero: the two hypothesis families live
on the hypersurface `det(S_T − 1) = 0`, triple by triple. -/
theorem fiveThree_gapDet_eq_zero_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg
    (D : WeightedDesign 5 3) (htie : IsTie D) {x y z : Fin 5}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hminorXY : 0 ≤ pairGapMinor (D.atom x) (D.atom y))
    (hminorXZ : 0 ≤ pairGapMinor (D.atom x) (D.atom z))
    (hminorYZ : 0 ≤ pairGapMinor (D.atom y) (D.atom z))
    (hdet : 0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1).det) :
    (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1).det = 0 :=
  le_antisymm
    (fiveThree_gapDet_nonpos_of_isTie_of_pairGapMinor_nonneg D htie hxy hxz hyz
      hminorXY hminorXZ hminorYZ) hdet

/-! ## 2. The two families and Theorem D at `(5,3)` -/

/-- **The pair family `(I)₅₃`.**  At a primitive `(5,3)` tie, every pair minor
is nonnegative.  Holds STRICTLY at both landed fixtures.  CLOSED:
`Gtz.pairMinorNonnegFiveThree_holds` in `Gtz.Ties.RankTwoTieStructure`, with
the strict form `Gtz.pairGapMinor_pos_of_isTie_fiveThree`. -/
def PairMinorNonnegFiveThree : Prop :=
  ∀ D : WeightedDesign 5 3, IsTie D → IsPrimitiveDesign D →
    ∀ a b : Fin 5, a ≠ b → 0 ≤ pairGapMinor (D.atom a) (D.atom b)

/-- **The co-minor family `(I′)₅₃`.**  At a primitive `(5,3)` tie, every
INDEPENDENT triple has a nonnegative gap determinant.  Holds with EQUALITY at
both landed fixtures.  CLOSED: `Gtz.coMinorNonnegFiveThree_holds` in
`Gtz.Ties.RankTwoTieStructure`, with the exact zero
`Gtz.fiveThree_gapDet_eq_zero_of_isTie`. -/
def CoMinorNonnegFiveThree : Prop :=
  ∀ D : WeightedDesign 5 3, IsTie D → IsPrimitiveDesign D →
    ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1).det

/-- **The support law at `(5,3)`.**  At a primitive `(5,3)` tie, every
independent triple dominates.  Its conclusion is INHABITED at the two landed
fixtures, unlike the vacuous-or-killing `(6,3)` analogue.  CLOSED:
`Gtz.supportLawFiveThree_holds` in `Gtz.Ties.RankTwoTieStructure`. -/
def SupportLawFiveThree : Prop :=
  ∀ D : WeightedDesign 5 3, IsTie D → IsPrimitiveDesign D →
    ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 5))

/-- **Theorem D at `(5,3)`.**  The two weak minor families give the support
law, through the trace law and the cubic criterion. -/
theorem supportLawFiveThree_of_pairMinorNonneg_of_coMinorNonneg
    (hminor : PairMinorNonnegFiveThree) (hco : CoMinorNonnegFiveThree) :
    SupportLawFiveThree := by
  intro D htie hprimitive x y z hxy hxz hyz hbr
  exact fiveThree_dominates_of_isTie_of_pairGapMinor_nonneg_of_gapDet_nonneg D htie
    hxy hxz hyz
    (hminor D htie hprimitive x y hxy) (hminor D htie hprimitive x z hxz)
    (hminor D htie hprimitive y z hyz)
    (hco D htie hprimitive x y z hxy hxz hyz hbr)

/-! ## 3. The complement bridge: the co-minor family is a whitened pair sign -/

/-- The complement of a triple of `Fin 5` is a pair. -/
theorem fiveThree_compl_pair {x y z : Fin 5} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ d e : Fin 5, d ≠ e ∧ ({x, y, z} : Finset (Fin 5))ᶜ = {d, e} := by
  have hcardT : ({x, y, z} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hcard : (({x, y, z} : Finset (Fin 5))ᶜ).card = 2 := by
    rw [Finset.card_compl, hcardT, Fintype.card_fin]
  obtain ⟨d, e, hde, hpair⟩ := Finset.card_eq_two.mp hcard
  exact ⟨d, e, hde, hpair⟩

/-- **The bridge at `(5,3)`.**  The gap determinant of a triple is
`det(totalGap)` times the co-pair minor of the complementary pair — the landed
size-generic complement law, read at the one size where the complement of a
triple is a pair. -/
theorem fiveThree_gapDet_eq_det_totalGap_mul_coPairMinor (D : WeightedDesign 5 3)
    {x y z d e : Fin 5} (hde : d ≠ e)
    (hcompl : ({x, y, z} : Finset (Fin 5))ᶜ = {d, e}) :
    (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1).det
      = (totalGap D).det * coPairMinor D d e := by
  have hbridge := det_totalGap_mul_coPairMinor D (by norm_num) hde
  rw [← hcompl, compl_compl] at hbridge
  exact hbridge.symm

/-- **The sign reading.**  The co-minor family at a triple is EXACTLY the
nonnegativity of the whitened minor of the complementary pair: `totalGap` is
positive definite, so its determinant is a positive factor. -/
theorem fiveThree_gapDet_nonneg_iff_coPairMinor_nonneg (D : WeightedDesign 5 3)
    {x y z d e : Fin 5} (hde : d ≠ e)
    (hcompl : ({x, y, z} : Finset (Fin 5))ᶜ = {d, e}) :
    0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1).det
      ↔ 0 ≤ coPairMinor D d e := by
  rw [fiveThree_gapDet_eq_det_totalGap_mul_coPairMinor D hde hcompl]
  have hpos : 0 < (totalGap D).det := (posDef_totalGap D (by norm_num)).det_pos
  constructor
  · intro hprod
    by_contra hneg
    push Not at hneg
    nlinarith
  · intro hminor
    exact mul_nonneg hpos.le hminor

/-! ## 4. The defect dichotomy: the `(5,3)` shape of the coplanar cap

The landed `Gtz.exists_orthogonal_of_pairDefect_eq` reads equality in the pair
defect law as a common orthogonal for the complement.  The converse below makes
the equality case an exact dichotomy at every size, and at `(5,3)` the
complement is a TRIPLE, so the dichotomy reads as one bracket sign. -/

/-- **THE CONVERSE OF THE EQUALITY CASE.**  A nonzero vector orthogonal to
every atom outside the pair `{c, d}` forces EQUALITY in the pair defect law at
`{c, d}`.  The scaled readings of that vector are a nonzero fixed point of the
projection form supported on the pair, so the pair block of `1 − P` is
singular.  No tie and no primitivity. -/
theorem pairDefect_eq_of_forall_orthogonal (D : WeightedDesign m k) {c d : Fin m}
    (hcd : c ≠ d) {normal : Fin k → ℝ} (hnormalNe : normal ≠ 0)
    (horth : ∀ e : Fin m, e ≠ c → e ≠ d → D.atom e ⬝ᵥ normal = 0) :
    D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2
      = (1 - atomShare D c) * (1 - atomShare D d) := by
  classical
  set readings : Fin m → ℝ := scaledAtomRows D *ᵥ normal with hreadings
  have hread : ∀ e : Fin m, readings e
      = Real.sqrt (D.weight e) * (D.atom e ⬝ᵥ normal) := by
    intro e
    rw [hreadings]
    show (fun j => scaledAtomRows D e j) ⬝ᵥ normal = _
    simp only [scaledAtomRows_row, Pi.smul_apply, smul_eq_mul, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hoff : ∀ e : Fin m, e ≠ c → e ≠ d → readings e = 0 := by
    intro e hec hed
    rw [hread e, horth e hec hed, mul_zero]
  -- the readings vector is nonzero: an all-zero reading kills the normal
  have hreadingsNe : readings ≠ 0 := by
    intro hzero
    have hallzero : ∀ e : Fin m, D.atom e ⬝ᵥ normal = 0 := by
      intro e
      have hentry : readings e = 0 := by rw [hzero]; rfl
      rw [hread e] at hentry
      rcases mul_eq_zero.mp hentry with hsqrt | hdot
      · exact absurd hsqrt (ne_of_gt (Real.sqrt_pos.mpr (D.weight_pos e)))
      · exact hdot
    have hrepro := parseval_reproduces D normal
    have hzerosum : ∑ e, (D.weight e * (D.atom e ⬝ᵥ normal)) • D.atom e = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [hallzero e, mul_zero, zero_smul]
    rw [hzerosum] at hrepro
    exact hnormalNe hrepro.symm
  -- the readings vector is a fixed point of the projection form
  have hfix : projectionOfDesign D *ᵥ readings = readings := by
    rw [hreadings, Matrix.mulVec_mulVec]
    congr 1
    show scaledAtomRows D * (scaledAtomRows D)ᵀ * scaledAtomRows D = scaledAtomRows D
    rw [Matrix.mul_assoc, transpose_mul_scaledAtomRows, Matrix.mul_one]
  have hker : (1 - projectionOfDesign D) *ᵥ readings = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  -- restrict to the pair block
  set pairVec : Fin 2 → ℝ := ![readings c, readings d] with hpairVec
  have hpairVecNe : pairVec ≠ 0 := by
    intro hzero
    apply hreadingsNe
    funext e
    by_cases hec : e = c
    · subst hec
      have := congrFun hzero 0
      simpa [hpairVec] using this
    · by_cases hed : e = d
      · subst hed
        have := congrFun hzero 1
        simpa [hpairVec] using this
      · exact hoff e hec hed
  have hblockRow : ∀ p : Fin m,
      ((1 - projectionOfDesign D) *ᵥ readings) p
        = (1 - projectionOfDesign D) p c * readings c
          + (1 - projectionOfDesign D) p d * readings d := by
    intro p
    show (fun j => (1 - projectionOfDesign D) p j) ⬝ᵥ readings = _
    rw [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ ({c, d} : Finset (Fin m)))
      (fun e _ he => ?_)]
    · rw [Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
    · have hec : e ≠ c := fun h => he (by rw [h]; exact Finset.mem_insert_self c {d})
      have hed : e ≠ d := fun h =>
        he (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
      rw [hoff e hec hed, mul_zero]
  set blockM : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - (projectionOfDesign D).submatrix ![c, d] ![c, d]
    with hblockM
  have hentry00 : blockM 0 0 = 1 - projectionOfDesign D c c := by
    rw [hblockM, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.submatrix_apply]
    simp
  have hentry01 : blockM 0 1 = -(projectionOfDesign D c d) := by
    rw [hblockM, Matrix.sub_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.submatrix_apply]
    simp
  have hentry10 : blockM 1 0 = -(projectionOfDesign D d c) := by
    rw [hblockM, Matrix.sub_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.submatrix_apply]
    simp
  have hentry11 : blockM 1 1 = 1 - projectionOfDesign D d d := by
    rw [hblockM, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.submatrix_apply]
    simp
  have hkerC : (1 - projectionOfDesign D c c) * readings c
      + -(projectionOfDesign D c d) * readings d = 0 := by
    have hkerAt : ((1 - projectionOfDesign D) *ᵥ readings) c = 0 := by rw [hker]; rfl
    rw [hblockRow c, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.sub_apply,
      Matrix.one_apply_ne hcd] at hkerAt
    linarith
  have hkerD : -(projectionOfDesign D d c) * readings c
      + (1 - projectionOfDesign D d d) * readings d = 0 := by
    have hkerAt : ((1 - projectionOfDesign D) *ᵥ readings) d = 0 := by rw [hker]; rfl
    rw [hblockRow d, Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hcd),
      Matrix.sub_apply, Matrix.one_apply_eq] at hkerAt
    linarith
  have hblock : blockM *ᵥ pairVec = 0 := by
    funext slot
    have hexpand : (blockM *ᵥ pairVec) slot
        = blockM slot 0 * readings c + blockM slot 1 * readings d := by
      show (fun j => blockM slot j) ⬝ᵥ pairVec = _
      rw [dotProduct, Fin.sum_univ_two, hpairVec]
      simp
    show (blockM *ᵥ pairVec) slot = 0
    rw [hexpand]
    by_cases hslot : slot = 0
    · subst hslot
      rw [hentry00, hentry01]
      exact hkerC
    · rw [Fin.eq_one_of_ne_zero slot hslot, hentry10, hentry11]
      exact hkerD
  have hdetzero : blockM.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨pairVec, hpairVecNe, hblock⟩
  rw [hblockM] at hdetzero
  rw [det_one_sub_pairSubmatrix_projectionOfDesign D c d] at hdetzero
  linarith

/-- **THE DICHOTOMY.**  Equality in the pair defect law at `{c, d}` holds
exactly when SOME nonzero vector is orthogonal to every atom outside the pair.
Both halves are tie-free: the forward half is the landed equality case, the
backward half is the converse above. -/
theorem pairDefect_eq_iff_exists_orthogonal (D : WeightedDesign m k) {c d : Fin m}
    (hcd : c ≠ d) :
    D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2
        = (1 - atomShare D c) * (1 - atomShare D d)
      ↔ ∃ normal : Fin k → ℝ, normal ≠ 0
          ∧ ∀ e : Fin m, e ≠ c → e ≠ d → D.atom e ⬝ᵥ normal = 0 := by
  constructor
  · exact exists_orthogonal_of_pairDefect_eq D hcd
  · rintro ⟨normal, hne, horth⟩
    exact pairDefect_eq_of_forall_orthogonal D hcd hne horth

/-- **THE `(5,3)` READING.**  At `(5,3)` the complement of a pair is a TRIPLE,
and a common orthogonal for three vectors of `ℝ³` is exactly a vanishing
bracket.  Equality in the pair defect law at the pair `{c, d}` holds exactly
when the complementary triple `{x, y, z}` is DEPENDENT.  No tie, no
primitivity: this is the `(5,3)` shape of the statement whose `(6,3)` strict
form consumes the coplanar cap. -/
theorem fiveThree_pairDefect_eq_iff_tripleBracket_eq_zero (D : WeightedDesign 5 3)
    {c d x y z : Fin 5} (hcd : c ≠ d)
    (hxc : x ≠ c) (hxd : x ≠ d) (hyc : y ≠ c) (hyd : y ≠ d)
    (hzc : z ≠ c) (hzd : z ≠ d)
    (hcover : ∀ e : Fin 5, e ≠ c → e ≠ d → e = x ∨ e = y ∨ e = z) :
    D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2
        = (1 - atomShare D c) * (1 - atomShare D d)
      ↔ tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 := by
  have hrows : ∀ (v : Fin 3 → ℝ),
      (Matrix.of ![D.atom x, D.atom y, D.atom z]) *ᵥ v
        = ![D.atom x ⬝ᵥ v, D.atom y ⬝ᵥ v, D.atom z ⬝ᵥ v] := by
    intro v
    funext slot
    fin_cases slot <;>
      simp [Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  rw [pairDefect_eq_iff_exists_orthogonal D hcd]
  constructor
  · rintro ⟨normal, hne, horth⟩
    have hMv : (Matrix.of ![D.atom x, D.atom y, D.atom z]) *ᵥ normal = 0 := by
      rw [hrows]
      funext slot
      fin_cases slot
      · simpa using horth x hxc hxd
      · simpa using horth y hyc hyd
      · simpa using horth z hzc hzd
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨normal, hne, hMv⟩
  · intro hbr
    obtain ⟨normal, hne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hbr
    refine ⟨normal, hne, fun e hec hed => ?_⟩
    rw [hrows] at hMv
    rcases hcover e hec hed with rfl | rfl | rfl
    · have hslot := congrFun hMv 0
      simpa using hslot
    · have hslot := congrFun hMv 1
      simpa using hslot
    · have hslot := congrFun hMv 2
      simpa using hslot

/-- **THE STRICT `(5,3)` DEFECT LAW.**  At a pair whose complementary triple is
independent, the pair defect inequality is STRICT — with no tie and no
primitivity hypothesis, strictly cleaner than the `(6,3)` strict law. -/
theorem fiveThree_pairDefect_lt_of_tripleBracket_ne_zero (D : WeightedDesign 5 3)
    {c d x y z : Fin 5} (hcd : c ≠ d)
    (hxc : x ≠ c) (hxd : x ≠ d) (hyc : y ≠ c) (hyd : y ≠ d)
    (hzc : z ≠ c) (hzd : z ≠ d)
    (hbr : tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0) :
    D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2
      < (1 - atomShare D c) * (1 - atomShare D d) := by
  rcases lt_or_eq_of_le (weight_mul_sq_dotProduct_le_shareDefect_product D hcd) with
    hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨normal, hne, horth⟩ := exists_orthogonal_of_pairDefect_eq D hcd heq
    apply hbr
    have hrows : (Matrix.of ![D.atom x, D.atom y, D.atom z]) *ᵥ normal = 0 := by
      funext slot
      fin_cases slot
      · simpa [Matrix.mulVec, Matrix.of_apply] using horth x hxc hxd
      · simpa [Matrix.mulVec, Matrix.of_apply] using horth y hyc hyd
      · simpa [Matrix.mulVec, Matrix.of_apply] using horth z hzc hzd
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨normal, hne, hrows⟩

/-! ## 5. The ground truth at the uniform `ℚ(√5)` parent

`Gtz.uniformTieParentDesign` is a landed `(5,3)` tie.  This section makes it a
PRIMITIVE tie and evaluates both families at it exactly: all ten pair minors
strictly positive (`2/3` at the four apex pairs, `5/3` at the two axial pairs,
`20/3` at the four cross pairs), every independent triple exactly tight, and
the two dependent triples at gap determinant exactly `−10`. -/

/-- A parallel pair saturates Cauchy–Schwarz: the squared pairing is the
product of the two leverages. -/
theorem sq_dotProduct_of_eq_smul {n : ℕ} {a b : Fin n → ℝ} {r : ℝ} (h : b = r • a) :
    (a ⬝ᵥ b) ^ 2 = leverageOf a * leverageOf b := by
  subst h
  rw [leverageOf_eq_dotProduct, leverageOf_eq_dotProduct]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The parent's five leverages, as one table. -/
theorem uniformTieParent_leverage (i : Fin 5) :
    leverageOf (uniformTieParentAtom i)
      = ![(5 : ℝ) / 3, 11 / 3, 11 / 3, 11 / 3, 11 / 3] i := by
  fin_cases i
  · exact uniformTieParent_leverage_apex
  · exact uniformTieParent_leverage_rim 1 (by decide)
  · exact uniformTieParent_leverage_rim 2 (by decide)
  · exact uniformTieParent_leverage_rim 3 (by decide)
  · exact uniformTieParent_leverage_rim 4 (by decide)

/-- The parent's twenty-five squared pairings, in closed form: `10/9` at the
four apex pairs, `49/9` at the two axial pairs `{1,3}` and `{2,4}`, `4/9` at
the four cross pairs. -/
noncomputable def uniformTieParentSqPairing : Fin 5 → Fin 5 → ℝ :=
  ![![25 / 9, 10 / 9, 10 / 9, 10 / 9, 10 / 9],
    ![10 / 9, 121 / 9, 4 / 9, 49 / 9, 4 / 9],
    ![10 / 9, 4 / 9, 121 / 9, 4 / 9, 49 / 9],
    ![10 / 9, 49 / 9, 4 / 9, 121 / 9, 4 / 9],
    ![10 / 9, 4 / 9, 49 / 9, 4 / 9, 121 / 9]]

/-- **The squared pairings of the parent.**  The two design roots clear at once
in the squared form. -/
theorem uniformTieParent_sq_pairing (i j : Fin 5) :
    (uniformTieParentAtom i ⬝ᵥ uniformTieParentAtom j) ^ 2
      = uniformTieParentSqPairing i j := by
  fin_cases i <;> fin_cases j
  all_goals
    simp [dotProduct, Fin.sum_univ_three, uniformTieParentAtom,
      uniformTieParentSqPairing, mul_pow]
  all_goals norm_num

/-- The parent's pair-minor table: `2/3` at the four apex pairs, `5/3` at the
two axial pairs, `20/3` at the four cross pairs, and the strictly negative
diagonal `1 − 2ℓ`. -/
noncomputable def uniformTieParentPairMinor : Fin 5 → Fin 5 → ℝ :=
  ![![-(7 : ℝ) / 3, 2 / 3, 2 / 3, 2 / 3, 2 / 3],
    ![2 / 3, -19 / 3, 20 / 3, 5 / 3, 20 / 3],
    ![2 / 3, 20 / 3, -19 / 3, 20 / 3, 5 / 3],
    ![2 / 3, 5 / 3, 20 / 3, -19 / 3, 20 / 3],
    ![2 / 3, 20 / 3, 5 / 3, 20 / 3, -19 / 3]]

/-- **THE TEN PAIR MINORS OF THE PARENT, EXACTLY.** -/
theorem uniformTieParent_pairGapMinor (i j : Fin 5) :
    pairGapMinor (uniformTieParentAtom i) (uniformTieParentAtom j)
      = uniformTieParentPairMinor i j := by
  rw [pairGapMinor, uniformTieParent_leverage, uniformTieParent_leverage,
    uniformTieParent_sq_pairing]
  fin_cases i <;> fin_cases j <;>
    norm_num [uniformTieParentSqPairing, uniformTieParentPairMinor]

/-- **THE PAIR FAMILY HOLDS STRICTLY AT THE PARENT.**  Every one of the ten
pair minors is strictly positive — the first direct evaluation of `(I)₅₃` at
an inhabited primitive tie. -/
theorem uniformTieParent_pairGapMinor_pos {i j : Fin 5} (hij : i ≠ j) :
    0 < pairGapMinor (uniformTieParentAtom i) (uniformTieParentAtom j) := by
  rw [uniformTieParent_pairGapMinor]
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | norm_num [uniformTieParentPairMinor]

/-- **THE PARENT IS PRIMITIVE.**  A parallel pair would saturate Cauchy–Schwarz,
and no squared pairing of the parent equals the product of its two leverages. -/
theorem uniformTieParent_isPrimitiveDesign : IsPrimitiveDesign uniformTieParentDesign := by
  intro kept drop ratio hne heq
  have hsq := sq_dotProduct_of_eq_smul (a := uniformTieParentDesign.atom kept) heq
  rw [uniformTieParentDesign_atom, uniformTieParent_sq_pairing,
    uniformTieParent_leverage, uniformTieParent_leverage] at hsq
  fin_cases kept <;> fin_cases drop <;>
    first
      | exact hne rfl
      | norm_num [uniformTieParentSqPairing] at hsq

/-- Domination transports across an extensional equality of edge sets. -/
theorem uniformTieParent_dominates_congr {left right : Finset (Fin 5)}
    (heq : left = right) (hdom : Dominates uniformTieParentDesign right) :
    Dominates uniformTieParentDesign left := heq ▸ hdom

set_option maxHeartbeats 4000000 in
/-- **THE SUPPORT LAW HOLDS AT THE PARENT.**  Every independent triple of the
parent dominates: the eight independent triples carry the landed rank-two gap
decompositions, and the two remaining triples are dependent, so the bracket
hypothesis excludes them.  The first inhabited instance of a support law at a
primitive tie. -/
theorem uniformTieParent_supportLawAt (x y z : Fin 5)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hbr : tripleBracket (uniformTieParentDesign.atom x) (uniformTieParentDesign.atom y)
      (uniformTieParentDesign.atom z) ≠ 0) :
    Dominates uniformTieParentDesign ({x, y, z} : Finset (Fin 5)) := by
  rw [uniformTieParentDesign_atom] at hbr
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
      | (exact absurd rfl hxy)
      | (exact absurd rfl hxz)
      | (exact absurd rfl hyz)
      | (exact uniformTieParent_dominates_congr (by decide)
          uniformTieParentDesign_dominates_zeroOneTwo)
      | (exact uniformTieParent_dominates_congr (by decide)
          uniformTieParentDesign_dominates_zeroOneFour)
      | (exact uniformTieParent_dominates_congr (by decide)
          uniformTieParentDesign_dominates_zeroTwoThree)
      | (exact uniformTieParent_dominates_congr (by decide)
          uniformTieParentDesign_dominates_zeroThreeFour)
      | (exact uniformTieParent_dominates_congr (by decide)
          uniformTieParentDesign_dominates_oneTwoThree)
      | (exact uniformTieParent_dominates_congr (by decide)
          uniformTieParentDesign_dominates_oneTwoFour)
      | (exact uniformTieParent_dominates_congr (by decide)
          uniformTieParentDesign_dominates_oneThreeFour)
      | (exact uniformTieParent_dominates_congr (by decide)
          uniformTieParentDesign_dominates_twoThreeFour)
      | (exact absurd (by simp [tripleBracket_eq, uniformTieParentAtom]) hbr)

/-- **THE CO-MINOR FAMILY HOLDS WITH EQUALITY AT THE PARENT.**  Every
independent triple has gap determinant EXACTLY zero: nonpositive by the landed
determinant scan, nonnegative because the triple dominates.  So `(I′)₅₃` sits
on its zero boundary at this inhabitant, and no strict co-minor route can
exist. -/
theorem uniformTieParent_gapDet_eq_zero_of_tripleBracket_ne_zero
    {x y z : Fin 5} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hbr : tripleBracket (uniformTieParentDesign.atom x) (uniformTieParentDesign.atom y)
      (uniformTieParentDesign.atom z) ≠ 0) :
    (subsetSum uniformTieParentDesign ({x, y, z} : Finset (Fin 5)) - 1).det = 0 := by
  have hcard : ({x, y, z} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  exact le_antisymm (uniformTieParent_det_nonpos _ hcard)
    (Matrix.PosSemidef.det_nonneg (uniformTieParent_supportLawAt x y z hxy hxz hyz hbr))

/-- **THE FIRST DEPENDENT TRIPLE READS `−10`, EXACTLY.** -/
theorem uniformTieParent_gapDet_zeroOneThree :
    (subsetSum uniformTieParentDesign ({0, 1, 3} : Finset (Fin 5)) - 1).det = -10 := by
  rw [det_subsetSum_sub_one_eq_discriminantTie uniformTieParentDesign
    (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 3)
    (by decide : (1 : Fin 5) ≠ 3)]
  simp [discriminantTie, heavyExcess, atomPairing, leverageOf, Fin.sum_univ_three,
    dotProduct, uniformTieParentAtom]
  ring_nf
  try simp
  try norm_num

/-- **THE SECOND DEPENDENT TRIPLE READS `−10`, EXACTLY.** -/
theorem uniformTieParent_gapDet_zeroTwoFour :
    (subsetSum uniformTieParentDesign ({0, 2, 4} : Finset (Fin 5)) - 1).det = -10 := by
  rw [det_subsetSum_sub_one_eq_discriminantTie uniformTieParentDesign
    (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 4)
    (by decide : (2 : Fin 5) ≠ 4)]
  simp [discriminantTie, heavyExcess, atomPairing, leverageOf, Fin.sum_univ_three,
    dotProduct, uniformTieParentAtom]
  ring_nf
  try simp
  try norm_num

/-- The parent's shares: `5/9` at the apex, `11/18` at each rim label. -/
theorem uniformTieParent_atomShare (i : Fin 5) :
    atomShare uniformTieParentDesign i
      = ![(5 : ℝ) / 9, 11 / 18, 11 / 18, 11 / 18, 11 / 18] i := by
  rw [atomShare, uniformTieParentDesign_weight, uniformTieParentDesign_atom,
    uniformTieParent_leverage]
  fin_cases i <;> norm_num [uniformTieParentWeight]

/-- **THE SHARE-WEIGHT LAW HOLDS AT THE PARENT**: `s_c + t_c < 1` at every
label (`8/9` at the apex, `7/9` at each rim label).  The first direct test of
the `(5,3)` reading of `Gtz.ShareWeightLawSixThree` at an inhabited primitive
tie. -/
theorem uniformTieParent_atomShare_add_weight_lt_one (i : Fin 5) :
    atomShare uniformTieParentDesign i + uniformTieParentDesign.weight i < 1 := by
  rw [uniformTieParent_atomShare, uniformTieParentDesign_weight]
  fin_cases i <;> norm_num [uniformTieParentWeight]

/-- **THE FIVE-SET SHARE FLOOR HOLDS AT THE PARENT**: every other label's
weight sits strictly below `1 − s_p`, the `(5,3)` reading of the landed `(6,3)`
five-set share law. -/
theorem uniformTieParent_weight_lt_one_sub_atomShare {p c : Fin 5} (hne : c ≠ p) :
    uniformTieParentDesign.weight c < 1 - atomShare uniformTieParentDesign p := by
  rw [uniformTieParent_atomShare, uniformTieParentDesign_weight]
  fin_cases p <;> fin_cases c <;>
    first
      | exact absurd rfl hne
      | norm_num [uniformTieParentWeight]

/-! ## 6. The ground truth at the diamond

`Gtz.diamondDesign` is the graphic `(5,3)` primitive.  Its leverages and
squared pairings are landed (`Gtz.diamondDesign_leverage`,
`Gtz.diamondDesign_sq_pairing`); this section evaluates both families at it:
all ten pair minors strictly positive (`3/4`, `2`, `9/2`), every spanning-tree
triple exactly tight, and the two circuit triples at gap determinant exactly
`−10` — the same value as at the parent. -/

/-- **THE DIAMOND IS PRIMITIVE**, in the vocabulary the `(5,3)` families
quantify over. -/
theorem diamondDesign_isPrimitiveDesign : IsPrimitiveDesign diamondDesign :=
  (isPrimitiveDesign_iff_not_hasParallelPair diamondDesign).mpr
    not_hasParallelPair_diamondDesign

/-- The diamond's pair-minor table: `3/4` at the four spine pairs, `2` at the
two series pairs `{1,3}` and `{2,4}`, `9/2` at the four cross pairs, and the
strictly negative diagonal `1 − 2ℓ`. -/
noncomputable def diamondPairMinor : Fin 5 → Fin 5 → ℝ :=
  ![![(-3 : ℝ), 3 / 4, 3 / 4, 3 / 4, 3 / 4],
    ![3 / 4, -11 / 2, 9 / 2, 2, 9 / 2],
    ![3 / 4, 9 / 2, -11 / 2, 9 / 2, 2],
    ![3 / 4, 2, 9 / 2, -11 / 2, 9 / 2],
    ![3 / 4, 9 / 2, 2, 9 / 2, -11 / 2]]

/-- **THE TEN PAIR MINORS OF THE DIAMOND, EXACTLY.**  Sharpens the landed
nonvanishing `Gtz.diamondDesign_pairGapMinor_ne_zero` to the exact values. -/
theorem diamondDesign_pairGapMinor (firstEdge secondEdge : Fin 5) :
    pairGapMinor (diamondDesign.atom firstEdge) (diamondDesign.atom secondEdge)
      = diamondPairMinor firstEdge secondEdge := by
  rw [pairGapMinor, diamondDesign_leverage, diamondDesign_leverage,
    diamondDesign_sq_pairing]
  fin_cases firstEdge <;> fin_cases secondEdge <;>
    norm_num [diamondSqPairing, diamondPairMinor]

/-- **THE PAIR FAMILY HOLDS STRICTLY AT THE DIAMOND.** -/
theorem diamondDesign_pairGapMinor_pos {firstEdge secondEdge : Fin 5}
    (hne : firstEdge ≠ secondEdge) :
    0 < pairGapMinor (diamondDesign.atom firstEdge) (diamondDesign.atom secondEdge) := by
  rw [diamondDesign_pairGapMinor]
  fin_cases firstEdge <;> fin_cases secondEdge <;>
    first
      | exact absurd rfl hne
      | norm_num [diamondPairMinor]

/-! ### The graphic determinant transport

Whitening is a congruence, so gap determinants of a graphic design are
Laplacian determinants up to the fixed factor `det L`.  These two lemmas make
every graphic gap determinant a rational `3 × 3` computation. -/

/-- **THE GRAPHIC GAP DETERMINANT, WITHOUT THE WHITENER.**  For every graph
design and every edge set,
`det L · det(S_E − 1) = det(L′_E − L)`, with `L′_E` the selected rescaled
Laplacian.  The whitener's two determinant factors cancel against `det L`. -/
theorem graphicDesign_det_fullLaplacian_mul_det_gap {edgeCount vertexRank : ℕ}
    (data : GraphDesignData edgeCount vertexRank) (edgeSet : Finset (Fin edgeCount)) :
    (data.fullLaplacian).det * (subsetSum (graphicDesign data) edgeSet - 1).det
      = (data.selectedLaplacian edgeSet - data.fullLaplacian).det := by
  have hgap : subsetSum (graphicDesign data) edgeSet - 1
      = (data.whitener)ᵀ * (data.selectedLaplacian edgeSet - data.fullLaplacian)
        * data.whitener := by
    rw [graphicDesign_subsetSum]
    nth_rewrite 1 [← data.whitener_spec]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hdetone : ((data.whitener)ᵀ).det * (data.fullLaplacian).det
      * (data.whitener).det = 1 := by
    have hspec := congrArg Matrix.det data.whitener_spec
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hspec
  rw [hgap, Matrix.det_mul, Matrix.det_mul]
  linear_combination
    (data.selectedLaplacian edgeSet - data.fullLaplacian).det * hdetone

/-- A singular selected Laplacian makes the whitened moment singular: the
graphic reading of a dependent edge set. -/
theorem graphicDesign_det_subsetSum_eq_zero {edgeCount vertexRank : ℕ}
    (data : GraphDesignData edgeCount vertexRank) (edgeSet : Finset (Fin edgeCount))
    (hzero : (data.selectedLaplacian edgeSet).det = 0) :
    (subsetSum (graphicDesign data) edgeSet).det = 0 := by
  rw [graphicDesign_subsetSum, Matrix.det_mul, Matrix.det_mul, hzero, mul_zero, zero_mul]

/-- The diamond's incidence drops, read on the bare graph: the shape the
selected-Laplacian expansions expose after `diamondData` unfolds. -/
theorem diamondGraph_edgeVector_closedForm (edge : Fin 5) :
    diamondGraph.edgeVector edge
      = ![![1, -1, 0], ![1, 0, -1], ![1, 0, 0], ![0, 1, -1], ![0, 1, 0]] edge :=
  diamondEdgeVector_eq edge

/-- The diamond's weighted spanning-tree count: `det L = 180`. -/
theorem diamondFullLaplacian_det : (diamondData.fullLaplacian).det = 180 := by
  rw [diamondFullLaplacian_eq, Matrix.det_fin_three]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]

/-- The first circuit's rescaled Laplacian is singular: `{ab, ac, bc}` does not
reach the ground. -/
theorem diamond_selectedLaplacian_det_zeroOneThree :
    (diamondData.selectedLaplacian ({0, 1, 3} : Finset (Fin 5))).det = 0 := by
  rw [GraphDesignData.selectedLaplacian, laplacianOn,
    show ({0, 1, 3} : Finset (Fin 5)) = insert 0 (insert 1 {3}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Matrix.det_fin_three]
  norm_num [Matrix.add_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    diamondGraph_edgeVector_closedForm, diamondData, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_fin_const]

/-- The second circuit's rescaled Laplacian is singular. -/
theorem diamond_selectedLaplacian_det_zeroTwoFour :
    (diamondData.selectedLaplacian ({0, 2, 4} : Finset (Fin 5))).det = 0 := by
  rw [GraphDesignData.selectedLaplacian, laplacianOn,
    show ({0, 2, 4} : Finset (Fin 5)) = insert 0 (insert 2 {4}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Matrix.det_fin_three]
  norm_num [Matrix.add_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    diamondGraph_edgeVector_closedForm, diamondData, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_fin_const]

/-- The first circuit's Laplacian gap determinant: `det(L′ − L) = −1800`. -/
theorem diamond_gapLaplacian_det_zeroOneThree :
    (diamondData.selectedLaplacian ({0, 1, 3} : Finset (Fin 5))
      - diamondData.fullLaplacian).det = -1800 := by
  rw [GraphDesignData.selectedLaplacian, laplacianOn, diamondFullLaplacian_eq,
    show ({0, 1, 3} : Finset (Fin 5)) = insert 0 (insert 1 {3}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Matrix.det_fin_three]
  norm_num [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, atomMatrix,
    Matrix.vecMulVec_apply, diamondGraph_edgeVector_closedForm, diamondData, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]

/-- The second circuit's Laplacian gap determinant: `det(L′ − L) = −1800`. -/
theorem diamond_gapLaplacian_det_zeroTwoFour :
    (diamondData.selectedLaplacian ({0, 2, 4} : Finset (Fin 5))
      - diamondData.fullLaplacian).det = -1800 := by
  rw [GraphDesignData.selectedLaplacian, laplacianOn, diamondFullLaplacian_eq,
    show ({0, 2, 4} : Finset (Fin 5)) = insert 0 (insert 2 {4}) from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Matrix.det_fin_three]
  norm_num [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, atomMatrix,
    Matrix.vecMulVec_apply, diamondGraph_edgeVector_closedForm, diamondData, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]

/-- **THE FIRST CIRCUIT READS `−10`, EXACTLY** — the same value as both
dependent triples of the parent. -/
theorem diamondDesign_gapDet_zeroOneThree :
    (subsetSum diamondDesign ({0, 1, 3} : Finset (Fin 5)) - 1).det = -10 := by
  have htransport := graphicDesign_det_fullLaplacian_mul_det_gap diamondData
    ({0, 1, 3} : Finset (Fin 5))
  rw [diamondFullLaplacian_det, diamond_gapLaplacian_det_zeroOneThree] at htransport
  have hdesign : diamondDesign = graphicDesign diamondData := rfl
  rw [hdesign]
  linarith

/-- **THE SECOND CIRCUIT READS `−10`, EXACTLY.** -/
theorem diamondDesign_gapDet_zeroTwoFour :
    (subsetSum diamondDesign ({0, 2, 4} : Finset (Fin 5)) - 1).det = -10 := by
  have htransport := graphicDesign_det_fullLaplacian_mul_det_gap diamondData
    ({0, 2, 4} : Finset (Fin 5))
  rw [diamondFullLaplacian_det, diamond_gapLaplacian_det_zeroTwoFour] at htransport
  have hdesign : diamondDesign = graphicDesign diamondData := rfl
  rw [hdesign]
  linarith

/-- The first circuit's moment is singular, in design vocabulary. -/
theorem diamond_det_subsetSum_zeroOneThree :
    (subsetSum diamondDesign ({0, 1, 3} : Finset (Fin 5))).det = 0 :=
  graphicDesign_det_subsetSum_eq_zero diamondData _ diamond_selectedLaplacian_det_zeroOneThree

/-- The second circuit's moment is singular, in design vocabulary. -/
theorem diamond_det_subsetSum_zeroTwoFour :
    (subsetSum diamondDesign ({0, 2, 4} : Finset (Fin 5))).det = 0 :=
  graphicDesign_det_subsetSum_eq_zero diamondData _ diamond_selectedLaplacian_det_zeroTwoFour

/-- **THE SUPPORT LAW HOLDS AT THE DIAMOND.**  A triple with a nonzero bracket
is not a circuit — a circuit's moment is singular and the squared bracket IS
its determinant — and every non-circuit triple dominates by the landed closed
form.  No case analysis over orderings: the squared bracket reads the SET. -/
theorem diamondDesign_supportLawAt (x y z : Fin 5)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hbr : tripleBracket (diamondDesign.atom x) (diamondDesign.atom y)
      (diamondDesign.atom z) ≠ 0) :
    Dominates diamondDesign ({x, y, z} : Finset (Fin 5)) := by
  have hcard : ({x, y, z} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  refine (diamondDesign_dominates_iff hcard).mpr ⟨?_, ?_⟩
  · intro heq
    apply hbr
    have hsq := (det_subsetSum_triple diamondDesign hxy hxz hyz).symm
    rw [heq, diamond_det_subsetSum_zeroOneThree] at hsq
    exact sq_eq_zero_iff.mp hsq
  · intro heq
    apply hbr
    have hsq := (det_subsetSum_triple diamondDesign hxy hxz hyz).symm
    rw [heq, diamond_det_subsetSum_zeroTwoFour] at hsq
    exact sq_eq_zero_iff.mp hsq

/-- **THE CO-MINOR FAMILY HOLDS WITH EQUALITY AT THE DIAMOND.**  The exact zero
comes from the module's own `(5,3)` determinant cap consuming the diamond's
strictly positive pair minors, against domination from the support law — the
chain eating its own theorems at an inhabitant. -/
theorem diamondDesign_gapDet_eq_zero_of_tripleBracket_ne_zero
    {x y z : Fin 5} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hbr : tripleBracket (diamondDesign.atom x) (diamondDesign.atom y)
      (diamondDesign.atom z) ≠ 0) :
    (subsetSum diamondDesign ({x, y, z} : Finset (Fin 5)) - 1).det = 0 :=
  le_antisymm
    (fiveThree_gapDet_nonpos_of_isTie_of_pairGapMinor_nonneg diamondDesign
      diamondDesign_isTie hxy hxz hyz
      (diamondDesign_pairGapMinor_pos hxy).le (diamondDesign_pairGapMinor_pos hxz).le
      (diamondDesign_pairGapMinor_pos hyz).le)
    (Matrix.PosSemidef.det_nonneg (diamondDesign_supportLawAt x y z hxy hxz hyz hbr))

/-- The diamond's shares: `2/5` at the spine, `13/20` at each rim edge. -/
theorem diamondDesign_atomShare (edge : Fin 5) :
    atomShare diamondDesign edge
      = ![(2 : ℝ) / 5, 13 / 20, 13 / 20, 13 / 20, 13 / 20] edge := by
  rw [atomShare, diamondDesign_leverage]
  fin_cases edge <;>
    norm_num [show diamondDesign.weight = diamondData.weight from rfl, diamondData]

/-- **THE SHARE-WEIGHT LAW HOLDS AT THE DIAMOND**: `s_c + t_c < 1` at every
edge (`3/5` at the spine, `17/20` at each rim edge). -/
theorem diamondDesign_atomShare_add_weight_lt_one (edge : Fin 5) :
    atomShare diamondDesign edge + diamondDesign.weight edge < 1 := by
  rw [diamondDesign_atomShare]
  fin_cases edge <;>
    norm_num [show diamondDesign.weight = diamondData.weight from rfl, diamondData]

/-- **THE FIVE-SET SHARE FLOOR HOLDS AT THE DIAMOND**: every other edge's
weight sits strictly below `1 − s_p`. -/
theorem diamondDesign_weight_lt_one_sub_atomShare {p c : Fin 5} (hne : c ≠ p) :
    diamondDesign.weight c < 1 - atomShare diamondDesign p := by
  rw [diamondDesign_atomShare]
  fin_cases p <;> fin_cases c <;>
    first
      | exact absurd rfl hne
      | norm_num [show diamondDesign.weight = diamondData.weight from rfl, diamondData]

/-! ## 7. The headline: the `(5,3)` families are statements about inhabited objects -/

/-- **BOTH LANDED PRIMITIVE `(5,3)` TIES SATISFY THE SUPPORT LAW.**  The
`(5,3)` support law's conclusion is inhabited — unlike the `(6,3)` analogue,
whose primitive ties are conjecturally nonexistent.  The diamond packages the
witness. -/
theorem exists_isTie_isPrimitiveDesign_supportLawAt_fiveThree :
    ∃ D : WeightedDesign 5 3, IsTie D ∧ IsPrimitiveDesign D ∧
      ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
        tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
          Dominates D ({x, y, z} : Finset (Fin 5)) :=
  ⟨diamondDesign, diamondDesign_isTie, diamondDesign_isPrimitiveDesign,
    fun x y z hxy hxz hyz hbr => diamondDesign_supportLawAt x y z hxy hxz hyz hbr⟩

/-- **THE PARENT IS A SECOND, DISTINCT INHABITANT** — a primitive tie with
strictly positive pair minors at every pair, packaged in the shape the pair
family `(I)₅₃` quantifies over.  Its leverage multiset `{5/3, 11/3⁴}` differs
from the diamond's `{2, 13/4⁴}`, so the two witnesses are genuinely different
points of the `(5,3)` tie variety on the diamond matroid. -/
theorem exists_isTie_isPrimitiveDesign_pairGapMinor_pos_fiveThree :
    ∃ D : WeightedDesign 5 3, IsTie D ∧ IsPrimitiveDesign D ∧
      ∀ a b : Fin 5, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b) :=
  ⟨uniformTieParentDesign, uniformTieParentDesign_isTie,
    uniformTieParent_isPrimitiveDesign,
    fun a b hab => by
      rw [uniformTieParentDesign_atom]
      exact uniformTieParent_pairGapMinor_pos hab⟩

end Gtz

