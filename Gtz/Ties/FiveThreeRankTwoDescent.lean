/-
# The two `(5,3)` minor families descend to rank two through the sharp bridge

`Gtz/Ties/FiveThreeMinorFamilies.lean` states the two `(5,3)` families and
records that the `(6,3)` counting pincer does not decide them: the strict
positivity measured at the two fixtures has an invisible cause.  This module
finds that cause at rank two.  Under the two named rank-two residuals of
`Gtz/Ties/RankTwoTripleGapSplit.lean` — `Gtz.FiveTwoTieAllHeavy` and
`Gtz.CrossPairGapFlatFiveTwo`, both theorems as of
`Gtz.Ties.RankTwoTieStructure` (`Gtz.fiveTwoTieAllHeavy_holds`,
`Gtz.crossPairGapFlatFiveTwo_holds`) — BOTH `(5,3)` families close, and the
pair family closes STRICTLY.  That module composes the conditional theorems
below into their `_holds` forms, so every conditional statement here has an
unconditional successor.

## The descent, in four steps

* **A parallel pair of the sharp dual is a dependent complement upstairs.**
  A vanished `pairBracket` of the sharp `(5,2)` design exhibits a nonzero
  direction orthogonal to the two dual co-atoms
  (`Gtz.exists_co_orthogonal_of_sharp_pairBracket_eq_zero`).  The dependency
  law of the Naimark dual turns that direction into a nontrivial linear
  relation on the three atoms OUTSIDE the pair
  (`Gtz.tripleBracket_eq_zero_of_co_orthogonal_pair`).
* **Primitivity forbids a parallel triple downstairs.**  Three parallel pairs
  inside one triple of the sharp dual force three dependent complements
  through one upstairs pair.  The pair's bracket normal is then orthogonal to
  all five atoms, and Parseval kills it
  (`Gtz.naimarkSharp_no_parallel_triple_of_isPrimitiveDesign`).  So the sharp
  dual of a primitive `(5,3)` design has parallel classes of size at most two
  — the exact transported shape of primitivity, and the reason the rank-two
  hypotheses below must not assume a primitive dual.
* **The two residuals decide every non-parallel triple.**  The rank-two triple
  gap identity plus heaviness and cross-pair flatness give a strictly positive
  gap determinant at every triple that is not fully parallel
  (`Gtz.fiveTwo_det_tripleGap_pos_of_not_all_parallel`) — the strict form of
  the landed regularity split, with the fully parallel case excised.
* **The bridge carries the sign back up.**  The landed corank-two determinant
  bridge reads every pair minor of the design as the complementary triple gap
  determinant of the sharp dual, with positive factors
  (`Gtz.pairGapMinor_pos_iff_sharp_complGap_det_pos_fiveThree`).

Composition: `Gtz.pairGapMinor_pos_of_fiveTwoResiduals` — at a primitive
`(5,3)` tie every pair minor is STRICTLY positive, under the two rank-two
residuals.  The counting pincer could not see this strictness; the descent
reads it directly.

## The bridge exchange (the co-minor family)

The sharp involution (`Gtz/Wave/SharpDesignInvolution.lean`) makes `D` the
sharp design of its own sharp dual.  The corank-three determinant bridge,
applied one level down, then reads the TRIPLE gap determinant of `D` as the
PAIR gap form of the sharp dual (`Gtz.naimarkSharp_exchanged_complPair_gap_det`):

  `(1 - t_y)(1 - t_z) · det(S_{{y,z}ᶜ} - 1) = det(congr⁻¹)² · t_y t_z · pgf'(y,z)` .

So the two `(5,3)` families EXCHANGE across the duality: the pair family reads
triple gaps downstairs, the co-minor family reads pair gap forms downstairs.
The co-minor quantity at an independent triple is the flatness quantity of the
sibling residual at a non-parallel dual pair.  Under the residuals the
co-minor family closes WITH EQUALITY
(`Gtz.fiveThree_gapDet_eq_zero_of_fiveTwoResiduals`) — the exact-zero ground
truth of the census, explained: the eight vanished whitened co-minors of each
fixture are the eight flat non-parallel pairs of its sharp dual.

[MEASURED 2026-08-22, exact sympy at the two fixtures, rootless kernel-basis
hat construction (the method of `scratchpad/sharpshare.py`).  Diamond: sharp
leverages `(3, 7/4, 7/4, 7/4, 7/4)`, `Σ t·ℓ' = 2`; parallel classes
`{1,3} | {2,4} | {0}`, exactly the complements of the two circuits, none of
size three; `pgf' = 0` at all eight non-parallel pairs and `-5/2` at the two
parallel pairs; forward bridge constant `det(whiten)² = 16` across all ten
pairs; exchanged bridge constant `det(congr⁻¹)² = 64 = det(totalGap)` across
all ten pairs.  Parent: sharp leverages uniformly `2`; the same class pattern;
`pgf' = -3` at the two parallel pairs; constants `15` and `250/3 =
det(totalGap)`.  Both fixtures confirm every clause of this module.]

## The `(6,3)` translation (the lift lesson)

At `(6,3)` the sharp dual is again `(6,3)`, the tie and primitivity transports
are landed, and the SAME exchanged bridge holds with `m = 6`.  The complement
of a pair is a FOUR-set, so the exchange converts the pair family into a
four-set statement about the same primitive-tie class:
`Gtz.pairMinorNonnegSixThree_iff_fourSetComplGapNonneg` — the pair family
holds at every primitive `(6,3)` tie EXACTLY when every complement-of-pair
four-set of every primitive `(6,3)` tie has a nonnegative gap determinant.

The assessment.  At `(5,3)` the descent TERMINATES: the dual rank is two, and
the sibling lane classifies rank-two ties.  At `(6,3)` the involution is a
free bijection of the same cell, so the exchange is a fixed-point equation,
not a reduction.  The four-set determinant expands as
`det(S_F - 1) = Σ_{T⊂F} br(T)² - Σ_{{c,d}⊂F} pgm(c,d) - 2 Σ_F ℓ + 5`
(three-term elementary symmetric expansion with Cauchy–Binet at orders two
and three), so the four-set family asks the six squared volumes of `F` to
outweigh the six pair minors plus `2 Σ ℓ - 5` — a volume floor in which the
pair minors themselves reappear.  The landed four-set squeeze
(`Gtz.isTie_heavyFour_det_le_e2`) caps the same determinant from ABOVE at
heavy admissible four-sets; the exchange supplies the statement that the
missing content is the matching FLOOR at zero.
-/
import Gtz.Ties.FiveThreeMinorFamilies
import Gtz.Ties.RankTwoTripleGapSplit
import Gtz.Design.PrimitiveTightClassification
import Gtz.Reduction.PolarCrossWitness
import Gtz.Reduction.PolarPlaneTurn
import Gtz.Wave.PairMinorTarget
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.PlaneShadowPairBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k r : ℕ}

/-! ## Part 1 — a parallel pair of the sharp dual, read upstairs -/

/-- **A vanished `2 × 2` bracket exhibits a common orthogonal.**  Two vectors
of `ℝ²` with zero bracket have a nonzero common orthogonal direction: the
matrix that carries them as rows is singular. -/
theorem exists_ne_zero_orthogonal_of_two_bracket_eq_zero {u v : Fin 2 → ℝ}
    (hbr : u 0 * v 1 - u 1 * v 0 = 0) :
    ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 := by
  have hdet : (Matrix.of ![u, v]).det = 0 := by
    rw [Matrix.det_fin_two]
    simpa [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using hbr
  obtain ⟨w, hwne, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨w, hwne, ?_, ?_⟩
  · have h := congrFun hker 0
    simpa [Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons] using h
  · have h := congrFun hker 1
    simpa [Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons] using h

/-- **A PARALLEL PAIR OF THE SHARP DUAL IS A CO-ORTHOGONAL PAIR.**  A vanished
pair bracket of the sharp `(m, 2)` design gives a nonzero direction orthogonal
to the two CO-ATOMS of the pair: the whitener carries the common orthogonal of
the sharp atoms back to the dual frame, and the two positive sharp scales drop
out. -/
theorem exists_co_orthogonal_of_sharp_pairBracket_eq_zero {D : WeightedDesign m k}
    {N : NaimarkDual D 2} (F : SharpFrame N) (hm : 2 ≤ m) {a b : Fin m}
    (hzero : pairBracket (naimarkSharpDesign F hm) a b = 0) :
    ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ N.co a ⬝ᵥ w = 0 ∧ N.co b ⬝ᵥ w = 0 := by
  rw [pairBracket] at hzero
  obtain ⟨w0, hw0, hua, hub⟩ := exists_ne_zero_orthogonal_of_two_bracket_eq_zero hzero
  simp only [naimarkSharpDesign_atom] at hua hub
  have hkey : ∀ u : Fin 2 → ℝ, (F.whitenᵀ *ᵥ u) ⬝ᵥ w0 = u ⬝ᵥ (F.whiten *ᵥ w0) := by
    intro u
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm]
  have hread : ∀ c : Fin m, naimarkSharpAtom F c ⬝ᵥ w0
      = sharpScale D c * (N.co c ⬝ᵥ (F.whiten *ᵥ w0)) := by
    intro c
    rw [naimarkSharpAtom, hkey, smul_dotProduct, smul_eq_mul]
  refine ⟨F.whiten *ᵥ w0, ?_, ?_, ?_⟩
  · intro hzero'
    exact F.unit.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w0, hw0, hzero'⟩)
  · rw [hread a] at hua
    exact (mul_eq_zero.mp hua).resolve_left (sharpScale_pos D hm a).ne'
  · rw [hread b] at hub
    exact (mul_eq_zero.mp hub).resolve_left (sharpScale_pos D hm b).ne'

/-- **A CO-ORTHOGONAL PAIR IS A DEPENDENT COMPLEMENT UPSTAIRS.**  A nonzero
direction orthogonal to the co-atoms of the pair `{a, b}` gives a nontrivial
linear relation on the three atoms outside the pair: the dependency law of the
dual pairs the direction against every atom, and the co-Parseval law refuses
the trivial relation.  This is the exact transported meaning of dual
parallelism at `(5,3)`. -/
theorem tripleBracket_eq_zero_of_co_orthogonal_pair {D : WeightedDesign 5 3}
    (N : NaimarkDual D 2) {a b x y z : Fin 5}
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hab : a ≠ b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcover : ∀ e : Fin 5, e = a ∨ e = b ∨ e = x ∨ e = y ∨ e = z)
    {w : Fin 2 → ℝ} (hwne : w ≠ 0)
    (ha : N.co a ⬝ᵥ w = 0) (hb : N.co b ⬝ᵥ w = 0) :
    tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 := by
  classical
  have huniv : (Finset.univ : Finset (Fin 5)) = {a, b, x, y, z} := by
    symm
    refine Finset.eq_univ_iff_forall.mpr fun e => ?_
    rcases hcover e with rfl | rfl | rfl | rfl | rfl <;> simp
  -- the dependency law, paired against the direction
  have hdep : ∀ i : Fin 3, ∑ c, (D.weight c * (N.co c ⬝ᵥ w)) * D.atom c i = 0 := by
    intro i
    have hexp : ∀ c : Fin 5, (D.weight c * (N.co c ⬝ᵥ w)) * D.atom c i
        = ∑ j, w j * (D.weight c * D.atom c i * N.co c j) := by
      intro c
      simp only [dotProduct]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun c _ => hexp c, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, N.dependency i j, mul_zero]
  -- restrict to the complementary triple
  have hsum3 : ∀ i : Fin 3,
      (D.weight x * (N.co x ⬝ᵥ w)) * D.atom x i
        + (D.weight y * (N.co y ⬝ᵥ w)) * D.atom y i
        + (D.weight z * (N.co z ⬝ᵥ w)) * D.atom z i = 0 := by
    intro i
    have h := hdep i
    rw [huniv, Finset.sum_insert (by simp [hab, hax, hay, haz]),
      Finset.sum_insert (by simp [hbx, hby, hbz]),
      Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton, ha, hb] at h
    ring_nf at h ⊢
    linarith
  set muVec : Fin 3 → ℝ :=
    ![D.weight x * (N.co x ⬝ᵥ w), D.weight y * (N.co y ⬝ᵥ w),
      D.weight z * (N.co z ⬝ᵥ w)] with hmuVec
  -- the relation is nontrivial: a trivial one reproduces the direction to zero
  have hmuVecNe : muVec ≠ 0 := by
    intro h0
    have hx' : D.weight x * (N.co x ⬝ᵥ w) = 0 := by
      have := congrFun h0 0
      simpa [hmuVec] using this
    have hy' : D.weight y * (N.co y ⬝ᵥ w) = 0 := by
      have := congrFun h0 1
      simpa [hmuVec] using this
    have hz' : D.weight z * (N.co z ⬝ᵥ w) = 0 := by
      have := congrFun h0 2
      simpa [hmuVec] using this
    have hall : ∀ c : Fin 5, N.co c ⬝ᵥ w = 0 := by
      intro c
      rcases hcover c with rfl | rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact (mul_eq_zero.mp hx').resolve_left (D.weight_pos _).ne'
      · exact (mul_eq_zero.mp hy').resolve_left (D.weight_pos _).ne'
      · exact (mul_eq_zero.mp hz').resolve_left (D.weight_pos _).ne'
    have hco := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M *ᵥ w) N.coParseval
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hco
    have hzsum : ∑ c, D.weight c • (atomMatrix (N.co c) *ᵥ w) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [atomMatrix, vecMulVec_mulVec_eq, hall c, zero_smul, smul_zero]
    rw [hzsum] at hco
    exact hwne hco.symm
  -- a nontrivial relation kills the bracket
  have hker : (Matrix.of ![D.atom x, D.atom y, D.atom z])ᵀ *ᵥ muVec = 0 := by
    funext i
    have h := hsum3 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, hmuVec, Pi.zero_apply] at h ⊢
    linear_combination h
  have hdet0 : ((Matrix.of ![D.atom x, D.atom y, D.atom z])ᵀ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨muVec, hmuVecNe, hker⟩
  rw [Matrix.det_transpose] at hdet0
  show (Matrix.of ![D.atom x, D.atom y, D.atom z]).det = 0
  exact hdet0

/-! ## Part 2 — primitivity forbids a parallel triple downstairs -/

/-- **THREE DEPENDENT COMPLEMENTS THROUGH ONE PAIR KILL PRIMITIVITY.**  If the
three triples that a pair of a primitive `(5,3)` design makes with each other
atom are all dependent, the pair's bracket normal is orthogonal to all five
atoms, and Parseval forces the normal to zero — against primitivity. -/
theorem fiveThree_no_coplanar_complement_of_isPrimitiveDesign (D : WeightedDesign 5 3)
    (hprim : IsPrimitiveDesign D) {y z a b c : Fin 5} (hyz : y ≠ z)
    (hcover : ∀ e : Fin 5, e = y ∨ e = z ∨ e = a ∨ e = b ∨ e = c)
    (hbra : tripleBracket (D.atom y) (D.atom z) (D.atom a) = 0)
    (hbrb : tripleBracket (D.atom y) (D.atom z) (D.atom b) = 0)
    (hbrc : tripleBracket (D.atom y) (D.atom z) (D.atom c) = 0) : False := by
  set normalVec := bracketNormal (D.atom y) (D.atom z) with hnv
  have hne : normalVec ≠ 0 :=
    bracketNormal_atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprim y z hyz
  have hdot : ∀ e : Fin 5, D.atom e ⬝ᵥ normalVec = 0 := by
    intro e
    rcases hcover e with rfl | rfl | rfl | rfl | rfl
    · rw [dotProduct_comm, hnv]
      exact bracketNormal_dotProduct_left _ _
    · rw [dotProduct_comm, hnv]
      exact bracketNormal_dotProduct_right _ _
    · rw [dotProduct_comm, hnv, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact hbra
    · rw [dotProduct_comm, hnv, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact hbrb
    · rw [dotProduct_comm, hnv, ← tripleBracket_eq_bracketNormal_dotProduct]
      exact hbrc
  have hrepro := parseval_reproduces D normalVec
  rw [Finset.sum_congr rfl fun e _ => by rw [hdot e, mul_zero, zero_smul]] at hrepro
  simp only [Finset.sum_const_zero] at hrepro
  exact hne hrepro.symm

/-- **THE SHARP DUAL OF A PRIMITIVE `(5,3)` DESIGN HAS NO PARALLEL TRIPLE.**
Three vanished pair brackets inside the complement of a pair give three
dependent complements through that pair, and primitivity refuses them.  So
every parallel class of the sharp dual has at most two atoms — the transported
shape of primitivity, one rank down. -/
theorem naimarkSharp_no_parallel_triple_of_isPrimitiveDesign (D : WeightedDesign 5 3)
    (hprim : IsPrimitiveDesign D) (N : NaimarkDual D 2) (F : SharpFrame N)
    (hm : 2 ≤ 5) {y z a b c : Fin 5} (hyz : y ≠ z)
    (hT : ({y, z} : Finset (Fin 5))ᶜ = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (pairBracket (naimarkSharpDesign F hm) a b = 0
        ∧ pairBracket (naimarkSharpDesign F hm) a c = 0
        ∧ pairBracket (naimarkSharpDesign F hm) b c = 0) := by
  rintro ⟨hzab, hzac, hzbc⟩
  have hmem : ∀ e ∈ ({a, b, c} : Finset (Fin 5)), e ≠ y ∧ e ≠ z := by
    intro e he
    rw [← hT, Finset.mem_compl] at he
    exact ⟨fun h => he (by simp [h]), fun h => he (by simp [h])⟩
  obtain ⟨hay, haz⟩ := hmem a (by simp)
  obtain ⟨hby, hbz⟩ := hmem b (by simp)
  obtain ⟨hcy, hcz⟩ := hmem c (by simp)
  have hcover : ∀ e : Fin 5, e = y ∨ e = z ∨ e = a ∨ e = b ∨ e = c := by
    intro e
    by_cases hey : e = y
    · exact Or.inl hey
    by_cases hez : e = z
    · exact Or.inr (Or.inl hez)
    have he : e ∈ ({y, z} : Finset (Fin 5))ᶜ := by
      rw [Finset.mem_compl]
      simp [hey, hez]
    rw [hT] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    tauto
  obtain ⟨w1, hw1, ha1, hb1⟩ := exists_co_orthogonal_of_sharp_pairBracket_eq_zero F hm hzab
  have hdepC : tripleBracket (D.atom y) (D.atom z) (D.atom c) = 0 :=
    tripleBracket_eq_zero_of_co_orthogonal_pair N hay haz hac hby hbz hbc hab hyz
      (Ne.symm hcy) (Ne.symm hcz) (fun e => by have := hcover e; tauto) hw1 ha1 hb1
  obtain ⟨w2, hw2, ha2, hc2⟩ := exists_co_orthogonal_of_sharp_pairBracket_eq_zero F hm hzac
  have hdepB : tripleBracket (D.atom y) (D.atom z) (D.atom b) = 0 :=
    tripleBracket_eq_zero_of_co_orthogonal_pair N hay haz hab hcy hcz (Ne.symm hbc)
      hac hyz (Ne.symm hby) (Ne.symm hbz) (fun e => by have := hcover e; tauto) hw2 ha2 hc2
  obtain ⟨w3, hw3, hb3, hc3⟩ := exists_co_orthogonal_of_sharp_pairBracket_eq_zero F hm hzbc
  have hdepA : tripleBracket (D.atom y) (D.atom z) (D.atom a) = 0 :=
    tripleBracket_eq_zero_of_co_orthogonal_pair N hby hbz (Ne.symm hab) hcy hcz
      (Ne.symm hac) hbc hyz (Ne.symm hay) (Ne.symm haz)
      (fun e => by have := hcover e; tauto) hw3 hb3 hc3
  exact fiveThree_no_coplanar_complement_of_isPrimitiveDesign D hprim hyz hcover
    hdepA hdepB hdepC

/-! ## Part 3 — the residuals decide every non-parallel triple -/

/-- **THE STRICT TRIPLE POSITIVITY, OFF THE PARALLEL STRATUM.**  Under
cross-pair flatness, every triple of an all-heavy `(5,2)` tie that is not
fully parallel has a STRICTLY positive gap determinant: the triple gap
identity leaves the leverage total at zero vanished brackets and one leverage
less one at a single vanished bracket.  This is the strict half of the landed
regularity split, with the fully parallel case excised. -/
theorem fiveTwo_det_tripleGap_pos_of_not_all_parallel
    (hflat : CrossPairGapFlatFiveTwo) (D₂ : WeightedDesign 5 2) (htie : IsTie D₂)
    (hall : AllHeavy D₂) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnot : ¬ (pairBracket D₂ a b = 0 ∧ pairBracket D₂ a c = 0
      ∧ pairBracket D₂ b c = 0)) :
    0 < (subsetSum D₂ ({a, b, c} : Finset (Fin 5)) - 1).det := by
  have hA := hall a
  have hB := hall b
  have hC := hall c
  rw [det_tripleGap_eq_sum_pairGapForm_rankTwo D₂ hab hac hbc]
  have hbrAB := pairGapForm_eq_pairBracket_sq_sub D₂ a b
  have hbrAC := pairGapForm_eq_pairBracket_sq_sub D₂ a c
  have hbrBC := pairGapForm_eq_pairBracket_sq_sub D₂ b c
  by_cases hzAB : pairBracket D₂ a b = 0
  · by_cases hzAC : pairBracket D₂ a c = 0
    · exact absurd ⟨hzAB, hzAC, pairBracket_eq_zero_trans D₂
        (atom_ne_zero_of_one_lt_leverage D₂ hA) hzAB hzAC⟩ hnot
    · by_cases hzBC : pairBracket D₂ b c = 0
      · have hba : pairBracket D₂ b a = 0 := by
          rw [pairBracket_antisymm D₂ b a, hzAB, neg_zero]
        exact absurd (pairBracket_eq_zero_trans D₂
          (atom_ne_zero_of_one_lt_leverage D₂ hB) hba hzBC) hzAC
      · have hflAC := hflat D₂ htie hall a c hac hzAC
        have hflBC := hflat D₂ htie hall b c hbc hzBC
        rw [hzAB] at hbrAB
        rw [hflAC, hflBC]
        nlinarith [hC]
  · by_cases hzAC : pairBracket D₂ a c = 0
    · by_cases hzBC : pairBracket D₂ b c = 0
      · have hca : pairBracket D₂ c a = 0 := by
          rw [pairBracket_antisymm D₂ c a, hzAC, neg_zero]
        have hcb : pairBracket D₂ c b = 0 := by
          rw [pairBracket_antisymm D₂ c b, hzBC, neg_zero]
        exact absurd (pairBracket_eq_zero_trans D₂
          (atom_ne_zero_of_one_lt_leverage D₂ hC) hca hcb) hzAB
      · have hflAB := hflat D₂ htie hall a b hab hzAB
        have hflBC := hflat D₂ htie hall b c hbc hzBC
        rw [hzAC] at hbrAC
        rw [hflAB, hflBC]
        nlinarith [hB]
    · by_cases hzBC : pairBracket D₂ b c = 0
      · have hflAB := hflat D₂ htie hall a b hab hzAB
        have hflAC := hflat D₂ htie hall a c hac hzAC
        rw [hzBC] at hbrBC
        rw [hflAB, hflAC]
        nlinarith [hA]
      · have hflAB := hflat D₂ htie hall a b hab hzAB
        have hflAC := hflat D₂ htie hall a c hac hzAC
        have hflBC := hflat D₂ htie hall b c hbc hzBC
        rw [hflAB, hflAC, hflBC]
        nlinarith [hA, hB, hC]

/-! ## Part 4 — the sign transport and the pair family -/

/-- **THE SIGN TRANSPORT AT `(5,3)`.**  A pair minor of the design and the
complementary triple gap determinant of the sharp dual have the same sign: the
`(6,3)` sign reading, one rank down, through the landed corank-two bridge. -/
theorem pairGapMinor_pos_iff_sharp_complGap_det_pos_fiveThree (D : WeightedDesign 5 3)
    (N : NaimarkDual D 2) (F : SharpFrame N) (hm : 2 ≤ 5) {y z : Fin 5} (hyz : y ≠ z) :
    0 < pairGapMinor (D.atom y) (D.atom z)
      ↔ 0 < (subsetSum (naimarkSharpDesign F hm)
          (({y, z} : Finset (Fin 5))ᶜ) - 1).det := by
  have hbridge := naimarkSharp_complPair_gap_det_fiveThree D N F hm hyz
  have hty := D.weight_pos y
  have htz := D.weight_pos z
  have h1y : (0 : ℝ) < 1 - D.weight y := by linarith [weight_lt_one D hm y]
  have h1z : (0 : ℝ) < 1 - D.weight z := by linarith [weight_lt_one D hm z]
  have hdetW : F.whiten.det ≠ 0 := F.unit.ne_zero
  have hWsq : (0 : ℝ) < F.whiten.det ^ 2 := by positivity
  constructor
  · intro hpos
    nlinarith [hbridge, mul_pos h1y h1z, mul_pos hty htz,
      mul_pos hWsq (mul_pos (mul_pos hty htz) hpos)]
  · intro hpos
    by_contra hq
    rw [not_lt] at hq
    have hL : 0 < (1 - D.weight y) * (1 - D.weight z)
        * (subsetSum (naimarkSharpDesign F hm)
          (({y, z} : Finset (Fin 5))ᶜ) - 1).det :=
      mul_pos (mul_pos h1y h1z) hpos
    have hprod : 0 < F.whiten.det ^ 2 * (D.weight y * D.weight z) :=
      mul_pos hWsq (mul_pos hty htz)
    have hR : F.whiten.det ^ 2 * (D.weight y * D.weight z)
        * pairGapMinor (D.atom y) (D.atom z) ≤ 0 :=
      mul_nonpos_iff.mpr (Or.inl ⟨hprod.le, hq⟩)
    linarith [hbridge]

/-- **THE PAIR FAMILY, STRICT, FROM THE TWO RANK-TWO RESIDUALS.**  At a
primitive `(5,3)` tie, every pair minor is STRICTLY positive under heaviness
and cross-pair flatness at `(5,2)` ties.  The tie passes to the sharp dual,
the residuals give strict positivity at its non-parallel triples, primitivity
excludes the parallel triple, and the bridge carries the sign up.  The
counting pincer fails at `(5,3)`; this descent replaces it.  Unconditional
successor: `Gtz.pairGapMinor_pos_of_isTie_fiveThree` in
`Gtz.Ties.RankTwoTieStructure`. -/
theorem pairGapMinor_pos_of_fiveTwoResiduals
    (hheavy : FiveTwoTieAllHeavy) (hflat : CrossPairGapFlatFiveTwo)
    (D : WeightedDesign 5 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    {y z : Fin 5} (hyz : y ≠ z) :
    0 < pairGapMinor (D.atom y) (D.atom z) := by
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 2) := exists_naimarkDual D (by norm_num)
  obtain ⟨F⟩ : Nonempty (SharpFrame N) := exists_sharpFrame N (by norm_num)
  have hm : (2 : ℕ) ≤ 5 := by norm_num
  have htie₂ : IsTie (naimarkSharpDesign F hm) :=
    isTie_naimarkSharpDesign_of_isTie F hm htie
  have hall : AllHeavy (naimarkSharpDesign F hm) := hheavy _ htie₂
  have hcard : (({y, z} : Finset (Fin 5))ᶜ).card = 3 := by
    rw [Finset.card_compl, Finset.card_pair hyz, Fintype.card_fin]
  obtain ⟨a, b, c, hab, hac, hbc, hT⟩ := Finset.card_eq_three.mp hcard
  have hnot := naimarkSharp_no_parallel_triple_of_isPrimitiveDesign D hprim N F hm
    hyz hT hab hac hbc
  have hdet := fiveTwo_det_tripleGap_pos_of_not_all_parallel hflat _ htie₂ hall
    hab hac hbc hnot
  rw [pairGapMinor_pos_iff_sharp_complGap_det_pos_fiveThree D N F hm hyz, hT]
  exact hdet

/-- **THE PAIR FAMILY `(I)₅₃` CLOSES UNDER THE RANK-TWO RESIDUALS.**
Unconditional successor: `Gtz.pairMinorNonnegFiveThree_holds`. -/
theorem pairMinorNonnegFiveThree_of_fiveTwoResiduals
    (hheavy : FiveTwoTieAllHeavy) (hflat : CrossPairGapFlatFiveTwo) :
    PairMinorNonnegFiveThree :=
  fun D htie hprim _ _ hab =>
    (pairGapMinor_pos_of_fiveTwoResiduals hheavy hflat D htie hprim hab).le

/-! ## Part 5 — the exchanged bridge and the co-minor family -/

/-- **THE EXCHANGED BRIDGE.**  The sharp involution makes `D` the sharp design
of its own sharp dual, so the corank-three bridge applied one level down reads
the TRIPLE gap determinant of a rank-three design as the PAIR gap form of its
sharp dual, with positive factors:

  `(1 - t_y)(1 - t_z) · det(S_{{y,z}ᶜ} - 1)`
    `= det(congr⁻¹)² · t_y t_z · pairGapForm(sharp, y, z)` .

The forward bridge reads pair minors downward; this one reads triple gaps
downward.  The two `(5,3)` families exchange across the duality. -/
theorem naimarkSharp_exchanged_complPair_gap_det {D : WeightedDesign m 3}
    (N : NaimarkDual D r) (F : SharpFrame N) (hm : 2 ≤ m)
    (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit congruence.det)
    (hcongr : congruenceᵀ * totalGap D * congruence = 1)
    {y z : Fin m} (hyz : y ≠ z) :
    (1 - D.weight y) * (1 - D.weight z)
        * (subsetSum D (({y, z} : Finset (Fin m))ᶜ) - 1).det
      = (congruence⁻¹).det ^ 2 * (D.weight y * D.weight z)
          * pairGapForm (naimarkSharpDesign F hm) y z := by
  have hbridge := naimarkSharp_complPair_gap_det_rankThree
    (sharpNaimarkDual F hm congruence hcongr)
    (secondSharpFrame F hm congruence hunit hcongr) hm hyz
  have hwh : (secondSharpFrame F hm congruence hunit hcongr).whiten = congruence⁻¹ :=
    rfl
  have hsub : subsetSum
      (naimarkSharpDesign (secondSharpFrame F hm congruence hunit hcongr) hm)
      (({y, z} : Finset (Fin m))ᶜ) = subsetSum D (({y, z} : Finset (Fin m))ᶜ) := by
    rw [subsetSum, subsetSum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [naimarkSharpDesign_atom, naimarkSharpAtom_secondSharpFrame]
  rw [hwh, hsub] at hbridge
  simp only [naimarkSharpDesign_weight] at hbridge
  rw [pairGapForm]
  exact hbridge

/-- **THE CO-MINOR FAMILY CLOSES WITH EQUALITY.**  At a `(5,3)` tie, under the
two rank-two residuals, every INDEPENDENT triple has gap determinant EXACTLY
zero — with NO primitivity hypothesis.  The exchanged bridge reads the
determinant as the pair gap form of the sharp dual at the complementary pair.
A parallel dual pair would make the triple dependent, so the pair is
non-parallel, and cross-pair flatness vanishes its gap form.  This is the
exact-zero ground truth of the census, explained one rank down.  Unconditional
successor: `Gtz.fiveThree_gapDet_eq_zero_of_isTie` in
`Gtz.Ties.RankTwoTieStructure`. -/
theorem fiveThree_gapDet_eq_zero_of_fiveTwoResiduals
    (hheavy : FiveTwoTieAllHeavy) (hflat : CrossPairGapFlatFiveTwo)
    (D : WeightedDesign 5 3) (htie : IsTie D)
    {x y z : Fin 5} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hbr : tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0) :
    (subsetSum D ({x, y, z} : Finset (Fin 5)) - 1).det = 0 := by
  obtain ⟨d, e, hde, hpair⟩ := fiveThree_compl_pair hxy hxz hyz
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 2) := exists_naimarkDual D (by norm_num)
  obtain ⟨F⟩ : Nonempty (SharpFrame N) := exists_sharpFrame N (by norm_num)
  have hm : (2 : ℕ) ≤ 5 := by norm_num
  obtain ⟨congruence, hunit, hcongr⟩ :=
    exists_congruence_to_one (posDef_totalGap D hm)
  have htie₂ := isTie_naimarkSharpDesign_of_isTie F hm htie
  have hall := hheavy _ htie₂
  -- the labels of the pair sit outside the triple
  have hmem : ∀ f ∈ ({d, e} : Finset (Fin 5)), f ≠ x ∧ f ≠ y ∧ f ≠ z := by
    intro f hf
    rw [← hpair, Finset.mem_compl] at hf
    exact ⟨fun h => hf (by simp [h]), fun h => hf (by simp [h]),
      fun h => hf (by simp [h])⟩
  obtain ⟨hdx, hdy, hdz⟩ := hmem d (by simp)
  obtain ⟨hex, hey, hez⟩ := hmem e (by simp)
  have hcover : ∀ f : Fin 5, f = d ∨ f = e ∨ f = x ∨ f = y ∨ f = z := by
    intro f
    by_cases hfx : f = x
    · exact Or.inr (Or.inr (Or.inl hfx))
    by_cases hfy : f = y
    · exact Or.inr (Or.inr (Or.inr (Or.inl hfy)))
    by_cases hfz : f = z
    · exact Or.inr (Or.inr (Or.inr (Or.inr hfz)))
    have hf : f ∈ ({x, y, z} : Finset (Fin 5))ᶜ := by
      rw [Finset.mem_compl]
      simp [hfx, hfy, hfz]
    rw [hpair] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    tauto
  -- the sharp pair gap form vanishes at the complementary pair
  have hpgf : pairGapForm (naimarkSharpDesign F hm) d e = 0 := by
    by_cases hbr₂ : pairBracket (naimarkSharpDesign F hm) d e = 0
    · exfalso
      obtain ⟨w, hwne, hcd, hce⟩ :=
        exists_co_orthogonal_of_sharp_pairBracket_eq_zero F hm hbr₂
      exact hbr (tripleBracket_eq_zero_of_co_orthogonal_pair N hdx hdy hdz
        hex hey hez hde hxy hxz hyz hcover hwne hcd hce)
    · exact hflat _ htie₂ hall d e hde hbr₂
  have hbridge := naimarkSharp_exchanged_complPair_gap_det N F hm congruence
    hunit hcongr hde
  rw [hpgf, mul_zero] at hbridge
  have hcc : (({d, e} : Finset (Fin 5))ᶜ) = {x, y, z} := by
    rw [← hpair, compl_compl]
  rw [hcc] at hbridge
  have h1d : (0 : ℝ) < 1 - D.weight d := by linarith [weight_lt_one D hm d]
  have h1e : (0 : ℝ) < 1 - D.weight e := by linarith [weight_lt_one D hm e]
  rcases mul_eq_zero.mp hbridge with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h1d.ne'
    · exact absurd h'' h1e.ne'
  · exact h'

/-- **THE CO-MINOR FAMILY `(I′)₅₃` CLOSES UNDER THE RANK-TWO RESIDUALS.**
Unconditional successor: `Gtz.coMinorNonnegFiveThree_holds`. -/
theorem coMinorNonnegFiveThree_of_fiveTwoResiduals
    (hheavy : FiveTwoTieAllHeavy) (hflat : CrossPairGapFlatFiveTwo) :
    CoMinorNonnegFiveThree :=
  fun D htie _ _ _ _ hxy hxz hyz hbr =>
    le_of_eq (fiveThree_gapDet_eq_zero_of_fiveTwoResiduals hheavy hflat D htie
      hxy hxz hyz hbr).symm

/-- **THE `(5,3)` SUPPORT LAW FROM THE TWO RANK-TWO RESIDUALS.**  Heaviness
and cross-pair flatness at `(5,2)` ties give the full `(5,3)` support law:
both families close, and the landed Theorem D composes them.  The whole
`(5,3)` cell rests on the rank-two structure lane.  Unconditional successor:
`Gtz.supportLawFiveThree_holds` in `Gtz.Ties.RankTwoTieStructure`. -/
theorem supportLawFiveThree_of_fiveTwoResiduals
    (hheavy : FiveTwoTieAllHeavy) (hflat : CrossPairGapFlatFiveTwo) :
    SupportLawFiveThree :=
  supportLawFiveThree_of_pairMinorNonneg_of_coMinorNonneg
    (pairMinorNonnegFiveThree_of_fiveTwoResiduals hheavy hflat)
    (coMinorNonnegFiveThree_of_fiveTwoResiduals hheavy hflat)

/-! ## Part 6 — the `(6,3)` translation through self-duality -/

/-- **THE FOUR-SET FAMILY AT `(6,3)`.**  At a primitive `(6,3)` tie, every
complement of a pair has a nonnegative gap determinant.  The exchanged image
of the pair family under the sharp involution. -/
def FourSetComplGapNonnegSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ y z : Fin 6, y ≠ z →
      0 ≤ (subsetSum D (({y, z} : Finset (Fin 6))ᶜ) - 1).det

/-- **THE FOUR-SET FAMILY GIVES THE PAIR FAMILY.**  The sharp dual of a
primitive `(6,3)` tie is a primitive `(6,3)` tie (both transports landed), and
the forward bridge reads each pair minor as the dual's complementary four-set
gap determinant with positive factors. -/
theorem pairMinorNonnegSixThree_of_fourSetComplGapNonneg
    (hfour : FourSetComplGapNonnegSixThree) : PairMinorNonnegSixThree := by
  intro D htie hprim y z hyz
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 3) := exists_naimarkDual D (by norm_num)
  obtain ⟨F⟩ : Nonempty (SharpFrame N) := exists_sharpFrame N (by norm_num)
  have hm : (2 : ℕ) ≤ 6 := by norm_num
  have htie₂ := isTie_naimarkSharpDesign_of_isTie F hm htie
  have hprim₂ := isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie
    D N F hm hprim htie
  have hdet := hfour _ htie₂ hprim₂ y z hyz
  have hbridge := naimarkSharp_complPair_gap_det_sixThree D N F hm hyz
  have hty := D.weight_pos y
  have htz := D.weight_pos z
  have h1y : (0 : ℝ) < 1 - D.weight y := by linarith [weight_lt_one D hm y]
  have h1z : (0 : ℝ) < 1 - D.weight z := by linarith [weight_lt_one D hm z]
  have hdetW : F.whiten.det ≠ 0 := F.unit.ne_zero
  have hWsq : (0 : ℝ) < F.whiten.det ^ 2 := by positivity
  by_contra hneg
  push Not at hneg
  have hL : 0 ≤ (1 - D.weight y) * (1 - D.weight z)
      * (subsetSum (naimarkSharpDesign F hm) (({y, z} : Finset (Fin 6))ᶜ) - 1).det :=
    mul_nonneg (mul_nonneg h1y.le h1z.le) hdet
  have hR : F.whiten.det ^ 2 * (D.weight y * D.weight z)
      * pairGapMinor (D.atom y) (D.atom z) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hWsq (mul_pos hty htz)) hneg
  linarith [hbridge]

/-- **THE PAIR FAMILY GIVES THE FOUR-SET FAMILY.**  The exchanged bridge reads
each four-set gap determinant as the dual's pair gap form, which at rank three
is the dual's pair minor, nonnegative by the pair family at the transported
primitive tie. -/
theorem fourSetComplGapNonneg_of_pairMinorNonneg
    (hminor : PairMinorNonnegSixThree) : FourSetComplGapNonnegSixThree := by
  intro D htie hprim y z hyz
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 3) := exists_naimarkDual D (by norm_num)
  obtain ⟨F⟩ : Nonempty (SharpFrame N) := exists_sharpFrame N (by norm_num)
  have hm : (2 : ℕ) ≤ 6 := by norm_num
  obtain ⟨congruence, hunit, hcongr⟩ :=
    exists_congruence_to_one (posDef_totalGap D hm)
  have htie₂ := isTie_naimarkSharpDesign_of_isTie F hm htie
  have hprim₂ := isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie
    D N F hm hprim htie
  have hminor₂ := hminor _ htie₂ hprim₂ y z hyz
  have hbridge := naimarkSharp_exchanged_complPair_gap_det N F hm congruence
    hunit hcongr hyz
  rw [pairGapForm_eq_pairGapMinor] at hbridge
  have hty := D.weight_pos y
  have htz := D.weight_pos z
  have h1y : (0 : ℝ) < 1 - D.weight y := by linarith [weight_lt_one D hm y]
  have h1z : (0 : ℝ) < 1 - D.weight z := by linarith [weight_lt_one D hm z]
  have hCne : (congruence⁻¹).det ≠ 0 :=
    (Matrix.isUnit_nonsing_inv_det congruence hunit).ne_zero
  have hCsq : (0 : ℝ) < (congruence⁻¹).det ^ 2 := by positivity
  by_contra hneg
  push Not at hneg
  have hL : (1 - D.weight y) * (1 - D.weight z)
      * (subsetSum D (({y, z} : Finset (Fin 6))ᶜ) - 1).det < 0 :=
    mul_neg_of_pos_of_neg (mul_pos h1y h1z) hneg
  have hR : 0 ≤ (congruence⁻¹).det ^ 2 * (D.weight y * D.weight z)
      * pairGapMinor ((naimarkSharpDesign F hm).atom y)
        ((naimarkSharpDesign F hm).atom z) :=
    mul_nonneg (mul_nonneg hCsq.le (mul_pos hty htz).le) hminor₂
  linarith [hbridge]

/-- **THE `(6,3)` EXCHANGE.**  The sharp involution converts the pair family
into the four-set family of the SAME primitive-tie class, and back.  At
`(5,3)` the analogous exchange terminates at rank two, where the tie structure
is classified; at `(6,3)` it is a fixed-point equation on one cell.  The
landed four-set squeeze caps the exchanged determinant from above; the pair
family IS the matching floor at zero. -/
theorem pairMinorNonnegSixThree_iff_fourSetComplGapNonneg :
    PairMinorNonnegSixThree ↔ FourSetComplGapNonnegSixThree :=
  ⟨fourSetComplGapNonneg_of_pairMinorNonneg,
    pairMinorNonnegSixThree_of_fourSetComplGapNonneg⟩

end Gtz
