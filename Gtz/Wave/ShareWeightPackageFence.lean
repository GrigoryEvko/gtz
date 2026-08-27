import Gtz.Wave.PairDefectLaw
import Gtz.Wave.SharpDesignInvolution
import Gtz.Reduction.Reductions
import Gtz.Design.StressFreeNormalizer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

/-!
# The pointwise package does not force the share-weight law

`Gtz.ShareWeightLawSixThree` conjectures `s_c + t_c < 1` at each label of a
primitive `(6,3)` tie.  The campaign owns four pointwise laws at such ties:
primitivity, all-heavy leverages, the strict pair defect law at all fifteen
pairs, and the five-set clause (every erased five-set dominates strictly, which
is sharp heaviness by `Gtz.one_sub_naimarkSharpShare`).  This module settles,
with one exact rational witness, that these four laws TOGETHER — even at an
actual Parseval design — do NOT force the share-weight law.  Whatever proves
the law must consume the tie's no-strict-dominator half itself, not only its
landed label-wise corollaries.

## The witness

Two scaled orthogonal triads: `(3/2) e_i` at weight `52/165` each, and `4 f_i`
at weight `1/55` each, with `f` the rows of the rational rotation
`(1/3) [[2,-2,1],[2,1,-2],[1,2,2]]`.  Every check is exact rational
arithmetic:

* Parseval holds on the nose, and the weights sum to one.
* Leverages are `9/4, 9/4, 9/4, 16, 16, 16` — ALL-HEAVY.
* Shares are `39/55` and `16/55`; the shares sum to three.
* The design is PRIMITIVE: all fifteen pair areas are nonzero.
* The strict pair defect law holds at all fifteen pairs, with minimum slack
  `256/3025`.
* The five-set clause holds: `S_[6] − 1 = (69/4)·1` minus one atom stays
  positive definite at every label.
* And STILL `s_0 + t_0 = 117/165 + 52/165 = 169/165 > 1` — the share-weight
  law FAILS at the three heavy-weight labels.

The witness is of course NOT a tie: the first triad dominates STRICTLY
(`S_{012} − 1 = (5/4)·1`), and `Gtz.not_isTie_shareWeightFenceDesign` records
it.  That is the point: the strict-dominator refusal is exactly the tie half
that the pointwise package forgets, and this fence proves that half is where
the share-weight law must be paid for.

`Gtz.not_shareWeightFromPointwisePackageSixThree` packages the verdict.  It
also settles the finite projection question of the wave brief: the fifteen
strict defect inequalities, idempotence, trace three, all-heavy and even sharp
heaviness admit a common model whose `Q`-diagonal drops below the weight.
-/

namespace Gtz

open Matrix

/-- The six atoms: the scaled standard triad `(3/2) e_i`, then the scaled
rotated triad `4 f_i` with `f` the rows of `(1/3)[[2,-2,1],[2,1,-2],[1,2,2]]`. -/
noncomputable def shareWeightFenceAtom : Fin 6 → Fin 3 → ℝ
  | 0 => ![3 / 2, 0, 0]
  | 1 => ![0, 3 / 2, 0]
  | 2 => ![0, 0, 3 / 2]
  | 3 => ![8 / 3, -(8 / 3), 4 / 3]
  | 4 => ![8 / 3, 4 / 3, -(8 / 3)]
  | 5 => ![4 / 3, 8 / 3, 8 / 3]

/-- Weight `52/165` on each standard atom and `1/55` on each rotated atom. -/
noncomputable def shareWeightFenceWeight : Fin 6 → ℝ
  | 0 => 52 / 165
  | 1 => 52 / 165
  | 2 => 52 / 165
  | 3 => 1 / 55
  | 4 => 1 / 55
  | 5 => 1 / 55

/-- The fence as a weighted `(6,3)` design.  Parseval is exact: the standard
triad contributes `(52/165)(9/4) = 117/165` on the diagonal, the rotated triad
`(1/55)(16) = 48/165`, and every off-diagonal entry cancels because the
rotation has orthogonal columns. -/
noncomputable def shareWeightFenceDesign : WeightedDesign 6 3 where
  atom := shareWeightFenceAtom
  weight := shareWeightFenceWeight
  weight_pos := by intro label; fin_cases label <;> norm_num [shareWeightFenceWeight]
  weight_sum_one := by rw [Fin.sum_univ_six]; norm_num [shareWeightFenceWeight]
  isParseval := by
    rw [Fin.sum_univ_six]
    ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;>
      simp [shareWeightFenceAtom, shareWeightFenceWeight, atomMatrix,
        Matrix.cons_val_two] <;> norm_num

theorem shareWeightFenceDesign_atom :
    shareWeightFenceDesign.atom = shareWeightFenceAtom := rfl

theorem shareWeightFenceDesign_weight :
    shareWeightFenceDesign.weight = shareWeightFenceWeight := rfl

/-- **The leverage profile: three atoms at `9/4` and three at `16`.** -/
theorem shareWeightFenceDesign_leverage (label : Fin 6) :
    leverageOf (shareWeightFenceDesign.atom label)
      = if label.val < 3 then 9 / 4 else 16 := by
  fin_cases label <;>
    norm_num [leverageOf, shareWeightFenceDesign, shareWeightFenceAtom,
      Fin.sum_univ_three, Matrix.cons_val_two]

/-- **ALL-HEAVY**: every leverage passes one. -/
theorem allHeavy_shareWeightFenceDesign : AllHeavy shareWeightFenceDesign := by
  intro label
  rw [shareWeightFenceDesign_leverage]
  fin_cases label <;> norm_num

/-- **The share profile: `39/55` on the heavy-weight triad, `16/55` on the
light one.** -/
theorem shareWeightFenceDesign_atomShare (label : Fin 6) :
    atomShare shareWeightFenceDesign label
      = if label.val < 3 then 39 / 55 else 16 / 55 := by
  rw [atomShare, shareWeightFenceDesign_leverage, shareWeightFenceDesign_weight]
  fin_cases label <;> norm_num [shareWeightFenceWeight]

/-- **THE VIOLATION.**  At label `0` the share plus the weight is
`169/165 > 1`: the share-weight law FAILS at the fence. -/
theorem one_lt_atomShare_add_weight_shareWeightFenceDesign :
    1 < atomShare shareWeightFenceDesign 0 + shareWeightFenceDesign.weight 0 := by
  rw [shareWeightFenceDesign_atomShare, shareWeightFenceDesign_weight]
  norm_num [shareWeightFenceWeight]

/-- **PRIMITIVITY**: no two atoms are parallel.  Every pair area
`ℓ_c ℓ_d − ⟨g_c, g_d⟩²` is a nonzero rational (`81/16`, `20`, `32` or `256`). -/
theorem isPrimitiveDesign_shareWeightFenceDesign :
    IsPrimitiveDesign shareWeightFenceDesign := by
  intro kept drop ratio hne hcon
  have hzero : crossNormSq (shareWeightFenceDesign.atom kept)
      (shareWeightFenceDesign.atom drop) = 0 :=
    (crossNormSq_eq_zero_iff_dependent _ _).mpr (Or.inr ⟨ratio, hcon⟩)
  rw [crossNormSq_eq_leverage_mul_sub_sq] at hzero
  fin_cases kept <;> fin_cases drop <;>
    first
      | exact hne rfl
      | norm_num [shareWeightFenceDesign, shareWeightFenceAtom, leverageOf,
          dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] at hzero

/-- **THE STRICT PAIR DEFECT LAW HOLDS AT ALL FIFTEEN PAIRS** of the fence,
with minimum slack `256/3025` at the heavy-light pairs of largest reading. -/
theorem shareWeightFenceDesign_strict_pairDefect {c d : Fin 6} (hcd : c ≠ d) :
    shareWeightFenceDesign.weight c * shareWeightFenceDesign.weight d
        * (shareWeightFenceDesign.atom c ⬝ᵥ shareWeightFenceDesign.atom d) ^ 2
      < (1 - atomShare shareWeightFenceDesign c)
        * (1 - atomShare shareWeightFenceDesign d) := by
  rw [shareWeightFenceDesign_atomShare, shareWeightFenceDesign_atomShare]
  fin_cases c <;> fin_cases d <;>
    first
      | exact absurd rfl hcd
      | norm_num [shareWeightFenceDesign, shareWeightFenceAtom,
          shareWeightFenceWeight, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_two]

/-- The full atom sum of the fence is `(73/4)·1`. -/
theorem subsetSum_univ_shareWeightFenceDesign :
    subsetSum shareWeightFenceDesign Finset.univ
      = !![73 / 4, 0, 0; 0, 73 / 4, 0; 0, 0, 73 / 4] := by
  rw [subsetSum, Fin.sum_univ_six]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [shareWeightFenceDesign, shareWeightFenceAtom, atomMatrix,
      Matrix.cons_val_two] <;> norm_num

/-- **THE FIVE-SET CLAUSE HOLDS AT THE FENCE**: erasing any one label leaves a
strictly dominating five-set.  This is sharp heaviness in the form
`Gtz.forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie` produces at ties,
and it holds here WITHOUT a tie. -/
theorem shareWeightFenceDesign_posDef_gap_erase (p : Fin 6) :
    (subsetSum shareWeightFenceDesign (Finset.univ.erase p) - 1).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_subsetSum_sub_one _ _, ?_⟩
  intro xvec hx
  have hx2 : 0 < xvec ⬝ᵥ xvec := dotProduct_self_pos hx
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    dotProduct_subsetSum_mulVec_of_finset,
    Finset.sum_erase_eq_sub (Finset.mem_univ p), Fin.sum_univ_six]
  rw [dotProduct_self_eq_sum_sq, Fin.sum_univ_three] at hx2 ⊢
  fin_cases p <;>
    · simp only [shareWeightFenceDesign, shareWeightFenceAtom, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      nlinarith [hx2, sq_nonneg (xvec 0), sq_nonneg (xvec 1), sq_nonneg (xvec 2),
        sq_nonneg (xvec 0 + xvec 1), sq_nonneg (xvec 0 - xvec 1),
        sq_nonneg (xvec 0 + xvec 2), sq_nonneg (xvec 0 - xvec 2),
        sq_nonneg (xvec 1 + xvec 2), sq_nonneg (xvec 1 - xvec 2)]

/-- **THE FIRST TRIAD DOMINATES STRICTLY**: `S_{012} − 1 = (5/4)·1 ≻ 0`. -/
theorem shareWeightFenceDesign_posDef_gap_base :
    (subsetSum shareWeightFenceDesign ({0, 1, 2} : Finset (Fin 6)) - 1).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_subsetSum_sub_one _ _, ?_⟩
  intro xvec hx
  have hx2 : 0 < xvec ⬝ᵥ xvec := dotProduct_self_pos hx
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    dotProduct_subsetSum_mulVec_of_finset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [dotProduct_self_eq_sum_sq, Fin.sum_univ_three] at hx2 ⊢
  simp only [shareWeightFenceDesign, shareWeightFenceAtom, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  nlinarith [hx2]

/-- **THE FENCE IS NOT A TIE** — a tie refuses every strict dominator, and the
first triad dominates strictly. -/
theorem not_isTie_shareWeightFenceDesign : ¬ IsTie shareWeightFenceDesign := by
  intro htie
  exact htie.2 ({0, 1, 2} : Finset (Fin 6)) (by decide)
    shareWeightFenceDesign_posDef_gap_base

/-- The pointwise package: primitivity, all-heavy, the strict pair defect law
and the five-set clause force the share-weight law at every label of a `(6,3)`
design.  FALSE — the next theorem refutes it. -/
def ShareWeightFromPointwisePackageSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsPrimitiveDesign D → AllHeavy D →
    (∀ c d : Fin 6, c ≠ d →
      D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2
        < (1 - atomShare D c) * (1 - atomShare D d)) →
    (∀ p : Fin 6, (subsetSum D (Finset.univ.erase p) - 1).PosDef) →
    ∀ c : Fin 6, atomShare D c + D.weight c < 1

/-- **THE VERDICT ON THE POINTWISE PACKAGE.**  Primitivity, all-heavy, all
fifteen strict pair defect inequalities and the five-set clause do NOT force
the share-weight law: the fence satisfies every hypothesis and violates the
conclusion at label `0` by `4/165`.  A proof of
`Gtz.ShareWeightLawSixThree` must consume the refusal of strict dominators
itself. -/
theorem not_shareWeightFromPointwisePackageSixThree :
    ¬ ShareWeightFromPointwisePackageSixThree := by
  intro hpackage
  have hlaw := hpackage shareWeightFenceDesign
    isPrimitiveDesign_shareWeightFenceDesign
    allHeavy_shareWeightFenceDesign
    (fun c d hcd => shareWeightFenceDesign_strict_pairDefect hcd)
    shareWeightFenceDesign_posDef_gap_erase 0
  have hviol := one_lt_atomShare_add_weight_shareWeightFenceDesign
  linarith

end Gtz
