import Gtz.Wave.ProjectionMinorShift
import Gtz.Quantitative.ChartDuality
import Gtz.Wave.TieStratumClassification
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.ShareOneForcing
import Gtz.Wave.CornerFormConsumers
import Gtz.Design.UniversalNeedle
import Gtz.Ties.TotalTieCorankOne

/-!
# The pair defect law, its equality case, and the strict form at primitive ties

Write `s_c = Gtz.atomShare D c` for the share and `t_c = D.weight c` for the
weight of a label.  This module proves five laws and states one target.

## The five laws

* `Gtz.weight_mul_sq_dotProduct_le_shareDefect_product` — **THE PAIR DEFECT
  LAW.**  For each design and each label pair, Parseval alone gives
  `t_c t_d (g_c ⬝ᵥ g_d)² ≤ (1 - s_c)(1 - s_d)`.  The proof reads the
  two-by-two principal minor of `1 - P`, where `P` is the projection form.
* `Gtz.exists_orthogonal_of_pairDefect_eq` — **THE EQUALITY CASE.**  Equality
  puts the other `m - 2` atoms in one plane: a nonzero normal reads each of
  them as zero.
* `Gtz.weight_mul_sq_dotProduct_lt_shareDefect_product_of_isPrimitiveDesign_of_isTie`
  — **THE STRICT DEFECT LAW.**  At a primitive `(6,3)` tie the equality case
  needs four coplanar atoms, and the landed coplanar cap
  `Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie` forbids that.
* `Gtz.shareGap_product_lt_shareDefect_product_of_pairGapMinor_eq_zero` —
  **THE ANCHORED ODDS LAW.**  At an anchored pair the vanished minor turns the
  strict defect law into `(s_y - t_y)(s_z - t_z) < (1 - s_y)(1 - s_z)`.
* `Gtz.exists_two_light_of_hasCornerDominator` — **THE CORNER TWO-LIGHT
  COROLLARY.**  A corner dominator has three anchored inside pairs, so a
  minimum of two inside labels obey `2 s_i < 1 + t_i`.

## The five-set share law, constant one

`Gtz.weightFloor_lt_one_sub_atomShare_of_isPrimitiveDesign_of_isTie` proves
`tau < 1 - s_p` for each label `p` of a primitive `(6,3)` tie and each floor
`tau` on the other five weights.  The five-set clause
`Gtz.forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie` pays for the
constant one.

RETIRED AT TIES: this supersedes the `5 tau / 6` floor of
`Gtz.weightFloor_le_one_sub_atomShare_sixThree_sharp` at each primitive `(6,3)`
tie.  The two theorems stay incomparable in scope.  The sharp `5/6` theorem
holds on the full-dimensional no-strict-dominator set, where the five-set
clause is not available.  This law is sharper in constant, on the tie set only.

## The stated target

`Gtz.ShareWeightLawSixThree` is the conjectured bound `s_c + t_c < 1` at each
label of a primitive `(6,3)` tie.  NOT PROVED here — the docstring records the
three gates on this target.
-/

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## Part 1 — the pair defect law from Parseval alone -/

/-- The two-by-two principal minor of `1 - P` at a label pair, in design
vocabulary.  The diagonal of `P` is the share, and the squared off-diagonal
entry is `t_c t_d (g_c ⬝ᵥ g_d)²`.  No hypothesis on the pair is necessary. -/
theorem det_one_sub_pairSubmatrix_projectionOfDesign (D : WeightedDesign m k)
    (c d : Fin m) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ)
        - (projectionOfDesign D).submatrix ![c, d] ![c, d]).det
      = (1 - atomShare D c) * (1 - atomShare D d)
        - D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2 := by
  have e00 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)
      - (projectionOfDesign D).submatrix ![c, d] ![c, d]) 0 0 = 1 - atomShare D c := by
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.one_apply_eq, projectionOfDesign_diagonal, atomShare]
  have e11 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)
      - (projectionOfDesign D).submatrix ![c, d] ![c, d]) 1 1 = 1 - atomShare D d := by
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, projectionOfDesign_diagonal, atomShare]
  have e01 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)
      - (projectionOfDesign D).submatrix ![c, d] ![c, d]) 0 1
      = -(Real.sqrt (D.weight c) * Real.sqrt (D.weight d) * (D.atom c ⬝ᵥ D.atom d)) := by
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, projectionOfDesign_apply,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)]
    ring
  have e10 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)
      - (projectionOfDesign D).submatrix ![c, d] ![c, d]) 1 0
      = -(Real.sqrt (D.weight d) * Real.sqrt (D.weight c) * (D.atom d ⬝ᵥ D.atom c)) := by
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, projectionOfDesign_apply,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  rw [Matrix.det_fin_two, e00, e01, e10, e11, dotProduct_comm (D.atom d) (D.atom c)]
  have hsc := Real.mul_self_sqrt (D.weight_pos c).le
  have hsd := Real.mul_self_sqrt (D.weight_pos d).le
  linear_combination
    (-(Real.sqrt (D.weight d) * Real.sqrt (D.weight d) * (D.atom c ⬝ᵥ D.atom d) ^ 2)) * hsc
      - (D.weight c * (D.atom c ⬝ᵥ D.atom d) ^ 2) * hsd

/-- **THE PAIR DEFECT LAW, FROM PARSEVAL ALONE.**  For each `(m, k)` design and
each pair of distinct labels,

  `t_c t_d (g_c ⬝ᵥ g_d)² ≤ (1 - s_c)(1 - s_d)`.

The projection form `P` is a symmetric idempotent, so `1 - P` is positive
semidefinite, and its two-by-two principal minors are nonnegative. -/
theorem weight_mul_sq_dotProduct_le_shareDefect_product (D : WeightedDesign m k)
    {c d : Fin m} (hcd : c ≠ d) :
    D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2
      ≤ (1 - atomShare D c) * (1 - atomShare D d) := by
  have hinj : Function.Injective (![c, d] : Fin 2 → Fin m) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hdet := (posSemidef_one_sub_submatrix_projectionOfDesign D ![c, d] hinj).det_nonneg
  rw [det_one_sub_pairSubmatrix_projectionOfDesign D c d] at hdet
  linarith

/-! ## Part 2 — the equality case is a common orthogonal for the complement -/

/-- **THE EQUALITY CASE OF THE PAIR DEFECT LAW.**  Equality at the pair
`{c, d}` puts the other `m - 2` atoms in one plane: some nonzero vector `x`
reads each atom outside the pair as zero.

The proof: at equality the two-by-two block of `1 - P` at the pair is
singular, its kernel vector spreads to an index vector `w` in the kernel of
the full `1 - P`, and `w = P w` factors `w` through the atom space.  The
factor vector `x` is the normal. -/
theorem exists_orthogonal_of_pairDefect_eq (D : WeightedDesign m k) {c d : Fin m}
    (hcd : c ≠ d)
    (heq : D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2
      = (1 - atomShare D c) * (1 - atomShare D d)) :
    ∃ x : Fin k → ℝ, x ≠ 0 ∧ ∀ e : Fin m, e ≠ c → e ≠ d → D.atom e ⬝ᵥ x = 0 := by
  classical
  have hdetzero : ((1 : Matrix (Fin 2) (Fin 2) ℝ)
      - (projectionOfDesign D).submatrix ![c, d] ![c, d]).det = 0 := by
    rw [det_one_sub_pairSubmatrix_projectionOfDesign D c d]
    linear_combination -heq
  obtain ⟨v, hvne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetzero
  -- the two rows of the block kernel equation
  have h0 := congrFun hMv 0
  have h1 := congrFun hMv 1
  simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Pi.zero_apply] at h0 h1
  have hrowc : projectionOfDesign D c c * v 0 + projectionOfDesign D c d * v 1 = v 0 := by
    linear_combination -h0
  have hrowd : projectionOfDesign D d c * v 0 + projectionOfDesign D d d * v 1 = v 1 := by
    linear_combination -h1
  -- the index vector supported on the pair
  set w : Fin m → ℝ := Pi.single c (v 0) + Pi.single d (v 1) with hw
  have hwc : w c = v 0 := by
    rw [hw, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hcd, add_zero]
  have hwd : w d = v 1 := by
    rw [hw, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hcd), Pi.single_eq_same, zero_add]
  have hwe : ∀ e : Fin m, e ≠ c → e ≠ d → w e = 0 := by
    intro e hec hed
    rw [hw, Pi.add_apply, Pi.single_eq_of_ne hec, Pi.single_eq_of_ne hed, add_zero]
  have hPw : ∀ e : Fin m, (projectionOfDesign D *ᵥ w) e
      = projectionOfDesign D e c * v 0 + projectionOfDesign D e d * v 1 := by
    intro e
    rw [hw, Matrix.mulVec_add, Pi.add_apply]
    have hcpart : (projectionOfDesign D *ᵥ Pi.single c (v 0)) e
        = projectionOfDesign D e c * v 0 := by
      show (fun j => projectionOfDesign D e j) ⬝ᵥ Pi.single c (v 0) = _
      rw [dotProduct_single]
    have hdpart : (projectionOfDesign D *ᵥ Pi.single d (v 1)) e
        = projectionOfDesign D e d * v 1 := by
      show (fun j => projectionOfDesign D e j) ⬝ᵥ Pi.single d (v 1) = _
      rw [dotProduct_single]
    rw [hcpart, hdpart]
  -- the quadratic form of `1 - P` at `w` is zero
  have hQc : ((1 - projectionOfDesign D) *ᵥ w) c = 0 := by
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, hPw c, hwc]
    linear_combination -hrowc
  have hQd : ((1 - projectionOfDesign D) *ᵥ w) d = 0 := by
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, hPw d, hwd]
    linear_combination -hrowd
  have hdotw : ∀ u : Fin m → ℝ, w ⬝ᵥ u = v 0 * u c + v 1 * u d := by
    intro u
    rw [hw, add_dotProduct, single_dotProduct, single_dotProduct]
  have hquad : w ⬝ᵥ ((1 - projectionOfDesign D) *ᵥ w) = 0 := by
    rw [hdotw, hQc, hQd]
    ring
  -- the idempotent norm argument: the quadratic form is the image norm
  have hsymmQ := transpose_one_sub_projectionOfDesign D
  have hidemQ := one_sub_projectionOfDesign_mul_self D
  have hnorm : ((1 - projectionOfDesign D) *ᵥ w) ⬝ᵥ ((1 - projectionOfDesign D) *ᵥ w)
      = w ⬝ᵥ ((1 - projectionOfDesign D) *ᵥ w) := by
    calc ((1 - projectionOfDesign D) *ᵥ w) ⬝ᵥ ((1 - projectionOfDesign D) *ᵥ w)
        = (((1 - projectionOfDesign D) *ᵥ w) ᵥ* (1 - projectionOfDesign D)) ⬝ᵥ w :=
          Matrix.dotProduct_mulVec _ _ _
      _ = (((1 - projectionOfDesign D)ᵀ *ᵥ ((1 - projectionOfDesign D) *ᵥ w)) ⬝ᵥ w) := by
          rw [← Matrix.mulVec_transpose]
      _ = (((1 - projectionOfDesign D) *ᵥ ((1 - projectionOfDesign D) *ᵥ w)) ⬝ᵥ w) := by
          rw [hsymmQ]
      _ = ((((1 - projectionOfDesign D) * (1 - projectionOfDesign D)) *ᵥ w) ⬝ᵥ w) := by
          rw [Matrix.mulVec_mulVec]
      _ = (((1 - projectionOfDesign D) *ᵥ w) ⬝ᵥ w) := by rw [hidemQ]
      _ = w ⬝ᵥ ((1 - projectionOfDesign D) *ᵥ w) := dotProduct_comm _ _
  have hker : (1 - projectionOfDesign D) *ᵥ w = 0 := by
    rw [hquad] at hnorm
    exact dotProduct_self_eq_zero.mp hnorm
  have hfix : projectionOfDesign D *ᵥ w = w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hker
    exact (sub_eq_zero.mp hker).symm
  -- the normal vector: factor `w` through the atom space
  have hread : ∀ (y : Fin k → ℝ) (e : Fin m), (scaledAtomRows D *ᵥ y) e
      = Real.sqrt (D.weight e) * (D.atom e ⬝ᵥ y) := by
    intro y e
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [scaledAtomRows, Matrix.of_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hVx : scaledAtomRows D *ᵥ ((scaledAtomRows D)ᵀ *ᵥ w) = w := by
    have hproj : scaledAtomRows D * (scaledAtomRows D)ᵀ = projectionOfDesign D := rfl
    rw [Matrix.mulVec_mulVec, hproj]
    exact hfix
  refine ⟨(scaledAtomRows D)ᵀ *ᵥ w, ?_, ?_⟩
  · intro hzero
    rw [hzero, Matrix.mulVec_zero] at hVx
    have hwzero : w = 0 := hVx.symm
    have hv0 : v 0 = 0 := by rw [← hwc, hwzero]; rfl
    have hv1 : v 1 = 0 := by rw [← hwd, hwzero]; rfl
    apply hvne
    funext i
    fin_cases i
    · exact hv0
    · exact hv1
  · intro e hec hed
    have hprod : Real.sqrt (D.weight e) * (D.atom e ⬝ᵥ ((scaledAtomRows D)ᵀ *ᵥ w)) = 0 := by
      rw [← hread _ e, hVx]
      exact hwe e hec hed
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd h (ne_of_gt (Real.sqrt_pos.mpr (D.weight_pos e)))
    · exact h

/-! ## Part 3 — the strict defect law at primitive `(6,3)` ties -/

/-- **THE STRICT DEFECT LAW.**  At a primitive `(6,3)` tie each pair obeys

  `t_c t_d (g_c ⬝ᵥ g_d)² < (1 - s_c)(1 - s_d)`.

Equality puts the four complementary atoms on one plane, and
`Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie` caps a coplanar set
of such a tie at three labels. -/
theorem weight_mul_sq_dotProduct_lt_shareDefect_product_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {c d : Fin 6} (hcd : c ≠ d) :
    D.weight c * D.weight d * (D.atom c ⬝ᵥ D.atom d) ^ 2
      < (1 - atomShare D c) * (1 - atomShare D d) := by
  rcases lt_or_eq_of_le (weight_mul_sq_dotProduct_le_shareDefect_product D hcd) with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨normal, hnormalNe, horth⟩ := exists_orthogonal_of_pairDefect_eq D hcd heq
    have hcoplanar : ∀ label ∈ (({c, d} : Finset (Fin 6))ᶜ), D.atom label ⬝ᵥ normal = 0 := by
      intro label hmem
      rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hmem
      push Not at hmem
      exact horth label hmem.1 hmem.2
    have hcap := card_coplanar_le_three_of_isPrimitiveDesign_of_isTie D hprimitive htie
      (({c, d} : Finset (Fin 6))ᶜ) hnormalNe hcoplanar
    rw [Finset.card_compl, Finset.card_pair hcd, Fintype.card_fin] at hcap
    omega

/-! ## Part 4 — the anchored odds law -/

/-- **THE ANCHORED ODDS LAW.**  At an anchored pair of a primitive `(6,3)` tie
— a pair whose `Gtz.pairGapMinor` is zero —

  `(s_y - t_y)(s_z - t_z) < (1 - s_y)(1 - s_z)`.

The vanished minor gives `(g_y ⬝ᵥ g_z)² = (ℓ_y - 1)(ℓ_z - 1)`, and the strict
defect law prices the product.  No heaviness hypothesis is necessary. -/
theorem shareGap_product_lt_shareDefect_product_of_pairGapMinor_eq_zero
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {y z : Fin 6} (hyz : y ≠ z)
    (hanchor : pairGapMinor (D.atom y) (D.atom z) = 0) :
    (atomShare D y - D.weight y) * (atomShare D z - D.weight z)
      < (1 - atomShare D y) * (1 - atomShare D z) := by
  have hstrict :=
    weight_mul_sq_dotProduct_lt_shareDefect_product_of_isPrimitiveDesign_of_isTie
      D hprimitive htie hyz
  have hgram : (atomShare D y - D.weight y) * (atomShare D z - D.weight z)
      = D.weight y * D.weight z * (D.atom y ⬝ᵥ D.atom z) ^ 2 := by
    rw [pairGapMinor] at hanchor
    simp only [atomShare]
    linear_combination (D.weight y * D.weight z) * hanchor
  rw [hgram]
  exact hstrict

/-! ## Part 5 — the corner two-light corollary -/

/-- **TWO INSIDE LABELS OF A CORNER TRIPLE ARE LIGHT.**  At a primitive `(6,3)`
tie with three vanished inside pair minors, a minimum of two of the three
labels obey `2 s_i < 1 + t_i`.  If two labels refuse the bound, the product of
their share gaps beats the product of their share defects, against the
anchored odds law at that pair. -/
theorem exists_two_light_of_insideMinors_eq_zero (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hXY : pairGapMinor (D.atom x) (D.atom y) = 0)
    (hXZ : pairGapMinor (D.atom x) (D.atom z) = 0)
    (hYZ : pairGapMinor (D.atom y) (D.atom z) = 0) :
    ∃ i j : Fin 6, i ≠ j ∧ i ∈ ({x, y, z} : Finset (Fin 6))
      ∧ j ∈ ({x, y, z} : Finset (Fin 6))
      ∧ 2 * atomShare D i < 1 + D.weight i ∧ 2 * atomShare D j < 1 + D.weight j := by
  have hclash : ∀ a b : Fin 6, a ≠ b → pairGapMinor (D.atom a) (D.atom b) = 0 →
      2 * atomShare D a < 1 + D.weight a ∨ 2 * atomShare D b < 1 + D.weight b := by
    intro a b hab hmin
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hodds := shareGap_product_lt_shareDefect_product_of_pairGapMinor_eq_zero
      D hprimitive htie hab hmin
    have hsa := atomShare_lt_one_of_isTie D htie a
    have hsb := atomShare_lt_one_of_isTie D htie b
    have h2 : (0 : ℝ) < 1 - atomShare D b := by linarith
    have h3 : 1 - atomShare D a ≤ atomShare D a - D.weight a := by linarith
    have h4 : 1 - atomShare D b ≤ atomShare D b - D.weight b := by linarith
    have h5 : (1 - atomShare D a) * (1 - atomShare D b)
        ≤ (atomShare D a - D.weight a) * (atomShare D b - D.weight b) :=
      mul_le_mul h3 h4 h2.le (by linarith)
    linarith
  rcases hclash x y hxy hXY with hxlight | hylight
  · rcases hclash y z hyz hYZ with hylight | hzlight
    · exact ⟨x, y, hxy, by simp, by simp, hxlight, hylight⟩
    · exact ⟨x, z, hxz, by simp, by simp, hxlight, hzlight⟩
  · rcases hclash x z hxz hXZ with hxlight | hzlight
    · exact ⟨x, y, hxy, by simp, by simp, hxlight, hylight⟩
    · exact ⟨y, z, hyz, by simp, by simp, hylight, hzlight⟩

/-- **THE CORNER TWO-LIGHT COROLLARY.**  At a primitive `(6,3)` tie with a
corner dominator, two distinct labels obey `2 s_i < 1 + t_i`.  The entry
`Gtz.exists_cornerPackage_of_hasCornerDominator` supplies the three vanished
inside pair minors. -/
theorem exists_two_light_of_hasCornerDominator (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (hcorner : HasCornerDominator D) :
    ∃ i j : Fin 6, i ≠ j ∧ 2 * atomShare D i < 1 + D.weight i
      ∧ 2 * atomShare D j < 1 + D.weight j := by
  obtain ⟨x, y, z, lam, u, hxy, hxz, hyz, hlam, hunit, hdom, hlev, hXY, hXZ, hYZ⟩ :=
    exists_cornerPackage_of_hasCornerDominator D hcorner
  obtain ⟨i, j, hij, _, _, hi, hj⟩ :=
    exists_two_light_of_insideMinors_eq_zero D hprimitive htie hxy hxz hyz hXY hXZ hYZ
  exact ⟨i, j, hij, hi, hj⟩

/-! ## Part 6 — the five-set share law with constant one -/

/-- **THE FIVE-SET SHARE LAW, CONSTANT ONE.**  At a primitive `(6,3)` tie, a
floor `tau` on the five weights away from `p` obeys `tau < 1 - s_p`.

The probe is the unit vector along `g_p`.  Parseval reads `1 - s_p` as the
weighted energy of the other five atoms at the probe, and the five-set clause
`Gtz.forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie` makes the
unweighted energy pass one.

RETIRED AT TIES: this beats `Gtz.weightFloor_le_one_sub_atomShare_sixThree_sharp`
(`5 tau / 6`) at ties.  The `5/6` theorem holds on the full-dimensional
no-strict-dominator set, where the five-set clause is not available, so the
two are incomparable in scope. -/
theorem weightFloor_lt_one_sub_atomShare_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (p : Fin 6) {tau : ℝ} (hfloor : ∀ c, c ≠ p → tau ≤ D.weight c) :
    tau < 1 - atomShare D p := by
  rcases le_or_gt tau 0 with htau | htau
  · have hshare := atomShare_lt_one_of_isTie D htie p
    linarith
  · have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie
    have hlev : 1 < leverageOf (D.atom p) := hheavy p
    have hlevpos : 0 < leverageOf (D.atom p) := by linarith
    have hsqrtpos : 0 < Real.sqrt (leverageOf (D.atom p)) := Real.sqrt_pos.mpr hlevpos
    have hself : D.atom p ⬝ᵥ D.atom p = leverageOf (D.atom p) :=
      dotProduct_self_eq_sum_sq (D.atom p)
    have hss : Real.sqrt (leverageOf (D.atom p)) * Real.sqrt (leverageOf (D.atom p))
        = leverageOf (D.atom p) := Real.mul_self_sqrt hlevpos.le
    set probe : Fin 3 → ℝ := (Real.sqrt (leverageOf (D.atom p)))⁻¹ • D.atom p with hprobe
    have hunit : probe ⬝ᵥ probe = 1 := by
      rw [hprobe, smul_dotProduct, dotProduct_smul, hself, smul_eq_mul, smul_eq_mul]
      have hdiv : (Real.sqrt (leverageOf (D.atom p)))⁻¹
          * ((Real.sqrt (leverageOf (D.atom p)))⁻¹ * leverageOf (D.atom p))
          = leverageOf (D.atom p)
            / (Real.sqrt (leverageOf (D.atom p)) * Real.sqrt (leverageOf (D.atom p))) := by
        ring
      rw [hdiv, hss, div_self (ne_of_gt hlevpos)]
    have hprobeNe : probe ≠ 0 := by
      intro hzero
      rw [hzero] at hunit
      simp at hunit
    have hposDef := forall_posDef_gap_erase_of_isPrimitiveDesign_of_isTie
      D hprimitive htie p
    have hquadPos := (Matrix.posDef_iff_dotProduct_mulVec.mp hposDef).2 hprobeNe
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
      dotProduct_subsetSum_mulVec_of_finset, Matrix.one_mulVec, hunit] at hquadPos
    have hbig : 1 < ∑ c ∈ Finset.univ.erase p, (D.atom c ⬝ᵥ probe) ^ 2 := by linarith
    have hpars := sum_weight_mul_sq_dotProduct D probe
    rw [hunit, ← Finset.add_sum_erase Finset.univ
      (fun label => D.weight label * (D.atom label ⬝ᵥ probe) ^ 2)
      (Finset.mem_univ p)] at hpars
    have hpread : D.atom p ⬝ᵥ probe = Real.sqrt (leverageOf (D.atom p)) := by
      rw [hprobe, dotProduct_smul, hself, smul_eq_mul,
        show (Real.sqrt (leverageOf (D.atom p)))⁻¹ * leverageOf (D.atom p)
          = leverageOf (D.atom p) / Real.sqrt (leverageOf (D.atom p)) from by ring,
        Real.div_sqrt]
    have hpterm : D.weight p * (D.atom p ⬝ᵥ probe) ^ 2 = atomShare D p := by
      rw [hpread, Real.sq_sqrt hlevpos.le, atomShare]
    rw [hpterm] at hpars
    have hterm : ∀ c ∈ Finset.univ.erase p,
        tau * (D.atom c ⬝ᵥ probe) ^ 2 ≤ D.weight c * (D.atom c ⬝ᵥ probe) ^ 2 := by
      intro c hc
      exact mul_le_mul_of_nonneg_right (hfloor c (Finset.mem_erase.mp hc).1) (sq_nonneg _)
    have hsumfloor : tau * ∑ c ∈ Finset.univ.erase p, (D.atom c ⬝ᵥ probe) ^ 2
        ≤ ∑ c ∈ Finset.univ.erase p, D.weight c * (D.atom c ⬝ᵥ probe) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have htimes : tau * 1 < tau * ∑ c ∈ Finset.univ.erase p, (D.atom c ⬝ᵥ probe) ^ 2 :=
      mul_lt_mul_of_pos_left hbig htau
    linarith

/-- **THE FIVE-SET SHARE LAW AT THE MINIMUM WEIGHT.**  At a primitive `(6,3)`
tie, the minimum weight away from `p` stays strictly below `1 - s_p`. -/
theorem inf_weight_erase_lt_one_sub_atomShare_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (p : Fin 6) (hne : (Finset.univ.erase p).Nonempty) :
    (Finset.univ.erase p).inf' hne D.weight < 1 - atomShare D p := by
  refine weightFloor_lt_one_sub_atomShare_of_isPrimitiveDesign_of_isTie
    D hprimitive htie p ?_
  intro c hc
  exact Finset.inf'_le D.weight (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)

/-! ## Part 7 — the conjectured share-weight law, stated only -/

/-- **THE SHARE-WEIGHT LAW AT `(6,3)`, STATED ONLY.**  At each label of a
primitive `(6,3)` tie, the share plus the weight stays below one.  NOT PROVED.

Three records gate this target:

- The measured spike escape VIOLATES this law.  At the spike label the sum
  `s + t` is `1.000088`.  So the law excludes the escape region.
- A derivation through the plain Gale dual is INVALID.  The tie-preserving
  dual is `Gtz.naimarkSharpDesign`, and that dual rescales each co-atom by
  `√(t/(1-t))`.  This is the naive-dual trap.
- The law is FALSE over `ℂ`.  At `Gtz.complexHingeSixDesign` the spike label
  has `s + t = 1 + 1/25`. -/
def ShareWeightLawSixThree : Prop :=
  ∀ D : WeightedDesign 6 3, IsTie D → IsPrimitiveDesign D →
    ∀ c, atomShare D c + D.weight c < 1

end Gtz
