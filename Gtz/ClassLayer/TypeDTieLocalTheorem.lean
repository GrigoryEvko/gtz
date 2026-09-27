/-
# Type-D ties: the weight row, the class `55` and the local theorem

A type-D design is a `(6,3)` design with two repeated atoms, `a₃ = a₀` and `a₂ = a₁`. The
uniform split tie `Gtz.splitTieDDesign` is a type-D tie. The type-D ties at general weights are a
family of ties of the class `55`. The merge of the two repeated pairs gives a `(4,3)` design
(`Gtz.typeDMergedDesign`) with the atoms `a₀, a₁, a₄, a₅` and the weights
`t₀ + t₃, t₁ + t₂, t₄, t₅`. The merged design of a type-D tie is a tie, because each merged
subset sum is a subset sum of the type-D design.

## The merged tie (sections 1 to 6)

At a `(4,3)` tie, the criterion `Gtz.isTie_iff_leverage_identity` puts each merged atom on the
budget boundary `3 s = 2 + T`. The co-share of a merged atom is `u_x = 1 - s_x`. The one-point
and two-point marginals of the determinantal measure of the merged design give two laws:

* The squared bracket of three merged atoms, times their weights, is `u` of the fourth atom.
* The pair determinant `T_x T_y ((|a_x|² - 1)(|a_y|² - 1) - (a_x · a_y)²)` is `3 u_x u_y`.

## The weight row (section 7)

The canonical stress `μ_C = d_C / t^C` of `Gtz.Reduction.CanonicalStress` is the squared bracket
of the atoms of `C`. It has the same value on the copies of a merged triple. The weight row
`W_c = Σ_{C ∋ c} μ_C K_{C \ c}` (`Gtz.weightStressRow`) of the type-D design is equal to the weight
row of the merged tie. The two laws give `T · W_c = 9 U` at each atom, with
`T = (t₀ + t₃)(t₁ + t₂) t₄ t₅` and `U = u_A u_B u₄ u₅`. The row is constant. Then the canonical
stress is a Gordan stress in the weight directions (`Gtz.weightGordan_iff_row_const`).

## The class of the tie (sections 8 to 11)

Each type-D tie has fifteen nonzero pairings, and it is blocked. Its link word is `620`, and it
is in the class `55` (`Gtz.typeD_classFiftyFive` gives `Gtz.InLinkClass 55`). Its dominating
triples are its twelve incoherent triples, and only these. A type-D design is not primitive
(`Gtz.typeD_not_isPrimitiveDesign`). The pinned target `Gtz.NoPrimitivePinnedTieOnClass 55` does
not include the type-D ties.

## The local theorem (sections 12 to 20)

At a type-D tie, the Gram entries of the merged atoms obey the twelve apex relations
`(|a_x|² - 1)(a_y · a_z) + 2 (a_x · a_y)(a_x · a_z) = 0`. Then the gap of each family triple has
the null vector `(a_y · a_z) a_x + (a_x · a_z) a_y + (a_x · a_y) a_z`, and the gap has rank two.
The chart of the tie keeps the frame atoms `a₀, a₁, a₄` and moves the light atoms `a₃, a₂, a₅`.
In this chart:

* The squared Plücker coordinates are a positive stress of the twelve tight first-order forms
  (the weighted Cauchy-Binet formula and the symmetric weighted kernel).
* The twelve forms have full rank nine (the adjugate identity at a singular symmetric matrix,
  and two bases of null vectors).

Then `Gtz.local_domination_of_gapCertificate` gives linear growth at each type-D tie, at its own
weights. `Gtz.typeD_local_domination` gives the result in design form: near the tie some family
triple dominates, and off the tie its gap is positive definite.
-/
import Mathlib
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Reduction.CanonicalStress
import Gtz.Reduction.CollinearTieFamily
import Gtz.Ties.CorankOneTieCriterion
import Gtz.Quantitative.ProjectionOnePointMarginal
import Gtz.Quantitative.JohnsonMinorForm
import Gtz.Reduction.Reductions
import Gtz.Quantitative.EdgeOrbitSectors
import Gtz.Reduction.BranchTransferConstants
import Gtz.Design.StratumTieFreeClasses
import Gtz.Design.StratumEmptinessLedger
import Gtz.Wave.SplitTieDesignsABD
import Gtz.Ties.TotalTieCorankOne

namespace Gtz

open Matrix

/-! ## 1. Chart entries in atom coordinates -/

/-- **The Gram determinant of three atoms.** It is the squared bracket `[a_x a_y a_z]²`. -/
noncomputable def typeDAtomGram3 {m : ℕ} (D : WeightedDesign m 3) (x y z : Fin m) : ℝ :=
  (D.atom x ⬝ᵥ D.atom x) * (D.atom y ⬝ᵥ D.atom y) * (D.atom z ⬝ᵥ D.atom z)
    + 2 * (D.atom x ⬝ᵥ D.atom y) * (D.atom y ⬝ᵥ D.atom z) * (D.atom x ⬝ᵥ D.atom z)
    - (D.atom x ⬝ᵥ D.atom x) * (D.atom y ⬝ᵥ D.atom z) ^ 2
    - (D.atom y ⬝ᵥ D.atom y) * (D.atom x ⬝ᵥ D.atom z) ^ 2
    - (D.atom z ⬝ᵥ D.atom z) * (D.atom x ⬝ᵥ D.atom y) ^ 2

/-- **The pair gap determinant of two atoms.** It is `(|a_x|² - 1)(|a_y|² - 1) - (a_x · a_y)²`,
in leverage units. -/
noncomputable def typeDAtomPairGap {m : ℕ} (D : WeightedDesign m 3) (x y : Fin m) : ℝ :=
  (D.atom x ⬝ᵥ D.atom x - 1) * (D.atom y ⬝ᵥ D.atom y - 1) - (D.atom x ⬝ᵥ D.atom y) ^ 2

/-- **The shadow determinant of a triple is the weight product times the squared bracket.** -/
theorem shadowDeterminant_triple_eq_weight_mul_typeDAtomGram3 {m : ℕ} (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    shadowDeterminant D {x, y, z}
      = D.weight x * D.weight y * D.weight z * typeDAtomGram3 D x y z := by
  rw [shadowDeterminant_triple_eq_det_tripleBlock D hxy hxz hyz, tripleBlock, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, projectionOfDesign_apply]
  have hx : Real.sqrt (D.weight x) * Real.sqrt (D.weight x) = D.weight x :=
    Real.mul_self_sqrt (D.weight_pos x).le
  have hy : Real.sqrt (D.weight y) * Real.sqrt (D.weight y) = D.weight y :=
    Real.mul_self_sqrt (D.weight_pos y).le
  have hz : Real.sqrt (D.weight z) * Real.sqrt (D.weight z) = D.weight z :=
    Real.mul_self_sqrt (D.weight_pos z).le
  rw [show D.weight x * D.weight y * D.weight z
      = (Real.sqrt (D.weight x) * Real.sqrt (D.weight x))
        * (Real.sqrt (D.weight y) * Real.sqrt (D.weight y))
        * (Real.sqrt (D.weight z) * Real.sqrt (D.weight z)) by rw [hx, hy, hz],
    typeDAtomGram3, dotProduct_comm (D.atom y) (D.atom x),
    dotProduct_comm (D.atom z) (D.atom x), dotProduct_comm (D.atom z) (D.atom y)]
  ring

/-- **The weighted pair determinant at the design weights, in atom coordinates.** It is the
product of the two weights and the pair gap determinant. -/
theorem weightedPairDet_eq_weight_mul_typeDAtomPairGap (D : WeightedDesign 6 3) (x y : Fin 6) :
    weightedPairDet D D.weight x y = D.weight x * D.weight y * typeDAtomPairGap D x y := by
  have hx : Real.sqrt (D.weight x) * Real.sqrt (D.weight x) = D.weight x :=
    Real.mul_self_sqrt (D.weight_pos x).le
  have hy : Real.sqrt (D.weight y) * Real.sqrt (D.weight y) = D.weight y :=
    Real.mul_self_sqrt (D.weight_pos y).le
  rw [weightedPairDet, projectionOfDesign_apply, projectionOfDesign_apply,
    projectionOfDesign_apply, typeDAtomPairGap]
  rw [show Real.sqrt (D.weight x) * Real.sqrt (D.weight y) * (D.atom x ⬝ᵥ D.atom y)
      = Real.sqrt (D.weight x) * Real.sqrt (D.weight y) * (D.atom x ⬝ᵥ D.atom y) from rfl]
  have hxx : Real.sqrt (D.weight x) * Real.sqrt (D.weight x) * (D.atom x ⬝ᵥ D.atom x)
      = D.weight x * (D.atom x ⬝ᵥ D.atom x) := by rw [hx]
  have hyy : Real.sqrt (D.weight y) * Real.sqrt (D.weight y) * (D.atom y ⬝ᵥ D.atom y)
      = D.weight y * (D.atom y ⬝ᵥ D.atom y) := by rw [hy]
  rw [hxx, hyy]
  have hxy : (Real.sqrt (D.weight x) * Real.sqrt (D.weight y) * (D.atom x ⬝ᵥ D.atom y)) ^ 2
      = D.weight x * D.weight y * (D.atom x ⬝ᵥ D.atom y) ^ 2 := by
    rw [show (Real.sqrt (D.weight x) * Real.sqrt (D.weight y) * (D.atom x ⬝ᵥ D.atom y)) ^ 2
      = (Real.sqrt (D.weight x) * Real.sqrt (D.weight x))
        * (Real.sqrt (D.weight y) * Real.sqrt (D.weight y)) * (D.atom x ⬝ᵥ D.atom y) ^ 2 by ring,
      hx, hy]
  rw [hxy]
  ring

/-! ## 2. The weight form of a triple, for each order of its labels -/

/-- **The weight form of an explicit triple.** Along `t + s δ`, the first-order change of the
gap determinant of `{a, b, c}` is `-(δ_a K_bc + δ_b K_ac + δ_c K_ab)`. The formula is correct
for each order of the three labels. -/
theorem typeD_tripleWeightForm_triple (D : WeightedDesign 6 3) (t δ : Fin 6 → ℝ) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tripleWeightForm D t {a, b, c} δ
      = -(δ a * weightedPairDet D t b c + δ b * weightedPairDet D t a c
          + δ c * weightedPairDet D t a b) := by
  have hcard : ({a, b, c} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hform := hasDerivAt_weightedTripleDet_weight D t δ hcard
  have hfun : (fun s : ℝ => weightedTripleDet D (t + s • δ) {a, b, c}) = fun s : ℝ =>
      (tripleBlock (projectionOfDesign D) a b c).det
        - (t a + s * δ a) * pairMinorAt (projectionOfDesign D) b c
        - (t b + s * δ b) * pairMinorAt (projectionOfDesign D) a c
        - (t c + s * δ c) * pairMinorAt (projectionOfDesign D) a b
        + (t b + s * δ b) * (t c + s * δ c) * projectionOfDesign D a a
        + (t a + s * δ a) * (t c + s * δ c) * projectionOfDesign D b b
        + (t a + s * δ a) * (t b + s * δ b) * projectionOfDesign D c c
        - (t a + s * δ a) * (t b + s * δ b) * (t c + s * δ c) := by
    funext s
    rw [weightedTripleDet_triple D _ hab hac hbc, det_weightedBlock_expand D _ hab hac hbc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hT : ∀ x, HasDerivAt (fun s : ℝ => t x + s * δ x) (δ x) 0 := fun x =>
    (((hasDerivAt_id' (0 : ℝ)).mul_const (δ x)).const_add (t x)).congr_deriv (by ring)
  have hexplicit :=
    ((((((((hasDerivAt_const (0 : ℝ) (tripleBlock (projectionOfDesign D) a b c).det).sub
      ((hT a).mul_const (pairMinorAt (projectionOfDesign D) b c))).sub
      ((hT b).mul_const (pairMinorAt (projectionOfDesign D) a c))).sub
      ((hT c).mul_const (pairMinorAt (projectionOfDesign D) a b))).add
      (((hT b).mul (hT c)).mul_const (projectionOfDesign D a a))).add
      (((hT a).mul (hT c)).mul_const (projectionOfDesign D b b))).add
      (((hT a).mul (hT b)).mul_const (projectionOfDesign D c c))).sub
      (((hT a).mul (hT b)).mul (hT c)))
  have hderiv : HasDerivAt (fun s : ℝ => weightedTripleDet D (t + s • δ) {a, b, c})
      (-(δ a * weightedPairDet D t b c + δ b * weightedPairDet D t a c
          + δ c * weightedPairDet D t a b)) 0 := by
    rw [hfun]
    refine hexplicit.congr_deriv ?_
    simp only [weightedPairDet, pairMinorAt, Pi.mul_apply]
    ring
  exact hform.unique hderiv

/-! ## 3. The merged design of a type-D design -/

/-- **THE MERGED `(4,3)` DESIGN.** For a `(6,3)` design with `a₃ = a₀` and `a₂ = a₁`, this
design has the atoms `a₀, a₁, a₄, a₅` and the weights `t₀ + t₃, t₁ + t₂, t₄, t₅`. -/
noncomputable def typeDMergedDesign (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) : WeightedDesign 4 3 where
  atom := ![D.atom 0, D.atom 1, D.atom 4, D.atom 5]
  weight := ![D.weight 0 + D.weight 3, D.weight 1 + D.weight 2, D.weight 4, D.weight 5]
  weight_pos := by
    intro c
    fin_cases c <;> simp <;> linarith [D.weight_pos 0, D.weight_pos 1, D.weight_pos 2,
      D.weight_pos 3, D.weight_pos 4, D.weight_pos 5]
  weight_sum_one := by
    have h := D.weight_sum_one
    rw [Fin.sum_univ_six] at h
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linarith
  isParseval := by
    have h := D.isParseval
    rw [Fin.sum_univ_six, hA, hB] at h
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_smul]
    rw [← h]
    abel

/-- The atoms of the merged design. -/
theorem typeDMergedDesign_atom (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) :
    (typeDMergedDesign D hA hB).atom = ![D.atom 0, D.atom 1, D.atom 4, D.atom 5] := rfl

/-- The weights of the merged design. -/
theorem typeDMergedDesign_weight (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) :
    (typeDMergedDesign D hA hB).weight
      = ![D.weight 0 + D.weight 3, D.weight 1 + D.weight 2, D.weight 4, D.weight 5] := rfl

/-- The label map of the merge. -/
def typeDLabel : Fin 4 → Fin 6 := ![0, 1, 4, 5]

/-- The label map of the merge is injective. -/
theorem typeDLabel_injective : Function.Injective typeDLabel := by decide

/-- A subset sum of the merged design is a subset sum of the type-D design. -/
theorem subsetSum_typeDMergedDesign (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (C : Finset (Fin 4)) :
    subsetSum (typeDMergedDesign D hA hB) C = subsetSum D (C.image typeDLabel) := by
  rw [subsetSum, subsetSum, Finset.sum_image (fun x _ y _ h => typeDLabel_injective h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  fin_cases c <;> rfl

/-- **THE MERGED DESIGN OF A TYPE-D TIE IS A TIE.** The `(4,3)` cell gives a dominator. A strict
dominator of the merged design lifts to a strict dominator of the type-D tie, and a tie has no
strict dominator. -/
theorem isTie_typeDMergedDesign (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) : IsTie (typeDMergedDesign D hA hB) := by
  refine ⟨gtzWeighted_of_le_five 4 3 (by norm_num) (by norm_num) _, ?_⟩
  intro C hcard hposDef
  rw [subsetSum_typeDMergedDesign] at hposDef
  refine htie.2 (C.image typeDLabel) ?_ hposDef
  rw [Finset.card_image_of_injective _ typeDLabel_injective, hcard]

/-- **THE BUDGET BOUNDARY AT A TYPE-D TIE.** Each merged atom has `3 s = 2 + T`. -/
theorem typeD_budget_of_isTie (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    3 * ((D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0)) = 2 + (D.weight 0 + D.weight 3)
      ∧ 3 * ((D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1))
          = 2 + (D.weight 1 + D.weight 2)
      ∧ 3 * (D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4)) = 2 + D.weight 4
      ∧ 3 * (D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5)) = 2 + D.weight 5 := by
  have hid := (isTie_iff_leverage_identity (k := 3) (by norm_num) _).mp
    (isTie_typeDMergedDesign D hA hB htie)
  have hlev : ∀ v : Fin 3 → ℝ, leverageOf v = v ⬝ᵥ v := fun v => by
    rw [leverageOf, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 := hid 0
  have h1 := hid 1
  have h2 := hid 2
  have h3 := hid 3
  simp only [typeDMergedDesign_atom, typeDMergedDesign_weight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, hlev] at h0 h1 h2 h3
  push_cast at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## 4. The two marginal laws of a `(4,3)` design -/

/-- The four triples of four labels. -/
private theorem powersetCard_three_fin_four :
    (Finset.univ : Finset (Fin 4)).powersetCard 3
      = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
  decide

/-- **THE COMPLEMENTARY TRIPLE OF A LABEL IN A `(4,3)` DESIGN.** The shadow determinant of the
triple that does not contain a label is one minus the share of that label. -/
private theorem fourThree_shadowDeterminant_avoid (E : WeightedDesign 4 3) :
    shadowDeterminant E {1, 2, 3} = 1 - projectionOfDesign E 0 0
      ∧ shadowDeterminant E {0, 2, 3} = 1 - projectionOfDesign E 1 1
      ∧ shadowDeterminant E {0, 1, 3} = 1 - projectionOfDesign E 2 2
      ∧ shadowDeterminant E {0, 1, 2} = 1 - projectionOfDesign E 3 3 := by
  have htot := sum_shadowDeterminant_eq_one E
  have h0 := sum_shadowDeterminant_mem_eq_diag E 0
  have h1 := sum_shadowDeterminant_mem_eq_diag E 1
  have h2 := sum_shadowDeterminant_mem_eq_diag E 2
  have h3 := sum_shadowDeterminant_mem_eq_diag E 3
  rw [powersetCard_three_fin_four] at htot h0 h1 h2 h3
  repeat rw [Finset.sum_insert (by decide)] at htot h0 h1 h2 h3
  rw [Finset.sum_singleton] at htot h0 h1 h2 h3
  simp +decide only [ite_true, ite_false] at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The sum of the four shares of a `(4,3)` design is three. -/
private theorem fourThree_sum_diag (E : WeightedDesign 4 3) :
    projectionOfDesign E 0 0 + projectionOfDesign E 1 1 + projectionOfDesign E 2 2
      + projectionOfDesign E 3 3 = 3 := by
  have h := trace_projectionOfDesign E
  rw [Matrix.trace, Fin.sum_univ_four] at h
  simpa using h

/-- **THE COMPLEMENT OF A `(4,3)` CHART HAS RANK ONE.** Each squared chart entry off the diagonal
is the product of the two complementary shares: `P_xy² = (1 - P_xx)(1 - P_yy)`. -/
private theorem fourThree_sq_eq (E : WeightedDesign 4 3) {x y : Fin 4} (hxy : x ≠ y) :
    projectionOfDesign E x y ^ 2
      = (1 - projectionOfDesign E x x) * (1 - projectionOfDesign E y y) := by
  obtain ⟨a0, a1, a2, a3⟩ := fourThree_shadowDeterminant_avoid E
  have hsum := fourThree_sum_diag E
  have hpair := sum_shadowDeterminant_pair_mem_eq_pairMinorAt E hxy
  rw [powersetCard_three_fin_four] at hpair
  repeat rw [Finset.sum_insert (by decide)] at hpair
  rw [Finset.sum_singleton, pairMinorAt] at hpair
  fin_cases x <;> fin_cases y <;>
    simp +decide only [ite_true, ite_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] at hpair hxy ⊢ <;>
    first
      | exact absurd rfl hxy
      | nlinarith [hpair, a0, a1, a2, a3, hsum]

/-! ## 5. The weight row, expanded over the twenty triples -/

/-- **THE WEIGHT ROW, TERM BY TERM.** The expansion of `Gtz.weightStressRow` over the twenty
triples. -/
private theorem weightStressRow_explicit (D : WeightedDesign 6 3) (t : Fin 6 → ℝ)
    (μ : Finset (Fin 6) → ℝ) (i : Fin 6) :
    weightStressRow D t μ i
      = μ {0, 1, 2} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 1 2
        + (Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 0 2
        + (Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 0 1)
      + μ {0, 1, 3} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 1 3
        + (Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 0 3
        + (Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 0 1)
      + μ {0, 1, 4} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 1 4
        + (Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 0 4
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 0 1)
      + μ {0, 1, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 1 5
        + (Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 0 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 0 1)
      + μ {0, 2, 3} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 2 3
        + (Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 0 3
        + (Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 0 2)
      + μ {0, 2, 4} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 2 4
        + (Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 0 4
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 0 2)
      + μ {0, 2, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 2 5
        + (Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 0 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 0 2)
      + μ {0, 3, 4} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 3 4
        + (Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 0 4
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 0 3)
      + μ {0, 3, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 3 5
        + (Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 0 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 0 3)
      + μ {0, 4, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 0 * weightedPairDet D t 4 5
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 0 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 0 4)
      + μ {1, 2, 3} * ((Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 2 3
        + (Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 1 3
        + (Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 1 2)
      + μ {1, 2, 4} * ((Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 2 4
        + (Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 1 4
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 1 2)
      + μ {1, 2, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 2 5
        + (Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 1 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 1 2)
      + μ {1, 3, 4} * ((Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 3 4
        + (Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 1 4
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 1 3)
      + μ {1, 3, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 3 5
        + (Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 1 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 1 3)
      + μ {1, 4, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 1 * weightedPairDet D t 4 5
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 1 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 1 4)
      + μ {2, 3, 4} * ((Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 3 4
        + (Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 2 4
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 2 3)
      + μ {2, 3, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 3 5
        + (Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 2 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 2 3)
      + μ {2, 4, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 2 * weightedPairDet D t 4 5
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 2 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 2 4)
      + μ {3, 4, 5} * ((Pi.single i 1 : Fin 6 → ℝ) 3 * weightedPairDet D t 4 5
        + (Pi.single i 1 : Fin 6 → ℝ) 4 * weightedPairDet D t 3 5
        + (Pi.single i 1 : Fin 6 → ℝ) 5 * weightedPairDet D t 3 4) := by
  unfold weightStressRow
  rw [uniformTriples_eq_explicit]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp (disch := decide) only [typeD_tripleWeightForm_triple]
  ring

/-- **THE CANONICAL STRESS OF A TRIPLE IS ITS SQUARED BRACKET.** -/
theorem canonicalStress_triple_eq_typeDAtomGram3 (D : WeightedDesign 6 3) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    shadowDeterminant D {x, y, z} / ∏ c ∈ ({x, y, z} : Finset (Fin 6)), D.weight c
      = typeDAtomGram3 D x y z := by
  rw [shadowDeterminant_triple_eq_weight_mul_typeDAtomGram3 D hxy hxz hyz,
    Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_insert (by simp [hyz]),
    Finset.prod_singleton]
  have hx := (D.weight_pos x).ne'
  have hy := (D.weight_pos y).ne'
  have hz := (D.weight_pos z).ne'
  field_simp

/-! ## 6. The two marginal laws at a type-D design -/

/-- **THE COMPLEMENTARY TRIPLES OF THE MERGED DESIGN, IN ATOM COORDINATES.** The squared bracket
of three merged atoms, times their three weights, is one minus the share of the fourth merged
atom. -/
theorem typeD_avoid_relations (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) :
    (D.weight 1 + D.weight 2) * D.weight 4 * D.weight 5 * typeDAtomGram3 D 1 4 5
        = 1 - (D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0)
      ∧ (D.weight 0 + D.weight 3) * D.weight 4 * D.weight 5 * typeDAtomGram3 D 0 4 5
        = 1 - (D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1)
      ∧ (D.weight 0 + D.weight 3) * (D.weight 1 + D.weight 2) * D.weight 5
          * typeDAtomGram3 D 0 1 5
        = 1 - D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4)
      ∧ (D.weight 0 + D.weight 3) * (D.weight 1 + D.weight 2) * D.weight 4
          * typeDAtomGram3 D 0 1 4
        = 1 - D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5) := by
  obtain ⟨h0, h1, h2, h3⟩ := fourThree_shadowDeterminant_avoid (typeDMergedDesign D hA hB)
  rw [shadowDeterminant_triple_eq_weight_mul_typeDAtomGram3 _ (by decide) (by decide)
    (by decide), projectionOfDesign_diagonal, leverageOf_eq_dotProduct] at h0 h1 h2 h3
  simp only [typeDAtomGram3, typeDMergedDesign_atom, typeDMergedDesign_weight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3 ⊢
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2,
    by linear_combination h3⟩

/-- **THE PAIRINGS OF THE MERGED DESIGN, IN ATOM COORDINATES.** `T_x T_y (a_x · a_y)²` is the
product of the two complementary shares. -/
theorem typeD_pairing_relations (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) :
    (D.weight 0 + D.weight 3) * (D.weight 1 + D.weight 2) * (D.atom 0 ⬝ᵥ D.atom 1) ^ 2
        = (1 - (D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0))
          * (1 - (D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1))
      ∧ (D.weight 0 + D.weight 3) * D.weight 4 * (D.atom 0 ⬝ᵥ D.atom 4) ^ 2
        = (1 - (D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0))
          * (1 - D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4))
      ∧ (D.weight 0 + D.weight 3) * D.weight 5 * (D.atom 0 ⬝ᵥ D.atom 5) ^ 2
        = (1 - (D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0))
          * (1 - D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5))
      ∧ (D.weight 1 + D.weight 2) * D.weight 4 * (D.atom 1 ⬝ᵥ D.atom 4) ^ 2
        = (1 - (D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1))
          * (1 - D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4))
      ∧ (D.weight 1 + D.weight 2) * D.weight 5 * (D.atom 1 ⬝ᵥ D.atom 5) ^ 2
        = (1 - (D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1))
          * (1 - D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5))
      ∧ D.weight 4 * D.weight 5 * (D.atom 4 ⬝ᵥ D.atom 5) ^ 2
        = (1 - D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4))
          * (1 - D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5)) := by
  set E := typeDMergedDesign D hA hB with hE
  have h01 := fourThree_sq_eq E (x := 0) (y := 1) (by decide)
  have h02 := fourThree_sq_eq E (x := 0) (y := 2) (by decide)
  have h03 := fourThree_sq_eq E (x := 0) (y := 3) (by decide)
  have h12 := fourThree_sq_eq E (x := 1) (y := 2) (by decide)
  have h13 := fourThree_sq_eq E (x := 1) (y := 3) (by decide)
  have h23 := fourThree_sq_eq E (x := 2) (y := 3) (by decide)
  rw [sq_projectionOfDesign_apply, projectionOfDesign_diagonal, projectionOfDesign_diagonal,
    leverageOf_eq_dotProduct, leverageOf_eq_dotProduct] at h01 h02 h03 h12 h13 h23
  simp only [hE, typeDMergedDesign_atom, typeDMergedDesign_weight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] at h01 h02 h03 h12 h13 h23
  exact ⟨h01, h02, h03, h12, h13, h23⟩

/-! ## 7. The weight row of a type-D tie -/

/-- The six commutations that put the smaller label first in each pairing of `a₀, a₁, a₄, a₅`. -/
private theorem typeD_dot_comm (D : WeightedDesign 6 3) :
    (D.atom 1 ⬝ᵥ D.atom 0 = D.atom 0 ⬝ᵥ D.atom 1) ∧ (D.atom 4 ⬝ᵥ D.atom 0 = D.atom 0 ⬝ᵥ D.atom 4)
      ∧ (D.atom 5 ⬝ᵥ D.atom 0 = D.atom 0 ⬝ᵥ D.atom 5)
      ∧ (D.atom 4 ⬝ᵥ D.atom 1 = D.atom 1 ⬝ᵥ D.atom 4)
      ∧ (D.atom 5 ⬝ᵥ D.atom 1 = D.atom 1 ⬝ᵥ D.atom 5)
      ∧ (D.atom 5 ⬝ᵥ D.atom 4 = D.atom 4 ⬝ᵥ D.atom 5) :=
  ⟨dotProduct_comm _ _, dotProduct_comm _ _, dotProduct_comm _ _, dotProduct_comm _ _,
    dotProduct_comm _ _, dotProduct_comm _ _⟩

/-- **THE WEIGHT ROW OF A TYPE-D TIE.** With `T = (t₀ + t₃)(t₁ + t₂) t₄ t₅` and the four
complementary shares `u`, the canonical stress has `T · W_c = 9 u_A u_B u₄ u₅` at each atom. -/
theorem typeD_weightStressRow_mul (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) (i : Fin 6) :
    (D.weight 0 + D.weight 3) * (D.weight 1 + D.weight 2) * D.weight 4 * D.weight 5
      * weightStressRow D D.weight (fun C => shadowDeterminant D C / ∏ x ∈ C, D.weight x) i
      = 9 * (1 - (D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0))
        * (1 - (D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1))
        * (1 - D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4))
        * (1 - D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5)) := by
  obtain ⟨hcA, hcB, hc4, hc5⟩ := typeD_budget_of_isTie D hA hB htie
  obtain ⟨ha1, ha2, ha3, ha4⟩ := typeD_avoid_relations D hA hB
  obtain ⟨hbAB, hbA4, hbA5, hbB4, hbB5, hb45⟩ := typeD_pairing_relations D hA hB
  have hsum : D.weight 0 + D.weight 1 + D.weight 2 + D.weight 3 + D.weight 4 + D.weight 5 = 1 := by
    have h := D.weight_sum_one
    rw [Fin.sum_univ_six] at h
    exact h
  set t0 := D.weight 0 with ht0
  set t1 := D.weight 1 with ht1
  set t2 := D.weight 2 with ht2
  set t3 := D.weight 3 with ht3
  set t4 := D.weight 4 with ht4
  set t5 := D.weight 5 with ht5
  have hpAB : (t0 + t3) * (t1 + t2) * typeDAtomPairGap D 0 1
      = 3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) := by
    unfold typeDAtomPairGap
    linear_combination ((t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1) - (t1 + t2)) * hcA
      + (2 - 2 * ((t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0))) * hcB - hbAB
  have hpA4 : (t0 + t3) * t4 * typeDAtomPairGap D 0 4
      = 3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) := by
    unfold typeDAtomPairGap
    linear_combination (t4 * (D.atom 4 ⬝ᵥ D.atom 4) - t4) * hcA
      + (2 - 2 * ((t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0))) * hc4 - hbA4
  have hpA5 : (t0 + t3) * t5 * typeDAtomPairGap D 0 5
      = 3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5)) := by
    unfold typeDAtomPairGap
    linear_combination (t5 * (D.atom 5 ⬝ᵥ D.atom 5) - t5) * hcA
      + (2 - 2 * ((t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0))) * hc5 - hbA5
  have hpB4 : (t1 + t2) * t4 * typeDAtomPairGap D 1 4
      = 3 * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) := by
    unfold typeDAtomPairGap
    linear_combination (t4 * (D.atom 4 ⬝ᵥ D.atom 4) - t4) * hcB
      + (2 - 2 * ((t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1))) * hc4 - hbB4
  have hpB5 : (t1 + t2) * t5 * typeDAtomPairGap D 1 5
      = 3 * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5)) := by
    unfold typeDAtomPairGap
    linear_combination (t5 * (D.atom 5 ⬝ᵥ D.atom 5) - t5) * hcB
      + (2 - 2 * ((t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1))) * hc5 - hbB5
  have hp45 : t4 * t5 * typeDAtomPairGap D 4 5
      = 3 * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5)) := by
    unfold typeDAtomPairGap
    linear_combination (t5 * (D.atom 5 ⬝ᵥ D.atom 5) - t5) * hc4
      + (2 - 2 * (t4 * (D.atom 4 ⬝ᵥ D.atom 4))) * hc5 - hb45
  obtain ⟨c10', -, -, -, -, -⟩ := typeD_dot_comm D
  have g012 : typeDAtomGram3 D 0 1 2 = 0 := by
    simp only [typeDAtomGram3, hB]
    ring
  have g013 : typeDAtomGram3 D 0 1 3 = 0 := by
    simp only [typeDAtomGram3, hA, c10']
    ring
  have g023 : typeDAtomGram3 D 0 2 3 = 0 := by
    simp only [typeDAtomGram3, hA, hB, c10']
    ring
  have g024 : typeDAtomGram3 D 0 2 4 = typeDAtomGram3 D 0 1 4 := by
    simp only [typeDAtomGram3, hB]
  have g025 : typeDAtomGram3 D 0 2 5 = typeDAtomGram3 D 0 1 5 := by
    simp only [typeDAtomGram3, hB]
  have g034 : typeDAtomGram3 D 0 3 4 = 0 := by
    simp only [typeDAtomGram3, hA]
    ring
  have g035 : typeDAtomGram3 D 0 3 5 = 0 := by
    simp only [typeDAtomGram3, hA]
    ring
  have g123 : typeDAtomGram3 D 1 2 3 = 0 := by
    simp only [typeDAtomGram3, hA, hB, c10']
    ring
  have g124 : typeDAtomGram3 D 1 2 4 = 0 := by
    simp only [typeDAtomGram3, hB]
    ring
  have g125 : typeDAtomGram3 D 1 2 5 = 0 := by
    simp only [typeDAtomGram3, hB]
    ring
  have g134 : typeDAtomGram3 D 1 3 4 = typeDAtomGram3 D 0 1 4 := by
    simp only [typeDAtomGram3, hA, c10']
    ring
  have g135 : typeDAtomGram3 D 1 3 5 = typeDAtomGram3 D 0 1 5 := by
    simp only [typeDAtomGram3, hA, c10']
    ring
  have g234 : typeDAtomGram3 D 2 3 4 = typeDAtomGram3 D 0 1 4 := by
    simp only [typeDAtomGram3, hA, hB, c10']
    ring
  have g235 : typeDAtomGram3 D 2 3 5 = typeDAtomGram3 D 0 1 5 := by
    simp only [typeDAtomGram3, hA, hB, c10']
    ring
  have g245 : typeDAtomGram3 D 2 4 5 = typeDAtomGram3 D 1 4 5 := by
    simp only [typeDAtomGram3, hB]
  have g345 : typeDAtomGram3 D 3 4 5 = typeDAtomGram3 D 0 4 5 := by
    simp only [typeDAtomGram3, hA]
  have p02 : typeDAtomPairGap D 0 2 = typeDAtomPairGap D 0 1 := by
    simp only [typeDAtomPairGap, hB]
  have p03 : typeDAtomPairGap D 0 3 = typeDAtomPairGap D 0 0 := by
    simp only [typeDAtomPairGap, hA]
  have p12 : typeDAtomPairGap D 1 2 = typeDAtomPairGap D 1 1 := by
    simp only [typeDAtomPairGap, hB]
  have p13 : typeDAtomPairGap D 1 3 = typeDAtomPairGap D 0 1 := by
    simp only [typeDAtomPairGap, hA, c10']
    ring
  have p23 : typeDAtomPairGap D 2 3 = typeDAtomPairGap D 0 1 := by
    simp only [typeDAtomPairGap, hA, hB, c10']
    ring
  have p24 : typeDAtomPairGap D 2 4 = typeDAtomPairGap D 1 4 := by
    simp only [typeDAtomPairGap, hB]
  have p25 : typeDAtomPairGap D 2 5 = typeDAtomPairGap D 1 5 := by
    simp only [typeDAtomPairGap, hB]
  have p34 : typeDAtomPairGap D 3 4 = typeDAtomPairGap D 0 4 := by
    simp only [typeDAtomPairGap, hA]
  have p35 : typeDAtomPairGap D 3 5 = typeDAtomPairGap D 0 5 := by
    simp only [typeDAtomPairGap, hA]
  rw [weightStressRow_explicit]
  simp (disch := decide) only [canonicalStress_triple_eq_typeDAtomGram3,
    weightedPairDet_eq_weight_mul_typeDAtomPairGap]
  simp only [g012, g013, g023, g024, g025, g034, g035, g123, g124, g125, g134, g135, g234, g235,
    g245, g345, p02, p03, p12, p13, p23, p24, p25, p34, p35]
  fin_cases i
  · simp +decide only [Pi.single_apply, Fin.zero_eta, Fin.isValue, ite_true, ite_false, one_mul,
      zero_mul, mul_zero, add_zero, zero_add]
    linear_combination (t5 * ((t1 + t2) * t4 * typeDAtomPairGap D 1 4)) * ha4 + (t5 * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hpB4
      + (t4 * ((t1 + t2) * t5 * typeDAtomPairGap D 1 5)) * ha3 + (t4 * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4))) * hpB5
      + ((t1 + t2) * (t4 * t5 * typeDAtomPairGap D 4 5)) * ha2 + ((t1 + t2) * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1))) * hp45
      + (3 * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hsum + (3 * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hcA
  · simp +decide only [Pi.single_apply, Fin.mk_one, Fin.isValue, ite_true, ite_false, one_mul,
      zero_mul, mul_zero, add_zero, zero_add]
    linear_combination (t5 * ((t0 + t3) * t4 * typeDAtomPairGap D 0 4)) * ha4 + (t5 * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hpA4
      + (t4 * ((t0 + t3) * t5 * typeDAtomPairGap D 0 5)) * ha3 + (t4 * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4))) * hpA5
      + ((t0 + t3) * (t4 * t5 * typeDAtomPairGap D 4 5)) * ha1 + ((t0 + t3) * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0))) * hp45
      + (3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hsum + (3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hcB
  · simp +decide only [Pi.single_apply, Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
      one_mul, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination (t5 * ((t0 + t3) * t4 * typeDAtomPairGap D 0 4)) * ha4 + (t5 * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hpA4
      + (t4 * ((t0 + t3) * t5 * typeDAtomPairGap D 0 5)) * ha3 + (t4 * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4))) * hpA5
      + ((t0 + t3) * (t4 * t5 * typeDAtomPairGap D 4 5)) * ha1 + ((t0 + t3) * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0))) * hp45
      + (3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hsum + (3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hcB
  · simp +decide only [Pi.single_apply, Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
      one_mul, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination (t5 * ((t1 + t2) * t4 * typeDAtomPairGap D 1 4)) * ha4 + (t5 * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hpB4
      + (t4 * ((t1 + t2) * t5 * typeDAtomPairGap D 1 5)) * ha3 + (t4 * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4))) * hpB5
      + ((t1 + t2) * (t4 * t5 * typeDAtomPairGap D 4 5)) * ha2 + ((t1 + t2) * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1))) * hp45
      + (3 * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hsum + (3 * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hcA
  · simp +decide only [Pi.single_apply, Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
      one_mul, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination (t5 * ((t0 + t3) * (t1 + t2) * typeDAtomPairGap D 0 1)) * ha4 + (t5 * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hpAB
      + ((t1 + t2) * ((t0 + t3) * t5 * typeDAtomPairGap D 0 5)) * ha2 + ((t1 + t2) * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1))) * hpA5
      + ((t0 + t3) * ((t1 + t2) * t5 * typeDAtomPairGap D 1 5)) * ha1 + ((t0 + t3) * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0))) * hpB5
      + (3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hsum + (3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t5 * (D.atom 5 ⬝ᵥ D.atom 5))) * hc4
  · simp +decide only [Pi.single_apply, Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
      one_mul, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination (t4 * ((t0 + t3) * (t1 + t2) * typeDAtomPairGap D 0 1)) * ha3 + (t4 * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4))) * hpAB
      + ((t1 + t2) * ((t0 + t3) * t4 * typeDAtomPairGap D 0 4)) * ha2 + ((t1 + t2) * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1))) * hpA4
      + ((t0 + t3) * ((t1 + t2) * t4 * typeDAtomPairGap D 1 4)) * ha1 + ((t0 + t3) * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0))) * hpB4
      + (3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4))) * hsum + (3 * (1 - (t0 + t3) * (D.atom 0 ⬝ᵥ D.atom 0)) * (1 - (t1 + t2) * (D.atom 1 ⬝ᵥ D.atom 1)) * (1 - t4 * (D.atom 4 ⬝ᵥ D.atom 4))) * hc5


/-- **THE WEIGHT ROW OF A TYPE-D TIE IS CONSTANT.** Its value is `9 U / T` at each atom. -/
theorem typeD_weightStressRow_eq (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) (i : Fin 6) :
    weightStressRow D D.weight (fun C => shadowDeterminant D C / ∏ x ∈ C, D.weight x) i
      = 9 * (1 - (D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0))
          * (1 - (D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1))
          * (1 - D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4))
          * (1 - D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5))
        / ((D.weight 0 + D.weight 3) * (D.weight 1 + D.weight 2) * D.weight 4 * D.weight 5) := by
  have hT : 0 < (D.weight 0 + D.weight 3) * (D.weight 1 + D.weight 2) * D.weight 4 * D.weight 5 := by
    have := D.weight_pos 0; have := D.weight_pos 1; have := D.weight_pos 2
    have := D.weight_pos 3; have := D.weight_pos 4; have := D.weight_pos 5
    positivity
  rw [eq_div_iff hT.ne', mul_comm]
  exact typeD_weightStressRow_mul D hA hB htie i

/-- **THE CANONICAL STRESS IS WEIGHT-STATIONARY AT EACH TYPE-D TIE.** Its combination of the
weight forms is zero in each weight direction of the simplex. -/
theorem typeD_weightGordan (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) (δ : Fin 6 → ℝ) (hδ : ∑ c, δ c = 0) :
    ∑ C ∈ uniformTriples, (shadowDeterminant D C / ∏ x ∈ C, D.weight x)
        * tripleWeightForm D D.weight C δ = 0 := by
  refine (weightGordan_iff_row_const D D.weight
    (fun C => shadowDeterminant D C / ∏ x ∈ C, D.weight x)).mpr (fun c c' => ?_) δ hδ
  rw [typeD_weightStressRow_eq D hA hB htie c, typeD_weightStressRow_eq D hA hB htie c']

/-! ## 8. The loose triples of a type-D tie are coplanar -/

/-- The four merged triples of a type-D tie dominate in the type-D design. -/
private theorem typeD_base_dominates (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    Dominates D {0, 1, 4} ∧ Dominates D {0, 1, 5} ∧ Dominates D {0, 4, 5}
      ∧ Dominates D {1, 4, 5} := by
  have htieE := isTie_typeDMergedDesign D hA hB htie
  have hdom : ∀ S : Finset (Fin 4), S.card = 3 → Dominates D (S.image typeDLabel) := by
    intro S hS
    have h := corankOne_isTie_dominates (k := 3) (by norm_num) _ htieE hS
    unfold Dominates at h ⊢
    rwa [subsetSum_typeDMergedDesign] at h
  have i012 : ({0, 1, 2} : Finset (Fin 4)).image typeDLabel = {0, 1, 4} := by decide
  have i013 : ({0, 1, 3} : Finset (Fin 4)).image typeDLabel = {0, 1, 5} := by decide
  have i023 : ({0, 2, 3} : Finset (Fin 4)).image typeDLabel = {0, 4, 5} := by decide
  have i123 : ({1, 2, 3} : Finset (Fin 4)).image typeDLabel = {1, 4, 5} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← i012]; exact hdom _ (by decide)
  · rw [← i013]; exact hdom _ (by decide)
  · rw [← i023]; exact hdom _ (by decide)
  · rw [← i123]; exact hdom _ (by decide)

/-- Two triples with the same atom sum dominate together. -/
private theorem dominates_of_subsetSum_eq {D : WeightedDesign 6 3} {C C' : Finset (Fin 6)}
    (h : subsetSum D C = subsetSum D C') (hdom : Dominates D C') : Dominates D C := by
  unfold Dominates at hdom ⊢
  rw [h]
  exact hdom

/-- **EACH LOOSE TRIPLE OF A TYPE-D TIE IS COPLANAR.** The twelve triples with no repeated pair
dominate, because they are copies of the four merged triples. The eight other triples contain a
repeated pair. Then the chart half of the canonical stress
(`Gtz.canonicalWeightedStress_hasDerivAt`) is applicable. -/
theorem typeD_nonDominatingCoplanar (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) : NonDominatingCoplanar D := by
  obtain ⟨d014, d015, d045, d145⟩ := typeD_base_dominates D hA hB htie
  intro C hC hnot
  have hmem : C ∈ uniformTriples := mem_uniformTriples.mpr hC
  rw [uniformTriples_eq_explicit] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have zA : ∀ S : Finset (Fin 6), S.card = 3 → 0 ∈ S → 3 ∈ S → shadowDeterminant D S = 0 :=
    fun S hS h0 h3 => shadowDeterminant_eq_zero_of_atom_eq D hS h0 h3 (by decide) hA.symm
  have zB : ∀ S : Finset (Fin 6), S.card = 3 → 1 ∈ S → 2 ∈ S → shadowDeterminant D S = 0 :=
    fun S hS h1 h2 => shadowDeterminant_eq_zero_of_atom_eq D hS h1 h2 (by decide) hB.symm
  have copy : ∀ {a b c a' b' c' : Fin 6}, a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
      atomMatrix (D.atom a) + atomMatrix (D.atom b) + atomMatrix (D.atom c)
        = atomMatrix (D.atom a') + atomMatrix (D.atom b') + atomMatrix (D.atom c') →
      Dominates D {a', b', c'} → Dominates D {a, b, c} := by
    intro a b c a' b' c' hab hac hbc hab' hac' hbc' hsum hdom
    refine dominates_of_subsetSum_eq ?_ hdom
    rw [subsetSum_triple_of_ne D hab hac hbc, subsetSum_triple_of_ne D hab' hac' hbc', hsum]
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zB _ hC (by decide) (by decide)
  · exact zA _ hC (by decide) (by decide)
  · exact absurd d014 hnot
  · exact absurd d015 hnot
  · exact zA _ hC (by decide) (by decide)
  · exact absurd (copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hB]) d014) hnot
  · exact absurd (copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hB]) d015) hnot
  · exact zA _ hC (by decide) (by decide)
  · exact zA _ hC (by decide) (by decide)
  · exact absurd d045 hnot
  · exact zB _ hC (by decide) (by decide)
  · exact zB _ hC (by decide) (by decide)
  · exact zB _ hC (by decide) (by decide)
  · exact absurd (copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hA]; abel) d014) hnot
  · exact absurd (copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hA]; abel) d015) hnot
  · exact absurd d145 hnot
  · exact absurd (copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hA, hB]; abel) d014) hnot
  · exact absurd (copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hA, hB]; abel) d015) hnot
  · exact absurd (copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hB]) d145) hnot
  · exact absurd (copy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hA]) d045) hnot

/-! ## 9. The uniform tie D -/

/-- **THE WEIGHT ROW OF THE UNIFORM TIE D.** Its value is `100/9` at each atom. -/
theorem splitTieDDesign_weightStressRow (i : Fin 6) :
    weightStressRow splitTieDDesign splitTieDDesign.weight
      (fun C => shadowDeterminant splitTieDDesign C / ∏ x ∈ C, splitTieDDesign.weight x) i
      = 100 / 9 := by
  rw [typeD_weightStressRow_eq splitTieDDesign splitTieDAtom_3_eq_0 splitTieDAtom_2_eq_1
    splitTieDDesign_isTie i]
  have h0 : splitTieDAtom 0 ⬝ᵥ splitTieDAtom 0 = 7 / 3 := by rw [splitTieDAtom_dot]; rfl
  have h1 : splitTieDAtom 1 ⬝ᵥ splitTieDAtom 1 = 7 / 3 := by rw [splitTieDAtom_dot]; rfl
  have h4 : splitTieDAtom 4 ⬝ᵥ splitTieDAtom 4 = 13 / 3 := by rw [splitTieDAtom_dot]; rfl
  have h5 : splitTieDAtom 5 ⬝ᵥ splitTieDAtom 5 = 13 / 3 := by rw [splitTieDAtom_dot]; rfl
  simp only [splitTieDDesign_weight, splitTieDDesign_atom, h0, h1, h4, h5]
  norm_num

/-! ## 10. The triple products of a `(4,3)` chart -/

/-- **THE TRIPLE PRODUCTS OF A `(4,3)` CHART.** The product of the three chart entries of a triple
is minus the product of its three complementary shares. It is negative when each share is less
than one. -/
private theorem fourThree_triple_product (E : WeightedDesign 4 3) {x y z w : Fin 4}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hw : shadowDeterminant E {x, y, z} = 1 - projectionOfDesign E w w)
    (hsum : projectionOfDesign E x x + projectionOfDesign E y y + projectionOfDesign E z z
      + projectionOfDesign E w w = 3) :
    projectionOfDesign E x y * projectionOfDesign E x z * projectionOfDesign E y z
      = -((1 - projectionOfDesign E x x) * (1 - projectionOfDesign E y y)
          * (1 - projectionOfDesign E z z)) := by
  have hsym : ∀ a b : Fin 4, projectionOfDesign E b a = projectionOfDesign E a b := by
    intro a b
    rw [projectionOfDesign_apply, projectionOfDesign_apply, dotProduct_comm]
    ring
  have hxy2 := fourThree_sq_eq E hxy
  have hxz2 := fourThree_sq_eq E hxz
  have hyz2 := fourThree_sq_eq E hyz
  have hdet := shadowDeterminant_triple_eq_det_tripleBlock E hxy hxz hyz
  rw [hw, tripleBlock, Matrix.det_fin_three] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet
  rw [hsym x y, hsym x z, hsym y z] at hdet
  linear_combination (-1 / 2) * hdet - (1 / 2) * hsum
    + (projectionOfDesign E z z / 2) * hxy2 + (projectionOfDesign E y y / 2) * hxz2
    + (projectionOfDesign E x x / 2) * hyz2

/-! ## 11. The class of a type-D tie, and its dominating triples -/

/-- The product of three chart entries is the weight product times the product of the three
pairings. -/
private theorem projectionOfDesign_triple_product {m : ℕ} (E : WeightedDesign m 3)
    (i j k : Fin m) :
    projectionOfDesign E i j * projectionOfDesign E i k * projectionOfDesign E j k
      = E.weight i * E.weight j * E.weight k
        * ((E.atom i ⬝ᵥ E.atom j) * (E.atom i ⬝ᵥ E.atom k) * (E.atom j ⬝ᵥ E.atom k)) := by
  have hi := Real.mul_self_sqrt (E.weight_pos i).le
  have hj := Real.mul_self_sqrt (E.weight_pos j).le
  have hk := Real.mul_self_sqrt (E.weight_pos k).le
  rw [projectionOfDesign_apply, projectionOfDesign_apply, projectionOfDesign_apply,
    show E.weight i * E.weight j * E.weight k
      = (Real.sqrt (E.weight i) * Real.sqrt (E.weight i))
        * (Real.sqrt (E.weight j) * Real.sqrt (E.weight j))
        * (Real.sqrt (E.weight k) * Real.sqrt (E.weight k)) by rw [hi, hj, hk]]
  ring

/-- **THE MERGED TRIPLES OF A TYPE-D TIE ARE INCOHERENT.** In atom coordinates, the products of
the three pairings over `{a₀, a₁, a₄}`, `{a₀, a₁, a₅}`, `{a₀, a₄, a₅}` and `{a₁, a₄, a₅}` are
negative. -/
theorem typeD_merged_products_neg (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    (D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 4) < 0
      ∧ (D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 1 ⬝ᵥ D.atom 5) < 0
      ∧ (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5) < 0
      ∧ (D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5) < 0 := by
  set E := typeDMergedDesign D hA hB with hE
  have htieE : IsTie E := isTie_typeDMergedDesign D hA hB htie
  have hU : ∀ x : Fin 4, 0 < 1 - projectionOfDesign E x x := by
    intro x
    rw [projectionOfDesign_diagonal]
    linarith [share_lt_one_of_isTie (by norm_num) E htieE x]
  obtain ⟨a0, a1, a2, a3⟩ := fourThree_shadowDeterminant_avoid E
  have hsum := fourThree_sum_diag E
  have t012 := fourThree_triple_product E (x := 0) (y := 1) (z := 2) (w := 3) (by decide)
    (by decide) (by decide) a3 (by linarith)
  have t013 := fourThree_triple_product E (x := 0) (y := 1) (z := 3) (w := 2) (by decide)
    (by decide) (by decide) a2 (by linarith)
  have t023 := fourThree_triple_product E (x := 0) (y := 2) (z := 3) (w := 1) (by decide)
    (by decide) (by decide) a1 (by linarith)
  have t123 := fourThree_triple_product E (x := 1) (y := 2) (z := 3) (w := 0) (by decide)
    (by decide) (by decide) a0 (by linarith)
  rw [projectionOfDesign_triple_product] at t012 t013 t023 t123
  have hw : ∀ x : Fin 4, 0 < E.weight x := E.weight_pos
  have neg : ∀ {W X : ℝ}, 0 < W → W * X < 0 → X < 0 := fun hW h => by
    by_contra hX
    exact absurd h (not_lt.mpr (mul_nonneg hW.le (not_lt.mp hX)))
  have U0 := hU 0; have U1 := hU 1; have U2 := hU 2; have U3 := hU 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hprod : E.weight 0 * E.weight 1 * E.weight 2
        * ((E.atom 0 ⬝ᵥ E.atom 1) * (E.atom 0 ⬝ᵥ E.atom 2) * (E.atom 1 ⬝ᵥ E.atom 2)) < 0 := by
      rw [t012]; have := mul_pos (mul_pos U0 U1) U2; linarith
    exact neg (by have := hw 0; have := hw 1; have := hw 2; positivity) hprod
  · have hprod : E.weight 0 * E.weight 1 * E.weight 3
        * ((E.atom 0 ⬝ᵥ E.atom 1) * (E.atom 0 ⬝ᵥ E.atom 3) * (E.atom 1 ⬝ᵥ E.atom 3)) < 0 := by
      rw [t013]; have := mul_pos (mul_pos U0 U1) U3; linarith
    exact neg (by have := hw 0; have := hw 1; have := hw 3; positivity) hprod
  · have hprod : E.weight 0 * E.weight 2 * E.weight 3
        * ((E.atom 0 ⬝ᵥ E.atom 2) * (E.atom 0 ⬝ᵥ E.atom 3) * (E.atom 2 ⬝ᵥ E.atom 3)) < 0 := by
      rw [t023]; have := mul_pos (mul_pos U0 U2) U3; linarith
    exact neg (by have := hw 0; have := hw 2; have := hw 3; positivity) hprod
  · have hprod : E.weight 1 * E.weight 2 * E.weight 3
        * ((E.atom 1 ⬝ᵥ E.atom 2) * (E.atom 1 ⬝ᵥ E.atom 3) * (E.atom 2 ⬝ᵥ E.atom 3)) < 0 := by
      rw [t123]; have := mul_pos (mul_pos U1 U2) U3; linarith
    exact neg (by have := hw 1; have := hw 2; have := hw 3; positivity) hprod

/-- Each atom of a `(6,3)` tie has a leverage of one or more. -/
private theorem typeD_self_pos (D : WeightedDesign 6 3) (htie : IsTie D) (c : Fin 6) :
    1 ≤ D.atom c ⬝ᵥ D.atom c := by
  rw [← leverageOf_eq_dotProduct]
  exact leverage_one_le_of_isTie_sixThree D htie c

/-- **EACH PAIRING OF A TYPE-D TIE IS NONZERO.** A type-D tie is on the nonvanishing branch. -/
theorem typeD_pairing_ne_zero (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    ∀ c d : Fin 6, c ≠ d → D.atom c ⬝ᵥ D.atom d ≠ 0 := by
  obtain ⟨n014, n015, n045, n145⟩ := typeD_merged_products_neg D hA hB htie
  have h01 : D.atom 0 ⬝ᵥ D.atom 1 ≠ 0 := fun h => by rw [h] at n014; simp at n014
  have h04 : D.atom 0 ⬝ᵥ D.atom 4 ≠ 0 := fun h => by rw [h] at n014; simp at n014
  have h14 : D.atom 1 ⬝ᵥ D.atom 4 ≠ 0 := fun h => by rw [h] at n014; simp at n014
  have h05 : D.atom 0 ⬝ᵥ D.atom 5 ≠ 0 := fun h => by rw [h] at n015; simp at n015
  have h15 : D.atom 1 ⬝ᵥ D.atom 5 ≠ 0 := fun h => by rw [h] at n015; simp at n015
  have h45 : D.atom 4 ⬝ᵥ D.atom 5 ≠ 0 := fun h => by rw [h] at n045; simp at n045
  have h00 : D.atom 0 ⬝ᵥ D.atom 0 ≠ 0 := by linarith [typeD_self_pos D htie 0]
  have h11 : D.atom 1 ⬝ᵥ D.atom 1 ≠ 0 := by linarith [typeD_self_pos D htie 1]
  intro c d hcd
  fin_cases c <;> fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, hA, hB] at hcd ⊢ <;>
    first
      | exact absurd rfl hcd
      | assumption
      | (rw [dotProduct_comm]; assumption)

/-- **THE LINK WORD OF EACH TYPE-D TIE IS `620`.** It is the word of `Gtz.splitTieDDesign`. -/
theorem typeD_linkWordOf (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) : linkWordOf D = 620 := by
  obtain ⟨n014, n015, n045, n145⟩ := typeD_merged_products_neg D hA hB htie
  have hne := typeD_pairing_ne_zero D hA hB htie
  have s0 := typeD_self_pos D htie 0
  have s1 := typeD_self_pos D htie 1
  have h01 : 0 < (D.atom 0 ⬝ᵥ D.atom 1) ^ 2 := by
    have := hne 0 1 (by decide); positivity
  have h04 : 0 < (D.atom 0 ⬝ᵥ D.atom 4) ^ 2 := by
    have := hne 0 4 (by decide); positivity
  have h05 : 0 < (D.atom 0 ⬝ᵥ D.atom 5) ^ 2 := by
    have := hne 0 5 (by decide); positivity
  have pc : ∀ {x y : Fin 6},
      0 < atomPairing D 0 x * atomPairing D 0 y * atomPairing D x y →
      tripleParity D 0 x y = 1 := fun h => tripleParity_eq_one_of_pos_atomPairingProduct D h
  have pi : ∀ {x y : Fin 6},
      atomPairing D 0 x * atomPairing D 0 y * atomPairing D x y < 0 →
      tripleParity D 0 x y = -1 := fun h => tripleParity_eq_neg_one_of_neg_atomPairingProduct D h
  have p12 : tripleParity D 0 1 2 = 1 := pc (by
    simp only [atomPairing, hB]; nlinarith [h01, s1])
  have p13 : tripleParity D 0 1 3 = 1 := pc (by
    simp only [atomPairing, hA]; rw [dotProduct_comm (D.atom 1) (D.atom 0)]; nlinarith [h01, s0])
  have p14 : tripleParity D 0 1 4 = -1 := pi (by simp only [atomPairing]; exact n014)
  have p15 : tripleParity D 0 1 5 = -1 := pi (by simp only [atomPairing]; exact n015)
  have p23 : tripleParity D 0 2 3 = 1 := pc (by
    simp only [atomPairing, hA, hB]; rw [dotProduct_comm (D.atom 1) (D.atom 0)]
    nlinarith [h01, s0])
  have p24 : tripleParity D 0 2 4 = -1 := pi (by simp only [atomPairing, hB]; exact n014)
  have p25 : tripleParity D 0 2 5 = -1 := pi (by simp only [atomPairing, hB]; exact n015)
  have p34 : tripleParity D 0 3 4 = 1 := pc (by
    simp only [atomPairing, hA]; nlinarith [h04, s0])
  have p35 : tripleParity D 0 3 5 = 1 := pc (by
    simp only [atomPairing, hA]; nlinarith [h05, s0])
  have p45 : tripleParity D 0 4 5 = -1 := pi (by simp only [atomPairing]; exact n045)
  rw [linkWordOf, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]
  norm_num [packTenBits]

/-- **EACH TYPE-D TIE IS IN THE CLASS `55`.** The relabelling
`Gtz.splitTieDToRepresentative` sends its word `620` to the representative `55`. -/
theorem typeD_classFiftyFive (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) : InLinkClass 55 D :=
  ⟨splitTieDToRepresentative, by
    rw [linkWordOf_relabelDesign, typeD_linkWordOf D hA hB htie]
    exact splitTieD_relabelLinkWord_representative⟩

/-- **A TYPE-D DESIGN IS NOT PRIMITIVE.** The atoms `a₀` and `a₃` are a parallel pair with the
ratio one. The pinned target `Gtz.NoPrimitivePinnedTieOnClass 55` does not include the type-D
ties. -/
theorem typeD_not_isPrimitiveDesign (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0) :
    ¬ IsPrimitiveDesign D :=
  fun hprim => hprim 0 3 1 (by decide) (by rw [hA, one_smul])

/-- **EACH TYPE-D TIE IS BLOCKED.** The two single atoms are on the budget boundary. The atoms of
the two repeated pairs are strictly inside it. -/
theorem typeD_blocked (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    ∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot := by
  obtain ⟨hcA, hcB, hc4, hc5⟩ := typeD_budget_of_isTie D hA hB htie
  have s0 := typeD_self_pos D htie 0
  have s1 := typeD_self_pos D htie 1
  have w0 := D.weight_pos 0; have w1 := D.weight_pos 1; have w2 := D.weight_pos 2
  have w3 := D.weight_pos 3
  intro slot
  rw [atomShare, leverageOf_eq_dotProduct]
  fin_cases slot <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, hA, hB]
  · nlinarith [mul_le_mul_of_nonneg_left s0 w3.le]
  · nlinarith [mul_le_mul_of_nonneg_left s1 w2.le]
  · nlinarith [mul_le_mul_of_nonneg_left s1 w1.le]
  · nlinarith [mul_le_mul_of_nonneg_left s0 w0.le]
  · linarith
  · linarith

/-- The twelve triples of a type-D design that do not contain a repeated pair. -/
def typeDFamily : Finset (Finset (Fin 6)) :=
  {{0, 1, 4}, {0, 1, 5}, {0, 2, 4}, {0, 2, 5}, {0, 4, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5},
    {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}}

/-- A triple is in the family if and only if it is incoherent in the word `620`. -/
theorem mem_typeDFamily_iff_sectorIncoherent (a b c : Fin 6) (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset (Fin 6)) ∈ typeDFamily ↔ sectorIncoherent 620 a b c = true := by
  revert a b c
  decide

/-- **THE DOMINATORS OF A TYPE-D TIE ARE THE TWELVE FAMILY TRIPLES.** A triple dominates if and
only if it is in the family. -/
theorem typeD_dominates_iff (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) {C : Finset (Fin 6)} (hC : C.card = 3) :
    Dominates D C ↔ C ∈ typeDFamily := by
  obtain ⟨d014, d015, d045, d145⟩ := typeD_base_dominates D hA hB htie
  have copy : ∀ {a b c a' b' c' : Fin 6}, a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
      atomMatrix (D.atom a) + atomMatrix (D.atom b) + atomMatrix (D.atom c)
        = atomMatrix (D.atom a') + atomMatrix (D.atom b') + atomMatrix (D.atom c') →
      Dominates D {a', b', c'} → Dominates D {a, b, c} := by
    intro a b c a' b' c' hab hac hbc hab' hac' hbc' hsum hdom
    refine dominates_of_subsetSum_eq ?_ hdom
    rw [subsetSum_triple_of_ne D hab hac hbc, subsetSum_triple_of_ne D hab' hac' hbc', hsum]
  have parA : ∀ S : Finset (Fin 6), S.card = 3 → 0 ∈ S → 3 ∈ S → ¬ Dominates D S :=
    fun S hS h0 h3 => not_dominates_of_parallel D S hS h0 h3 (by decide)
      (ratio := 1) (by rw [hA, one_smul])
  have parB : ∀ S : Finset (Fin 6), S.card = 3 → 1 ∈ S → 2 ∈ S → ¬ Dominates D S :=
    fun S hS h1 h2 => not_dominates_of_parallel D S hS h1 h2 (by decide)
      (ratio := 1) (by rw [hB, one_smul])
  have hmem : C ∈ uniformTriples := mem_uniformTriples.mpr hC
  rw [uniformTriples_eq_explicit] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (parB _ hC (by decide) (by decide)) (by decide)
  · exact iff_of_false (parA _ hC (by decide) (by decide)) (by decide)
  · exact iff_of_true d014 (by decide)
  · exact iff_of_true d015 (by decide)
  · exact iff_of_false (parA _ hC (by decide) (by decide)) (by decide)
  · exact iff_of_true (copy (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hB]) d014) (by decide)
  · exact iff_of_true (copy (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hB]) d015) (by decide)
  · exact iff_of_false (parA _ hC (by decide) (by decide)) (by decide)
  · exact iff_of_false (parA _ hC (by decide) (by decide)) (by decide)
  · exact iff_of_true d045 (by decide)
  · exact iff_of_false (parB _ hC (by decide) (by decide)) (by decide)
  · exact iff_of_false (parB _ hC (by decide) (by decide)) (by decide)
  · exact iff_of_false (parB _ hC (by decide) (by decide)) (by decide)
  · exact iff_of_true (copy (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hA]; abel) d014) (by decide)
  · exact iff_of_true (copy (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hA]; abel) d015) (by decide)
  · exact iff_of_true d145 (by decide)
  · exact iff_of_true (copy (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hA, hB]; abel) d014) (by decide)
  · exact iff_of_true (copy (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hA, hB]; abel) d015) (by decide)
  · exact iff_of_true (copy (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hB]) d145) (by decide)
  · exact iff_of_true (copy (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hA]) d045) (by decide)

/-- **EACH TYPE-D TIE IS A TIGHT POINT OF THE CLASS STATEMENT AT `55`.** It has fifteen nonzero
pairings, it is blocked, and it is in the class `55`. These are the hypotheses of
`Gtz.BlockedClassDominatorStatement 55`. Its dominating triples are its incoherent triples, and
only these. All of them are tight. -/
theorem typeD_tight_point_of_classFiftyFive (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    (∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0)
      ∧ (∀ slot, 3 * atomShare D slot ≤ 2 + D.weight slot)
      ∧ InLinkClass 55 D
      ∧ (∀ a b c : Fin 6, a < b → b < c →
          (Dominates D {a, b, c} ↔ sectorIncoherent (linkWordOf D) a b c = true)) := by
  refine ⟨typeD_pairing_ne_zero D hA hB htie, typeD_blocked D hA hB htie,
    typeD_classFiftyFive D hA hB htie, fun a b c hab hbc => ?_⟩
  have hcard : ({a, b, c} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩
  rw [typeD_dominates_iff D hA hB htie hcard, typeD_linkWordOf D hA hB htie]
  exact mem_typeDFamily_iff_sectorIncoherent a b c hab hbc

/-! ## 12. Three identities of three by three matrices -/

/-- The entries of a weighted sum of six atom matrices. -/
private theorem sum_smul_atomMatrix_apply_six (v : Fin 6 → Fin 3 → ℝ) (lam : Fin 6 → ℝ)
    (i j : Fin 3) :
    (∑ c, lam c • atomMatrix (v c)) i j
      = lam 0 * v 0 i * v 0 j + lam 1 * v 1 i * v 1 j + lam 2 * v 2 i * v 2 j
        + lam 3 * v 3 i * v 3 j + lam 4 * v 4 i * v 4 j + lam 5 * v 5 i * v 5 j := by
  simp only [Matrix.sum_apply, Fin.sum_univ_six, Matrix.smul_apply, atomMatrix, vecMulVec_apply,
    smul_eq_mul]
  ring

set_option maxRecDepth 100000 in
/-- **THE WEIGHTED CAUCHY-BINET FORMULA.** For six rows and six coefficients,
`det (Σ_c λ_c v_c v_cᵀ) = Σ_T (∏_{c ∈ T} λ_c) · det(V_T)²`. The sum is over the twenty
triples `T`. -/
theorem typeD_det_sum_smul_atomMatrix_eq_sum_rowPluecker (v : Fin 6 → Fin 3 → ℝ)
    (lam : Fin 6 → ℝ) :
    (∑ c, lam c • atomMatrix (v c)).det
      = ∑ T ∈ uniformTriples, (∏ c ∈ T, lam c) * rowPluecker v T := by
  rw [uniformTriples_eq_explicit]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp (disch := decide) only [rowPluecker_triple_eq_bracket_sq]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton]
  rw [Matrix.det_fin_three]
  simp only [sum_smul_atomMatrix_apply_six, tripleBracket, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- **THE FIRST-ORDER FORM AT A SINGULAR SYMMETRIC MATRIX.** If a symmetric `G` has the null
vector `x`, then `|x|² · detLin(G, E) = e₂(G) · x ⬝ (E x)` in each direction `E`. At rank two
the adjugate of `G` is `e₂(G) x xᵀ / |x|²`, and at a lower rank the two sides are zero. -/
theorem typeD_dotProduct_self_mul_detLinearThree_of_mulVec_eq_zero
    {G : Matrix (Fin 3) (Fin 3) ℝ} (E : Matrix (Fin 3) (Fin 3) ℝ) {x : Fin 3 → ℝ}
    (hsymm : Gᵀ = G) (hnull : G *ᵥ x = 0) :
    (x ⬝ᵥ x) * detLinearThree G E = secondInvariantThree G * (x ⬝ᵥ (E *ᵥ x)) := by
  have hs : ∀ i j, G j i = G i j := fun i j => by
    have := congrFun (congrFun hsymm i) j
    simpa only [Matrix.transpose_apply] using this
  have e0 := congrFun hnull 0
  have e1 := congrFun hnull 1
  have e2 := congrFun hnull 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at e0 e1 e2
  rw [hs 0 1] at e1
  rw [hs 0 2, hs 1 2] at e2
  simp only [detLinearThree, secondInvariantThree, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [hs 0 1, hs 0 2, hs 1 2]
  linear_combination (-(E 0 0)*(G 1 1)*(x 0) - (E 0 0)*(G 2 2)*(x 0) + (E 0 1)*(G 0 1)*(x 0)
      + (E 0 1)*(G 1 2)*(x 2) - (E 0 1)*(G 2 2)*(x 1) + (E 0 2)*(G 0 2)*(x 0)
      - (E 0 2)*(G 1 1)*(x 2) + (E 0 2)*(G 1 2)*(x 1) + (E 1 0)*(G 0 1)*(x 0)
      + (E 1 0)*(G 1 2)*(x 2) - (E 1 0)*(G 2 2)*(x 1) + (E 1 1)*(G 0 1)*(x 1)
      - (E 1 1)*(G 0 2)*(x 2) + (E 1 1)*(G 2 2)*(x 0) + (E 1 2)*(G 0 1)*(x 2)
      + (E 1 2)*(G 0 2)*(x 1) - (E 1 2)*(G 1 2)*(x 0) + (E 2 0)*(G 0 2)*(x 0)
      - (E 2 0)*(G 1 1)*(x 2) + (E 2 0)*(G 1 2)*(x 1) + (E 2 1)*(G 0 1)*(x 2)
      + (E 2 1)*(G 0 2)*(x 1) - (E 2 1)*(G 1 2)*(x 0) - (E 2 2)*(G 0 1)*(x 1)
      + (E 2 2)*(G 0 2)*(x 2) + (E 2 2)*(G 1 1)*(x 0)) * e0
    + ((E 0 0)*(G 0 1)*(x 0) - (E 0 0)*(G 1 2)*(x 2) + (E 0 0)*(G 2 2)*(x 1)
      - (E 0 1)*(G 0 0)*(x 0) - (E 0 1)*(G 2 2)*(x 0) + (E 0 2)*(G 0 1)*(x 2)
      - (E 0 2)*(G 0 2)*(x 1) + (E 0 2)*(G 1 2)*(x 0) - (E 1 0)*(G 0 0)*(x 0)
      - (E 1 0)*(G 2 2)*(x 0) - (E 1 1)*(G 0 0)*(x 1) - (E 1 1)*(G 2 2)*(x 1)
      - (E 1 2)*(G 0 0)*(x 2) + (E 1 2)*(G 0 2)*(x 0) + (E 1 2)*(G 1 2)*(x 1)
      + (E 2 0)*(G 0 1)*(x 2) - (E 2 0)*(G 0 2)*(x 1) + (E 2 0)*(G 1 2)*(x 0)
      - (E 2 1)*(G 0 0)*(x 2) + (E 2 1)*(G 0 2)*(x 0) + (E 2 1)*(G 1 2)*(x 1)
      + (E 2 2)*(G 0 0)*(x 1) - (E 2 2)*(G 0 1)*(x 0) + (E 2 2)*(G 1 2)*(x 2)) * e1
    + ((E 0 0)*(G 0 2)*(x 0) + (E 0 0)*(G 1 1)*(x 2) - (E 0 0)*(G 1 2)*(x 1)
      - (E 0 1)*(G 0 1)*(x 2) + (E 0 1)*(G 0 2)*(x 1) + (E 0 1)*(G 1 2)*(x 0)
      - (E 0 2)*(G 0 0)*(x 0) - (E 0 2)*(G 1 1)*(x 0) - (E 1 0)*(G 0 1)*(x 2)
      + (E 1 0)*(G 0 2)*(x 1) + (E 1 0)*(G 1 2)*(x 0) + (E 1 1)*(G 0 0)*(x 2)
      - (E 1 1)*(G 0 2)*(x 0) + (E 1 1)*(G 1 2)*(x 1) - (E 1 2)*(G 0 0)*(x 1)
      - (E 1 2)*(G 1 1)*(x 1) - (E 2 0)*(G 0 0)*(x 0) - (E 2 0)*(G 1 1)*(x 0)
      - (E 2 1)*(G 0 0)*(x 1) - (E 2 1)*(G 1 1)*(x 1) - (E 2 2)*(G 0 0)*(x 2)
      - (E 2 2)*(G 1 1)*(x 2)) * e2

/-- **THE SECOND INVARIANT OF A TRIPLE GAP.** It is the sum of the three pair gap
determinants. -/
theorem typeD_secondInvariantThree_subsetSum_sub_one {m : ℕ} (D : WeightedDesign m 3)
    {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    secondInvariantThree (subsetSum D {x, y, z} - 1)
      = typeDAtomPairGap D x y + typeDAtomPairGap D x z + typeDAtomPairGap D y z := by
  rw [subsetSum_triple_of_ne D hxy hxz hyz]
  simp only [secondInvariantThree, typeDAtomPairGap, Matrix.sub_apply, Matrix.add_apply,
    atomMatrix, vecMulVec_apply, dotProduct, Fin.sum_univ_three, Matrix.one_apply_eq]
  simp only [Matrix.one_apply, Fin.isValue, Fin.reduceEq, ite_false, sub_zero]
  ring

/-- **THE TRACE OF A TRIPLE GAP.** It is the sum of the three leverages, minus three. -/
theorem typeD_trace_subsetSum_sub_one_triple {m : ℕ} (D : WeightedDesign m 3) {x y z : Fin m}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (subsetSum D {x, y, z} - 1) 0 0 + (subsetSum D {x, y, z} - 1) 1 1
        + (subsetSum D {x, y, z} - 1) 2 2
      = (D.atom x ⬝ᵥ D.atom x - 1) + (D.atom y ⬝ᵥ D.atom y - 1)
        + (D.atom z ⬝ᵥ D.atom z - 1) := by
  rw [subsetSum_triple_of_ne D hxy hxz hyz]
  simp only [Matrix.sub_apply, Matrix.add_apply, atomMatrix, vecMulVec_apply, dotProduct,
    Fin.sum_univ_three, Matrix.one_apply_eq]
  ring

/-! ## 13. The apex relations of a type-D tie -/

/-- **THE TRIPLE LAWS OF THE MERGED DESIGN, IN ATOM COORDINATES.** The product of the three
pairings of a merged triple, times the three merged weights, is minus the product of the three
complementary shares. These laws are true at each type-D design, also when it is not a tie. -/
theorem typeD_triple_relations (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) :
    (D.weight 0 + D.weight 3) * (D.weight 1 + D.weight 2) * D.weight 4
        * ((D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 4))
      = -((1 - (D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0))
          * (1 - (D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1))
          * (1 - D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4)))
    ∧ (D.weight 0 + D.weight 3) * (D.weight 1 + D.weight 2) * D.weight 5
        * ((D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 1 ⬝ᵥ D.atom 5))
      = -((1 - (D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0))
          * (1 - (D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1))
          * (1 - D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5)))
    ∧ (D.weight 0 + D.weight 3) * D.weight 4 * D.weight 5
        * ((D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5))
      = -((1 - (D.weight 0 + D.weight 3) * (D.atom 0 ⬝ᵥ D.atom 0))
          * (1 - D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4))
          * (1 - D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5)))
    ∧ (D.weight 1 + D.weight 2) * D.weight 4 * D.weight 5
        * ((D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5))
      = -((1 - (D.weight 1 + D.weight 2) * (D.atom 1 ⬝ᵥ D.atom 1))
          * (1 - D.weight 4 * (D.atom 4 ⬝ᵥ D.atom 4))
          * (1 - D.weight 5 * (D.atom 5 ⬝ᵥ D.atom 5))) := by
  set E := typeDMergedDesign D hA hB with hE
  obtain ⟨a0, a1, a2, a3⟩ := fourThree_shadowDeterminant_avoid E
  have hsum := fourThree_sum_diag E
  have t012 := fourThree_triple_product E (x := 0) (y := 1) (z := 2) (w := 3) (by decide)
    (by decide) (by decide) a3 (by linarith)
  have t013 := fourThree_triple_product E (x := 0) (y := 1) (z := 3) (w := 2) (by decide)
    (by decide) (by decide) a2 (by linarith)
  have t023 := fourThree_triple_product E (x := 0) (y := 2) (z := 3) (w := 1) (by decide)
    (by decide) (by decide) a1 (by linarith)
  have t123 := fourThree_triple_product E (x := 1) (y := 2) (z := 3) (w := 0) (by decide)
    (by decide) (by decide) a0 (by linarith)
  rw [projectionOfDesign_triple_product, projectionOfDesign_diagonal,
    projectionOfDesign_diagonal, projectionOfDesign_diagonal, leverageOf_eq_dotProduct,
    leverageOf_eq_dotProduct, leverageOf_eq_dotProduct] at t012 t013 t023 t123
  simp only [hE, typeDMergedDesign_atom, typeDMergedDesign_weight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] at t012 t013 t023 t123
  exact ⟨t012, t013, t023, t123⟩

/-- The budget law of the apex, the pair law of the opposite pair and the triple law give the
apex relation of one triple. -/
private theorem apex_relation {Tx Ty Tz gxx gyy gzz gxy gxz gyz : ℝ} (hTx : 0 < Tx)
    (hTy : 0 < Ty) (hTz : 0 < Tz) (hbx : 3 * (Tx * gxx) = 2 + Tx)
    (hsq : Ty * Tz * gyz ^ 2 = (1 - Ty * gyy) * (1 - Tz * gzz))
    (htrip : Tx * Ty * Tz * (gxy * gxz * gyz)
      = -((1 - Tx * gxx) * (1 - Ty * gyy) * (1 - Tz * gzz)))
    (hne : gyz ≠ 0) : (gxx - 1) * gyz + 2 * (gxy * gxz) = 0 := by
  have hkey : Tx * Ty * Tz * gyz * ((gxx - 1) * gyz + 2 * (gxy * gxz)) = 0 := by
    linear_combination (Tx * gxx - Tx) * hsq + 2 * htrip
      + ((1 - Ty * gyy) * (1 - Tz * gzz)) * hbx
  have hne' : Tx * Ty * Tz * gyz ≠ 0 := mul_ne_zero (by positivity) hne
  exact (mul_eq_zero.mp hkey).resolve_left hne'

/-- **THE TWELVE APEX RELATIONS OF A TYPE-D TIE.** Take a merged triple `{x, y, z}` of the atoms
`a₀, a₁, a₄, a₅`, with the apex `x`. Then `(|a_x|² - 1)(a_y · a_z) + 2 (a_x · a_y)(a_x · a_z) = 0`.
The relation is true at each merged triple and each apex. -/
theorem typeD_apex_relations (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    ((D.atom 0 ⬝ᵥ D.atom 0 - 1) * (D.atom 1 ⬝ᵥ D.atom 4)
        + 2 * ((D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 4)) = 0
      ∧ (D.atom 1 ⬝ᵥ D.atom 1 - 1) * (D.atom 0 ⬝ᵥ D.atom 4)
        + 2 * ((D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 4)) = 0
      ∧ (D.atom 4 ⬝ᵥ D.atom 4 - 1) * (D.atom 0 ⬝ᵥ D.atom 1)
        + 2 * ((D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 4)) = 0)
    ∧ ((D.atom 0 ⬝ᵥ D.atom 0 - 1) * (D.atom 1 ⬝ᵥ D.atom 5)
        + 2 * ((D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 5)) = 0
      ∧ (D.atom 1 ⬝ᵥ D.atom 1 - 1) * (D.atom 0 ⬝ᵥ D.atom 5)
        + 2 * ((D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 1 ⬝ᵥ D.atom 5)) = 0
      ∧ (D.atom 5 ⬝ᵥ D.atom 5 - 1) * (D.atom 0 ⬝ᵥ D.atom 1)
        + 2 * ((D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 1 ⬝ᵥ D.atom 5)) = 0)
    ∧ ((D.atom 0 ⬝ᵥ D.atom 0 - 1) * (D.atom 4 ⬝ᵥ D.atom 5)
        + 2 * ((D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 5)) = 0
      ∧ (D.atom 4 ⬝ᵥ D.atom 4 - 1) * (D.atom 0 ⬝ᵥ D.atom 5)
        + 2 * ((D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 4 ⬝ᵥ D.atom 5)) = 0
      ∧ (D.atom 5 ⬝ᵥ D.atom 5 - 1) * (D.atom 0 ⬝ᵥ D.atom 4)
        + 2 * ((D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5)) = 0)
    ∧ ((D.atom 1 ⬝ᵥ D.atom 1 - 1) * (D.atom 4 ⬝ᵥ D.atom 5)
        + 2 * ((D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 5)) = 0
      ∧ (D.atom 4 ⬝ᵥ D.atom 4 - 1) * (D.atom 1 ⬝ᵥ D.atom 5)
        + 2 * ((D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 4 ⬝ᵥ D.atom 5)) = 0
      ∧ (D.atom 5 ⬝ᵥ D.atom 5 - 1) * (D.atom 1 ⬝ᵥ D.atom 4)
        + 2 * ((D.atom 1 ⬝ᵥ D.atom 5) * (D.atom 4 ⬝ᵥ D.atom 5)) = 0) := by
  obtain ⟨hcA, hcB, hc4, hc5⟩ := typeD_budget_of_isTie D hA hB htie
  obtain ⟨hbAB, hbA4, hbA5, hbB4, hbB5, hb45⟩ := typeD_pairing_relations D hA hB
  obtain ⟨tAB4, tAB5, tA45, tB45⟩ := typeD_triple_relations D hA hB
  have hne := typeD_pairing_ne_zero D hA hB htie
  have w0 := D.weight_pos 0; have w1 := D.weight_pos 1; have w2 := D.weight_pos 2
  have w3 := D.weight_pos 3; have w4 := D.weight_pos 4; have w5 := D.weight_pos 5
  have pA : 0 < D.weight 0 + D.weight 3 := by linarith
  have pB : 0 < D.weight 1 + D.weight 2 := by linarith
  have n01 := hne 0 1 (by decide); have n04 := hne 0 4 (by decide)
  have n05 := hne 0 5 (by decide); have n14 := hne 1 4 (by decide)
  have n15 := hne 1 5 (by decide); have n45 := hne 4 5 (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact apex_relation pA pB w4 hcA hbB4 tAB4 n14
  · exact apex_relation pB pA w4 hcB hbA4 (by linear_combination tAB4) n04
  · exact apex_relation w4 pA pB hc4 hbAB (by linear_combination tAB4) n01
  · exact apex_relation pA pB w5 hcA hbB5 tAB5 n15
  · exact apex_relation pB pA w5 hcB hbA5 (by linear_combination tAB5) n05
  · exact apex_relation w5 pA pB hc5 hbAB (by linear_combination tAB5) n01
  · exact apex_relation pA w4 w5 hcA hb45 tA45 n45
  · exact apex_relation w4 pA w5 hc4 hbA5 (by linear_combination tA45) n05
  · exact apex_relation w5 pA w4 hc5 hbA4 (by linear_combination tA45) n04
  · exact apex_relation pB w4 w5 hcB hb45 tB45 n45
  · exact apex_relation w4 pB w5 hc4 hbB5 (by linear_combination tB45) n15
  · exact apex_relation w5 pB w4 hc5 hbB4 (by linear_combination tB45) n14

/-! ## 14. The null vectors of the family gaps -/

/-- **THE NULL VECTOR OF A MERGED TRIPLE.** It is
`(a_y · a_z) a_x + (a_x · a_z) a_y + (a_x · a_y) a_z`. -/
noncomputable def typeDNull (D : WeightedDesign 6 3) (x y z : Fin 6) : Fin 3 → ℝ :=
  (D.atom y ⬝ᵥ D.atom z) • D.atom x + (D.atom x ⬝ᵥ D.atom z) • D.atom y
    + (D.atom x ⬝ᵥ D.atom y) • D.atom z

/-- The pairing of an atom with the null vector of a merged triple. -/
theorem dotProduct_typeDNull (D : WeightedDesign 6 3) (w x y z : Fin 6) :
    D.atom w ⬝ᵥ typeDNull D x y z
      = (D.atom y ⬝ᵥ D.atom z) * (D.atom w ⬝ᵥ D.atom x)
        + (D.atom x ⬝ᵥ D.atom z) * (D.atom w ⬝ᵥ D.atom y)
        + (D.atom x ⬝ᵥ D.atom y) * (D.atom w ⬝ᵥ D.atom z) := by
  simp only [typeDNull, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- **A TRIPLE GAP SENDS ITS NULL VECTOR TO ZERO.** The hypothesis is that the pairing of each
atom of the triple with the null vector is the pairing of the two other atoms. -/
theorem subsetSum_sub_one_mulVec_typeDNull (D : WeightedDesign 6 3) {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : D.atom x ⬝ᵥ typeDNull D x y z = D.atom y ⬝ᵥ D.atom z)
    (hy : D.atom y ⬝ᵥ typeDNull D x y z = D.atom x ⬝ᵥ D.atom z)
    (hz : D.atom z ⬝ᵥ typeDNull D x y z = D.atom x ⬝ᵥ D.atom y) :
    (subsetSum D {x, y, z} - 1) *ᵥ typeDNull D x y z = 0 := by
  rw [subsetSum_triple_of_ne D hxy hxz hyz, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, atomMatrix_mulVec_eq_smul, atomMatrix_mulVec_eq_smul,
    atomMatrix_mulVec_eq_smul, hx, hy, hz]
  simp only [typeDNull, sub_self]

/-- **THE PAIRINGS OF THE FOUR NULL VECTORS OF A TYPE-D TIE WITH THEIR OWN ATOMS.** The pairing
of each atom of a merged triple with the null vector is the pairing of the two other atoms. -/
theorem typeD_null_pairings (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    (D.atom 0 ⬝ᵥ typeDNull D 0 1 4 = D.atom 1 ⬝ᵥ D.atom 4
      ∧ D.atom 1 ⬝ᵥ typeDNull D 0 1 4 = D.atom 0 ⬝ᵥ D.atom 4
      ∧ D.atom 4 ⬝ᵥ typeDNull D 0 1 4 = D.atom 0 ⬝ᵥ D.atom 1)
    ∧ (D.atom 0 ⬝ᵥ typeDNull D 0 1 5 = D.atom 1 ⬝ᵥ D.atom 5
      ∧ D.atom 1 ⬝ᵥ typeDNull D 0 1 5 = D.atom 0 ⬝ᵥ D.atom 5
      ∧ D.atom 5 ⬝ᵥ typeDNull D 0 1 5 = D.atom 0 ⬝ᵥ D.atom 1)
    ∧ (D.atom 0 ⬝ᵥ typeDNull D 0 4 5 = D.atom 4 ⬝ᵥ D.atom 5
      ∧ D.atom 4 ⬝ᵥ typeDNull D 0 4 5 = D.atom 0 ⬝ᵥ D.atom 5
      ∧ D.atom 5 ⬝ᵥ typeDNull D 0 4 5 = D.atom 0 ⬝ᵥ D.atom 4)
    ∧ (D.atom 1 ⬝ᵥ typeDNull D 1 4 5 = D.atom 4 ⬝ᵥ D.atom 5
      ∧ D.atom 4 ⬝ᵥ typeDNull D 1 4 5 = D.atom 1 ⬝ᵥ D.atom 5
      ∧ D.atom 5 ⬝ᵥ typeDNull D 1 4 5 = D.atom 1 ⬝ᵥ D.atom 4) := by
  obtain ⟨⟨r0a, r0b, r0c⟩, ⟨r1a, r1b, r1c⟩, ⟨r2a, r2b, r2c⟩, ⟨r3a, r3b, r3c⟩⟩ :=
    typeD_apex_relations D hA hB htie
  obtain ⟨c10, c40, c50, c41, c51, c54⟩ := typeD_dot_comm D
  simp only [dotProduct_typeDNull, c10, c40, c50, c41, c51, c54]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · linear_combination r0a
  · linear_combination r0b
  · linear_combination r0c
  · linear_combination r1a
  · linear_combination r1b
  · linear_combination r1c
  · linear_combination r2a
  · linear_combination r2b
  · linear_combination r2c
  · linear_combination r3a
  · linear_combination r3b
  · linear_combination r3c

/-- The list of the twelve family triples. -/
def typeDTight : Fin 12 → Finset (Fin 6) :=
  ![{0, 1, 4}, {0, 1, 5}, {0, 2, 4}, {0, 2, 5}, {0, 4, 5}, {1, 3, 4}, {1, 3, 5}, {1, 4, 5},
    {2, 3, 4}, {2, 3, 5}, {2, 4, 5}, {3, 4, 5}]

/-- Each listed family triple has three labels. -/
theorem typeDTight_card (k : Fin 12) : (typeDTight k).card = 3 := by
  fin_cases k <;> decide

/-- The list of the family triples has no repeated triple. -/
theorem typeDTight_injective : Function.Injective typeDTight := by
  decide

/-- Each listed triple is in the family. -/
theorem typeDTight_mem_typeDFamily (k : Fin 12) : typeDTight k ∈ typeDFamily := by
  fin_cases k <;> decide

/-- Each triple of the family is in the list. -/
theorem exists_typeDTight_of_mem_typeDFamily {C : Finset (Fin 6)} (hC : C ∈ typeDFamily) :
    ∃ k, typeDTight k = C := by
  revert C
  decide

/-- The null vector of the gap of each family triple. It is the null vector of the merged triple
of that family triple. -/
noncomputable def typeDTightNull (D : WeightedDesign 6 3) : Fin 12 → Fin 3 → ℝ :=
  ![typeDNull D 0 1 4, typeDNull D 0 1 5, typeDNull D 0 1 4, typeDNull D 0 1 5,
    typeDNull D 0 4 5, typeDNull D 0 1 4, typeDNull D 0 1 5, typeDNull D 1 4 5,
    typeDNull D 0 1 4, typeDNull D 0 1 5, typeDNull D 1 4 5, typeDNull D 0 4 5]

/-- **THE GAP OF EACH FAMILY TRIPLE OF A TYPE-D TIE SENDS ITS NULL VECTOR TO ZERO.** -/
theorem typeD_tightNull_mulVec (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) (k : Fin 12) :
    (subsetSum D (typeDTight k) - 1) *ᵥ typeDTightNull D k = 0 := by
  obtain ⟨⟨p0a, p0b, p0c⟩, ⟨p1a, p1b, p1c⟩, ⟨p2a, p2b, p2c⟩, ⟨p3a, p3b, p3c⟩⟩ :=
    typeD_null_pairings D hA hB htie
  have n014 := subsetSum_sub_one_mulVec_typeDNull D (x := 0) (y := 1) (z := 4) (by decide)
    (by decide) (by decide) p0a p0b p0c
  have n015 := subsetSum_sub_one_mulVec_typeDNull D (x := 0) (y := 1) (z := 5) (by decide)
    (by decide) (by decide) p1a p1b p1c
  have n045 := subsetSum_sub_one_mulVec_typeDNull D (x := 0) (y := 4) (z := 5) (by decide)
    (by decide) (by decide) p2a p2b p2c
  have n145 := subsetSum_sub_one_mulVec_typeDNull D (x := 1) (y := 4) (z := 5) (by decide)
    (by decide) (by decide) p3a p3b p3c
  have e024 : subsetSum D {0, 2, 4} = subsetSum D {0, 1, 4} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), hB]
  have e025 : subsetSum D {0, 2, 5} = subsetSum D {0, 1, 5} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), hB]
  have e134 : subsetSum D {1, 3, 4} = subsetSum D {0, 1, 4} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), hA]
    abel
  have e135 : subsetSum D {1, 3, 5} = subsetSum D {0, 1, 5} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), hA]
    abel
  have e234 : subsetSum D {2, 3, 4} = subsetSum D {0, 1, 4} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), hA, hB]
    abel
  have e235 : subsetSum D {2, 3, 5} = subsetSum D {0, 1, 5} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), hA, hB]
    abel
  have e245 : subsetSum D {2, 4, 5} = subsetSum D {1, 4, 5} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), hB]
  have e345 : subsetSum D {3, 4, 5} = subsetSum D {0, 4, 5} := by
    rw [subsetSum_triple_of_ne D (by decide) (by decide) (by decide),
      subsetSum_triple_of_ne D (by decide) (by decide) (by decide), hA]
  fin_cases k <;>
    simp only [typeDTight, typeDTightNull, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact n014
  · exact n015
  · rw [e024]; exact n014
  · rw [e025]; exact n015
  · exact n045
  · rw [e134]; exact n014
  · rw [e135]; exact n015
  · exact n145
  · rw [e234]; exact n014
  · rw [e235]; exact n015
  · rw [e245]; exact n145
  · rw [e345]; exact n045

/-! ## 15. The chart of a type-D design -/

/-- The light increments of the chart. The chart moves the atoms `a₃`, `a₂`, `a₅` by the rows
`H 0`, `H 1`, `H 2`, and it keeps the frame atoms `a₀`, `a₁`, `a₄`. -/
def typeDLightInc (H : Fin 3 → Fin 3 → ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![0, 0, H 1, H 0, 0, H 2]

/-- The rows of the chart point `H`. -/
def typeDChartRow (D : WeightedDesign 6 3) (H : Fin 3 → Fin 3 → ℝ) (c : Fin 6) : Fin 3 → ℝ :=
  D.atom c + typeDLightInc H c

/-- The coefficient of an atom in the gap of `C`. It is `1 - t_c` for an atom in `C`, and `-t_c`
for an atom that is not in `C`. -/
noncomputable def typeDGapCoeff (D : WeightedDesign 6 3) (C : Finset (Fin 6)) (c : Fin 6) : ℝ :=
  (if c ∈ C then 1 else 0) - D.weight c

/-- **THE CHART GAP OF A TRIPLE AT THE CHART POINT `H`.** It is
`Σ_{c ∈ C} r_c r_cᵀ - Σ_c t_c r_c r_cᵀ`. It is congruent to the gap `S_C - 1` of the design with
the same weights and these rows. -/
noncomputable def typeDChartGap (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ c, typeDGapCoeff D C c • atomMatrix (typeDChartRow D H c)

/-- The part of a chart gap that is linear in the chart point. -/
noncomputable def typeDGapLinear (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ c, typeDGapCoeff D C c • (vecMulVec (D.atom c) (typeDLightInc H c)
    + vecMulVec (typeDLightInc H c) (D.atom c))

/-- The part of a chart gap that is quadratic in the chart point. -/
noncomputable def typeDGapQuadratic (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ c, typeDGapCoeff D C c • atomMatrix (typeDLightInc H c)

/-- The light increments are additive in the chart point. -/
theorem typeDLightInc_add (H H' : Fin 3 → Fin 3 → ℝ) :
    typeDLightInc (H + H') = typeDLightInc H + typeDLightInc H' := by
  funext c
  fin_cases c <;> simp [typeDLightInc]

/-- The light increments are homogeneous of degree one in the chart point. -/
theorem typeDLightInc_smul (a : ℝ) (H : Fin 3 → Fin 3 → ℝ) :
    typeDLightInc (a • H) = a • typeDLightInc H := by
  funext c
  fin_cases c <;> simp [typeDLightInc]

/-- The light increments at the base point are zero. -/
theorem typeDLightInc_zero : typeDLightInc 0 = 0 := by
  funext c
  fin_cases c <;> simp [typeDLightInc]

/-- At the base point, the chart gap is the gap of the design. -/
theorem typeDChartGap_zero (D : WeightedDesign 6 3) (C : Finset (Fin 6)) :
    typeDChartGap D C 0 = subsetSum D C - 1 := by
  have hrow : ∀ c, typeDChartRow D 0 c = D.atom c := fun c => by
    rw [typeDChartRow, typeDLightInc_zero, Pi.zero_apply, add_zero]
  simp only [typeDChartGap, hrow, typeDGapCoeff, sub_smul, Finset.sum_sub_distrib, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, D.isParseval]
  rfl

/-- The outer product of a moved row. -/
private theorem atomMatrix_add_eq (a h : Fin 3 → ℝ) :
    atomMatrix (a + h) = atomMatrix a + (vecMulVec a h + vecMulVec h a) + atomMatrix h := by
  ext i j
  simp only [atomMatrix, vecMulVec_apply, Pi.add_apply, Matrix.add_apply]
  ring

/-- **THE EXPANSION OF A CHART GAP.** A chart gap is the gap of the design plus a linear part and
a quadratic part in the chart point. -/
theorem typeDChartGap_expand (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) :
    typeDChartGap D C H
      = (subsetSum D C - 1) + (typeDGapLinear D C H + typeDGapQuadratic D C H) := by
  rw [← typeDChartGap_zero D C]
  simp only [typeDChartGap, typeDGapLinear, typeDGapQuadratic, typeDChartRow, typeDLightInc_zero,
    Pi.zero_apply, add_zero, atomMatrix_add_eq, smul_add, Finset.sum_add_distrib]
  abel

/-- A chart gap is symmetric. -/
theorem typeDChartGap_transpose (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) : (typeDChartGap D C H)ᵀ = typeDChartGap D C H := by
  ext i j
  simp only [typeDChartGap, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    atomMatrix, vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The linear part of a chart gap is additive in the chart point. -/
theorem typeDGapLinear_add (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (H H' : Fin 3 → Fin 3 → ℝ) :
    typeDGapLinear D C (H + H') = typeDGapLinear D C H + typeDGapLinear D C H' := by
  simp only [typeDGapLinear, typeDLightInc_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The linear part of a chart gap is homogeneous of degree one in the chart point. -/
theorem typeDGapLinear_smul (D : WeightedDesign 6 3) (C : Finset (Fin 6)) (a : ℝ)
    (H : Fin 3 → Fin 3 → ℝ) : typeDGapLinear D C (a • H) = a • typeDGapLinear D C H := by
  simp only [typeDGapLinear, typeDLightInc_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The quadratic part of a chart gap is homogeneous of degree two in the chart point. -/
theorem typeDGapQuadratic_smul (D : WeightedDesign 6 3) (C : Finset (Fin 6)) (a : ℝ)
    (H : Fin 3 → Fin 3 → ℝ) :
    typeDGapQuadratic D C (a • H) = (a ^ 2) • typeDGapQuadratic D C H := by
  simp only [typeDGapQuadratic, typeDLightInc_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ext i j
  simp only [atomMatrix, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The first-order form of the chart gap of a triple. -/
noncomputable def typeDGapForm (D : WeightedDesign 6 3) (C : Finset (Fin 6)) :
    (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun H := detLinearThree (subsetSum D C - 1) (typeDGapLinear D C H)
  map_add' H H' := by rw [typeDGapLinear_add, detLinearThree_add]
  map_smul' a H := by
    rw [typeDGapLinear_smul, RingHom.id_apply, smul_eq_mul]
    unfold detLinearThree
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

/-- The value of the first-order form of a chart gap. -/
theorem typeDGapForm_apply (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) :
    typeDGapForm D C H = detLinearThree (subsetSum D C - 1) (typeDGapLinear D C H) := rfl

/-- **THE FIRST-ORDER FORM THROUGH THE NULL VECTOR.** At a triple with a gap that sends `n` to
zero, `|n|² F(H) = 2 e₂ Σ_ℓ λ_ℓ (a_ℓ · n)(H_ℓ · n)`. The sum is over the three light atoms. -/
theorem dotProduct_self_mul_typeDGapForm (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) {n : Fin 3 → ℝ} (hnull : (subsetSum D C - 1) *ᵥ n = 0) :
    (n ⬝ᵥ n) * typeDGapForm D C H
      = secondInvariantThree (subsetSum D C - 1)
        * (2 * (typeDGapCoeff D C 3 * (D.atom 3 ⬝ᵥ n) * (H 0 ⬝ᵥ n)
          + typeDGapCoeff D C 2 * (D.atom 2 ⬝ᵥ n) * (H 1 ⬝ᵥ n)
          + typeDGapCoeff D C 5 * (D.atom 5 ⬝ᵥ n) * (H 2 ⬝ᵥ n))) := by
  rw [typeDGapForm_apply, typeD_dotProduct_self_mul_detLinearThree_of_mulVec_eq_zero _
    (transpose_subsetSum_sub_one D C) hnull]
  congr 1
  have i0 : typeDLightInc H 0 = 0 := rfl
  have i1 : typeDLightInc H 1 = 0 := rfl
  have i2 : typeDLightInc H 2 = H 1 := rfl
  have i3 : typeDLightInc H 3 = H 0 := rfl
  have i4 : typeDLightInc H 4 = 0 := rfl
  have i5 : typeDLightInc H 5 = H 2 := rfl
  simp only [typeDGapLinear, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, vecMulVec_apply, Fin.sum_univ_six, Fin.sum_univ_three, i0, i1, i2, i3, i4,
    i5, smul_eq_mul, Pi.zero_apply]
  ring

/-! ## 16. The canonical stress in the chart -/

/-- **THE DERIVATIVE OF A SQUARED BRACKET ALONG A LINE OF ROWS.** The formula is correct at each
triple. -/
theorem typeD_hasDerivAt_rowPluecker_line_of_card (v w : Fin 6 → Fin 3 → ℝ)
    {C : Finset (Fin 6)} (hC : C.card = 3) :
    HasDerivAt (fun s : ℝ => rowPluecker (fun c => v c + s • w c) C)
      (2 * (rowRows v (C.orderEmbOfFin hC)).det
        * detLinearThree (rowRows v (C.orderEmbOfFin hC)) (rowRows w (C.orderEmbOfFin hC))) 0 := by
  have hd := hasDerivAt_det_fin_three
    (fun s : ℝ => rowRows (fun c => v c + s • w c) (C.orderEmbOfFin hC))
    (rowRows w (C.orderEmbOfFin hC)) 0 fun i j => by
      simp only [rowRows, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (((hasDerivAt_id' (0 : ℝ)).mul_const (w (C.orderEmbOfFin hC i) j)).const_add
        (v (C.orderEmbOfFin hC i) j)).congr_deriv (by ring)
  have hfun : (fun s : ℝ => rowPluecker (fun c => v c + s • w c) C)
      = fun s : ℝ => (rowRows (fun c => v c + s • w c) (C.orderEmbOfFin hC)).det ^ 2 := by
    funext s
    exact rowPluecker_of_card _ hC
  rw [hfun]
  refine (hd.pow 2).congr_deriv ?_
  simp only [zero_smul, add_zero, Nat.cast_ofNat]
  ring

/-- The chart rows along the line `s ↦ s H`. -/
theorem typeDChartRow_smul (D : WeightedDesign 6 3) (s : ℝ) (H : Fin 3 → Fin 3 → ℝ) :
    typeDChartRow D (s • H) = fun c => D.atom c + s • typeDLightInc H c := by
  funext c
  rw [typeDChartRow, typeDLightInc_smul, Pi.smul_apply]

/-- **THE CHART GAP IN THE SQUARED BRACKETS.** The determinant of a chart gap is the weighted
Johnson image of the squared brackets of the chart rows. -/
theorem det_typeDChartGap_eq_sum (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (H : Fin 3 → Fin 3 → ℝ) :
    (typeDChartGap D C H).det
      = ∑ T ∈ uniformTriples, weightedJohnsonCoeff D.weight T C
          * rowPluecker (typeDChartRow D H) T := by
  rw [typeDChartGap, typeD_det_sum_smul_atomMatrix_eq_sum_rowPluecker]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  rw [weightedJohnsonCoeff]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [typeDGapCoeff]
  split_ifs <;> ring

/-- The squared bracket of a triple of atoms, times the weights, is its shadow determinant. -/
theorem typeD_prod_weight_mul_rowPluecker_atom (D : WeightedDesign 6 3) {C : Finset (Fin 6)}
    (hC : C.card = 3) :
    (∏ c ∈ C, D.weight c) * rowPluecker D.atom C = shadowDeterminant D C := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hC
  rw [rowPluecker_triple_eq_bracket_sq D.atom hxy hxz hyz,
    shadowDeterminant_triple_eq_weight_mul_bracket_sq D hxy hxz hyz,
    Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_insert (by simp [hyz]),
    Finset.prod_singleton]
  ring

/-- **THE CANONICAL STRESS OF A TYPE-D TIE IN THE CHART.** The squared Plücker coordinates `d_C`
of the twelve family triples are a positive stress of the first-order forms of the chart gaps.
This is true at each type-D tie, at its own weights. -/
theorem typeD_chart_stress (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) (H : Fin 3 → Fin 3 → ℝ) :
    ∑ k, shadowDeterminant D (typeDTight k) * typeDGapForm D (typeDTight k) H = 0 := by
  classical
  set t := D.weight with htdef
  have ht : ∀ x, t x ≠ 0 := fun x => (D.weight_pos x).ne'
  set v : ℝ → Fin 6 → Fin 3 → ℝ := fun s c => D.atom c + s • typeDLightInc H c with hv
  set d : Finset (Fin 6) → ℝ → ℝ := fun T s => (∏ c ∈ T, t c) * rowPluecker (v s) T with hd
  set d' : Finset (Fin 6) → ℝ := fun T => if hT : T.card = 3 then (∏ c ∈ T, t c)
      * (2 * (rowRows D.atom (T.orderEmbOfFin hT)).det
        * detLinearThree (rowRows D.atom (T.orderEmbOfFin hT))
            (rowRows (typeDLightInc H) (T.orderEmbOfFin hT))) else 0 with hd'
  have hderiv : ∀ T ∈ uniformTriples, HasDerivAt (d T) (d' T) 0 := by
    intro T hT
    have hT3 := mem_uniformTriples.mp hT
    simp only [hd, hd', hT3, ↓reduceDIte]
    exact (typeD_hasDerivAt_rowPluecker_line_of_card D.atom (typeDLightInc H) hT3).const_mul _
  have hnonneg : ∀ T ∈ uniformTriples, ∀ s, 0 ≤ d T s := fun T _ s =>
    mul_nonneg (Finset.prod_nonneg fun c _ => (D.weight_pos c).le) (rowPluecker_nonneg _ _)
  have hv0 : v 0 = D.atom := by
    funext c
    simp only [hv, zero_smul, add_zero]
  have hvrow : ∀ s, v s = typeDChartRow D (s • H) := fun s => by
    rw [typeDChartRow_smul]
  -- the kernel image of `d` is the determinant of the chart gap along the line
  have himage : ∀ C ∈ uniformTriples, ∀ s,
      ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d T s
        = (typeDChartGap D C (s • H)).det := by
    intro C hC s
    rw [det_typeDChartGap_eq_sum, ← hvrow s]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hsymm := normalizedWeightedKernel_symm t (mem_uniformTriples.mp hC)
      (mem_uniformTriples.mp hT)
    have hdiv := weightedJohnsonCoeff_div_prod t ht T C
    have hprod : (∏ c ∈ T, t c) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => ht c
    rw [hsymm, ← hdiv, ← htdef]
    simp only [hd]
    field_simp
  have hcase : ∀ C ∈ uniformTriples,
      (∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d T 0) = 0 ∨ d C 0 = 0 := by
    intro C hC
    by_cases hdom : Dominates D C
    · left
      rw [himage C hC 0, zero_smul, typeDChartGap_zero]
      exact det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie
        (mem_uniformTriples.mp hC) hdom
    · right
      simp only [hd, hv0]
      rw [typeD_prod_weight_mul_rowPluecker_atom D (mem_uniformTriples.mp hC)]
      exact typeD_nonDominatingCoplanar D hA hB htie C (mem_uniformTriples.mp hC) hdom
  have hkey := sum_mul_kernel_deriv_eq_zero (normalizedWeightedKernel t)
    (fun C hC T hT => normalizedWeightedKernel_symm t (mem_uniformTriples.mp hC)
      (mem_uniformTriples.mp hT)) d d' hderiv hnonneg hcase
  -- the kernel image of `d'` is the first-order form
  have hform : ∀ C ∈ uniformTriples,
      ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d' T = typeDGapForm D C H := by
    intro C hC
    have hleft : HasDerivAt (fun s => ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d T s)
        (∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d' T) 0 :=
      HasDerivAt.fun_sum fun T hT => (hderiv T hT).const_mul _
    have hright : HasDerivAt (fun s : ℝ => (typeDChartGap D C (s • H)).det)
        (typeDGapForm D C H) 0 := by
      have hdet := hasDerivAt_det_fin_three (fun s : ℝ => typeDChartGap D C (s • H))
        (typeDGapLinear D C H) 0 fun i j => by
          have hentry : (fun s : ℝ => typeDChartGap D C (s • H) i j) = fun s : ℝ =>
              (subsetSum D C - 1) i j + (s * typeDGapLinear D C H i j
                + s ^ 2 * typeDGapQuadratic D C H i j) := by
            funext s
            rw [typeDChartGap_expand, typeDGapLinear_smul, typeDGapQuadratic_smul]
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hentry]
          have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (typeDGapLinear D C H i j)).add
            (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (typeDGapQuadratic D C H i j))
          exact (h1.const_add ((subsetSum D C - 1) i j)).congr_deriv (by simp)
      rw [zero_smul, typeDChartGap_zero] at hdet
      exact hdet
    have hfun : (fun s => ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d T s)
        = fun s : ℝ => (typeDChartGap D C (s • H)).det := funext fun s => himage C hC s
    rw [hfun] at hleft
    exact hleft.unique hright
  have hsum : ∑ C ∈ uniformTriples, shadowDeterminant D C * typeDGapForm D C H = 0 := by
    rw [← hkey]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [hform C hC]
    simp only [hd, hv0]
    rw [typeD_prod_weight_mul_rowPluecker_atom D (mem_uniformTriples.mp hC)]
  rw [sum_uniformTriples_eq_sum_enum typeDTight typeDTight_injective typeDTight_card] at hsum
  · exact hsum
  · intro C hC hnot
    have hnd : ¬ Dominates D C := fun hdom => by
      obtain ⟨k, hk⟩ := exists_typeDTight_of_mem_typeDFamily
        ((typeD_dominates_iff D hA hB htie (mem_uniformTriples.mp hC)).mp hdom)
      exact hnot k hk
    rw [typeD_nonDominatingCoplanar D hA hB htie C (mem_uniformTriples.mp hC) hnd, zero_mul]

/-! ## 17. The tight gaps have rank two -/

/-- **THE MERGED SHARES OF A TYPE-D TIE.** Each merged atom has a leverage more than one, and each
merged pair gap determinant is positive. -/
theorem typeD_gap_positivity (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    (1 < D.atom 0 ⬝ᵥ D.atom 0 ∧ 1 < D.atom 1 ⬝ᵥ D.atom 1 ∧ 1 < D.atom 4 ⬝ᵥ D.atom 4
      ∧ 1 < D.atom 5 ⬝ᵥ D.atom 5)
    ∧ (0 < typeDAtomPairGap D 0 1 ∧ 0 < typeDAtomPairGap D 0 4 ∧ 0 < typeDAtomPairGap D 0 5
      ∧ 0 < typeDAtomPairGap D 1 4 ∧ 0 < typeDAtomPairGap D 1 5
      ∧ 0 < typeDAtomPairGap D 4 5) := by
  obtain ⟨hcA, hcB, hc4, hc5⟩ := typeD_budget_of_isTie D hA hB htie
  obtain ⟨hbAB, hbA4, hbA5, hbB4, hbB5, hb45⟩ := typeD_pairing_relations D hA hB
  have w0 := D.weight_pos 0; have w1 := D.weight_pos 1; have w2 := D.weight_pos 2
  have w3 := D.weight_pos 3; have w4 := D.weight_pos 4; have w5 := D.weight_pos 5
  have hsum : D.weight 0 + D.weight 1 + D.weight 2 + D.weight 3 + D.weight 4 + D.weight 5 = 1 := by
    have h := D.weight_sum_one
    rw [Fin.sum_univ_six] at h
    exact h
  have pA : 0 < D.weight 0 + D.weight 3 := by linarith
  have pB : 0 < D.weight 1 + D.weight 2 := by linarith
  have lA : D.weight 0 + D.weight 3 < 1 := by linarith
  have lB : D.weight 1 + D.weight 2 < 1 := by linarith
  have l4 : D.weight 4 < 1 := by linarith
  have l5 : D.weight 5 < 1 := by linarith
  have lev : ∀ {T g : ℝ}, 0 < T → T < 1 → 3 * (T * g) = 2 + T → 1 < g := by
    intro T g hT hT1 hb
    have h1 : 0 < T * (g - 1) := by linarith
    have h2 := pos_of_mul_pos_right h1 hT.le
    linarith
  have pair : ∀ {Tx Ty gxx gyy gxy : ℝ}, 0 < Tx → 0 < Ty → Tx < 1 → Ty < 1 →
      3 * (Tx * gxx) = 2 + Tx → 3 * (Ty * gyy) = 2 + Ty →
      Tx * Ty * gxy ^ 2 = (1 - Tx * gxx) * (1 - Ty * gyy) →
      0 < (gxx - 1) * (gyy - 1) - gxy ^ 2 := by
    intro Tx Ty gxx gyy gxy hTx hTy hTx1 hTy1 hbx hby hsq
    have hkey : Tx * Ty * ((gxx - 1) * (gyy - 1) - gxy ^ 2)
        = 3 * (1 - Tx * gxx) * (1 - Ty * gyy) := by
      linear_combination (Ty * gyy - Ty) * hbx + (2 - 2 * (Tx * gxx)) * hby - hsq
    have hx : 0 < 1 - Tx * gxx := by linarith
    have hy : 0 < 1 - Ty * gyy := by linarith
    have hpos : 0 < Tx * Ty * ((gxx - 1) * (gyy - 1) - gxy ^ 2) := by
      rw [hkey]
      exact mul_pos (mul_pos (by norm_num) hx) hy
    exact pos_of_mul_pos_right hpos (mul_pos hTx hTy).le
  refine ⟨⟨lev pA lA hcA, lev pB lB hcB, lev w4 l4 hc4, lev w5 l5 hc5⟩, ?_⟩
  unfold typeDAtomPairGap
  exact ⟨pair pA pB lA lB hcA hcB hbAB, pair pA w4 lA l4 hcA hc4 hbA4,
    pair pA w5 lA l5 hcA hc5 hbA5, pair pB w4 lB l4 hcB hc4 hbB4,
    pair pB w5 lB l5 hcB hc5 hbB5, pair w4 w5 l4 l5 hc4 hc5 hb45⟩

/-- **THE GAP OF EACH FAMILY TRIPLE OF A TYPE-D TIE HAS A POSITIVE TRACE AND A POSITIVE SECOND
INVARIANT.** Its determinant is zero. Then the gap is positive semidefinite of rank two. -/
theorem typeD_tight_invariants (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) (k : Fin 12) :
    0 < (subsetSum D (typeDTight k) - 1) 0 0 + (subsetSum D (typeDTight k) - 1) 1 1
        + (subsetSum D (typeDTight k) - 1) 2 2
      ∧ 0 < secondInvariantThree (subsetSum D (typeDTight k) - 1) := by
  obtain ⟨⟨gA, gB, g4, g5⟩, ⟨p01, p04, p05, p14, p15, p45⟩⟩ :=
    typeD_gap_positivity D hA hB htie
  obtain ⟨c10, -, -, -, -, -⟩ := typeD_dot_comm D
  unfold typeDAtomPairGap at p01 p04 p05 p14 p15 p45
  fin_cases k <;>
    simp only [typeDTight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rw [typeD_trace_subsetSum_sub_one_triple D (by decide) (by decide) (by decide),
      typeD_secondInvariantThree_subsetSum_sub_one D (by decide) (by decide) (by decide)] <;>
    simp only [typeDAtomPairGap, hA, hB, c10] <;>
    constructor <;> linarith

/-! ## 18. The tight forms have full rank -/

/-- A vector orthogonal to three rows with a nonzero determinant is zero. -/
private theorem eq_zero_of_dotProduct_rows {u v w h : Fin 3 → ℝ}
    (hdet : (Matrix.of ![u, v, w]).det ≠ 0) (hu : h ⬝ᵥ u = 0) (hv : h ⬝ᵥ v = 0)
    (hw : h ⬝ᵥ w = 0) : h = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct_comm] using hu
  · simpa [Matrix.mulVec, dotProduct_comm] using hv
  · simpa [Matrix.mulVec, dotProduct_comm] using hw

/-- The determinant of the pairing matrix of three frame rows with three rows. -/
private theorem det_of_mul_transpose_of (a b c u v w : Fin 3 → ℝ) :
    (Matrix.of ![a, b, c] * (Matrix.of ![u, v, w])ᵀ).det
      = (a ⬝ᵥ u) * ((b ⬝ᵥ v) * (c ⬝ᵥ w) - (b ⬝ᵥ w) * (c ⬝ᵥ v))
        - (a ⬝ᵥ v) * ((b ⬝ᵥ u) * (c ⬝ᵥ w) - (b ⬝ᵥ w) * (c ⬝ᵥ u))
        + (a ⬝ᵥ w) * ((b ⬝ᵥ u) * (c ⬝ᵥ v) - (b ⬝ᵥ v) * (c ⬝ᵥ u)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **THE TWO BASES OF NULL VECTORS.** At a type-D tie, the null vectors of the merged triples
without `a₄`, without `a₅` and without `a₀` are a basis. The null vectors of the merged triples
without `a₄`, without `a₅` and without `a₁` are also a basis. The pairing determinants with the
frame `a₀, a₁, a₄` are `-2 p₁² p₄ p₅² (k + 6 p₄²)(3k + 2) / k³` and
`-2 p₁ p₄ p₅² (k + 6 p₁²)(k + 6 p₄²) / k³`. Here `k = |a₀|² - 1` and `p_x = a₀ · a_x`. -/
theorem typeD_null_bases (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    (Matrix.of ![typeDNull D 0 1 5, typeDNull D 0 1 4, typeDNull D 1 4 5]).det ≠ 0
      ∧ (Matrix.of ![typeDNull D 0 1 5, typeDNull D 0 1 4, typeDNull D 0 4 5]).det ≠ 0 := by
  obtain ⟨⟨r0a, -, -⟩, ⟨r1a, -, -⟩, ⟨r2a, -, -⟩, -⟩ := typeD_apex_relations D hA hB htie
  obtain ⟨⟨p0a, p0b, p0c⟩, ⟨p1a, p1b, -⟩, ⟨p2a, p2b, -⟩, ⟨p3a, p3b, -⟩⟩ :=
    typeD_null_pairings D hA hB htie
  obtain ⟨⟨gA, -, -, -⟩, -⟩ := typeD_gap_positivity D hA hB htie
  have hne := typeD_pairing_ne_zero D hA hB htie
  have n01 := hne 0 1 (by decide); have n04 := hne 0 4 (by decide)
  have n05 := hne 0 5 (by decide)
  obtain ⟨c10, c40, c50, c41, c51, c54⟩ := typeD_dot_comm D
  have s0 : D.atom 0 ⬝ᵥ typeDNull D 1 4 5
      = (D.atom 4 ⬝ᵥ D.atom 5) * (D.atom 0 ⬝ᵥ D.atom 1)
        + (D.atom 1 ⬝ᵥ D.atom 5) * (D.atom 0 ⬝ᵥ D.atom 4)
        + (D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 5) := dotProduct_typeDNull D 0 1 4 5
  have s1 : D.atom 1 ⬝ᵥ typeDNull D 0 4 5
      = (D.atom 4 ⬝ᵥ D.atom 5) * (D.atom 0 ⬝ᵥ D.atom 1)
        + (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 1 ⬝ᵥ D.atom 4)
        + (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 5) := by
    rw [dotProduct_typeDNull, c10]
  have s4 : D.atom 4 ⬝ᵥ typeDNull D 0 1 5
      = (D.atom 1 ⬝ᵥ D.atom 5) * (D.atom 0 ⬝ᵥ D.atom 4)
        + (D.atom 0 ⬝ᵥ D.atom 5) * (D.atom 1 ⬝ᵥ D.atom 4)
        + (D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 4 ⬝ᵥ D.atom 5) := by
    rw [dotProduct_typeDNull, c40, c41]
  set k := D.atom 0 ⬝ᵥ D.atom 0 - 1 with hk
  have hkpos : 0 < k := by rw [hk]; linarith
  set p1 := D.atom 0 ⬝ᵥ D.atom 1 with hp1
  set p4 := D.atom 0 ⬝ᵥ D.atom 4 with hp4
  set p5 := D.atom 0 ⬝ᵥ D.atom 5 with hp5
  have e14 : D.atom 1 ⬝ᵥ D.atom 4 = -2 * p1 * p4 / k := by
    field_simp
    linear_combination r0a
  have e15 : D.atom 1 ⬝ᵥ D.atom 5 = -2 * p1 * p5 / k := by
    field_simp
    linear_combination r1a
  have e45 : D.atom 4 ⬝ᵥ D.atom 5 = -2 * p4 * p5 / k := by
    field_simp
    linear_combination r2a
  have hpair : ∀ u v w : Fin 3 → ℝ, (Matrix.of ![D.atom 0, D.atom 1, D.atom 4]
      * (Matrix.of ![u, v, w])ᵀ).det ≠ 0 → (Matrix.of ![u, v, w]).det ≠ 0 := by
    intro u v w h
    rw [Matrix.det_mul, Matrix.det_transpose] at h
    exact right_ne_zero_of_mul h
  constructor
  · apply hpair
    rw [det_of_mul_transpose_of]
    rw [p1a, p0a, s0, p1b, p0b, p3a, s4, p0c, p3b, e14, e15, e45]
    have h1 : k + 6 * p4 ^ 2 ≠ 0 := by positivity
    have h2 : 3 * k + 2 ≠ 0 := by positivity
    have htarget : -2 * p1 ^ 2 * p4 * p5 ^ 2 * (k + 6 * p4 ^ 2) * (3 * k + 2) / k ^ 3 ≠ 0 := by
      refine div_ne_zero ?_ (pow_ne_zero 3 hkpos.ne')
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 n01)) n04) (pow_ne_zero 2 n05)) h1) h2
    convert htarget using 1
    field_simp
    ring
  · apply hpair
    rw [det_of_mul_transpose_of]
    rw [p1a, p0a, p2a, p1b, p0b, s1, s4, p0c, p2b, e14, e15, e45]
    have h1 : k + 6 * p1 ^ 2 ≠ 0 := by positivity
    have h2 : k + 6 * p4 ^ 2 ≠ 0 := by positivity
    have htarget : -2 * p1 * p4 * p5 ^ 2 * (k + 6 * p1 ^ 2) * (k + 6 * p4 ^ 2) / k ^ 3 ≠ 0 := by
      refine div_ne_zero ?_ (pow_ne_zero 3 hkpos.ne')
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        n01) n04) (pow_ne_zero 2 n05)) h1) h2
    convert htarget using 1
    field_simp
    ring

/-- **THE TWELVE TIGHT FORMS OF A TYPE-D TIE HAVE FULL RANK.** A chart direction is zero if each
family form is zero on it. The four copies of one merged triple separate the three light rows.
The two bases of null vectors then complete the proof. -/
theorem typeD_gapForm_eq_zero_imp (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) (H : Fin 3 → Fin 3 → ℝ)
    (hzero : ∀ k, typeDGapForm D (typeDTight k) H = 0) : H = 0 := by
  have heq : ∀ k, typeDGapCoeff D (typeDTight k) 3 * (D.atom 3 ⬝ᵥ typeDTightNull D k)
        * (H 0 ⬝ᵥ typeDTightNull D k)
      + typeDGapCoeff D (typeDTight k) 2 * (D.atom 2 ⬝ᵥ typeDTightNull D k)
        * (H 1 ⬝ᵥ typeDTightNull D k)
      + typeDGapCoeff D (typeDTight k) 5 * (D.atom 5 ⬝ᵥ typeDTightNull D k)
        * (H 2 ⬝ᵥ typeDTightNull D k) = 0 := by
    intro k
    have h := dotProduct_self_mul_typeDGapForm D (typeDTight k) H
      (typeD_tightNull_mulVec D hA hB htie k)
    rw [hzero k, mul_zero] at h
    have he2 := (typeD_tight_invariants D hA hB htie k).2
    rcases mul_eq_zero.mp h.symm with h0 | h0
    · exact absurd h0 he2.ne'
    · linarith
  have E0 := heq 0; have E1 := heq 1; have E2 := heq 2; have E3 := heq 3
  have E4 := heq 4; have E5 := heq 5; have E6 := heq 6; have E7 := heq 7
  have E10 := heq 10; have E11 := heq 11
  simp +decide only [typeDGapCoeff, typeDTightNull, Matrix.cons_val, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false, hA,
    hB] at E0 E1 E2 E3 E4 E5 E6 E7 E10 E11
  obtain ⟨⟨p0a, p0b, -⟩, ⟨p1a, p1b, p1c⟩, ⟨p2a, -, p2c⟩, ⟨p3a, -, p3c⟩⟩ :=
    typeD_null_pairings D hA hB htie
  obtain ⟨⟨r0a, -, -⟩, ⟨r1a, -, -⟩, ⟨r2a, -, -⟩, -⟩ := typeD_apex_relations D hA hB htie
  obtain ⟨hbase1, hbase2⟩ := typeD_null_bases D hA hB htie
  obtain ⟨⟨gA, -, -, -⟩, -⟩ := typeD_gap_positivity D hA hB htie
  have hne := typeD_pairing_ne_zero D hA hB htie
  have n01 := hne 0 1 (by decide); have n04 := hne 0 4 (by decide)
  have n05 := hne 0 5 (by decide); have n14 := hne 1 4 (by decide)
  have n15 := hne 1 5 (by decide); have n45 := hne 4 5 (by decide)
  have w0 := D.weight_pos 0; have w1 := D.weight_pos 1; have w2 := D.weight_pos 2
  have w3 := D.weight_pos 3; have w4 := D.weight_pos 4; have w5 := D.weight_pos 5
  have hsum : D.weight 0 + D.weight 1 + D.weight 2 + D.weight 3 + D.weight 4 + D.weight 5 = 1 := by
    have h := D.weight_sum_one
    rw [Fin.sum_univ_six] at h
    exact h
  have l5 : 0 < 1 - D.weight 5 := by linarith
  -- the pairing of the fifth atom with the null vector of `{a₀, a₁, a₄}`
  have s5 : D.atom 5 ⬝ᵥ typeDNull D 0 1 4
      = (D.atom 1 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 5)
        + (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 1 ⬝ᵥ D.atom 5)
        + (D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 4 ⬝ᵥ D.atom 5) := by
    rw [dotProduct_typeDNull, dotProduct_comm (D.atom 5) (D.atom 0),
      dotProduct_comm (D.atom 5) (D.atom 1), dotProduct_comm (D.atom 5) (D.atom 4)]
  have hS5 : D.atom 5 ⬝ᵥ typeDNull D 0 1 4 ≠ 0 := by
    intro h0
    have hk : (D.atom 0 ⬝ᵥ D.atom 0 - 1) * (D.atom 5 ⬝ᵥ typeDNull D 0 1 4)
        = -6 * ((D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 5)) := by
      rw [s5]
      linear_combination (D.atom 0 ⬝ᵥ D.atom 5) * r0a + (D.atom 0 ⬝ᵥ D.atom 4) * r1a
        + (D.atom 0 ⬝ᵥ D.atom 1) * r2a
    rw [h0, mul_zero] at hk
    have : (D.atom 0 ⬝ᵥ D.atom 1) * (D.atom 0 ⬝ᵥ D.atom 4) * (D.atom 0 ⬝ᵥ D.atom 5) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact n01 h
      · exact n04 h
    · exact n05 h
  rw [p1a, p1b, p1c] at E1 E3 E6
  rw [p0a, p0b] at E0 E2 E5
  rw [p3a, p3c] at E7 E10
  rw [p2a, p2c] at E4 E11
  -- the null vector of the merged triple without `a₄`
  have q41 : H 1 ⬝ᵥ typeDNull D 0 1 5 = 0 := by
    have h : (D.atom 0 ⬝ᵥ D.atom 5) * (H 1 ⬝ᵥ typeDNull D 0 1 5) = 0 := by
      linear_combination E3 - E1
    exact (mul_eq_zero.mp h).resolve_left n05
  have q40 : H 0 ⬝ᵥ typeDNull D 0 1 5 = 0 := by
    have h : (D.atom 1 ⬝ᵥ D.atom 5) * (H 0 ⬝ᵥ typeDNull D 0 1 5) = 0 := by
      linear_combination E6 - E1
    exact (mul_eq_zero.mp h).resolve_left n15
  have q42 : H 2 ⬝ᵥ typeDNull D 0 1 5 = 0 := by
    have h : ((1 - D.weight 5) * (D.atom 0 ⬝ᵥ D.atom 1)) * (H 2 ⬝ᵥ typeDNull D 0 1 5) = 0 := by
      rw [q40, q41] at E1
      linear_combination E1
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero l5.ne' n01)
  -- the null vector of the merged triple without `a₅`
  have q51 : H 1 ⬝ᵥ typeDNull D 0 1 4 = 0 := by
    have h : (D.atom 0 ⬝ᵥ D.atom 4) * (H 1 ⬝ᵥ typeDNull D 0 1 4) = 0 := by
      linear_combination E2 - E0
    exact (mul_eq_zero.mp h).resolve_left n04
  have q50 : H 0 ⬝ᵥ typeDNull D 0 1 4 = 0 := by
    have h : (D.atom 1 ⬝ᵥ D.atom 4) * (H 0 ⬝ᵥ typeDNull D 0 1 4) = 0 := by
      linear_combination E5 - E0
    exact (mul_eq_zero.mp h).resolve_left n14
  have q52 : H 2 ⬝ᵥ typeDNull D 0 1 4 = 0 := by
    have h : (D.weight 5 * (D.atom 5 ⬝ᵥ typeDNull D 0 1 4)) * (H 2 ⬝ᵥ typeDNull D 0 1 4) = 0 := by
      rw [q50, q51] at E0
      linear_combination -E0
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero w5.ne' hS5)
  -- the null vectors of the merged triples without `a₀` and without `a₁`
  have qA1 : H 1 ⬝ᵥ typeDNull D 1 4 5 = 0 := by
    have h : (D.atom 4 ⬝ᵥ D.atom 5) * (H 1 ⬝ᵥ typeDNull D 1 4 5) = 0 := by
      linear_combination E10 - E7
    exact (mul_eq_zero.mp h).resolve_left n45
  have qB0 : H 0 ⬝ᵥ typeDNull D 0 4 5 = 0 := by
    have h : (D.atom 4 ⬝ᵥ D.atom 5) * (H 0 ⬝ᵥ typeDNull D 0 4 5) = 0 := by
      linear_combination E11 - E4
    exact (mul_eq_zero.mp h).resolve_left n45
  have hH0 : H 0 = 0 := eq_zero_of_dotProduct_rows hbase2 q40 q50 qB0
  have hH1 : H 1 = 0 := eq_zero_of_dotProduct_rows hbase1 q41 q51 qA1
  have qA2 : H 2 ⬝ᵥ typeDNull D 1 4 5 = 0 := by
    have h : ((1 - D.weight 5) * (D.atom 1 ⬝ᵥ D.atom 4)) * (H 2 ⬝ᵥ typeDNull D 1 4 5) = 0 := by
      rw [hH0, qA1, zero_dotProduct] at E7
      linear_combination E7
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero l5.ne' n14)
  have hH2 : H 2 = 0 := eq_zero_of_dotProduct_rows hbase1 q42 q52 qA2
  funext j
  fin_cases j
  · exact hH0
  · exact hH1
  · exact hH2

/-! ## 19. The local theorem at each type-D tie -/

/-- The coefficients of a chart gap are in `[-1, 1]`. -/
theorem abs_typeDGapCoeff_le (D : WeightedDesign 6 3) (C : Finset (Fin 6)) (c : Fin 6) :
    |typeDGapCoeff D C c| ≤ 1 := by
  have hc := D.weight_pos c
  have hle : D.weight c ≤ 1 := by
    have h := D.weight_sum_one
    rw [← h]
    exact Finset.single_le_sum (fun x _ => (D.weight_pos x).le) (Finset.mem_univ c)
  rw [typeDGapCoeff, abs_le]
  split_ifs <;> constructor <;> linarith

/-- A bound for an entry of a combination of six matrices with chart-gap coefficients. -/
theorem abs_sum_typeDGapCoeff_smul_le (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (M : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ) (i j : Fin 3) (hM : ∀ c, |M c i j| ≤ β) :
    |(∑ c, typeDGapCoeff D C c • M c) i j| ≤ 6 * β := by
  rw [Matrix.sum_apply]
  have hterm : ∀ c, |(typeDGapCoeff D C c • M c) i j| ≤ β := by
    intro c
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    have h1 := abs_typeDGapCoeff_le D C c
    have h2 := hM c
    have h3 := abs_nonneg (M c i j)
    nlinarith [abs_nonneg (typeDGapCoeff D C c)]
  calc |∑ c, (typeDGapCoeff D C c • M c) i j| ≤ ∑ c, |(typeDGapCoeff D C c • M c) i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin 6, β := Finset.sum_le_sum fun c _ => hterm c
    _ = 6 * β := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- The chart norm is a bound for each entry of a light increment. -/
theorem abs_typeDLightInc_le (H : Fin 3 → Fin 3 → ℝ) (c : Fin 6) (i : Fin 3) :
    |typeDLightInc H c i| ≤ ‖H‖ := by
  fin_cases c <;> simp only [typeDLightInc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
    abs_zero] <;> first | exact norm_nonneg H | exact abs_apply_le_norm_chart H _ _

/-- The total of the absolute atom coordinates is a bound for each atom coordinate. -/
theorem abs_designAtom_le_sum (D : WeightedDesign 6 3) (c : Fin 6) (i : Fin 3) :
    |D.atom c i| ≤ ∑ c, ∑ i, |D.atom c i| :=
  (Finset.single_le_sum (f := fun i => |D.atom c i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans
  (Finset.single_le_sum (f := fun c => ∑ i, |D.atom c i|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c))

/-- **THE LOCAL THEOREM AT EACH TYPE-D TIE, CHART FORM.** At each type-D tie, at its own weights,
there are `c > 0` and `δ > 0` with this property. At each chart point `H` with `‖H‖ < δ`, some
family triple has a positive semidefinite chart gap with a determinant of `c ‖H‖` or more. Off
the tie, this chart gap is positive definite. The proof is first order. The canonical stress
(`Gtz.typeD_chart_stress`) and the full rank of the twelve tight forms
(`Gtz.typeD_gapForm_eq_zero_imp`) are the inputs of `Gtz.local_domination_of_gapCertificate`. -/
theorem typeD_chart_local_domination (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ H : Fin 3 → Fin 3 → ℝ, ‖H‖ < δ →
      ∃ k : Fin 12, c * ‖H‖ ≤ (typeDChartGap D (typeDTight k) H).det
        ∧ (typeDChartGap D (typeDTight k) H).PosSemidef
        ∧ (H ≠ 0 → (typeDChartGap D (typeDTight k) H).PosDef) := by
  set G : Fin 12 → Matrix (Fin 3) (Fin 3) ℝ := fun k => subsetSum D (typeDTight k) - 1 with hGdef
  set α := ∑ c, ∑ i, |D.atom c i| with hα
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hne : (Finset.univ : Finset (Fin 12)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hΓ : ∀ k i j, |G k i j| ≤ ∑ k, ∑ i, ∑ j, |G k i j| := fun k i j =>
    ((Finset.single_le_sum (f := fun j => |G k i j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |G k i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))).trans
    (Finset.single_le_sum (f := fun k => ∑ i, ∑ j, |G k i j|)
      (fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
      (Finset.mem_univ k))
  have hdet : ∀ k, (G k).det = 0 := fun k =>
    det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie (typeDTight_card k)
      ((typeD_dominates_iff D hA hB htie (typeDTight_card k)).mpr (typeDTight_mem_typeDFamily k))
  have hLin : ∀ k H i j, |typeDGapLinear D (typeDTight k) H i j| ≤ 12 * α * ‖H‖ := by
    intro k H i j
    have h := abs_sum_typeDGapCoeff_smul_le D (typeDTight k)
      (fun c => vecMulVec (D.atom c) (typeDLightInc H c) + vecMulVec (typeDLightInc H c) (D.atom c))
      (2 * α * ‖H‖) i j fun c => by
        simp only [Matrix.add_apply, vecMulVec_apply]
        have a1 := abs_designAtom_le_sum D c i; have a2 := abs_designAtom_le_sum D c j
        have b1 := abs_typeDLightInc_le H c i; have b2 := abs_typeDLightInc_le H c j
        calc |D.atom c i * typeDLightInc H c j + typeDLightInc H c i * D.atom c j|
            ≤ |D.atom c i| * |typeDLightInc H c j| + |typeDLightInc H c i| * |D.atom c j| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ α * ‖H‖ + ‖H‖ * α := by
              gcongr
          _ = 2 * α * ‖H‖ := by ring
    unfold typeDGapLinear
    linarith
  have hQuad : ∀ k H i j, |typeDGapQuadratic D (typeDTight k) H i j| ≤ 6 * ‖H‖ ^ 2 := by
    intro k H i j
    have h := abs_sum_typeDGapCoeff_smul_le D (typeDTight k)
      (fun c => atomMatrix (typeDLightInc H c)) (‖H‖ ^ 2) i j fun c => by
        simp only [atomMatrix, vecMulVec_apply, abs_mul]
        have b1 := abs_typeDLightInc_le H c i; have b2 := abs_typeDLightInc_le H c j
        rw [sq]
        exact mul_le_mul b1 b2 (abs_nonneg _) (norm_nonneg _)
    unfold typeDGapQuadratic
    exact h
  have hinv := typeD_tight_invariants D hA hB htie
  have hcert := local_domination_of_gapCertificate
    (fun k Z => typeDChartGap D (typeDTight k) Z) 0 G
    (fun k H => typeDGapLinear D (typeDTight k) H)
    (fun k H => typeDGapQuadratic D (typeDTight k) H)
    (fun k => typeDGapForm D (typeDTight k))
    (fun k => shadowDeterminant D (typeDTight k))
    (12 * α) 6 (∑ k, ∑ i, ∑ j, |G k i j|)
    (Finset.univ.inf' hne fun k => G k 0 0 + G k 1 1 + G k 2 2)
    (Finset.univ.inf' hne fun k => secondInvariantThree (G k)) (by positivity) (by norm_num)
    (fun k H => by rw [zero_add]; exact typeDChartGap_expand D _ H)
    (fun k Z => typeDChartGap_transpose D _ Z)
    (fun k H i j => by have := hLin k H i j; linarith)
    hQuad hΓ hdet (fun k => Finset.inf'_le _ (Finset.mem_univ k))
    ((Finset.lt_inf'_iff hne).mpr fun k _ => (hinv k).1)
    (fun k => Finset.inf'_le _ (Finset.mem_univ k))
    ((Finset.lt_inf'_iff hne).mpr fun k _ => (hinv k).2)
    (fun k H => rfl)
    (fun k => shadowDeterminant_pos_of_dominates D (typeDTight_card k)
      ((typeD_dominates_iff D hA hB htie (typeDTight_card k)).mpr (typeDTight_mem_typeDFamily k)))
    (fun H => typeD_chart_stress D hA hB htie H)
    (fun H hH => typeD_gapForm_eq_zero_imp D hA hB htie H hH)
  simpa only [zero_add] using hcert

/-! ## 20. The local theorem in design form -/

/-- The frame of the chart. Its rows are `a₀, a₁, a₄`. -/
def typeDFrame (D : WeightedDesign 6 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![D.atom 0, D.atom 1, D.atom 4]

/-- The linear map that sends the frame of `D'` to the frame of `D`. -/
noncomputable def typeDChartMap (D D' : WeightedDesign 6 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (typeDFrame D)ᵀ * ((typeDFrame D')ᵀ)⁻¹

/-- **THE CHART POINT OF A DESIGN IN THE CHART OF `D`.** It is the three light atoms of `D'`,
moved by the frame map, minus the three light atoms of `D`. -/
noncomputable def typeDChartOfDesign (D D' : WeightedDesign 6 3) : Fin 3 → Fin 3 → ℝ :=
  ![typeDChartMap D D' *ᵥ D'.atom 3 - D.atom 3, typeDChartMap D D' *ᵥ D'.atom 2 - D.atom 2,
    typeDChartMap D D' *ᵥ D'.atom 5 - D.atom 5]

/-- The frame map sends each frame row of `D'` to the frame row of `D`. -/
theorem typeDChartMap_mulVec_frame (D D' : WeightedDesign 6 3) (hD' : (typeDFrame D').det ≠ 0)
    (a : Fin 3) : typeDChartMap D D' *ᵥ typeDFrame D' a = typeDFrame D a := by
  have hdetT : IsUnit (typeDFrame D')ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hD'
  rw [← transpose_mulVec_axisVecThree (typeDFrame D') a, typeDChartMap, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT, Matrix.mul_one,
    transpose_mulVec_axisVecThree]

/-- The chart rows of the chart point of `D'` are the atoms of `D'` moved by the frame map. -/
theorem typeDChartRow_chartOfDesign (D D' : WeightedDesign 6 3)
    (hD' : (typeDFrame D').det ≠ 0) (c : Fin 6) :
    typeDChartRow D (typeDChartOfDesign D D') c = typeDChartMap D D' *ᵥ D'.atom c := by
  have f0 : typeDChartMap D D' *ᵥ D'.atom 0 = D.atom 0 := typeDChartMap_mulVec_frame D D' hD' 0
  have f1 : typeDChartMap D D' *ᵥ D'.atom 1 = D.atom 1 := typeDChartMap_mulVec_frame D D' hD' 1
  have f2 : typeDChartMap D D' *ᵥ D'.atom 4 = D.atom 4 := typeDChartMap_mulVec_frame D D' hD' 2
  fin_cases c
  · change D.atom 0 + 0 = typeDChartMap D D' *ᵥ D'.atom 0
    rw [add_zero, f0]
  · change D.atom 1 + 0 = typeDChartMap D D' *ᵥ D'.atom 1
    rw [add_zero, f1]
  · change D.atom 2 + (typeDChartMap D D' *ᵥ D'.atom 2 - D.atom 2) = typeDChartMap D D' *ᵥ D'.atom 2
    abel
  · change D.atom 3 + (typeDChartMap D D' *ᵥ D'.atom 3 - D.atom 3) = typeDChartMap D D' *ᵥ D'.atom 3
    abel
  · change D.atom 4 + 0 = typeDChartMap D D' *ᵥ D'.atom 4
    rw [add_zero, f2]
  · change D.atom 5 + (typeDChartMap D D' *ᵥ D'.atom 5 - D.atom 5) = typeDChartMap D D' *ᵥ D'.atom 5
    abel

/-- **THE CHART GAP OF A DESIGN WITH THE SAME WEIGHTS.** It is the gap of the design, conjugated
by the frame map. -/
theorem typeDChartGap_chartOfDesign (D D' : WeightedDesign 6 3)
    (hD' : (typeDFrame D').det ≠ 0) (hw : D'.weight = D.weight) (C : Finset (Fin 6)) :
    typeDChartGap D C (typeDChartOfDesign D D')
      = typeDChartMap D D' * (subsetSum D' C - 1) * (typeDChartMap D D')ᵀ := by
  have hconj : ∀ v : Fin 3 → ℝ, atomMatrix (typeDChartMap D D' *ᵥ v)
      = typeDChartMap D D' * atomMatrix v * (typeDChartMap D D')ᵀ := fun v => by
    have h := atomMatrix_transpose_mulVec (typeDChartMap D D')ᵀ v
    rwa [Matrix.transpose_transpose] at h
  have hcoeff : ∀ c, typeDGapCoeff D' C c = typeDGapCoeff D C c := fun c => by
    rw [typeDGapCoeff, typeDGapCoeff, hw]
  have hrow0 : ∀ c, typeDChartRow D' 0 c = D'.atom c := fun c => by
    rw [typeDChartRow, typeDLightInc_zero, Pi.zero_apply, add_zero]
  rw [← typeDChartGap_zero D' C]
  unfold typeDChartGap
  simp only [typeDChartRow_chartOfDesign D D' hD', hrow0, hconj, hcoeff, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The chart point of the tie itself is zero. -/
theorem typeDChartOfDesign_self (D : WeightedDesign 6 3) (hD : (typeDFrame D).det ≠ 0) :
    typeDChartOfDesign D D = 0 := by
  have hdetT : IsUnit (typeDFrame D)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hD
  have hone : typeDChartMap D D = 1 := by
    rw [typeDChartMap, Matrix.mul_nonsing_inv _ hdetT]
  funext j
  fin_cases j <;> simp [typeDChartOfDesign, hone]

/-- **THE FRAME OF A TYPE-D TIE IS A BASIS.** The frame triple `{a₀, a₁, a₄}` dominates. -/
theorem typeDFrame_det_ne_zero (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) : (typeDFrame D).det ≠ 0 := by
  have hdom : Dominates D {0, 1, 4} :=
    (typeD_dominates_iff D hA hB htie (by decide)).mpr (by decide)
  exact atomBracket_ne_zero_of_dominates D 0 1 4 hdom

/-- **LOCAL GTZ AT EACH TYPE-D TIE, AT ITS OWN WEIGHTS.** Each design in this theorem has the
weights of the type-D tie and an invertible frame. If the chart point of the design has a norm
less than `δ`, then a family triple dominates. Off the tie, this triple dominates strictly. The
family is the class-`55` family: the twelve incoherent triples of the word `620`. -/
theorem typeD_local_domination (D : WeightedDesign 6 3) (hA : D.atom 3 = D.atom 0)
    (hB : D.atom 2 = D.atom 1) (htie : IsTie D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D' : WeightedDesign 6 3, D'.weight = D.weight →
      (typeDFrame D').det ≠ 0 → ‖typeDChartOfDesign D D'‖ < δ →
        ∃ k : Fin 12, typeDTight k ∈ typeDFamily ∧ Dominates D' (typeDTight k)
          ∧ (typeDChartOfDesign D D' ≠ 0 → (subsetSum D' (typeDTight k) - 1).PosDef) := by
  obtain ⟨_c, _hc, δ, hδ, hlocal⟩ := typeD_chart_local_domination D hA hB htie
  refine ⟨δ, hδ, fun D' hw hD' hH => ?_⟩
  obtain ⟨k, _hgrow, hpsd, hpd⟩ := hlocal _ hH
  have hdetD := typeDFrame_det_ne_zero D hA hB htie
  have hunit : IsUnit (typeDChartMap D D')ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, typeDChartMap, Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_nonsing_inv, Matrix.det_transpose]
    rw [Ring.inverse_eq_inv]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hdetD (inv_ne_zero hD'))
  rw [typeDChartGap_chartOfDesign D D' hD' hw] at hpsd hpd
  have hpsdIff := Matrix.IsUnit.posSemidef_star_left_conjugate_iff
    (x := subsetSum D' (typeDTight k) - 1) hunit
  have hpdIff := Matrix.IsUnit.posDef_star_left_conjugate_iff
    (x := subsetSum D' (typeDTight k) - 1) hunit
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] at hpsdIff hpdIff
  exact ⟨k, typeDTight_mem_typeDFamily k, hpsdIff.mp hpsd, fun hne => hpdIff.mp (hpd hne)⟩

/-! ## 20. The canonical stress in the chart at every tie with coplanar loose triples -/

/-- **THE CANONICAL STRESS IN THE CHART, AT EACH TIE WITH COPLANAR LOOSE TRIPLES.** The squared
Plücker coordinates `d_C` are a stress of the first-order forms of the twenty chart gaps. The
chart keeps the frame atoms `a₀, a₁, a₄` and moves `a₃, a₂, a₅`. -/
theorem sum_shadowDeterminant_mul_typeDGapForm_eq_zero (D : WeightedDesign 6 3) (htie : IsTie D)
    (hcop : NonDominatingCoplanar D) (H : Fin 3 → Fin 3 → ℝ) :
    ∑ C ∈ uniformTriples, shadowDeterminant D C * typeDGapForm D C H = 0 := by
  classical
  set t := D.weight with htdef
  have ht : ∀ x, t x ≠ 0 := fun x => (D.weight_pos x).ne'
  set v : ℝ → Fin 6 → Fin 3 → ℝ := fun s c => D.atom c + s • typeDLightInc H c with hv
  set d : Finset (Fin 6) → ℝ → ℝ := fun T s => (∏ c ∈ T, t c) * rowPluecker (v s) T with hd
  set d' : Finset (Fin 6) → ℝ := fun T => if hT : T.card = 3 then (∏ c ∈ T, t c)
      * (2 * (rowRows D.atom (T.orderEmbOfFin hT)).det
        * detLinearThree (rowRows D.atom (T.orderEmbOfFin hT))
            (rowRows (typeDLightInc H) (T.orderEmbOfFin hT))) else 0 with hd'
  have hderiv : ∀ T ∈ uniformTriples, HasDerivAt (d T) (d' T) 0 := by
    intro T hT
    have hT3 := mem_uniformTriples.mp hT
    simp only [hd, hd', hT3, ↓reduceDIte]
    exact (typeD_hasDerivAt_rowPluecker_line_of_card D.atom (typeDLightInc H) hT3).const_mul _
  have hnonneg : ∀ T ∈ uniformTriples, ∀ s, 0 ≤ d T s := fun T _ s =>
    mul_nonneg (Finset.prod_nonneg fun c _ => (D.weight_pos c).le) (rowPluecker_nonneg _ _)
  have hv0 : v 0 = D.atom := by
    funext c
    simp only [hv, zero_smul, add_zero]
  have hvrow : ∀ s, v s = typeDChartRow D (s • H) := fun s => by
    rw [typeDChartRow_smul]
  have himage : ∀ C ∈ uniformTriples, ∀ s,
      ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d T s
        = (typeDChartGap D C (s • H)).det := by
    intro C hC s
    rw [det_typeDChartGap_eq_sum, ← hvrow s]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hsymm := normalizedWeightedKernel_symm t (mem_uniformTriples.mp hC)
      (mem_uniformTriples.mp hT)
    have hdiv := weightedJohnsonCoeff_div_prod t ht T C
    have hprod : (∏ c ∈ T, t c) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => ht c
    rw [hsymm, ← hdiv, ← htdef]
    simp only [hd]
    field_simp
  have hcase : ∀ C ∈ uniformTriples,
      (∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d T 0) = 0 ∨ d C 0 = 0 := by
    intro C hC
    by_cases hdom : Dominates D C
    · left
      rw [himage C hC 0, zero_smul, typeDChartGap_zero]
      exact det_subsetSum_sub_one_eq_zero_of_isTie_of_dominates D htie
        (mem_uniformTriples.mp hC) hdom
    · right
      simp only [hd, hv0]
      rw [typeD_prod_weight_mul_rowPluecker_atom D (mem_uniformTriples.mp hC)]
      exact hcop C (mem_uniformTriples.mp hC) hdom
  have hkey := sum_mul_kernel_deriv_eq_zero (normalizedWeightedKernel t)
    (fun C hC T hT => normalizedWeightedKernel_symm t (mem_uniformTriples.mp hC)
      (mem_uniformTriples.mp hT)) d d' hderiv hnonneg hcase
  have hform : ∀ C ∈ uniformTriples,
      ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d' T = typeDGapForm D C H := by
    intro C hC
    have hleft : HasDerivAt (fun s => ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d T s)
        (∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d' T) 0 :=
      HasDerivAt.fun_sum fun T hT => (hderiv T hT).const_mul _
    have hright : HasDerivAt (fun s : ℝ => (typeDChartGap D C (s • H)).det)
        (typeDGapForm D C H) 0 := by
      have hdet := hasDerivAt_det_fin_three (fun s : ℝ => typeDChartGap D C (s • H))
        (typeDGapLinear D C H) 0 fun i j => by
          have hentry : (fun s : ℝ => typeDChartGap D C (s • H) i j) = fun s : ℝ =>
              (subsetSum D C - 1) i j + (s * typeDGapLinear D C H i j
                + s ^ 2 * typeDGapQuadratic D C H i j) := by
            funext s
            rw [typeDChartGap_expand, typeDGapLinear_smul, typeDGapQuadratic_smul]
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hentry]
          have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (typeDGapLinear D C H i j)).add
            (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (typeDGapQuadratic D C H i j))
          exact (h1.const_add ((subsetSum D C - 1) i j)).congr_deriv (by simp)
      rw [zero_smul, typeDChartGap_zero] at hdet
      exact hdet
    have hfun : (fun s => ∑ T ∈ uniformTriples, normalizedWeightedKernel t C T * d T s)
        = fun s : ℝ => (typeDChartGap D C (s • H)).det := funext fun s => himage C hC s
    rw [hfun] at hleft
    exact hleft.unique hright
  rw [← hkey]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [hform C hC]
  simp only [hd, hv0]
  rw [typeD_prod_weight_mul_rowPluecker_atom D (mem_uniformTriples.mp hC)]


end Gtz
