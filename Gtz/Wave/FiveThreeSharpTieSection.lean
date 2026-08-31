/-
# An explicit sharp tie section for the five-three tangent face

The classified sharp dual of a primitive `(5,3)` tie has class pattern
`(1,2,2)` in rank two.  `splitClassDesign` already constructs such a rank-two
tie over every positive weight vector.  This module makes its projection
explicit, so the construction can serve as a local section rather than only
an existence theorem.
-/
import Gtz.Wave.FiveThreeCorrectedMergeTransversality
import Gtz.Ties.SplitClassTieFamily
import Gtz.Wave.TieConstraintIntersectionCorankOne

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset Filter Topology

/-- Matrix inversion preserves a sequential limit at every matrix with
nonzero determinant. -/
theorem Tendsto.matrix_inv_of_det_ne_zero
    {size : ℕ} {matrix : ℕ → Matrix (Fin size) (Fin size) ℝ}
    {limit : Matrix (Fin size) (Fin size) ℝ}
    (hmatrix : Tendsto matrix atTop (nhds limit))
    (hdet : limit.det ≠ 0) :
    Tendsto (fun n => (matrix n)⁻¹) atTop (nhds limit⁻¹) := by
  have hdetLimit : Tendsto (fun n => (matrix n).det)
      atTop (nhds limit.det) :=
    (continuous_id.matrix_det.tendsto limit).comp hmatrix
  have hinvDet := hdetLimit.inv₀ hdet
  apply tendsto_pi_nhds.mpr
  intro row
  apply tendsto_pi_nhds.mpr
  intro column
  have hadjugate : Tendsto (fun n => (matrix n).adjugate row column)
      atTop (nhds (limit.adjugate row column)) :=
    ((continuous_apply column).comp
      ((continuous_apply row).comp continuous_id.matrix_adjugate)
        |>.tendsto limit).comp hmatrix
  simpa only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv,
    smul_eq_mul] using hinvDet.mul hadjugate

/-- Class totals preserve coordinatewise sequential limits. -/
theorem Tendsto.classTotalWeight
    {m k : ℕ} (classOf : Fin m → Fin (k + 1))
    {weight : ℕ → Fin m → ℝ} {weightLimit : Fin m → ℝ}
    (hweight : Tendsto weight atTop (nhds weightLimit)) :
    Tendsto (fun n => classTotalWeight classOf (weight n))
      atTop (nhds (classTotalWeight classOf weightLimit)) := by
  apply tendsto_pi_nhds.mpr
  intro label
  exact tendsto_finset_sum
    (Finset.univ.filter fun atomIndex => classOf atomIndex = label)
    (fun atomIndex _ => hweight.apply_nhds atomIndex)

/-- The Householder defect is continuous in the weight vector. -/
theorem Tendsto.tieDefect
    {k : ℕ} {weight : ℕ → Fin (k + 1) → ℝ}
    {weightLimit : Fin (k + 1) → ℝ}
    (hweight : Tendsto weight atTop (nhds weightLimit))
    (label : Fin (k + 1)) :
    Tendsto (fun n => tieDefect (weight n) label)
      atTop (nhds (tieDefect weightLimit label)) := by
  change Tendsto (fun n => Real.sqrt ((1 - weight n label) / (k : ℝ)))
    atTop (nhds (Real.sqrt ((1 - weightLimit label) / (k : ℝ))))
  exact ((tendsto_const_nhds.sub
    (hweight.apply_nhds label)).div_const (k : ℝ)).sqrt

/-- **THREE-TWO TIES WITH THE SAME WEIGHTS HAVE THE SAME CHART UP TO ROW
SIGNS.**  Their complementary projections are rank-one squares.  Equal
weights fix the three squared kernel coordinates, leaving only independent
signs. -/
theorem exists_sign_signedRelabel_projection_eq_of_isTie_threeTwo
    (firstDesign secondDesign : WeightedDesign 3 2)
    (hfirstTie : IsTie firstDesign) (hsecondTie : IsTie secondDesign)
    (hweight : firstDesign.weight = secondDesign.weight) :
    ∃ sign : Fin 3 → ℝ, (∀ index, sign index ^ 2 = 1)
      ∧ signedRelabelMatrix (Equiv.refl (Fin 3)) sign
          (projectionOfDesign firstDesign)
        = projectionOfDesign secondDesign := by
  obtain ⟨firstCo, _hfirstUnit, hfirstEntry⟩ :=
    exists_coVector_corankOne firstDesign
  obtain ⟨secondCo, _hsecondUnit, hsecondEntry⟩ :=
    exists_coVector_corankOne secondDesign
  have hfirstSq (index : Fin 3) :
      firstCo index * firstCo index = (1 - firstDesign.weight index) / 2 := by
    have hentry := hfirstEntry index index
    have hleverage := leverage_of_isTie (by norm_num)
      firstDesign hfirstTie index
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hentry
    have hweightNe : firstDesign.weight index ≠ 0 :=
      (firstDesign.weight_pos index).ne'
    field_simp [hweightNe] at hentry ⊢
    norm_num at hentry ⊢
    nlinarith
  have hsecondSq (index : Fin 3) :
      secondCo index * secondCo index = (1 - secondDesign.weight index) / 2 := by
    have hentry := hsecondEntry index index
    have hleverage := leverage_of_isTie (by norm_num)
      secondDesign hsecondTie index
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hentry
    have hweightNe : secondDesign.weight index ≠ 0 :=
      (secondDesign.weight_pos index).ne'
    field_simp [hweightNe] at hentry ⊢
    norm_num at hentry ⊢
    nlinarith
  have hsq (index : Fin 3) :
      firstCo index * firstCo index = secondCo index * secondCo index := by
    rw [hfirstSq, hsecondSq, ← hweight]
  have hfirstNe (index : Fin 3) : firstCo index ≠ 0 := by
    have hlt := weight_lt_one firstDesign (by norm_num) index
    have hsquare := hfirstSq index
    intro hzero
    rw [hzero, zero_mul] at hsquare
    linarith
  let sign : Fin 3 → ℝ := fun index => secondCo index / firstCo index
  have hsignScale (index : Fin 3) :
      sign index * firstCo index = secondCo index := by
    dsimp only [sign]
    field_simp [hfirstNe index]
  have hsignSq (index : Fin 3) : sign index ^ 2 = 1 := by
    dsimp only [sign]
    rw [div_pow]
    apply (div_eq_one_iff_eq (pow_ne_zero 2 (hfirstNe index))).mpr
    simpa only [pow_two] using (hsq index).symm
  refine ⟨sign, hsignSq, ?_⟩
  ext row column
  have hfirstProjection : projectionOfDesign firstDesign row column
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) row column
        - firstCo row * firstCo column := by
    have hentry := hfirstEntry row column
    rw [complementProjection, Matrix.sub_apply] at hentry
    linarith
  have hsecondProjection : projectionOfDesign secondDesign row column
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) row column
        - secondCo row * secondCo column := by
    have hentry := hsecondEntry row column
    rw [complementProjection, Matrix.sub_apply] at hentry
    linarith
  rw [signedRelabelMatrix]
  change sign row * sign column * projectionOfDesign firstDesign row column
    = projectionOfDesign secondDesign row column
  rw [hfirstProjection, hsecondProjection]
  by_cases hrow : row = column
  · subst column
    rw [Matrix.one_apply_eq, ← hsignScale row]
    have hsquare := hsignSq row
    rw [pow_two] at hsquare
    nlinarith
  · rw [Matrix.one_apply_ne hrow]
    rw [← hsignScale row, ← hsignScale column]
    ring

/-- Inner products of the explicit corank-one atoms are the Householder tail
pairings divided by the two positive square-root weights. -/
theorem dotProduct_simplexTieAtom
    {k : ℕ} (weight : Fin (k + 1) → ℝ) (hk : 1 ≤ k)
    (hpos : ∀ c, 0 < weight c) (hsum : ∑ c, weight c = 1)
    (first second : Fin (k + 1)) :
    simplexTieAtom weight first ⬝ᵥ simplexTieAtom weight second
      = ((if first = second then (1 : ℝ) else 0)
          - tieDefect weight first * tieDefect weight second)
        / (Real.sqrt (weight first) * Real.sqrt (weight second)) := by
  have hlt : ∀ c, weight c < 1 := weight_lt_one_of_simplex hk hpos hsum
  have hpair := tieHouseholder_tail_pairing hk hlt hsum first second
  have hsqrtFirst : Real.sqrt (weight first) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos first)).ne'
  have hsqrtSecond : Real.sqrt (weight second) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos second)).ne'
  simp only [simplexTieAtom, dotProduct]
  calc
    ∑ i : Fin k,
        tieHouseholder weight first i.succ / Real.sqrt (weight first)
          * (tieHouseholder weight second i.succ / Real.sqrt (weight second))
        = (∑ i : Fin k, tieHouseholder weight first i.succ
            * tieHouseholder weight second i.succ)
            / (Real.sqrt (weight first) * Real.sqrt (weight second)) := by
              conv_rhs => rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro i _
              field_simp [hsqrtFirst, hsqrtSecond]
    _ = ((if first = second then (1 : ℝ) else 0)
          - tieDefect weight first * tieDefect weight second)
        / (Real.sqrt (weight first) * Real.sqrt (weight second)) := by
          rw [hpair]

/-- **EXPLICIT PROJECTION OF EVERY SPLIT-CLASS TIE.**  The entry is a
positive row rescaling of the corank-one Householder projection at the class
totals. -/
theorem projectionOfDesign_splitClassDesign_apply
    {m k : ℕ} (classOf : Fin m → Fin (k + 1))
    (weight : Fin m → ℝ) (hk : 1 ≤ k)
    (hsurjective : Function.Surjective classOf)
    (hpos : ∀ c, 0 < weight c) (hsum : ∑ c, weight c = 1)
    (first second : Fin m) :
    projectionOfDesign
        (splitClassDesign classOf weight hk hsurjective hpos hsum)
        first second
      = Real.sqrt (weight first) * Real.sqrt (weight second)
          * (((if classOf first = classOf second then (1 : ℝ) else 0)
              - tieDefect (classTotalWeight classOf weight) (classOf first)
                * tieDefect (classTotalWeight classOf weight) (classOf second))
            / (Real.sqrt (classTotalWeight classOf weight (classOf first))
              * Real.sqrt (classTotalWeight classOf weight (classOf second)))) := by
  rw [projectionOfDesign_apply, splitClassDesign_weight]
  change Real.sqrt (weight first) * Real.sqrt (weight second)
      * (simplexTieAtom (classTotalWeight classOf weight) (classOf first)
          ⬝ᵥ simplexTieAtom (classTotalWeight classOf weight) (classOf second))
    = _
  rw [dotProduct_simplexTieAtom (classTotalWeight classOf weight) hk
    (classTotalWeight_pos hsurjective hpos) (classTotalWeight_sum hsum)]

/-- Canonical `(1,2,2)` class labels for the sharp rank-two side of a
primitive `(5,3)` tie. -/
def fiveThreeSharpClass : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

theorem fiveThreeSharpClass_surjective :
    Function.Surjective fiveThreeSharpClass := by decide

/-- The three class totals in canonical order. -/
theorem classTotalWeight_fiveThreeSharpClass
    (weight : Fin 5 → ℝ) :
    classTotalWeight fiveThreeSharpClass weight
      = ![weight 0, weight 1 + weight 2, weight 3 + weight 4] := by
  funext label
  fin_cases label <;>
    simp only [classTotalWeight, Finset.sum_filter] <;>
    rw [Fin.sum_univ_five] <;>
    simp [fiveThreeSharpClass, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

/-- The explicit rank-two sharp-tie section over the open five-weight
simplex. -/
noncomputable def fiveThreeSharpTieSection
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) : WeightedDesign 5 2 :=
  splitClassDesign fiveThreeSharpClass weight (by norm_num)
    fiveThreeSharpClass_surjective hpos hsum

@[simp] theorem fiveThreeSharpTieSection_weight
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) :
    (fiveThreeSharpTieSection weight hpos hsum).weight = weight := rfl

/-- Every point of the sharp section is an exact rank-two tie. -/
theorem fiveThreeSharpTieSection_isTie
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) :
    IsTie (fiveThreeSharpTieSection weight hpos hsum) :=
  splitClassDesign_isTie fiveThreeSharpClass weight (by norm_num)
    fiveThreeSharpClass_surjective hpos hsum

/-- Specialized explicit projection formula for the canonical sharp section. -/
theorem projectionOfDesign_fiveThreeSharpTieSection_apply
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) (first second : Fin 5) :
    projectionOfDesign (fiveThreeSharpTieSection weight hpos hsum) first second
      = Real.sqrt (weight first) * Real.sqrt (weight second)
          * (((if fiveThreeSharpClass first = fiveThreeSharpClass second
                then (1 : ℝ) else 0)
              - tieDefect (classTotalWeight fiveThreeSharpClass weight)
                  (fiveThreeSharpClass first)
                * tieDefect (classTotalWeight fiveThreeSharpClass weight)
                  (fiveThreeSharpClass second))
            / (Real.sqrt (classTotalWeight fiveThreeSharpClass weight
                  (fiveThreeSharpClass first))
              * Real.sqrt (classTotalWeight fiveThreeSharpClass weight
                  (fiveThreeSharpClass second)))) := by
  exact projectionOfDesign_splitClassDesign_apply
    fiveThreeSharpClass weight (by norm_num)
      fiveThreeSharpClass_surjective hpos hsum first second

/-- The explicit rank-two section is continuous in its five weights. -/
theorem tendsto_projectionOfDesign_fiveThreeSharpTieSection
    {weight : ℕ → Fin 5 → ℝ} {weightLimit : Fin 5 → ℝ}
    (hweight : Tendsto weight atTop (nhds weightLimit))
    (hpos : ∀ n c, 0 < weight n c) (hsum : ∀ n, ∑ c, weight n c = 1)
    (hposLimit : ∀ c, 0 < weightLimit c)
    (hsumLimit : ∑ c, weightLimit c = 1) :
    Tendsto
      (fun n => projectionOfDesign
        (fiveThreeSharpTieSection (weight n) (hpos n) (hsum n)))
      atTop
      (nhds (projectionOfDesign
        (fiveThreeSharpTieSection weightLimit hposLimit hsumLimit))) := by
  have htotals := Gtz.Tendsto.classTotalWeight fiveThreeSharpClass hweight
  apply tendsto_pi_nhds.mpr
  intro first
  apply tendsto_pi_nhds.mpr
  intro second
  have hrootFirst := (hweight.apply_nhds first).sqrt
  have hrootSecond := (hweight.apply_nhds second).sqrt
  have hdefectFirst := Gtz.Tendsto.tieDefect htotals
    (fiveThreeSharpClass first)
  have hdefectSecond := Gtz.Tendsto.tieDefect htotals
    (fiveThreeSharpClass second)
  have hnumerator : Tendsto
      (fun n => (if fiveThreeSharpClass first = fiveThreeSharpClass second
          then (1 : ℝ) else 0)
        - tieDefect (classTotalWeight fiveThreeSharpClass (weight n))
            (fiveThreeSharpClass first)
          * tieDefect (classTotalWeight fiveThreeSharpClass (weight n))
            (fiveThreeSharpClass second))
      atTop
      (nhds ((if fiveThreeSharpClass first = fiveThreeSharpClass second
          then (1 : ℝ) else 0)
        - tieDefect (classTotalWeight fiveThreeSharpClass weightLimit)
            (fiveThreeSharpClass first)
          * tieDefect (classTotalWeight fiveThreeSharpClass weightLimit)
            (fiveThreeSharpClass second))) :=
    tendsto_const_nhds.sub (hdefectFirst.mul hdefectSecond)
  have htotalFirst := htotals.apply_nhds (fiveThreeSharpClass first)
  have htotalSecond := htotals.apply_nhds (fiveThreeSharpClass second)
  have hdenominator := htotalFirst.sqrt.mul htotalSecond.sqrt
  have hdenominatorNe :
      Real.sqrt (classTotalWeight fiveThreeSharpClass weightLimit
          (fiveThreeSharpClass first))
        * Real.sqrt (classTotalWeight fiveThreeSharpClass weightLimit
          (fiveThreeSharpClass second)) ≠ 0 := by
    have hfirstPos := classTotalWeight_pos
      fiveThreeSharpClass_surjective hposLimit (fiveThreeSharpClass first)
    have hsecondPos := classTotalWeight_pos
      fiveThreeSharpClass_surjective hposLimit (fiveThreeSharpClass second)
    positivity
  have hquotient := hnumerator.div hdenominator hdenominatorNe
  have hentry := (hrootFirst.mul hrootSecond).mul hquotient
  simpa only [Function.comp_def, Pi.div_apply,
    projectionOfDesign_fiveThreeSharpTieSection_apply] using hentry

/-- A named rank-three Naimark dual of the explicit rank-two section. -/
noncomputable def fiveThreeSharpTieSectionDual
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) :
    NaimarkDual (fiveThreeSharpTieSection weight hpos hsum) 3 :=
  Classical.choice (exists_naimarkDual
    (fiveThreeSharpTieSection weight hpos hsum) (by norm_num))

/-- A named sharpening frame for the rank-three side. -/
noncomputable def fiveThreeSharpTieSectionFrame
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) :
    SharpFrame (fiveThreeSharpTieSectionDual weight hpos hsum) :=
  Classical.choice (exists_sharpFrame
    (fiveThreeSharpTieSectionDual weight hpos hsum) (by norm_num))

/-- **THE GENUINE `(5,3)` TIE SECTION OVER THE OPEN WEIGHT SIMPLEX.** -/
noncomputable def fiveThreePrimalTieSection
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) : WeightedDesign 5 3 :=
  naimarkSharpDesign (fiveThreeSharpTieSectionFrame weight hpos hsum)
    (by norm_num)

@[simp] theorem fiveThreePrimalTieSection_weight
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) :
    (fiveThreePrimalTieSection weight hpos hsum).weight = weight := by
  rfl

/-- Every member of the rank-three section is an exact tie. -/
theorem fiveThreePrimalTieSection_isTie
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) :
    IsTie (fiveThreePrimalTieSection weight hpos hsum) := by
  exact isTie_naimarkSharpDesign_of_isTie
    (fiveThreeSharpTieSectionFrame weight hpos hsum) (by norm_num)
      (fiveThreeSharpTieSection_isTie weight hpos hsum)

/-- The section's chart is the sharp hat of its explicit rank-two member. -/
theorem projectionOfDesign_fiveThreePrimalTieSection
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) :
    projectionOfDesign (fiveThreePrimalTieSection weight hpos hsum)
      = sharpHat (fiveThreeSharpTieSection weight hpos hsum)
          (fiveThreeSharpTieSectionDual weight hpos hsum) := by
  exact projectionOfDesign_naimarkSharpDesign
    (fiveThreeSharpTieSectionFrame weight hpos hsum) (by norm_num)

/-- **THE PRIMAL SECTION CHART IS CHOICE-FREE.**  Although its physical sharp
frame was selected noncomputably, its projection is the explicit complement
of `totalGapHat` of the rank-two split-class section. -/
theorem projectionOfDesign_fiveThreePrimalTieSection_eq
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) :
    projectionOfDesign (fiveThreePrimalTieSection weight hpos hsum)
      = 1 - totalGapHat (fiveThreeSharpTieSection weight hpos hsum) := by
  rw [projectionOfDesign_fiveThreePrimalTieSection,
    sharpHat_eq_one_sub_totalGapHat (m := 5) (by norm_num)]

/-- Equivalent rational chart formula: diagonal weight plus the conjugated
inverse of the explicit rank-two section's chart gap. -/
theorem projectionOfDesign_fiveThreePrimalTieSection_eq_negConjInv
    (weight : Fin 5 → ℝ) (hpos : ∀ c, 0 < weight c)
    (hsum : ∑ c, weight c = 1) :
    projectionOfDesign (fiveThreePrimalTieSection weight hpos hsum)
      = negConjInv
          (pairRootDiagonal (fiveThreeSharpTieSection weight hpos hsum))
          (chartGapOfDesign (fiveThreeSharpTieSection weight hpos hsum))
        + Matrix.diagonal weight := by
  let sharp := fiveThreeSharpTieSection weight hpos hsum
  let primal := fiveThreePrimalTieSection weight hpos hsum
  have hgap := chartGapOfDesign_sharpDual_eq_sharpDesign
    (fiveThreeSharpTieSectionFrame weight hpos hsum) (by norm_num)
  have hrecover := chartGapOfDesign_add_weightDiagonal primal
  dsimp only [primal, fiveThreePrimalTieSection] at hrecover
  rw [← hgap] at hrecover
  convert hrecover.symm using 1 <;> rfl

/-- **THE GENUINE `(5,3)` TIE SECTION IS CONTINUOUS IN PROJECTION CHART.**
The physical sharp frames may be chosen noncanonically, but their projections
follow the choice-free conjugated-inverse formula and hence converge. -/
theorem tendsto_projectionOfDesign_fiveThreePrimalTieSection
    {weight : ℕ → Fin 5 → ℝ} {weightLimit : Fin 5 → ℝ}
    (hweight : Tendsto weight atTop (nhds weightLimit))
    (hpos : ∀ n c, 0 < weight n c) (hsum : ∀ n, ∑ c, weight n c = 1)
    (hposLimit : ∀ c, 0 < weightLimit c)
    (hsumLimit : ∑ c, weightLimit c = 1) :
    Tendsto
      (fun n => projectionOfDesign
        (fiveThreePrimalTieSection (weight n) (hpos n) (hsum n)))
      atTop
      (nhds (projectionOfDesign
        (fiveThreePrimalTieSection weightLimit hposLimit hsumLimit))) := by
  let sharp : ℕ → WeightedDesign 5 2 := fun n =>
    fiveThreeSharpTieSection (weight n) (hpos n) (hsum n)
  let sharpLimit : WeightedDesign 5 2 :=
    fiveThreeSharpTieSection weightLimit hposLimit hsumLimit
  have hprojection : Tendsto (fun n => projectionOfDesign (sharp n))
      atTop (nhds (projectionOfDesign sharpLimit)) := by
    simpa only [sharp, sharpLimit] using
      tendsto_projectionOfDesign_fiveThreeSharpTieSection
        hweight hpos hsum hposLimit hsumLimit
  have hdiagonal : Tendsto (fun n => Matrix.diagonal (weight n))
      atTop (nhds (Matrix.diagonal weightLimit)) := by
    apply tendsto_pi_nhds.mpr
    intro row
    apply tendsto_pi_nhds.mpr
    intro column
    by_cases hrow : row = column
    · subst column
      simpa only [Matrix.diagonal_apply_eq] using hweight.apply_nhds row
    · simp only [Matrix.diagonal_apply_ne _ hrow]
      exact tendsto_const_nhds
  have hgap : Tendsto (fun n => chartGapOfDesign (sharp n))
      atTop (nhds (chartGapOfDesign sharpLimit)) := by
    simpa only [chartGapOfDesign, sharp, sharpLimit,
      fiveThreeSharpTieSection_weight] using hprojection.sub hdiagonal
  have hgapDet : (chartGapOfDesign sharpLimit).det ≠ 0 :=
    (isUnit_det_chartGapOfDesign sharpLimit (by norm_num)).ne_zero
  have hgapInv := Gtz.Tendsto.matrix_inv_of_det_ne_zero hgap hgapDet
  have hroot : Tendsto (fun n => pairRootDiagonal (sharp n))
      atTop (nhds (pairRootDiagonal sharpLimit)) := by
    apply tendsto_pi_nhds.mpr
    intro row
    apply tendsto_pi_nhds.mpr
    intro column
    by_cases hrow : row = column
    · subst column
      have hone : Tendsto (fun _ : ℕ => (1 : ℝ))
          atTop (nhds (1 : ℝ)) := tendsto_const_nhds
      have hentry := (hweight.apply_nhds row).mul
        (hone.sub (hweight.apply_nhds row))
      simpa only [pairRootDiagonal, Matrix.diagonal_apply_eq, sharp, sharpLimit,
        fiveThreeSharpTieSection_weight] using hentry.sqrt
    · simp only [pairRootDiagonal, Matrix.diagonal_apply_ne _ hrow]
      exact tendsto_const_nhds
  have hconjugate := ((hroot.mul hgapInv).mul hroot).neg
  have htotal := hconjugate.add hdiagonal
  simpa only [projectionOfDesign_fiveThreePrimalTieSection_eq_negConjInv,
    negConjInv, sharp, sharpLimit, fiveThreeSharpTieSection_weight] using htotal

end Gtz
