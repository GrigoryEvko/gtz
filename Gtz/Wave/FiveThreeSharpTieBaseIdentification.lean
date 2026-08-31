/-
# Identifying a classified five-three tie with the explicit tie section

Compress the `(1,2,2)` classes of the actual sharp rank-two tie to three
representatives.  The compressed design is a `(3,2)` tie.  The same-weight
corank-one uniqueness theorem then aligns it, up to three row signs, with the
explicit simplex section.  The remaining two signs are the square-one member
signs inside the two doubleton classes.
-/
import Gtz.Wave.FiveThreeSharpTieSection
import Gtz.Wave.SelectionClassMemberSigns
import Gtz.Wave.ComplementBlockBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6400000

namespace Gtz

open Matrix Finset

/-! ## Signed relabeling as a matrix-algebra equivalence -/

theorem signedRelabelMatrix_one
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1) :
    signedRelabelMatrix relabel sign (1 : Matrix (Fin size) (Fin size) ℝ) = 1 := by
  ext row column
  rw [signedRelabelMatrix]
  by_cases hrow : row = column
  · subst column
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    have hsquare := hsign row
    rw [pow_two] at hsquare
    rw [hsquare, one_mul]
  · rw [Matrix.one_apply_ne hrow,
      Matrix.one_apply_ne (relabel.injective.ne hrow), mul_zero]

theorem signedRelabelMatrix_add
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (left right : Matrix (Fin size) (Fin size) ℝ) :
    signedRelabelMatrix relabel sign (left + right)
      = signedRelabelMatrix relabel sign left
        + signedRelabelMatrix relabel sign right := by
  ext row column
  simp only [signedRelabelMatrix, Matrix.add_apply]
  ring

theorem signedRelabelMatrix_sub
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (left right : Matrix (Fin size) (Fin size) ℝ) :
    signedRelabelMatrix relabel sign (left - right)
      = signedRelabelMatrix relabel sign left
        - signedRelabelMatrix relabel sign right := by
  ext row column
  simp only [signedRelabelMatrix, Matrix.sub_apply]
  ring

theorem signedRelabelMatrix_neg
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (matrix : Matrix (Fin size) (Fin size) ℝ) :
    signedRelabelMatrix relabel sign (-matrix)
      = -signedRelabelMatrix relabel sign matrix := by
  ext row column
  simp only [signedRelabelMatrix, Matrix.neg_apply]
  ring

theorem signedRelabelMatrix_diagonal
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1) (diagonal : Fin size → ℝ) :
    signedRelabelMatrix relabel sign (Matrix.diagonal diagonal)
      = Matrix.diagonal (diagonal ∘ relabel) := by
  ext row column
  rw [signedRelabelMatrix]
  by_cases hrow : row = column
  · subst column
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      Function.comp_apply]
    have hsquare := hsign row
    rw [pow_two] at hsquare
    rw [hsquare, one_mul]
  · rw [Matrix.diagonal_apply_ne _ hrow,
      Matrix.diagonal_apply_ne _ (relabel.injective.ne hrow), mul_zero]

theorem signedRelabelMatrix_inv
    {size : ℕ} (relabel : Equiv.Perm (Fin size)) (sign : Fin size → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1)
    (matrix : Matrix (Fin size) (Fin size) ℝ) (hunit : IsUnit matrix.det) :
    signedRelabelMatrix relabel sign matrix⁻¹
      = (signedRelabelMatrix relabel sign matrix)⁻¹ := by
  have hproduct : signedRelabelMatrix relabel sign matrix
      * signedRelabelMatrix relabel sign matrix⁻¹ = 1 := by
    rw [← signedRelabelMatrix_mul relabel sign hsign,
      Matrix.mul_nonsing_inv matrix hunit,
      signedRelabelMatrix_one relabel sign hsign]
  exact (Matrix.inv_eq_right_inv hproduct).symm

/-- Recover the original design chart by applying the rational sharp
involution to any named sharp design. -/
theorem projectionOfDesign_eq_negConjInv_naimarkSharpDesign
    {m k r : ℕ} (design : WeightedDesign m k)
    {dual : NaimarkDual design r} (frame : SharpFrame dual) (hm : 2 ≤ m) :
    projectionOfDesign design
      = negConjInv
          (pairRootDiagonal (naimarkSharpDesign frame hm))
          (chartGapOfDesign (naimarkSharpDesign frame hm))
        + Matrix.diagonal design.weight := by
  let sharp := naimarkSharpDesign frame hm
  have hsharpGap := chartGapOfDesign_naimarkSharpDesign frame hm
  have hinvolutive := chartGapOfDesign_sharpDual_involutive design hm
  have hgap : negConjInv (pairRootDiagonal sharp)
      (chartGapOfDesign sharp) = chartGapOfDesign design := by
    dsimp only [sharp]
    rw [hsharpGap]
    simpa only [pairRootDiagonal, naimarkSharpDesign_weight]
      using hinvolutive
  have hrecover := chartGapOfDesign_add_weightDiagonal design
  rw [← hgap] at hrecover
  exact hrecover.symm

/-- Relabeling followed by atom signs realizes `signedRelabelMatrix` at the
design level. -/
theorem projectionOfDesign_signFlip_relabelDesign
    {m k : ℕ} (design : WeightedDesign m k)
    (relabel : Equiv.Perm (Fin m)) (sign : Fin m → ℝ)
    (hsign : ∀ label, sign label ^ 2 = 1) :
    projectionOfDesign
        (signFlipDesign (relabelDesign design relabel) sign hsign)
      = signedRelabelMatrix relabel sign (projectionOfDesign design) := by
  ext row column
  rw [projectionOfDesign_apply, signedRelabelMatrix,
    projectionOfDesign_apply]
  change Real.sqrt (design.weight (relabel row))
      * Real.sqrt (design.weight (relabel column))
      * ((sign row • design.atom (relabel row)) ⬝ᵥ
        (sign column • design.atom (relabel column)))
    = sign row * sign column
      * (Real.sqrt (design.weight (relabel row))
        * Real.sqrt (design.weight (relabel column))
        * (design.atom (relabel row) ⬝ᵥ design.atom (relabel column)))
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- Representative canonical slots `0,1,3` of the three sharp classes. -/
def fiveThreeCompressedRep : Fin 3 → Fin 5 := ![0, 1, 3]

def fiveThreeCompressedRepEmbedding : Fin 3 ↪ Fin 5 where
  toFun := fiveThreeCompressedRep
  inj' := by decide

/-- Canonical class totals of the actual sharp dual. -/
noncomputable def FiveThreeOrientedCheckerboardData.compressedSharpWeight
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 3 → ℝ :=
  ![design.weight (data.relabel 0),
    design.weight (data.relabel 1) + design.weight (data.relabel 2),
    design.weight (data.relabel 3) + design.weight (data.relabel 4)]

/-- One representative atom from each actual sharp class. -/
noncomputable def FiveThreeOrientedCheckerboardData.compressedSharpAtom
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 3 → Fin 2 → ℝ :=
  let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
  ![sharp.atom (data.relabel 0), sharp.atom (data.relabel 1),
    sharp.atom (data.relabel 3)]

/-- **THE THREE CLASS REPRESENTATIVES FORM A WEIGHTED `(3,2)` DESIGN.** -/
noncomputable def FiveThreeOrientedCheckerboardData.compressedSharpDesign
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : WeightedDesign 3 2 where
  atom := data.compressedSharpAtom
  weight := data.compressedSharpWeight
  weight_pos := by
    intro label
    fin_cases label
    · exact design.weight_pos (data.relabel 0)
    · exact add_pos (design.weight_pos (data.relabel 1))
        (design.weight_pos (data.relabel 2))
    · exact add_pos (design.weight_pos (data.relabel 3))
        (design.weight_pos (data.relabel 4))
  weight_sum_one := by
    have hsum := design.weight_sum_one
    rw [← Equiv.sum_comp data.relabel] at hsum
    simp [compressedSharpWeight, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four]
    rw [Fin.sum_univ_five] at hsum
    linarith
  isParseval := by
    let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
    have htieSharp : IsTie sharp :=
      isTie_naimarkSharpDesign_of_isTie data.frame (by norm_num) data.isTie
    have hbetaMem : data.relabel 2 ∈ tieClass sharp (data.relabel 1) := by
      rw [data.betaClass]
      simp
    have hgammaMem : data.relabel 4 ∈ tieClass sharp (data.relabel 3) := by
      rw [data.gammaClass]
      simp
    have hbetaMatrix := atomMatrix_eq_of_mem_tieClass sharp htieSharp hbetaMem
    have hgammaMatrix := atomMatrix_eq_of_mem_tieClass sharp htieSharp hgammaMem
    have hparseval := sharp.isParseval
    rw [← Equiv.sum_comp data.relabel] at hparseval
    dsimp only [sharp] at hparseval hbetaMatrix hgammaMatrix
    simp only [naimarkSharpDesign_weight, naimarkSharpDesign_atom] at hparseval
    simp only [naimarkSharpDesign_atom] at hbetaMatrix hgammaMatrix
    rw [Fin.sum_univ_five] at hparseval
    rw [hbetaMatrix, hgammaMatrix] at hparseval
    simp [compressedSharpWeight, compressedSharpAtom,
      Fin.sum_univ_three, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four]
    rw [add_smul, add_smul]
    simpa only [add_assoc] using hparseval

@[simp] theorem FiveThreeOrientedCheckerboardData.compressedSharpDesign_weight
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.compressedSharpDesign.weight = data.compressedSharpWeight := rfl

@[simp] theorem FiveThreeOrientedCheckerboardData.compressedSharpDesign_atom
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    data.compressedSharpDesign.atom = data.compressedSharpAtom := rfl

/-- Subset sums of the compressed design are the corresponding actual sharp
subset sums. -/
theorem FiveThreeOrientedCheckerboardData.subsetSum_compressedSharpDesign
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design)
    (selected : Finset (Fin 3)) :
    subsetSum data.compressedSharpDesign selected
      = subsetSum (naimarkSharpDesign data.frame (by norm_num))
          (selected.map
            (fiveThreeCompressedRepEmbedding.trans data.relabel.toEmbedding)) := by
  rw [subsetSum, subsetSum, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro label _
  fin_cases label <;>
    simp [compressedSharpDesign, compressedSharpAtom,
      fiveThreeCompressedRepEmbedding, fiveThreeCompressedRep,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- **THE CLASS-COMPRESSED ACTUAL SHARP DESIGN IS A `(3,2)` TIE.** -/
theorem FiveThreeOrientedCheckerboardData.compressedSharpDesign_isTie
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    IsTie data.compressedSharpDesign := by
  let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie data.frame (by norm_num) data.isTie
  have hheavy := heavy_of_isTie sharp htieSharp
  have hnostrict := noStrictPair_of_isTie sharp htieSharp
  have hnotMem : data.relabel 1 ∉ tieClass sharp (data.relabel 0) := by
    rw [data.alphaClass]
    simp
  have hwedge : planeWedge (sharp.atom (data.relabel 0))
      (sharp.atom (data.relabel 1)) ≠ 0 := by
    intro hzero
    exact hnotMem ((mem_tieClass_iff_planeWedge_eq_zero
      sharp hheavy hnostrict (data.relabel 0) (data.relabel 1)).mpr hzero)
  have hdomSharp : Dominates sharp {data.relabel 0, data.relabel 1} :=
    dominates_of_planeWedge_ne_zero sharp hheavy hnostrict
      (data.relabel.injective.ne (by decide)) hwedge
  refine ⟨⟨{0, 1}, by decide, ?_⟩, ?_⟩
  · rw [Dominates, data.subsetSum_compressedSharpDesign]
    have himage : ({0, 1} : Finset (Fin 3)).map
        (fiveThreeCompressedRepEmbedding.trans data.relabel.toEmbedding)
        = {data.relabel 0, data.relabel 1} := by
      ext label
      simp [fiveThreeCompressedRepEmbedding, fiveThreeCompressedRep]
    rw [himage]
    exact hdomSharp
  · intro selected hcard hpos
    have himageCard : (selected.map
        (fiveThreeCompressedRepEmbedding.trans data.relabel.toEmbedding)).card = 2 := by
      rw [Finset.card_map, hcard]
    have hrefuse := htieSharp.2
      (selected.map
        (fiveThreeCompressedRepEmbedding.trans data.relabel.toEmbedding))
      himageCard
    rw [data.subsetSum_compressedSharpDesign] at hpos
    exact hrefuse hpos

/-- The actual sharp weights in canonical slot order. -/
noncomputable def FiveThreeOrientedCheckerboardData.canonicalSharpWeight
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) : Fin 5 → ℝ :=
  fun slot => design.weight (data.relabel slot)

theorem FiveThreeOrientedCheckerboardData.canonicalSharpWeight_pos
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) (slot : Fin 5) :
    0 < data.canonicalSharpWeight slot := design.weight_pos _

theorem FiveThreeOrientedCheckerboardData.canonicalSharpWeight_sum
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    ∑ slot, data.canonicalSharpWeight slot = 1 := by
  change ∑ slot, design.weight (data.relabel slot) = 1
  have hsum := design.weight_sum_one
  rw [← Equiv.sum_comp data.relabel] at hsum
  exact hsum

/-- Its three class totals are the compressed sharp weights. -/
theorem FiveThreeOrientedCheckerboardData.classTotalWeight_canonicalSharpWeight
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    classTotalWeight fiveThreeSharpClass data.canonicalSharpWeight
      = data.compressedSharpWeight := by
  rw [classTotalWeight_fiveThreeSharpClass]
  rfl

/-- The compressed actual sharp tie and the explicit simplex tie have the
same projection up to three class signs. -/
theorem FiveThreeOrientedCheckerboardData.exists_compressedSharpClassSign
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    ∃ classSign : Fin 3 → ℝ, (∀ index, classSign index ^ 2 = 1)
      ∧ signedRelabelMatrix (Equiv.refl (Fin 3)) classSign
          (projectionOfDesign data.compressedSharpDesign)
        = projectionOfDesign
          (simplexTieDesign data.compressedSharpWeight (by norm_num)
            data.compressedSharpDesign.weight_pos
            data.compressedSharpDesign.weight_sum_one) := by
  exact exists_sign_signedRelabel_projection_eq_of_isTie_threeTwo
    data.compressedSharpDesign
      (simplexTieDesign data.compressedSharpWeight (by norm_num)
        data.compressedSharpDesign.weight_pos
        data.compressedSharpDesign.weight_sum_one)
    data.compressedSharpDesign_isTie
    (simplexTieDesign_isTie data.compressedSharpWeight (by norm_num)
      data.compressedSharpDesign.weight_pos
      data.compressedSharpDesign.weight_sum_one)
    rfl

/-- **THE ACTUAL SHARP PROJECTION IS THE EXPLICIT SECTION PROJECTION, UP TO
FIXED RELABELING AND ROW SIGNS.** -/
theorem FiveThreeOrientedCheckerboardData.exists_sharpSectionSign
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    ∃ sign : Fin 5 → ℝ, (∀ slot, sign slot ^ 2 = 1)
      ∧ signedRelabelMatrix data.relabel sign
          (projectionOfDesign
            (naimarkSharpDesign data.frame (by norm_num)))
        = projectionOfDesign
          (fiveThreeSharpTieSection data.canonicalSharpWeight
            data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum) := by
  let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
  let simplex := simplexTieDesign data.compressedSharpWeight (by norm_num)
    data.compressedSharpDesign.weight_pos
    data.compressedSharpDesign.weight_sum_one
  obtain ⟨classSign, hclassSignSq, hclassProjection⟩ :=
    data.exists_compressedSharpClassSign
  have hclassGram (first second : Fin 3) :
      classSign first * classSign second
          * (data.compressedSharpDesign.atom first ⬝ᵥ
            data.compressedSharpDesign.atom second)
        = simplex.atom first ⬝ᵥ simplex.atom second := by
    have hentry := congrFun (congrFun hclassProjection first) second
    rw [signedRelabelMatrix] at hentry
    change classSign first * classSign second
        * projectionOfDesign data.compressedSharpDesign first second
      = projectionOfDesign simplex first second at hentry
    rw [projectionOfDesign_apply, projectionOfDesign_apply] at hentry
    change classSign first * classSign second
        * (Real.sqrt (data.compressedSharpWeight first)
          * Real.sqrt (data.compressedSharpWeight second)
          * (data.compressedSharpDesign.atom first ⬝ᵥ
            data.compressedSharpDesign.atom second))
      = Real.sqrt (data.compressedSharpWeight first)
          * Real.sqrt (data.compressedSharpWeight second)
          * (simplex.atom first ⬝ᵥ simplex.atom second) at hentry
    let factor := Real.sqrt (data.compressedSharpWeight first)
      * Real.sqrt (data.compressedSharpWeight second)
    have hfactorPos : 0 < factor := mul_pos
      (Real.sqrt_pos.mpr (data.compressedSharpDesign.weight_pos first))
      (Real.sqrt_pos.mpr (data.compressedSharpDesign.weight_pos second))
    have hfactorNe : factor ≠ 0 := hfactorPos.ne'
    apply (mul_left_cancel₀ hfactorNe)
    dsimp only [factor]
    linear_combination hentry
  obtain ⟨betaSign, gammaSign, hbetaSignSq, hgammaSignSq,
      hbetaAtom, hgammaAtom⟩ :=
    exists_selectionPairClass_memberSigns sharp
      (isTie_naimarkSharpDesign_of_isTie data.frame (by norm_num) data.isTie)
      data.relabel data.betaClass data.gammaClass
  let memberSign : Fin 5 → ℝ := ![1, 1, betaSign, 1, gammaSign]
  have hmemberSignSq (slot : Fin 5) : memberSign slot ^ 2 = 1 := by
    fin_cases slot <;>
      simp [memberSign, hbetaSignSq, hgammaSignSq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
  have hactualAtom (slot : Fin 5) :
      sharp.atom (data.relabel slot)
        = memberSign slot •
          data.compressedSharpDesign.atom (fiveThreeSharpClass slot) := by
    fin_cases slot
    · simp [sharp, memberSign, compressedSharpDesign,
        compressedSharpAtom, fiveThreeSharpClass,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · simp [sharp, memberSign, compressedSharpDesign,
        compressedSharpAtom, fiveThreeSharpClass,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · simpa [sharp, memberSign, compressedSharpDesign,
        compressedSharpAtom, fiveThreeSharpClass,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        using hbetaAtom
    · simp [sharp, memberSign, compressedSharpDesign,
        compressedSharpAtom, fiveThreeSharpClass,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · simpa [sharp, memberSign, compressedSharpDesign,
        compressedSharpAtom, fiveThreeSharpClass,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        using hgammaAtom
  have hsectionAtom (slot : Fin 5) :
      (fiveThreeSharpTieSection data.canonicalSharpWeight
          data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum).atom slot
        = simplex.atom (fiveThreeSharpClass slot) := by
    change simplexTieAtom
        (classTotalWeight fiveThreeSharpClass data.canonicalSharpWeight)
          (fiveThreeSharpClass slot)
      = simplexTieAtom data.compressedSharpWeight (fiveThreeSharpClass slot)
    rw [data.classTotalWeight_canonicalSharpWeight]
  let sign : Fin 5 → ℝ := fun slot =>
    classSign (fiveThreeSharpClass slot) * memberSign slot
  have hsignSq (slot : Fin 5) : sign slot ^ 2 = 1 := by
    dsimp only [sign]
    rw [mul_pow, hclassSignSq, hmemberSignSq, one_mul]
  refine ⟨sign, hsignSq, ?_⟩
  ext first second
  rw [signedRelabelMatrix, projectionOfDesign_apply,
    projectionOfDesign_apply]
  simp only [sharp, naimarkSharpDesign_weight,
    fiveThreeSharpTieSection_weight, canonicalSharpWeight]
  rw [hactualAtom, hactualAtom, hsectionAtom, hsectionAtom]
  have hdot :
      (memberSign first •
          data.compressedSharpDesign.atom (fiveThreeSharpClass first)) ⬝ᵥ
        (memberSign second •
          data.compressedSharpDesign.atom (fiveThreeSharpClass second))
      = (memberSign first * memberSign second)
          * (data.compressedSharpDesign.atom (fiveThreeSharpClass first) ⬝ᵥ
            data.compressedSharpDesign.atom (fiveThreeSharpClass second)) := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hdot]
  dsimp only [sign]
  have hfirstMember := hmemberSignSq first
  have hsecondMember := hmemberSignSq second
  rw [pow_two] at hfirstMember hsecondMember
  let firstClass := fiveThreeSharpClass first
  let secondClass := fiveThreeSharpClass second
  let firstRoot := Real.sqrt (design.weight (data.relabel first))
  let secondRoot := Real.sqrt (design.weight (data.relabel second))
  let classDot := data.compressedSharpDesign.atom firstClass ⬝ᵥ
    data.compressedSharpDesign.atom secondClass
  let simplexDot := simplex.atom firstClass ⬝ᵥ simplex.atom secondClass
  have hclass := hclassGram firstClass secondClass
  change classSign firstClass * memberSign first
        * (classSign secondClass * memberSign second)
        * (firstRoot * secondRoot
          * (memberSign first * memberSign second * classDot))
      = firstRoot * secondRoot * simplexDot
  calc
    classSign firstClass * memberSign first
          * (classSign secondClass * memberSign second)
          * (firstRoot * secondRoot
            * (memberSign first * memberSign second * classDot))
        = (memberSign first * memberSign first)
            * (memberSign second * memberSign second)
            * (firstRoot * secondRoot
              * (classSign firstClass * classSign secondClass * classDot)) := by ring
    _ = firstRoot * secondRoot
          * (classSign firstClass * classSign secondClass * classDot) := by
            rw [hfirstMember, hsecondMember, one_mul, one_mul]
    _ = firstRoot * secondRoot * simplexDot := by rw [hclass]

/-- **BASE-POINT IDENTIFICATION FOR THE CONTINUOUS PRIMAL TIE SECTION.**
The same fixed relabeling and row signs that identify the two sharp rank-two
charts also identify their rank-three sharp images. -/
theorem FiveThreeOrientedCheckerboardData.exists_primalSectionSign
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    ∃ sign : Fin 5 → ℝ, (∀ slot, sign slot ^ 2 = 1)
      ∧ signedRelabelMatrix data.relabel sign (projectionOfDesign design)
        = projectionOfDesign
          (fiveThreePrimalTieSection data.canonicalSharpWeight
            data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum) := by
  let sharp := naimarkSharpDesign data.frame (by norm_num : (2 : ℕ) ≤ 5)
  let sectionSharp := fiveThreeSharpTieSection data.canonicalSharpWeight
    data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum
  let sectionPrimal := fiveThreePrimalTieSection data.canonicalSharpWeight
    data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum
  obtain ⟨sign, hsignSq, hsharpProjection⟩ := data.exists_sharpSectionSign
  have hdiagonal : signedRelabelMatrix data.relabel sign
      (Matrix.diagonal sharp.weight)
      = Matrix.diagonal sectionSharp.weight := by
    have hraw := signedRelabelMatrix_diagonal data.relabel sign hsignSq
      design.weight
    change signedRelabelMatrix data.relabel sign
        (Matrix.diagonal design.weight)
      = Matrix.diagonal data.canonicalSharpWeight
    change signedRelabelMatrix data.relabel sign
        (Matrix.diagonal design.weight)
      = Matrix.diagonal data.canonicalSharpWeight at hraw
    exact hraw
  have hgap : signedRelabelMatrix data.relabel sign
      (chartGapOfDesign sharp) = chartGapOfDesign sectionSharp := by
    calc
      signedRelabelMatrix data.relabel sign (chartGapOfDesign sharp)
          = signedRelabelMatrix data.relabel sign
              (projectionOfDesign sharp - Matrix.diagonal sharp.weight) := rfl
      _ = signedRelabelMatrix data.relabel sign (projectionOfDesign sharp)
            - signedRelabelMatrix data.relabel sign
                (Matrix.diagonal sharp.weight) :=
          signedRelabelMatrix_sub data.relabel sign _ _
      _ = projectionOfDesign sectionSharp - Matrix.diagonal sectionSharp.weight := by
          rw [hsharpProjection, hdiagonal]
      _ = chartGapOfDesign sectionSharp := rfl
  have hroot : signedRelabelMatrix data.relabel sign
      (pairRootDiagonal sharp) = pairRootDiagonal sectionSharp := by
    rw [pairRootDiagonal, pairRootDiagonal]
    have hraw := signedRelabelMatrix_diagonal data.relabel sign hsignSq
      (fun label => Real.sqrt
        (sharp.weight label * (1 - sharp.weight label)))
    simpa only [sharp, sectionSharp, naimarkSharpDesign_weight,
      fiveThreeSharpTieSection_weight, canonicalSharpWeight,
      Function.comp_def] using hraw
  have hgapInv : signedRelabelMatrix data.relabel sign
      (chartGapOfDesign sharp)⁻¹ = (chartGapOfDesign sectionSharp)⁻¹ := by
    calc
      signedRelabelMatrix data.relabel sign (chartGapOfDesign sharp)⁻¹
          = (signedRelabelMatrix data.relabel sign
              (chartGapOfDesign sharp))⁻¹ :=
            signedRelabelMatrix_inv data.relabel sign hsignSq _
              (isUnit_det_chartGapOfDesign sharp (by norm_num))
      _ = (chartGapOfDesign sectionSharp)⁻¹ := by rw [hgap]
  have hdualGap : signedRelabelMatrix data.relabel sign
      (negConjInv (pairRootDiagonal sharp) (chartGapOfDesign sharp))
      = negConjInv (pairRootDiagonal sectionSharp)
          (chartGapOfDesign sectionSharp) := by
    rw [negConjInv, negConjInv,
      signedRelabelMatrix_neg,
      signedRelabelMatrix_mul data.relabel sign hsignSq,
      signedRelabelMatrix_mul data.relabel sign hsignSq,
      hroot, hgapInv]
  have hactual := projectionOfDesign_eq_negConjInv_naimarkSharpDesign
    design data.frame (by norm_num)
  have hsection :=
    projectionOfDesign_fiveThreePrimalTieSection_eq_negConjInv
      data.canonicalSharpWeight data.canonicalSharpWeight_pos
        data.canonicalSharpWeight_sum
  change projectionOfDesign design
      = negConjInv (pairRootDiagonal sharp) (chartGapOfDesign sharp)
          + Matrix.diagonal sharp.weight at hactual
  change projectionOfDesign sectionPrimal
      = negConjInv (pairRootDiagonal sectionSharp)
          (chartGapOfDesign sectionSharp)
          + Matrix.diagonal sectionSharp.weight at hsection
  refine ⟨sign, hsignSq, ?_⟩
  calc
    signedRelabelMatrix data.relabel sign (projectionOfDesign design)
        = signedRelabelMatrix data.relabel sign
            (negConjInv (pairRootDiagonal sharp) (chartGapOfDesign sharp)
              + Matrix.diagonal sharp.weight) := by
                rw [hactual]
    _ = signedRelabelMatrix data.relabel sign
          (negConjInv (pairRootDiagonal sharp) (chartGapOfDesign sharp))
        + signedRelabelMatrix data.relabel sign (Matrix.diagonal sharp.weight) :=
          signedRelabelMatrix_add data.relabel sign _ _
    _ = negConjInv (pairRootDiagonal sectionSharp)
          (chartGapOfDesign sectionSharp) + Matrix.diagonal sectionSharp.weight := by
            rw [hdualGap, hdiagonal]
    _ = projectionOfDesign sectionPrimal := by
          exact hsection.symm

/-- **THE CONTINUOUS SECTION PASSES THROUGH THE GIVEN TIE IN AN ACTUAL DESIGN
GAUGE.**  Relabel and sign-flip the base design once; the resulting design is
still a tie, has the canonical weights, and has exactly the section chart. -/
theorem FiveThreeOrientedCheckerboardData.exists_gauged_eq_primalTieSection
    {design : WeightedDesign 5 3}
    (data : FiveThreeOrientedCheckerboardData design) :
    ∃ (sign : Fin 5 → ℝ) (hsign : ∀ slot, sign slot ^ 2 = 1),
      let gauged := signFlipDesign (relabelDesign design data.relabel) sign hsign
      IsTie gauged
        ∧ gauged.weight = data.canonicalSharpWeight
        ∧ projectionOfDesign gauged
          = projectionOfDesign
            (fiveThreePrimalTieSection data.canonicalSharpWeight
              data.canonicalSharpWeight_pos data.canonicalSharpWeight_sum) := by
  obtain ⟨sign, hsign, hprojection⟩ := data.exists_primalSectionSign
  refine ⟨sign, hsign, ?_, rfl, ?_⟩
  · exact (isTie_signFlipDesign_iff
      (relabelDesign design data.relabel) sign hsign).mpr
        ((isTie_relabelDesign_iff design data.relabel).mpr data.isTie)
  · rw [projectionOfDesign_signFlip_relabelDesign]
    exact hprojection

end Gtz
