/-
# The weight total ONE is critical in the projection chart

`Gtz.WeightedProjectionCoveringSixThree` asks every symmetric idempotent of
trace three on six coordinates, against every positive weight vector of total
ONE, for three rows whose principal block clears the weight diagonal.  This
module shows that the total one cannot move: at every total above one the
same statement is FALSE, with a kernel witness.

## The law

At a tie, scale every weight by a common factor `total > 1`.  A block
`P_TT ⪰ total * D_T` reads, through the landed positive-diagonal congruence,
as `S_T ⪰ total * I`, which is a STRICT dominator.  A tie has none.  The
landed `(6,3)` tie `Gtz.uniformTieDesign` supplies the witness at every total.

So any proof of the covering must consume the weight total with equality.
No argument that survives a small excess of mass can close the cell.  The
measured side of this law: `ingredient.jl` finds failures of the projection
form already at total `1.05`, and the diagonal case of the Loewner relaxation
closes by the pigeonhole `sum a = 3`, `a <= 1`, `sum t = 1` and by nothing
weaker.
-/
import Gtz.Wave.WeightedProjectionCovering
import Gtz.Quantitative.UniformWeightTie
import Gtz.Design.VolumeSamplingAverage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## 1. The chart at an arbitrary total -/

/-- **THE WEIGHTED PROJECTION CHART AT A TOTAL.**  The same statement as
`Gtz.WeightedProjectionCoveringSixThree`, with the weight total a parameter. -/
def WeightedProjectionCoveringAtTotal (total : ℝ) : Prop :=
  ∀ (projection : Matrix (Fin 6) (Fin 6) ℝ) (weight : Fin 6 → ℝ),
    projectionᵀ = projection → projection * projection = projection →
    Matrix.trace projection = 3 →
    (∀ label : Fin 6, 0 < weight label) → (∑ label, weight label = total) →
      ∃ rowPick : Fin 3 → Fin 6, Function.Injective rowPick ∧
        (projection.submatrix rowPick rowPick
          - Matrix.diagonal (fun index => weight (rowPick index))).PosSemidef

/-- At total one the parametrized chart is the chart of the cell. -/
theorem weightedProjectionCoveringAtTotal_one :
    WeightedProjectionCoveringAtTotal 1 ↔ WeightedProjectionCoveringSixThree :=
  Iff.rfl

/-! ## 2. The scaled congruence -/

/-- **THE CONGRUENCE AT A SCALE.**  The projection block less a scaled weight
diagonal is the congruence of the selected Gram less the scaled identity. -/
theorem projectionBlock_sub_smul_weightDiagonal (D : WeightedDesign m k) {size : ℕ}
    (pick : Fin size → Fin m) (scale : ℝ) :
    (projectionOfDesign D).submatrix pick pick
        - scale • Matrix.diagonal (fun index => D.weight (pick index))
      = (sqrtWeightDiagonal D pick)ᵀ
          * (selectedAtomRows D pick * (selectedAtomRows D pick)ᵀ - scale • 1)
          * sqrtWeightDiagonal D pick := by
  have hbase := projectionBlock_sub_weightDiagonal D pick
  have hsq := sqrtWeightDiagonal_mul_self D pick
  have hsymm : (sqrtWeightDiagonal D pick)ᵀ = sqrtWeightDiagonal D pick := by
    rw [sqrtWeightDiagonal, Matrix.diagonal_transpose]
  have hshift : (projectionOfDesign D).submatrix pick pick
        - scale • Matrix.diagonal (fun index => D.weight (pick index))
      = ((projectionOfDesign D).submatrix pick pick
          - Matrix.diagonal (fun index => D.weight (pick index)))
        - (scale - 1) • Matrix.diagonal (fun index => D.weight (pick index)) := by
    rw [sub_smul, one_smul]
    abel
  rw [hshift, hbase, ← hsq, hsymm]
  have hexpand : sqrtWeightDiagonal D pick
        * (selectedAtomRows D pick * (selectedAtomRows D pick)ᵀ - scale • 1)
        * sqrtWeightDiagonal D pick
      = sqrtWeightDiagonal D pick
          * (selectedAtomRows D pick * (selectedAtomRows D pick)ᵀ - 1)
          * sqrtWeightDiagonal D pick
        - (scale - 1) • (sqrtWeightDiagonal D pick * sqrtWeightDiagonal D pick) := by
    have hsplit : selectedAtomRows D pick * (selectedAtomRows D pick)ᵀ - scale • 1
        = (selectedAtomRows D pick * (selectedAtomRows D pick)ᵀ - 1) - (scale - 1) • 1 := by
      rw [sub_smul, one_smul]
      abel
    rw [hsplit, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  rw [hexpand]

/-- **A SCALED BLOCK GIVES A SCALED DOMINATOR.**  If the projection block clears
`scale` times the weight diagonal on an injective pick of size `k`, the selected
atoms sum to at least `scale` times the identity. -/
theorem subsetSum_sub_smul_one_posSemidef_of_projectionBlock (D : WeightedDesign m k)
    (pick : Fin k → Fin m) (hinj : Function.Injective pick) {scale : ℝ}
    (hscale : 0 < scale)
    (hblock : ((projectionOfDesign D).submatrix pick pick
      - scale • Matrix.diagonal (fun index => D.weight (pick index))).PosSemidef) :
    (subsetSum D (Finset.image pick Finset.univ) - scale • 1).PosSemidef := by
  rw [projectionBlock_sub_smul_weightDiagonal] at hblock
  have hsymm : (selectedAtomRows D pick * (selectedAtomRows D pick)ᵀ - scale • 1)ᵀ
      = selectedAtomRows D pick * (selectedAtomRows D pick)ᵀ - scale • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hgram := (posSemidef_congr_right hsymm (isUnit_det_sqrtWeightDiagonal D pick)).mpr hblock
  rw [← transpose_mul_selectedAtomRows D pick hinj]
  exact (posSemidef_transpose_mul_sub_smul_one_comm (selectedAtomRows D pick) hscale).mpr hgram

/-! ## 3. The fence -/

/-- **A TIE REFUTES EVERY TOTAL ABOVE ONE.**  Take any `(6,3)` tie and scale
its weights by `total > 1`.  A block that clears the scaled diagonal gives a
triple with `S_T ⪰ total * I`, a strict dominator, and the tie has none. -/
theorem not_weightedProjectionCoveringAtTotal_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) {total : ℝ} (htotal : 1 < total) :
    ¬ WeightedProjectionCoveringAtTotal total := by
  classical
  intro hcover
  have hpos : 0 < total := by linarith
  obtain ⟨pick, hinj, hblock⟩ := hcover (projectionOfDesign D) (fun c => total * D.weight c)
    (projectionOfDesign_transpose D) (projectionOfDesign_mul_self D)
    (by rw [trace_projectionOfDesign]; norm_num)
    (fun c => mul_pos hpos (D.weight_pos c))
    (by rw [← Finset.mul_sum, D.weight_sum_one, mul_one])
  have hdiag : Matrix.diagonal (fun index => total * D.weight (pick index))
      = total • Matrix.diagonal (fun index => D.weight (pick index)) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hdiag] at hblock
  have hscaled := subsetSum_sub_smul_one_posSemidef_of_projectionBlock D pick hinj hpos hblock
  have hcard : (Finset.image pick Finset.univ).card = 3 := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  refine htie.2 _ hcard ?_
  have hsplit : subsetSum D (Finset.image pick Finset.univ) - 1
      = (subsetSum D (Finset.image pick Finset.univ) - total • 1) + (total - 1) • 1 := by
    rw [sub_smul, one_smul]
    abel
  rw [hsplit, add_comm]
  exact Matrix.PosDef.add_posSemidef (Matrix.PosDef.smul Matrix.PosDef.one (by linarith)) hscaled

/-- **THE TOTAL ONE IS CRITICAL.**  The landed tie `Gtz.uniformTieDesign`
refutes the chart at every total above one. -/
theorem not_weightedProjectionCoveringAtTotal_of_one_lt {total : ℝ} (htotal : 1 < total) :
    ¬ WeightedProjectionCoveringAtTotal total :=
  not_weightedProjectionCoveringAtTotal_of_isTie uniformTieDesign uniformTieDesign_isTie htotal

/-! ## 4. The threshold is exactly one -/

/-- **THE CHART IS MONOTONE IN THE TOTAL.**  A covering at total one gives a
covering at every positive total at most one: scale the weights up to total
one, take the block, and the scaled diagonal dominates the original one. -/
theorem weightedProjectionCoveringAtTotal_of_le_one (hone : WeightedProjectionCoveringSixThree)
    {total : ℝ} (hpos : 0 < total) (hle : total ≤ 1) :
    WeightedProjectionCoveringAtTotal total := by
  intro projection weight hsymm hidem htrace hweight hsum
  obtain ⟨pick, hinj, hblock⟩ := hone projection (fun c => weight c / total) hsymm hidem htrace
    (fun c => div_pos (hweight c) hpos)
    (by rw [← Finset.sum_div, hsum, div_self hpos.ne'])
  refine ⟨pick, hinj, ?_⟩
  have hgap : Matrix.diagonal (fun index => weight (pick index) / total)
      - Matrix.diagonal (fun index => weight (pick index))
      = Matrix.diagonal (fun index => weight (pick index) / total - weight (pick index)) := by
    rw [Matrix.diagonal_sub]
  have hdiagPsd : (Matrix.diagonal (fun index => weight (pick index) / total
      - weight (pick index))).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun index => ?_
    have hw := hweight (pick index)
    rw [sub_nonneg, le_div_iff₀ hpos]
    nlinarith
  have hsplit : projection.submatrix pick pick
        - Matrix.diagonal (fun index => weight (pick index))
      = (projection.submatrix pick pick
          - Matrix.diagonal (fun index => weight (pick index) / total))
        + Matrix.diagonal (fun index => weight (pick index) / total - weight (pick index)) := by
    rw [← hgap]
    abel
  rw [hsplit]
  exact hblock.add hdiagPsd

/-- **THE LOEWNER RELAXATION AT A TOTAL.**  The relaxation of
`Gtz.LoewnerBlockCoveringSixThree` with the weight total a parameter. -/
def LoewnerBlockCoveringAtTotal (total : ℝ) : Prop :=
  ∀ (form : Matrix (Fin 6) (Fin 6) ℝ) (weight : Fin 6 → ℝ),
    form.PosSemidef → ((1 : Matrix (Fin 6) (Fin 6) ℝ) - form).PosSemidef →
    Matrix.trace form = 3 →
    (∀ label : Fin 6, 0 < weight label) → (∑ label, weight label = total) →
      ∃ rowPick : Fin 3 → Fin 6, Function.Injective rowPick ∧
        (form.submatrix rowPick rowPick
          - Matrix.diagonal (fun index => weight (rowPick index))).PosSemidef

/-- The relaxation at a total contains the chart at that total. -/
theorem weightedProjectionCoveringAtTotal_of_loewner {total : ℝ}
    (hloewner : LoewnerBlockCoveringAtTotal total) : WeightedProjectionCoveringAtTotal total := by
  intro projection weight hsymm hidem htrace hweight hsum
  refine hloewner projection weight ?_ ?_ htrace hweight hsum
  · have hsq : projectionᵀ * projection = projection := by rw [hsymm, hidem]
    have := Matrix.posSemidef_conjTranspose_mul_self projection
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsq] at this
  · have hsq : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - projection)
        * ((1 : Matrix (Fin 6) (Fin 6) ℝ) - projection) = 1 - projection := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hidem]
      abel
    have hsy : ((1 : Matrix (Fin 6) (Fin 6) ℝ) - projection)ᵀ = 1 - projection := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hsymm]
    have := Matrix.posSemidef_conjTranspose_mul_self
      ((1 : Matrix (Fin 6) (Fin 6) ℝ) - projection)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsy, hsq] at this

/-- **THE RELAXATION FAILS AT EVERY TOTAL ABOVE ONE.**  The tie witness of the
chart is a Loewner point, so the relaxation falls with the chart. -/
theorem not_loewnerBlockCoveringAtTotal_of_one_lt {total : ℝ} (htotal : 1 < total) :
    ¬ LoewnerBlockCoveringAtTotal total := fun hloewner =>
  not_weightedProjectionCoveringAtTotal_of_one_lt htotal
    (weightedProjectionCoveringAtTotal_of_loewner hloewner)

end Gtz
