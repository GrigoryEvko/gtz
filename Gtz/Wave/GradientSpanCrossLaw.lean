/-
# The gradient-span inequality implies the cross-sum law

`Gtz/Wave/CrossSumRowLaw.lean` states the cross-sum law `CrossSumNegSixThree`: at every crux
with the annihilator package and active count at most nine, some flat family of chart
directions and some pseudo-inverse data have a negative multiplier-weighted total of the
cross terms `- 2 k^T N r`. In the frames a chart direction is a matrix `X` in the
nine-dimensional space `E = Matrix (Fin 3) (Fin 3) ℝ` with the Frobenius pairing, the cross
term of a block is `- 8 (K0 (X a))^T N (V0 (X^T b))`, and flatness at a block is the
orthogonality of `X` to the gradient dyad `g_T = b_T a_T^T` (`chartFlatFunctional_of_frames`).

**The reduction.** Write `F` for the multiplier average of the cross terms, a quadratic form
on `E`. Its trace over the nine matrix units is `8 sum_T mu_T Q_T` with
`Q_T = (w ⊙ y_T)^T N_T (w ⊙ y_T) >= 0` and `w = t + v` the level weights
(`sum_ebRowCrossTerm_single_eq`). The trace of a quadratic form over any Frobenius-orthonormal
nine-family equals the trace over the units (`sum_crossBilin_orthonormal_eq`). So for an
orthonormal nine-family whose members indexed by a set `S` span the gradient dyads, the
members off `S` are flat at every active block, and the total of `F` over them is
`8 sum_T mu_T Q_T - sum_{k in S} F(u_k)`. The cross-sum law therefore follows from

    sum_{k in S} F(u_k) > 8 sum_T mu_T Q_T,

the gradient-span inequality: the gradient span carries more than the whole nine-trace of
the averaged cross form. `GradientSpanCrossLawSixThree` states it, with no flat family and no
flat space in it, and `crossSumNegSixThree_of_gradientSpan` proves the cross-sum law from
it; the chain continues to the trace law and the descent law.

**The measured record.** At the count-six population data `nc_r2_649`, `nc_r2_721`,
`nc_r4_867`, `nc_r4_942`, `nc_r5_502`: the nine-trace of the ambient cross average equals
`8 sum_T mu_T Q_T` with residual at most `9.1e-77`, the traces over orthonormal bases of the
gradient span and of its complement sum to the nine-trace with residual at most `1.5e-77`,
the complement part is four times the cross sum of lane B, and the complement basis is flat
at every active block with residual at most `3.3e-71`
(`scratchpad/fakecrux/logs/qli_parseval.log`). At every one of 596 stationary data the
gradient-span inequality holds, with the gradient span carrying at least three times the
nine-trace at count six (`scratchpad/fakecrux/logs/qcoord_geneig.log`).
-/
import Mathlib
import Gtz.Wave.CrossSumRowLaw
import Gtz.Wave.CrossFormNineTrace

namespace Gtz

open Matrix

/-! ## Part I: the cross bilinear form of a block in the ambient frames -/

/-- **THE CROSS BILINEAR FORM** of a block in the ambient frames:
`(K0 (X a))^T N (V0 (Y^T b))`. The cross term of the block at a chart direction `X` is `- 8`
times its diagonal value. -/
def crossBilin (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ) (inv : Matrix (Fin 6) (Fin 6) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) (left right : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (frameK *ᵥ (left *ᵥ chartPart)) ⬝ᵥ (inv *ᵥ (frameV *ᵥ (rightᵀ *ᵥ complementPart)))

/-- The cross term in the frames is `- 8` times the cross bilinear form on the diagonal. -/
theorem ebRowCrossTerm_eq_crossBilin {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = chart)
    (hcross : frameVᵀ * frameK = 0) (inv : Matrix (Fin 6) (Fin 6) ℝ) (tightVec : Fin 6 → ℝ) :
    ebRowCrossTerm chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv tightVec
      = -(8 * crossBilin frameV frameK inv (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec) X X) := by
  rw [ebRowCrossTerm_of_frames X hunitV hchartV hcross inv tightVec]
  rfl

/-- The cross bilinear form is additive on the left. -/
theorem crossBilin_add_left (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ)
    (left left' right : Matrix (Fin 3) (Fin 3) ℝ) :
    crossBilin frameV frameK inv chartPart complementPart (left + left') right
      = crossBilin frameV frameK inv chartPart complementPart left right
        + crossBilin frameV frameK inv chartPart complementPart left' right := by
  simp only [crossBilin, Matrix.add_mulVec, Matrix.mulVec_add, add_dotProduct]

/-- The cross bilinear form is homogeneous on the left. -/
theorem crossBilin_smul_left (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ) (scale : ℝ)
    (left right : Matrix (Fin 3) (Fin 3) ℝ) :
    crossBilin frameV frameK inv chartPart complementPart (scale • left) right
      = scale * crossBilin frameV frameK inv chartPart complementPart left right := by
  simp only [crossBilin, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct,
    smul_eq_mul]

/-- The cross bilinear form is additive on the right. -/
theorem crossBilin_add_right (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ)
    (left right right' : Matrix (Fin 3) (Fin 3) ℝ) :
    crossBilin frameV frameK inv chartPart complementPart left (right + right')
      = crossBilin frameV frameK inv chartPart complementPart left right
        + crossBilin frameV frameK inv chartPart complementPart left right' := by
  simp only [crossBilin, Matrix.transpose_add, Matrix.add_mulVec, Matrix.mulVec_add,
    dotProduct_add]

/-- The cross bilinear form is homogeneous on the right. -/
theorem crossBilin_smul_right (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ) (scale : ℝ)
    (left right : Matrix (Fin 3) (Fin 3) ℝ) :
    crossBilin frameV frameK inv chartPart complementPart left (scale • right)
      = scale * crossBilin frameV frameK inv chartPart complementPart left right := by
  simp only [crossBilin, Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul]

/-- **THE CROSS BILINEAR FORM AS A BILINEAR MAP.** -/
def crossBilinMap (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ) (inv : Matrix (Fin 6) (Fin 6) ℝ)
    (chartPart complementPart : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (crossBilin frameV frameK inv chartPart complementPart)
    (fun left left' right => crossBilin_add_left frameV frameK inv chartPart complementPart left
      left' right)
    (fun scale left right => by
      rw [crossBilin_smul_left, smul_eq_mul])
    (fun left right right' => crossBilin_add_right frameV frameK inv chartPart complementPart left
      right right')
    (fun scale left right => by
      rw [crossBilin_smul_right, smul_eq_mul])

/-- The bilinear map evaluates to the cross bilinear form. -/
theorem crossBilinMap_apply (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ)
    (left right : Matrix (Fin 3) (Fin 3) ℝ) :
    crossBilinMap frameV frameK inv chartPart complementPart left right
      = crossBilin frameV frameK inv chartPart complementPart left right :=
  rfl

/-- The cross bilinear form of a finite sum on the left. -/
theorem crossBilin_sum_left {ι : Type*} (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ) (s : Finset ι)
    (family : ι → Matrix (Fin 3) (Fin 3) ℝ) (right : Matrix (Fin 3) (Fin 3) ℝ) :
    crossBilin frameV frameK inv chartPart complementPart (∑ i ∈ s, family i) right
      = ∑ i ∈ s, crossBilin frameV frameK inv chartPart complementPart (family i) right := by
  have hmap := map_sum ((crossBilinMap frameV frameK inv chartPart complementPart).flip right)
    family s
  simpa only [LinearMap.flip_apply, crossBilinMap_apply] using hmap

/-- The cross bilinear form of a finite sum on the right. -/
theorem crossBilin_sum_right {ι : Type*} (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ)
    (left : Matrix (Fin 3) (Fin 3) ℝ) (s : Finset ι) (family : ι → Matrix (Fin 3) (Fin 3) ℝ) :
    crossBilin frameV frameK inv chartPart complementPart left (∑ i ∈ s, family i)
      = ∑ i ∈ s, crossBilin frameV frameK inv chartPart complementPart left (family i) := by
  have hmap := map_sum (crossBilinMap frameV frameK inv chartPart complementPart left) family s
  simpa only [crossBilinMap_apply] using hmap

/-! ## Part II: the trace over an orthonormal family -/

/-- A matrix is the sum of its entries times the matrix units, indexed by pairs. -/
theorem matrix_eq_sum_entry_smul_single (X : Matrix (Fin 3) (Fin 3) ℝ) :
    X = ∑ p : Fin 3 × Fin 3, X p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

/-- **THE UNIT EXPANSION OF THE CROSS BILINEAR FORM.** -/
theorem crossBilin_eq_sum_single (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ)
    (left right : Matrix (Fin 3) (Fin 3) ℝ) :
    crossBilin frameV frameK inv chartPart complementPart left right
      = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          left p.1 p.2 * right q.1 q.2
            * crossBilin frameV frameK inv chartPart complementPart
              (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single q.1 q.2 (1 : ℝ)) := by
  conv_lhs => rw [matrix_eq_sum_entry_smul_single left, matrix_eq_sum_entry_smul_single right]
  rw [crossBilin_sum_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [crossBilin_smul_left, crossBilin_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [crossBilin_smul_right]
  ring

/-- **THE COORDINATE GRAM OF AN ORTHONORMAL NINE-FAMILY IS THE IDENTITY**: a square matrix with
orthonormal columns has orthonormal rows. -/
theorem sum_mul_eq_ite_of_orthonormal (basis : Fin 3 × Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (horth : ∀ k l, frobeniusPairing (basis k) (basis l) = if k = l then 1 else 0)
    (p q : Fin 3 × Fin 3) :
    ∑ k, basis k p.1 p.2 * basis k q.1 q.2 = if p = q then 1 else 0 := by
  let coord : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := fun r k => basis k r.1 r.2
  have hcolumns : coordᵀ * coord = 1 := by
    ext k l
    have hkl := horth k l
    rw [frobeniusPairing, ← Fintype.sum_prod_type'] at hkl
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hkl
  have hrows : coord * coordᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hcolumns
  have hentry := congrFun (congrFun hrows p) q
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  exact hentry

/-- **THE TRACE OVER AN ORTHONORMAL NINE-FAMILY IS THE TRACE OVER THE UNITS**, for the cross
bilinear form. -/
theorem sum_crossBilin_orthonormal_eq (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ)
    (basis : Fin 3 × Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (horth : ∀ k l, frobeniusPairing (basis k) (basis l) = if k = l then 1 else 0) :
    ∑ k, crossBilin frameV frameK inv chartPart complementPart (basis k) (basis k)
      = ∑ p : Fin 3 × Fin 3, crossBilin frameV frameK inv chartPart complementPart
          (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single p.1 p.2 (1 : ℝ)) := by
  calc ∑ k, crossBilin frameV frameK inv chartPart complementPart (basis k) (basis k)
      = ∑ k, ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          basis k p.1 p.2 * basis k q.1 q.2
            * crossBilin frameV frameK inv chartPart complementPart
              (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single q.1 q.2 (1 : ℝ)) :=
        Finset.sum_congr rfl fun k _ =>
          crossBilin_eq_sum_single frameV frameK inv chartPart complementPart (basis k) (basis k)
    _ = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          (∑ k, basis k p.1 p.2 * basis k q.1 q.2)
            * crossBilin frameV frameK inv chartPart complementPart
              (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single q.1 q.2 (1 : ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          (if p = q then (1 : ℝ) else 0)
            * crossBilin frameV frameK inv chartPart complementPart
              (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single q.1 q.2 (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [sum_mul_eq_ite_of_orthonormal basis horth p q]
    _ = ∑ p : Fin 3 × Fin 3, crossBilin frameV frameK inv chartPart complementPart
          (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single p.1 p.2 (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ## Part III: the nine-sum of the units at a tight block -/

/-- The cross bilinear form at a matrix unit on the diagonal:
`a_j b_i (K0 e_i)^T N (V0 e_j)`. -/
theorem crossBilin_single (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ) (rowDir colDir : Fin 3) :
    crossBilin frameV frameK inv chartPart complementPart
        (Matrix.single rowDir colDir (1 : ℝ)) (Matrix.single rowDir colDir (1 : ℝ))
      = chartPart colDir * complementPart rowDir
        * ((frameK *ᵥ Pi.single rowDir (1 : ℝ))
          ⬝ᵥ (inv *ᵥ (frameV *ᵥ Pi.single colDir (1 : ℝ)))) := by
  rw [crossBilin, Matrix.transpose_single, Matrix.single_mulVec, Matrix.single_mulVec]
  have hleft : Function.update (0 : Fin 3 → ℝ) rowDir (1 * chartPart colDir)
      = chartPart colDir • Pi.single rowDir (1 : ℝ) := by
    funext atomIndex
    simp [Function.update_apply, Pi.single_apply]
  have hright : Function.update (0 : Fin 3 → ℝ) colDir (1 * complementPart rowDir)
      = complementPart rowDir • Pi.single colDir (1 : ℝ) := by
    funext atomIndex
    simp [Function.update_apply, Pi.single_apply]
  rw [hleft, hright, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **THE NINE-SUM OF THE CROSS BILINEAR FORM OVER THE UNITS** is `(K0 b)^T N (V0 a)`. -/
theorem sum_crossBilin_single_eq (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (chartPart complementPart : Fin 3 → ℝ) :
    ∑ p : Fin 3 × Fin 3, crossBilin frameV frameK inv chartPart complementPart
        (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single p.1 p.2 (1 : ℝ))
      = (frameK *ᵥ complementPart) ⬝ᵥ (inv *ᵥ (frameV *ᵥ chartPart)) := by
  rw [Fintype.sum_prod_type]
  simp only [crossBilin_single]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six, Pi.single_apply,
    Fin.isValue, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, one_ne_zero,
    zero_ne_one, Fin.reduceEq]
  ring

/-- **THE FRAMES ARE COMPLETE**: `V0 V0^T + K0 K0^T = 1` for two orthonormal frames of
complementary ranges, by the block matrix `[V0 K0]` whose transpose is its inverse. -/
theorem frame_mul_transpose_add_eq_one {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ}
    (hunitV : frameVᵀ * frameV = 1) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) :
    frameV * frameVᵀ + frameK * frameKᵀ = 1 := by
  have hcrossK : frameKᵀ * frameV = 0 := by
    have htrans := congrArg Matrix.transpose hcross
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at htrans
  have hleft : Matrix.fromRows frameVᵀ frameKᵀ * Matrix.fromCols frameV frameK = 1 := by
    rw [Matrix.fromRows_mul_fromCols, hunitV, hcross, hcrossK, hunitK, Matrix.fromBlocks_one]
  have hright := (Matrix.fromCols_mul_fromRows_eq_one_comm
    (finSumFinEquiv (m := 3) (n := 3)).symm frameV frameK frameVᵀ frameKᵀ).mpr hleft
  rwa [Matrix.fromCols_mul_fromRows] at hright

/-- The image under the complementary frame of the complement part is `(1 - P) y`. -/
theorem frameK_mulVec_complementPart {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) (tightVec : Fin 6 → ℝ) :
    frameK *ᵥ (frameKᵀ *ᵥ tightVec) = (1 - chart) *ᵥ tightVec := by
  have hcomplete := frame_mul_transpose_add_eq_one hunitV hunitK hcross
  rw [hchartV] at hcomplete
  rw [Matrix.mulVec_mulVec, show frameK * frameKᵀ = 1 - chart by
    rw [← hcomplete, add_sub_cancel_left]]

/-- A vector supported on the triple pairs equally with two vectors that agree on the
triple. -/
theorem dotProduct_congr_of_support {triple : Finset (Fin 6)} {carrier left right : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex, atomIndex ∉ triple → carrier atomIndex = 0)
    (hagree : ∀ atomIndex ∈ triple, left atomIndex = right atomIndex) :
    left ⬝ᵥ carrier = right ⬝ᵥ carrier := by
  rw [dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun atomIndex _ => ?_
  by_cases hmem : atomIndex ∈ triple
  · rw [hagree atomIndex hmem]
  · rw [hsupp atomIndex hmem, mul_zero, mul_zero]

/-- A pseudo-inverse maps two vectors that agree on the triple to the same image. -/
theorem IsEBRowPseudoInverse.mulVec_congr_on_triple {gap : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) {left right : Fin 6 → ℝ}
    (hagree : ∀ atomIndex ∈ triple, left atomIndex = right atomIndex) :
    inv *ᵥ left = inv *ᵥ right := by
  funext rowIndex
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun colIndex _ => ?_
  by_cases hmem : colIndex ∈ triple
  · rw [hagree colIndex hmem]
  · rw [hpi.support rowIndex colIndex (Or.inr hmem), zero_mul, zero_mul]

/-- **THE LEVEL VECTOR** `w ⊙ y` of a tight block, `w = t + v`. -/
def levelVec (weight : Fin 6 → ℝ) (value : ℝ) (tightVec : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun atomIndex => (weight atomIndex + value) * tightVec atomIndex

/-- **THE OWN-GRADIENT QUANTITY** `Q = (w ⊙ y)^T N (w ⊙ y)` of a block. -/
def ownGradientQuantity (weight : Fin 6 → ℝ) (value : ℝ) (inv : Matrix (Fin 6) (Fin 6) ℝ)
    (tightVec : Fin 6 → ℝ) : ℝ :=
  levelVec weight value tightVec ⬝ᵥ (inv *ᵥ levelVec weight value tightVec)

/-- The own-gradient quantity is nonnegative. -/
theorem ownGradientQuantity_nonneg {gap : Matrix (Fin 6) (Fin 6) ℝ} {triple : Finset (Fin 6)}
    {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) (weight : Fin 6 → ℝ) (value : ℝ) :
    0 ≤ ownGradientQuantity weight value inv tightVec := by
  have hq := hpi.psd.dotProduct_mulVec_nonneg (levelVec weight value tightVec)
  rwa [star_trivial] at hq

/-- **THE CHART IMAGE OF A TIGHT VECTOR IS THE LEVEL VECTOR ON THE TRIPLE**: `(P y)_c = w_c y_c`
at the three atoms. -/
theorem chart_mulVec_tight_apply {projection : Matrix (Fin 6) (Fin 6) ℝ} {weight : Fin 6 → ℝ}
    {value : ℝ} {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    {atomIndex : Fin 6} (hmem : atomIndex ∈ triple) :
    (projection *ᵥ tightVec) atomIndex = levelVec weight value tightVec atomIndex := by
  have hgap := htight.isTight atomIndex hmem
  rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal] at hgap
  rw [levelVec]
  linear_combination hgap

/-- **THE NINE-SUM AT A TIGHT BLOCK IS `- Q`**: `(K0 b)^T N (V0 a) = - (w ⊙ y)^T N (w ⊙ y)`,
because `V0 a = P y` agrees with `w ⊙ y` on the triple, `K0 b = y - P y`, and `N` kills `y`. -/
theorem sum_crossBilin_single_tight_eq {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection chart weight value triple tightVec)
    {gap inv : Matrix (Fin 6) (Fin 6) ℝ} (hpi : IsEBRowPseudoInverse gap triple tightVec inv) :
    ∑ p : Fin 3 × Fin 3, crossBilin frameV frameK inv (frameVᵀ *ᵥ tightVec) (frameKᵀ *ᵥ tightVec)
        (Matrix.single p.1 p.2 (1 : ℝ)) (Matrix.single p.1 p.2 (1 : ℝ))
      = -ownGradientQuantity weight value inv tightVec := by
  rw [sum_crossBilin_single_eq, frameK_mulVec_complementPart hunitV hchartV hunitK hcross]
  have hchart : frameV *ᵥ (frameVᵀ *ᵥ tightVec) = chart *ᵥ tightVec := by
    rw [Matrix.mulVec_mulVec, hchartV]
  rw [hchart]
  have hlevel : inv *ᵥ (chart *ᵥ tightVec) = inv *ᵥ levelVec weight value tightVec :=
    hpi.mulVec_congr_on_triple fun atomIndex hmem => chart_mulVec_tight_apply htight hmem
  rw [hlevel, Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct,
    hpi.tightVec_dotProduct_mulVec, zero_sub, ownGradientQuantity]
  congr 1
  exact dotProduct_congr_of_support (hpi.mulVec_support _)
    fun atomIndex hmem => chart_mulVec_tight_apply htight hmem

/-- **THE NINE-TRACE OF THE CROSS TERM OF A BLOCK IS `8 Q`.** -/
theorem sum_ebRowCrossTerm_single_eq {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection chart weight value triple tightVec)
    {gap inv : Matrix (Fin 6) (Fin 6) ℝ} (hpi : IsEBRowPseudoInverse gap triple tightVec inv) :
    ∑ p : Fin 3 × Fin 3, ebRowCrossTerm chart
        (frameK * Matrix.single p.1 p.2 (1 : ℝ) * frameVᵀ
          - frameV * (Matrix.single p.1 p.2 (1 : ℝ))ᵀ * frameKᵀ) inv tightVec
      = 8 * ownGradientQuantity weight value inv tightVec := by
  simp only [ebRowCrossTerm_eq_crossBilin _ hunitV hchartV hcross]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_crossBilin_single_tight_eq hunitV hchartV hunitK hcross htight hpi]
  ring

/-- **THE TRACE OF THE CROSS TERM OVER AN ORTHONORMAL NINE-FAMILY IS `8 Q`.** -/
theorem sum_ebRowCrossTerm_orthonormal_eq {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hunitK : frameKᵀ * frameK = 1)
    (hcross : frameVᵀ * frameK = 0) {weight : Fin 6 → ℝ} {value : ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection chart weight value triple tightVec)
    {gap inv : Matrix (Fin 6) (Fin 6) ℝ} (hpi : IsEBRowPseudoInverse gap triple tightVec inv)
    (basis : Fin 3 × Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (horth : ∀ k l, frobeniusPairing (basis k) (basis l) = if k = l then 1 else 0) :
    ∑ k, ebRowCrossTerm chart (frameK * basis k * frameVᵀ - frameV * (basis k)ᵀ * frameKᵀ) inv
        tightVec
      = 8 * ownGradientQuantity weight value inv tightVec := by
  simp only [ebRowCrossTerm_eq_crossBilin _ hunitV hchartV hcross]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, sum_crossBilin_orthonormal_eq _ _ _ _ _ basis horth,
    sum_crossBilin_single_tight_eq hunitV hchartV hunitK hcross htight hpi]
  ring

/-! ## Part IV: flatness off the gradient span -/

/-- The Frobenius pairing of a finite sum on the right. -/
theorem frobeniusPairing_sum_right {ι : Type*} (X : Matrix (Fin 3) (Fin 3) ℝ) (s : Finset ι)
    (family : ι → Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusPairing X (∑ i ∈ s, family i) = ∑ i ∈ s, frobeniusPairing X (family i) := by
  simp only [frobeniusPairing, Matrix.sum_apply, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

/-- The Frobenius pairing of a scalar multiple on the right. -/
theorem frobeniusPairing_smul_right (X : Matrix (Fin 3) (Fin 3) ℝ) (scale : ℝ)
    (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusPairing X (scale • Y) = scale * frobeniusPairing X Y := by
  simp only [frobeniusPairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **FLATNESS IN THE FRAMES IS THE FROBENIUS PAIRING WITH THE GRADIENT DYAD**:
the flat functional of `X` at a block is `4 <X, b a^T>`. -/
theorem chartFlatFunctional_frames_eq_frobenius {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hcross : frameVᵀ * frameK = 0)
    (X : Matrix (Fin 3) (Fin 3) ℝ) (tightVec : Fin 6 → ℝ) :
    chartFlatFunctional chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0 tightVec
      = 4 * frobeniusPairing X
          (Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec)) := by
  rw [chartFlatFunctional_of_frames hunitV hchartV hcross]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  congr 1
  simp only [frobeniusPairing, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **A MEMBER OFF THE SPANNING SET IS FLAT**: orthogonal to every member of the set, it is
orthogonal to the gradient dyad, which lies in their span. -/
theorem chartFlatFunctional_eq_zero_of_orthogonal_span {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hcross : frameVᵀ * frameK = 0)
    (basis : Fin 3 × Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (horth : ∀ k l, frobeniusPairing (basis k) (basis l) = if k = l then 1 else 0)
    {span : Finset (Fin 3 × Fin 3)} {tightVec : Fin 6 → ℝ} {coef : Fin 3 × Fin 3 → ℝ}
    (hspan : Matrix.vecMulVec (frameKᵀ *ᵥ tightVec) (frameVᵀ *ᵥ tightVec)
      = ∑ k ∈ span, coef k • basis k)
    {member : Fin 3 × Fin 3} (hmember : member ∉ span) :
    chartFlatFunctional chart
        (frameK * basis member * frameVᵀ - frameV * (basis member)ᵀ * frameKᵀ) 0 tightVec
      = 0 := by
  rw [chartFlatFunctional_frames_eq_frobenius hunitV hchartV hcross, hspan,
    frobeniusPairing_sum_right, Finset.sum_eq_zero, mul_zero]
  intro k hk
  have hne : member ≠ k := by
    intro h
    rw [h] at hmember
    exact hmember hk
  rw [frobeniusPairing_smul_right, horth, if_neg hne, mul_zero]

/-- The flat functional of the zero direction vanishes. -/
theorem chartFlatFunctional_frames_zero {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hcross : frameVᵀ * frameK = 0) (tightVec : Fin 6 → ℝ) :
    chartFlatFunctional chart (frameK * (0 : Matrix (Fin 3) (Fin 3) ℝ) * frameVᵀ
      - frameV * (0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * frameKᵀ) 0 tightVec = 0 := by
  rw [chartFlatFunctional_of_frames hunitV hchartV hcross]
  simp

/-- The cross term of the zero direction vanishes. -/
theorem ebRowCrossTerm_frames_zero {chart : Matrix (Fin 6) (Fin 6) ℝ}
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (hunitV : frameVᵀ * frameV = 1)
    (hchartV : frameV * frameVᵀ = chart) (hcross : frameVᵀ * frameK = 0)
    (inv : Matrix (Fin 6) (Fin 6) ℝ) (tightVec : Fin 6 → ℝ) :
    ebRowCrossTerm chart (frameK * (0 : Matrix (Fin 3) (Fin 3) ℝ) * frameVᵀ
      - frameV * (0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * frameKᵀ) inv tightVec = 0 := by
  rw [ebRowCrossTerm_of_frames _ hunitV hchartV hcross]
  simp

/-! ## Part V: the gradient-span law and the rung -/

/-- **THE GRADIENT-SPAN INEQUALITY.**  At every crux with the annihilator package and active
count at most nine, there are two frames of the chart, pseudo-inverse data at every active
block, and a Frobenius-orthonormal nine-family of chart directions with a subset `S` whose
members span every gradient dyad `b_T a_T^T`, such that the multiplier-weighted total of the
cross terms over `S` exceeds `8 sum_T mu_T Q_T`, eight times the multiplier average of the
own-gradient quantities `Q_T = (w ⊙ y_T)^T N_T (w ⊙ y_T)`. No flat family and no flat space
enter the statement: the gradient span must carry more than the whole nine-trace of the
averaged cross form. The hypotheses are those of `CrossSumNegSixThree`, in the same order. -/
def GradientSpanCrossLawSixThree : Prop :=
  ∀ crux : SixThreeCrux,
    ∀ (tightDir : Finset (Fin 6) → (Fin 6 → ℝ)) (multiplier : Finset (Fin 6) → ℝ),
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        IsChartTightDirection (chartPointOfDesign crux.design).chart
          (chartPointOfDesign crux.design).weight
          (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) →
      (∀ atomIndex : Fin 6,
        ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹) →
      (∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
        (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
        direction = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 ≤ multiplier triple) →
      (∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), multiplier triple = 1) →
      (∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1) →
      ((chartPointOfDesign crux.design).chart
          * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir
        = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            tightDir * (chartPointOfDesign crux.design).chart) →
      (chartArgmaxFamily (chartPointOfDesign crux.design)).card ≤ 9 →
      ∃ (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ)
        (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ)
        (basis : Fin 3 × Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (span : Finset (Fin 3 × Fin 3)),
        frameVᵀ * frameV = 1
          ∧ frameV * frameVᵀ = (chartPointOfDesign crux.design).chart
          ∧ frameKᵀ * frameK = 1
          ∧ frameVᵀ * frameK = 0
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              IsEBRowPseudoInverse
                (chartShiftedGap (chartPointOfDesign crux.design).chart
                  (chartPointOfDesign crux.design).weight
                  (chartObjective (chartPointOfDesign crux.design)))
                triple (tightDir triple) (inv triple))
          ∧ (∀ k l, frobeniusPairing (basis k) (basis l) = if k = l then 1 else 0)
          ∧ (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
              ∃ coef : Fin 3 × Fin 3 → ℝ,
                Matrix.vecMulVec (frameKᵀ *ᵥ tightDir triple) (frameVᵀ *ᵥ tightDir triple)
                  = ∑ k ∈ span, coef k • basis k)
          ∧ 8 * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                multiplier triple
                  * ownGradientQuantity (chartPointOfDesign crux.design).weight
                    (chartObjective (chartPointOfDesign crux.design)) (inv triple)
                    (tightDir triple)
              < ∑ k ∈ span,
                  ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                    multiplier triple
                      * ebRowCrossTerm (chartPointOfDesign crux.design).chart
                        (frameK * basis k * frameVᵀ - frameV * (basis k)ᵀ * frameKᵀ)
                        (inv triple) (tightDir triple)

/-- **THE GRADIENT-SPAN INEQUALITY GIVES THE CROSS-SUM LAW.**  The flat family is the part of the
orthonormal nine-family off the spanning set: its members are orthogonal to every gradient
dyad, and the total of the cross terms over them is the nine-trace `8 sum_T mu_T Q_T` minus the
total over the spanning set, which is negative. -/
theorem crossSumNegSixThree_of_gradientSpan (hlaw : GradientSpanCrossLawSixThree) :
    CrossSumNegSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  obtain ⟨frameV, frameK, inv, basis, span, hunitV, hchartV, hunitK, hcross, hpi, horth, hspan,
    hgap⟩ := hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum
      hcommute hcount
  -- the cross average at a direction
  let crossAverage : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun X =>
    ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple
        * ebRowCrossTerm (chartPointOfDesign crux.design).chart
          (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) (inv triple) (tightDir triple)
  have hzero : crossAverage 0 = 0 := by
    refine Finset.sum_eq_zero fun triple _ => ?_
    rw [ebRowCrossTerm_frames_zero hunitV hchartV hcross, mul_zero]
  -- the trace over the orthonormal family is the nine-trace
  have htrace : ∑ k, crossAverage (basis k)
      = 8 * ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
          multiplier triple
            * ownGradientQuantity (chartPointOfDesign crux.design).weight
              (chartObjective (chartPointOfDesign crux.design)) (inv triple) (tightDir triple) := by
    show ∑ k, ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), _ = _
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun triple hmem => ?_
    rw [← Finset.mul_sum, sum_ebRowCrossTerm_orthonormal_eq hunitV hchartV hunitK hcross
      (htight triple hmem) (hpi triple hmem) basis horth]
    ring
  -- the flat family: the members off the spanning set, indexed by `Fin 9`
  let dir : Fin 9 → Matrix (Fin 3) (Fin 3) ℝ := fun index =>
    if finProdFinEquiv.symm index ∈ span then 0 else basis (finProdFinEquiv.symm index)
  refine ⟨frameV, frameK, 9, dir, inv, hunitV, hchartV, hunitK, hcross, hpi, ?_, ?_⟩
  · intro index triple hmem
    show chartFlatFunctional _ (frameK * dir index * frameVᵀ - frameV * (dir index)ᵀ * frameKᵀ) 0 _
      = 0
    by_cases hin : finProdFinEquiv.symm index ∈ span
    · simp only [dir, hin, if_true]
      exact chartFlatFunctional_frames_zero hunitV hchartV hcross _
    · simp only [dir, hin, if_false]
      obtain ⟨coef, hcoef⟩ := hspan triple hmem
      exact chartFlatFunctional_eq_zero_of_orthogonal_span hunitV hchartV hcross basis horth hcoef
        hin
  · -- the total over the flat family
    have hreindex : ∑ index : Fin 9, crossAverage (dir index)
        = ∑ p : Fin 3 × Fin 3, crossAverage (if p ∈ span then 0 else basis p) := by
      have hcomp := (finProdFinEquiv (m := 3) (n := 3)).symm.sum_comp
        fun p : Fin 3 × Fin 3 => crossAverage (if p ∈ span then 0 else basis p)
      exact hcomp
    have hoff : ∑ p : Fin 3 × Fin 3, crossAverage (if p ∈ span then 0 else basis p)
        = ∑ p ∈ spanᶜ, crossAverage (basis p) := by
      calc ∑ p : Fin 3 × Fin 3, crossAverage (if p ∈ span then 0 else basis p)
          = ∑ p : Fin 3 × Fin 3, (if p ∈ spanᶜ then crossAverage (basis p) else 0) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [apply_ite crossAverage, hzero]
            by_cases hin : p ∈ span
            · simp [hin]
            · simp [hin]
        _ = ∑ p ∈ Finset.univ ∩ spanᶜ, crossAverage (basis p) := Finset.sum_ite_mem _ _ _
        _ = ∑ p ∈ spanᶜ, crossAverage (basis p) := by rw [Finset.univ_inter]
    have hsplit : ∑ p : Fin 3 × Fin 3, crossAverage (if p ∈ span then 0 else basis p)
        = ∑ k, crossAverage (basis k) - ∑ k ∈ span, crossAverage (basis k) := by
      rw [hoff, ← Finset.sum_add_sum_compl span fun k => crossAverage (basis k),
        add_sub_cancel_left]
    show ∑ index : Fin 9, crossAverage (dir index) < 0
    rw [hreindex, hsplit, htrace]
    linarith

/-- **THE GRADIENT-SPAN INEQUALITY GIVES THE `E_B` ROW-SUM LAW.** -/
theorem ebRowSumLawSixThree_of_gradientSpan (hlaw : GradientSpanCrossLawSixThree) :
    EBRowSumLawSixThree :=
  ebRowSumLawSixThree_of_crossSum (crossSumNegSixThree_of_gradientSpan hlaw)

/-- **THE GRADIENT-SPAN INEQUALITY GIVES THE FLAT-CRITICAL TRACE LAW.** -/
theorem flatCriticalTraceLawSixThree_of_gradientSpan (hlaw : GradientSpanCrossLawSixThree) :
    FlatCriticalTraceLawSixThree :=
  flatCriticalTraceLawSixThree_of_crossSum (crossSumNegSixThree_of_gradientSpan hlaw)

/-- **THE GRADIENT-SPAN INEQUALITY GIVES THE FLAT-CRITICAL DESCENT LAW.** -/
theorem flatCriticalDescentLawSixThree_of_gradientSpan (hlaw : GradientSpanCrossLawSixThree) :
    FlatCriticalDescentLawSixThree :=
  flatCriticalDescentLawSixThree_of_crossSum (crossSumNegSixThree_of_gradientSpan hlaw)

/-- **THE AVERAGE LAW FROM THE GRADIENT-SPAN INEQUALITY AND THE HIGH-COUNT LAW.** -/
theorem averageDescentLawSixThree_of_gradientSpan_of_highCount
    (hlaw : GradientSpanCrossLawSixThree) (hhigh : HighCountAverageDescentLawSixThree) :
    AverageDescentLawSixThree :=
  averageDescentLawSixThree_of_crossSum_of_highCount (crossSumNegSixThree_of_gradientSpan hlaw)
    hhigh

end Gtz

