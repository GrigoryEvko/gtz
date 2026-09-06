/-
# The cross-sum law implies the `E_B` row-sum law

`Gtz/Wave/EBRowSumTraceLaw.lean` states the `E_B` row-sum law `EBRowSumLawSixThree` and proves
the flat-critical trace law from it. At the optimal test vector `z* = - N w` of a block, with
`N` a pseudo-inverse of the shifted gap on the triple and `w = S y` the slope image, the row
of the block is at most the range term plus the cross term (`ebRowBlockRow_optimal_le`):

    row_T(K, z*) <= (|r|^2 - r^T N r) + (- 2 k^T N r),     k = (1 - P) w,  r = P w.

**This module discharges the range term.** At a flat direction with the strict floor the
range term is nonpositive: `|r|^2 <= r^T N r`. The argument is the ambient transport of the
Löwner bound of `Gtz/Wave/SingleBlockPointwiseEB.lean`. For a chart direction in the two
frames, `r = 2 V0 d` with `d = X^T b`, flatness reads `d . a = 0`, `|r|^2 = 4 |d|^2` because
`V0` is an isometry, and the restriction of `r` to the triple is `2 V d` with `V` the rows of
`V0` at the three atoms. The restriction of the shifted gap to the triple is `V V^T - diag w`
with `w = t + v` the level weights, the restriction of `N` is symmetric, positive semidefinite
and inverts that block on the plane orthogonal to `y`, and `w > 0` is the strict floor. The
three-by-three lemma `loewner_lower_bound` then gives `|d|^2 <= (V d)^T N (V d)`, which is the
claim. The enumeration of the triple is the order embedding `Finset.orderEmbOfFin`, and the
sums over the six atoms of vectors supported on the triple are sums over the three
enumerated atoms.

**The Prop.** `CrossSumNegSixThree` asks, at every crux with the annihilator package and
active count at most nine, for two frames of the chart, a finite family of chart directions
in those frames, flat on every active block, and pseudo-inverse data at every active block,
with a negative multiplier-weighted total of the cross terms:

    sum_i sum_T mu_T (- 2 k_{i,T}^T N_T r_{i,T}) < 0.

The existence of the pseudo-inverse data (a simple kernel of the shifted gap on every active
triple) is part of the existential; the module proves nothing about it.

**The rung.** `ebRowSumLawSixThree_of_crossSum`: the optimal test vectors of the family serve
the row-sum law, because the row average is at most the range sum plus the cross sum, and the
range sum is nonpositive. Then `flatCriticalTraceLawSixThree_of_crossSum` and
`flatCriticalDescentLawSixThree_of_crossSum` chain to the trace law and the descent law. The
cross-sum law is a sufficient condition for the row-sum law, strictly stronger, and its open
content is the cross sum alone: the wall of the trace-law branch, negative at 96 of 96
population data and positive at 32 of 703 single blocks
(`scratchpad/fakecrux/logs/qlb_cross.log`).

**The measured record.** At the five count-six population data `nc_r2_649`, `nc_r2_721`,
`nc_r4_867`, `nc_r4_942`, `nc_r5_502`, over an orthonormal basis of the chart-flat space and
every active block, the range term is nonpositive at 120 of 120 pairs and the transport
identities `r = 2 V0 (X^T b)`, `|r|^2 = 4 |d|^2`, `y . r = 0`, and the range term as
`4 (|d|^2 - (V d)^T N (V d))` hold with residual at most `1.3e-70` at 256 bits
(`scratchpad/fakecrux/logs/qle_range.log`).
-/
import Mathlib
import Gtz.Wave.EBRowSumTraceLaw
import Gtz.Wave.SelfDualStratumDescent

namespace Gtz

open Matrix

/-! ## Part I: the restriction of the ambient objects to a triple -/

/-- **THE ENUMERATION OF A TRIPLE**: the increasing embedding of `Fin 3` onto its three atoms. -/
def tripleEmbed {triple : Finset (Fin 6)} (hcard : triple.card = 3) : Fin 3 ↪ Fin 6 :=
  (triple.orderEmbOfFin hcard).toEmbedding

/-- The enumerated atoms are in the triple. -/
theorem tripleEmbed_mem {triple : Finset (Fin 6)} (hcard : triple.card = 3) (i : Fin 3) :
    tripleEmbed hcard i ∈ triple :=
  Finset.orderEmbOfFin_mem triple hcard i

/-- The enumeration is injective. -/
theorem tripleEmbed_injective {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    Function.Injective (tripleEmbed hcard) :=
  (tripleEmbed hcard).injective

/-- The image of the enumeration is the triple. -/
theorem map_tripleEmbed_univ {triple : Finset (Fin 6)} (hcard : triple.card = 3) :
    Finset.map (tripleEmbed hcard) Finset.univ = triple :=
  Finset.map_orderEmbOfFin_univ triple hcard

/-- **A SUM OVER THE SIX ATOMS OF A FUNCTION THAT VANISHES OFF THE TRIPLE** is the sum over the
three enumerated atoms. -/
theorem sum_eq_sum_tripleEmbed {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {f : Fin 6 → ℝ} (hzero : ∀ atomIndex, atomIndex ∉ triple → f atomIndex = 0) :
    ∑ atomIndex, f atomIndex = ∑ i : Fin 3, f (tripleEmbed hcard i) := by
  calc ∑ atomIndex, f atomIndex = ∑ atomIndex ∈ triple, f atomIndex :=
        (Finset.sum_subset (Finset.subset_univ triple)
          fun atomIndex _ hnot => hzero atomIndex hnot).symm
    _ = ∑ atomIndex ∈ Finset.map (tripleEmbed hcard) Finset.univ, f atomIndex := by
        rw [map_tripleEmbed_univ hcard]
    _ = ∑ i : Fin 3, f (tripleEmbed hcard i) := Finset.sum_map _ _ _

/-- The restriction of a vector on the six atoms to the three atoms of the triple. -/
def restrictVec {triple : Finset (Fin 6)} (hcard : triple.card = 3) (vec : Fin 6 → ℝ) :
    Fin 3 → ℝ :=
  fun i => vec (tripleEmbed hcard i)

/-- The restriction of an ambient matrix to the triple. -/
def restrictMat {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (form : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  form.submatrix (tripleEmbed hcard) (tripleEmbed hcard)

/-- The rows of a frame at the three atoms of the triple. -/
def restrictRows {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (frame : Matrix (Fin 6) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  frame.submatrix (tripleEmbed hcard) id

/-- The dot product of a vector supported on the triple with any vector is the dot product of
the restrictions. -/
theorem dotProduct_eq_restrict_of_support {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {left right : Fin 6 → ℝ} (hsupp : ∀ atomIndex, atomIndex ∉ triple → left atomIndex = 0) :
    left ⬝ᵥ right = restrictVec hcard left ⬝ᵥ restrictVec hcard right := by
  rw [dotProduct, dotProduct]
  exact sum_eq_sum_tripleEmbed hcard fun atomIndex hnot => by rw [hsupp atomIndex hnot, zero_mul]

/-- The restriction of the image of a vector supported on the triple. -/
theorem restrictVec_mulVec_of_support {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (form : Matrix (Fin 6) (Fin 6) ℝ) {vec : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex, atomIndex ∉ triple → vec atomIndex = 0) :
    restrictVec hcard (form *ᵥ vec) = restrictMat hcard form *ᵥ restrictVec hcard vec := by
  funext i
  show (form *ᵥ vec) (tripleEmbed hcard i) = _
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  exact sum_eq_sum_tripleEmbed hcard fun colIndex hnot => by rw [hsupp colIndex hnot, mul_zero]

/-- The restriction of the image under a matrix whose columns off the triple vanish. -/
theorem restrictVec_mulVec_of_colSupport {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {form : Matrix (Fin 6) (Fin 6) ℝ}
    (hsupp : ∀ rowIndex colIndex, colIndex ∉ triple → form rowIndex colIndex = 0)
    (vec : Fin 6 → ℝ) :
    restrictVec hcard (form *ᵥ vec) = restrictMat hcard form *ᵥ restrictVec hcard vec := by
  funext i
  show (form *ᵥ vec) (tripleEmbed hcard i) = _
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  exact sum_eq_sum_tripleEmbed hcard fun colIndex hnot => by rw [hsupp _ colIndex hnot, zero_mul]

/-- The restriction of the image of a frame is the image under the restricted rows. -/
theorem restrictVec_frame_mulVec {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (frame : Matrix (Fin 6) (Fin 3) ℝ) (vec : Fin 3 → ℝ) :
    restrictVec hcard (frame *ᵥ vec) = restrictRows hcard frame *ᵥ vec := by
  funext i
  rfl

/-- The transpose of a frame against a vector supported on the triple. -/
theorem transpose_frame_mulVec_of_support {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (frame : Matrix (Fin 6) (Fin 3) ℝ) {vec : Fin 6 → ℝ}
    (hsupp : ∀ atomIndex, atomIndex ∉ triple → vec atomIndex = 0) :
    frameᵀ *ᵥ vec = (restrictRows hcard frame)ᵀ *ᵥ restrictVec hcard vec := by
  funext j
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  exact sum_eq_sum_tripleEmbed hcard fun atomIndex hnot => by rw [hsupp atomIndex hnot, mul_zero]

/-- The restriction of a product whose left factor has no column off the triple. -/
theorem restrictMat_mul_of_colSupport {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {left : Matrix (Fin 6) (Fin 6) ℝ}
    (hsupp : ∀ rowIndex colIndex, colIndex ∉ triple → left rowIndex colIndex = 0)
    (right : Matrix (Fin 6) (Fin 6) ℝ) :
    restrictMat hcard (left * right) = restrictMat hcard left * restrictMat hcard right := by
  ext i j
  show (left * right) (tripleEmbed hcard i) (tripleEmbed hcard j) = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sum_eq_sum_tripleEmbed hcard fun k hnot => by rw [hsupp _ k hnot, zero_mul]

/-- The restriction commutes with the transpose. -/
theorem restrictMat_transpose {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (form : Matrix (Fin 6) (Fin 6) ℝ) :
    restrictMat hcard formᵀ = (restrictMat hcard form)ᵀ := by
  rw [restrictMat, restrictMat, Matrix.transpose_submatrix]

/-- The restriction of a frame Gram matrix is the Gram matrix of the restricted rows. -/
theorem restrictMat_frame_mul_transpose {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    (frame : Matrix (Fin 6) (Fin 3) ℝ) :
    restrictMat hcard (frame * frameᵀ)
      = restrictRows hcard frame * (restrictRows hcard frame)ᵀ := by
  rw [restrictMat, restrictRows,
    Matrix.submatrix_mul frame frameᵀ (tripleEmbed hcard) id (tripleEmbed hcard)
      Function.bijective_id,
    Matrix.transpose_submatrix]

/-- The restriction of a positive semidefinite matrix is positive semidefinite. -/
theorem restrictMat_posSemidef {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {form : Matrix (Fin 6) (Fin 6) ℝ} (hpsd : form.PosSemidef) :
    (restrictMat hcard form).PosSemidef :=
  hpsd.submatrix _

/-! ## Part II: the block data of a tight triple, restricted -/

/-- **THE SHIFTED GAP RESTRICTED TO THE TRIPLE** is the chart block minus the diagonal of the
level weights `t + v`. -/
theorem restrictMat_shiftedGap (point : ChartPoint 6 3) {triple : Finset (Fin 6)}
    (hcard : triple.card = 3) :
    restrictMat hcard (chartShiftedGap point.chart point.weight (chartObjective point))
      = restrictMat hcard point.chart
        - Matrix.diagonal fun i => point.weight (tripleEmbed hcard i) + chartObjective point := by
  ext i j
  simp only [restrictMat, chartShiftedGap, chartStationaryGap, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul,
    (tripleEmbed_injective hcard).eq_iff]
  split_ifs <;> ring

/-- **THE TIGHTNESS RESTRICTED TO THE TRIPLE**: `(P y)_c = (t_c + v) y_c` at the three atoms. -/
theorem restrictMat_chart_mulVec_of_tight {projection : Matrix (Fin 6) (Fin 6) ℝ}
    {weight : Fin 6 → ℝ} {value : ℝ} {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec) :
    restrictMat hcard projection *ᵥ restrictVec hcard tightVec
      = fun i => (weight (tripleEmbed hcard i) + value) * restrictVec hcard tightVec i := by
  rw [← restrictVec_mulVec_of_support hcard projection htight.hasSupport]
  funext i
  have hgap := htight.isTight (tripleEmbed hcard i) (tripleEmbed_mem hcard i)
  rw [chartStationaryGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal] at hgap
  show (projection *ᵥ tightVec) (tripleEmbed hcard i)
    = (weight (tripleEmbed hcard i) + value) * tightVec (tripleEmbed hcard i)
  linear_combination hgap

/-- The restricted tight vector is a unit vector. -/
theorem restrictVec_tight_dotProduct_self {projection : Matrix (Fin 6) (Fin 6) ℝ}
    {weight : Fin 6 → ℝ} {value : ℝ} {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec) :
    restrictVec hcard tightVec ⬝ᵥ restrictVec hcard tightVec = 1 := by
  rw [← dotProduct_eq_restrict_of_support hcard htight.hasSupport]
  exact htight.isUnit

/-- A pseudo-inverse kills every vector that vanishes on the triple. -/
theorem IsEBRowPseudoInverse.mulVec_eq_zero_of_zero_on {gap : Matrix (Fin 6) (Fin 6) ℝ}
    {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse gap triple tightVec inv) {probe : Fin 6 → ℝ}
    (hzero : ∀ atomIndex ∈ triple, probe atomIndex = 0) : inv *ᵥ probe = 0 := by
  funext rowIndex
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun colIndex _ => ?_
  by_cases hmem : colIndex ∈ triple
  · rw [hzero colIndex hmem, mul_zero]
  · rw [hpi.support rowIndex colIndex (Or.inr hmem), zero_mul]

/-- The shifted gap vanishes on the triple at the tight vector. -/
theorem shiftedGap_mulVec_tight_apply {projection : Matrix (Fin 6) (Fin 6) ℝ}
    {weight : Fin 6 → ℝ} {value : ℝ} {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    {atomIndex : Fin 6} (hmem : atomIndex ∈ triple) :
    (chartShiftedGap projection weight value *ᵥ tightVec) atomIndex = 0 := by
  rw [chartShiftedGap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, htight.isTight atomIndex hmem, sub_self]

/-- A pseudo-inverse kills the gap image of the tight vector. -/
theorem IsEBRowPseudoInverse.mulVec_shiftedGap_mulVec_tight {projection : Matrix (Fin 6) (Fin 6) ℝ}
    {weight : Fin 6 → ℝ} {value : ℝ} {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hpi : IsEBRowPseudoInverse (chartShiftedGap projection weight value) triple tightVec inv) :
    inv *ᵥ (chartShiftedGap projection weight value *ᵥ tightVec) = 0 :=
  hpi.mulVec_eq_zero_of_zero_on fun _ hmem => shiftedGap_mulVec_tight_apply htight hmem

/-- **THE COLUMNS OF `N G` ON THE TRIPLE**: `(N G)_{r c} = delta_{r c} - y_r y_c` for `c` in the
triple, from the reconstruction of `e_c - y_c y`. -/
theorem IsEBRowPseudoInverse.mul_shiftedGap_apply {projection : Matrix (Fin 6) (Fin 6) ℝ}
    {weight : Fin 6 → ℝ} {value : ℝ} {triple : Finset (Fin 6)} {tightVec : Fin 6 → ℝ}
    {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hpi : IsEBRowPseudoInverse (chartShiftedGap projection weight value) triple tightVec inv)
    {colIndex : Fin 6} (hcol : colIndex ∈ triple) (rowIndex : Fin 6) :
    (inv * chartShiftedGap projection weight value) rowIndex colIndex
      = (if rowIndex = colIndex then 1 else 0) - tightVec rowIndex * tightVec colIndex := by
  have hsupp : ∀ atomIndex, atomIndex ∉ triple →
      ((Pi.single colIndex (1 : ℝ) : Fin 6 → ℝ) - tightVec colIndex • tightVec) atomIndex = 0 := by
    intro atomIndex hnot
    have hne : atomIndex ≠ colIndex := fun h => hnot (h ▸ hcol)
    rw [Pi.sub_apply, Pi.single_apply, if_neg hne, Pi.smul_apply, htight.hasSupport atomIndex hnot,
      smul_zero, sub_zero]
  have horth : tightVec ⬝ᵥ (Pi.single colIndex (1 : ℝ) - tightVec colIndex • tightVec) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, htight.isUnit, smul_eq_mul, mul_one, dotProduct_single,
      mul_one, sub_self]
  have hrec := hpi.reconstruct _ hsupp horth
  have hy := hpi.mulVec_shiftedGap_mulVec_tight htight
  have hcol' : inv *ᵥ (chartShiftedGap projection weight value *ᵥ Pi.single colIndex (1 : ℝ))
      = Pi.single colIndex (1 : ℝ) - tightVec colIndex • tightVec := by
    calc inv *ᵥ (chartShiftedGap projection weight value *ᵥ Pi.single colIndex (1 : ℝ))
        = inv *ᵥ (chartShiftedGap projection weight value
            *ᵥ ((Pi.single colIndex (1 : ℝ) - tightVec colIndex • tightVec)
              + tightVec colIndex • tightVec)) := by rw [sub_add_cancel]
      _ = inv *ᵥ (chartShiftedGap projection weight value
            *ᵥ (Pi.single colIndex (1 : ℝ) - tightVec colIndex • tightVec))
          + tightVec colIndex • (inv *ᵥ (chartShiftedGap projection weight value *ᵥ tightVec)) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = Pi.single colIndex (1 : ℝ) - tightVec colIndex • tightVec := by
          rw [hrec, hy, smul_zero, add_zero]
  have hentry := congrFun hcol' rowIndex
  rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct_single, mul_one, Pi.sub_apply,
    Pi.single_apply, Pi.smul_apply, smul_eq_mul] at hentry
  rw [hentry, mul_comm]

/-- **THE PSEUDO-INVERSE IDENTITY RESTRICTED TO THE TRIPLE**: `N_3 G_3 = 1 - y_3 y_3^T`. -/
theorem restrictMat_inv_mul_shiftedGap {projection : Matrix (Fin 6) (Fin 6) ℝ}
    {weight : Fin 6 → ℝ} {value : ℝ} {triple : Finset (Fin 6)} (hcard : triple.card = 3)
    {tightVec : Fin 6 → ℝ} {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (htight : IsChartTightDirection projection weight value triple tightVec)
    (hpi : IsEBRowPseudoInverse (chartShiftedGap projection weight value) triple tightVec inv) :
    restrictMat hcard inv * restrictMat hcard (chartShiftedGap projection weight value)
      = 1 - atomMatrix (restrictVec hcard tightVec) := by
  rw [← restrictMat_mul_of_colSupport hcard
    (fun rowIndex colIndex hnot => hpi.support rowIndex colIndex (Or.inr hnot))]
  ext i j
  rw [restrictMat, Matrix.submatrix_apply,
    hpi.mul_shiftedGap_apply htight (tripleEmbed_mem hcard j) (tripleEmbed hcard i),
    Matrix.sub_apply, Matrix.one_apply, atomMatrix, Matrix.vecMulVec_apply]
  simp only [(tripleEmbed_injective hcard).eq_iff]
  rfl

/-! ## Part III: the ambient range bound -/

/-- **THE RANGE TERM IS NONPOSITIVE AT A FLAT DIRECTION UNDER THE STRICT FLOOR**:
`|r|^2 <= r^T N r` for the range part `r = P S y` of the slope image, by the Löwner bound of
the level block transported through the enumeration of the triple. -/
theorem ebRowRangeTerm_nonpos_of_flat (point : ChartPoint 6 3)
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = point.chart)
    (hcross : frameVᵀ * frameK = 0)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection point.chart point.weight (chartObjective point) triple
      tightVec)
    (hfloor : ∀ atomIndex, 0 < point.weight atomIndex + chartObjective point)
    {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
      triple tightVec inv)
    (hflat : chartFlatFunctional point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0
      tightVec = 0) :
    ebRowRangeTerm point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv tightVec
      ≤ 0 := by
  rw [ebRowRangeTerm_of_frames X hunitV hchartV hcross]
  obtain ⟨probe, hprobeDef⟩ : ∃ d : Fin 3 → ℝ, d = Xᵀ *ᵥ (frameKᵀ *ᵥ tightVec) := ⟨_, rfl⟩
  rw [← hprobeDef]
  -- the three-by-three data of the block
  have hV3 : restrictMat hcard point.chart
      = restrictRows hcard frameV * (restrictRows hcard frameV)ᵀ := by
    rw [← hchartV, restrictMat_frame_mul_transpose]
  have htight3 : (restrictRows hcard frameV * (restrictRows hcard frameV)ᵀ)
        *ᵥ restrictVec hcard tightVec
      = fun i => (point.weight (tripleEmbed hcard i) + chartObjective point)
        * restrictVec hcard tightVec i := by
    rw [← hV3]
    exact restrictMat_chart_mulVec_of_tight hcard htight
  have hunit3 := restrictVec_tight_dotProduct_self hcard htight
  have hsymm3 : (restrictMat hcard inv)ᵀ = restrictMat hcard inv := by
    rw [← restrictMat_transpose, hpi.symm]
  have hpsd3 := restrictMat_posSemidef hcard hpi.psd
  have hinv3 : restrictMat hcard inv
        * (restrictRows hcard frameV * (restrictRows hcard frameV)ᵀ
          - Matrix.diagonal fun i => point.weight (tripleEmbed hcard i) + chartObjective point)
      = 1 - atomMatrix (restrictVec hcard tightVec) := by
    rw [← hV3, ← restrictMat_shiftedGap, restrictMat_inv_mul_shiftedGap hcard htight hpi]
  have hfloor3 : ∀ i, 0 < point.weight (tripleEmbed hcard i) + chartObjective point :=
    fun i => hfloor _
  have hdet3 := isUnit_det_frameV_of_floor htight3 hunit3 hfloor3 hpsd3 hinv3
  -- flatness is the orthogonality `d . a = 0`
  have hprobe : probe ⬝ᵥ ((restrictRows hcard frameV)ᵀ *ᵥ restrictVec hcard tightVec) = 0 := by
    rw [← transpose_frame_mulVec_of_support hcard frameV htight.hasSupport, hprobeDef,
      dotProduct_mulVec_transpose]
    rw [chartFlatFunctional_of_frames hunitV hchartV hcross] at hflat
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hflat
    linarith
  have hbound := loewner_lower_bound htight3 hunit3 hsymm3 hpsd3 hinv3 hdet3 hprobe
  have hterm := dotProduct_diagonal_mulVec_nonneg
    (probe := ((restrictRows hcard frameV)ᵀ)⁻¹ *ᵥ probe) fun i => le_of_lt (hfloor3 i)
  -- the ambient pseudo-inverse form is the restricted one
  have hform : (frameV *ᵥ probe) ⬝ᵥ (inv *ᵥ (frameV *ᵥ probe))
      = (restrictRows hcard frameV *ᵥ probe)
        ⬝ᵥ (restrictMat hcard inv *ᵥ (restrictRows hcard frameV *ᵥ probe)) := by
    rw [dotProduct_comm, dotProduct_eq_restrict_of_support hcard (hpi.mulVec_support _),
      restrictVec_mulVec_of_colSupport hcard
        (fun rowIndex colIndex hnot => hpi.support rowIndex colIndex (Or.inr hnot)),
      restrictVec_frame_mulVec, dotProduct_comm]
  rw [hform]
  linarith

/-- **THE ROW AT THE OPTIMAL TEST VECTOR IS AT MOST THE CROSS TERM** at a flat direction under
the strict floor: the range term is nonpositive and the kernel form is nonnegative. -/
theorem ebRowBlockRow_optimal_le_crossTerm (point : ChartPoint 6 3)
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = point.chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection point.chart point.weight (chartObjective point) triple
      tightVec)
    (hfloor : ∀ atomIndex, 0 < point.weight atomIndex + chartObjective point)
    {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
      triple tightVec inv)
    (hflat : chartFlatFunctional point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0
      tightVec = 0) :
    ebRowBlockRow point (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0 tightVec
        (ebRowOptimalTestVec point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv
          tightVec)
      ≤ ebRowCrossTerm point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv
          tightVec := by
  have hrow := ebRowBlockRow_optimal_le point X hunitV hchartV hunitK hcross hpi
  have hrange := ebRowRangeTerm_nonpos_of_flat point X hunitV hchartV hcross hcard htight hfloor
    hpi hflat
  linarith

/-- **THE STRAIGHT COEFFICIENT AT THE OPTIMAL TEST VECTOR IS AT MOST THE CROSS TERM.** -/
theorem straightSecondCoefficient_optimal_le_crossTerm (point : ChartPoint 6 3)
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = point.chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0)
    {triple : Finset (Fin 6)} (hcard : triple.card = 3) {tightVec : Fin 6 → ℝ}
    (htight : IsChartTightDirection point.chart point.weight (chartObjective point) triple
      tightVec)
    (hfloor : ∀ atomIndex, 0 < point.weight atomIndex + chartObjective point)
    {inv : Matrix (Fin 6) (Fin 6) ℝ}
    (hpi : IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
      triple tightVec inv)
    (hflat : chartFlatFunctional point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0
      tightVec = 0) :
    straightSecondCoefficient point (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0 tightVec
        (ebRowOptimalTestVec point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv
          tightVec)
      ≤ ebRowCrossTerm point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) inv
          tightVec :=
  le_trans (straightSecondCoefficient_le_ebRowBlockRow point _ 0 tightVec _)
    (ebRowBlockRow_optimal_le_crossTerm point X hunitV hchartV hunitK hcross hcard htight hfloor
      hpi hflat)

/-- **THE ROW AVERAGE AT THE OPTIMAL TEST VECTORS IS AT MOST THE CROSS SUM** over an active
family of triples, with nonnegative multipliers, at a flat direction under the strict floor. -/
theorem ebRowAverage_optimal_le_crossSum (point : ChartPoint 6 3)
    {frameV frameK : Matrix (Fin 6) (Fin 3) ℝ} (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hunitV : frameVᵀ * frameV = 1) (hchartV : frameV * frameVᵀ = point.chart)
    (hunitK : frameKᵀ * frameK = 1) (hcross : frameVᵀ * frameK = 0)
    {family : Finset (Finset (Fin 6))} (hcard : ∀ triple ∈ family, triple.card = 3)
    {multiplier : Finset (Fin 6) → ℝ} (hnonneg : ∀ triple ∈ family, 0 ≤ multiplier triple)
    {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)}
    (htight : ∀ triple ∈ family,
      IsChartTightDirection point.chart point.weight (chartObjective point) triple
        (tightDir triple))
    (hfloor : ∀ atomIndex, 0 < point.weight atomIndex + chartObjective point)
    (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ)
    (hpi : ∀ triple ∈ family,
      IsEBRowPseudoInverse (chartShiftedGap point.chart point.weight (chartObjective point))
        triple (tightDir triple) (inv triple))
    (hflat : ∀ triple ∈ family,
      chartFlatFunctional point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0
        (tightDir triple) = 0) :
    ebRowAverage point family multiplier tightDir
        (fun triple => ebRowOptimalTestVec point.chart
          (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) (inv triple) (tightDir triple))
        (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ) 0
      ≤ ∑ triple ∈ family, multiplier triple
          * ebRowCrossTerm point.chart (frameK * X * frameVᵀ - frameV * Xᵀ * frameKᵀ)
            (inv triple) (tightDir triple) := by
  rw [ebRowAverage]
  refine Finset.sum_le_sum fun triple hmem => mul_le_mul_of_nonneg_left ?_ (hnonneg triple hmem)
  exact ebRowBlockRow_optimal_le_crossTerm point X hunitV hchartV hunitK hcross (hcard triple hmem)
    (htight triple hmem) hfloor (hpi triple hmem) (hflat triple hmem)

/-! ## Part IV: the cross-sum law and the rung -/

/-- **THE CROSS-SUM LAW, IN THE FAMILY FORM.**  At every crux with the annihilator package and
active count at most nine, there are two frames of the chart, a finite family of chart
directions in those frames, flat on every active block, and pseudo-inverse data of the shifted
gap at every active block, with a negative multiplier-weighted total of the cross terms
`- 2 k^T N r`. The hypotheses are those of `EBRowSumLawSixThree`, in the same order. The
existence of the pseudo-inverse data (a simple kernel of the shifted gap on every active
triple) is part of the existential. -/
def CrossSumNegSixThree : Prop :=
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
      ∃ (frameV frameK : Matrix (Fin 6) (Fin 3) ℝ) (count : ℕ)
        (dir : Fin count → Matrix (Fin 3) (Fin 3) ℝ)
        (inv : Finset (Fin 6) → Matrix (Fin 6) (Fin 6) ℝ),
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
          ∧ (∀ dirIndex : Fin count,
              ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                chartFlatFunctional (chartPointOfDesign crux.design).chart
                  (frameK * dir dirIndex * frameVᵀ - frameV * (dir dirIndex)ᵀ * frameKᵀ) 0
                  (tightDir triple) = 0)
          ∧ ∑ dirIndex : Fin count,
              ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
                multiplier triple
                  * ebRowCrossTerm (chartPointOfDesign crux.design).chart
                    (frameK * dir dirIndex * frameVᵀ - frameV * (dir dirIndex)ᵀ * frameKᵀ)
                    (inv triple) (tightDir triple) < 0

/-- **THE CROSS-SUM LAW GIVES THE `E_B` ROW-SUM LAW.**  The optimal test vectors of the family
serve: the row average of each member is at most its cross sum, because the range term of every
block is nonpositive at a flat direction under the strict floor of the crux. -/
theorem ebRowSumLawSixThree_of_crossSum (hlaw : CrossSumNegSixThree) : EBRowSumLawSixThree := by
  intro crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
    hcount
  obtain ⟨frameV, frameK, count, dir, inv, hunitV, hchartV, hunitK, hcross, hpi, hflat, htotal⟩ :=
    hlaw crux tightDir multiplier htight hassembly hannihilator hnonneg hmulSum hweightSum hcommute
      hcount
  have hfloor := crux.weight_add_value_pos_of_tightDir htight
  have hcard : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), triple.card = 3 :=
    fun triple hmem => ((mem_chartArgmaxFamily_iff _ triple).mp hmem).1
  refine ⟨count, fun dirIndex => frameK * dir dirIndex * frameVᵀ - frameV * (dir dirIndex)ᵀ * frameKᵀ,
    fun dirIndex triple => ebRowOptimalTestVec (chartPointOfDesign crux.design).chart
      (frameK * dir dirIndex * frameVᵀ - frameV * (dir dirIndex)ᵀ * frameKᵀ) (inv triple)
      (tightDir triple),
    fun dirIndex => ebRow_frameSkew_transpose (dir dirIndex),
    fun dirIndex triple hmem => ebRowOptimalTestVec_support (hpi triple hmem), hflat, ?_⟩
  calc ∑ dirIndex : Fin count,
        ebRowAverage (chartPointOfDesign crux.design)
          (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier tightDir
          (fun triple => ebRowOptimalTestVec (chartPointOfDesign crux.design).chart
            (frameK * dir dirIndex * frameVᵀ - frameV * (dir dirIndex)ᵀ * frameKᵀ) (inv triple)
            (tightDir triple))
          (frameK * dir dirIndex * frameVᵀ - frameV * (dir dirIndex)ᵀ * frameKᵀ) 0
      ≤ ∑ dirIndex : Fin count,
          ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
            multiplier triple
              * ebRowCrossTerm (chartPointOfDesign crux.design).chart
                (frameK * dir dirIndex * frameVᵀ - frameV * (dir dirIndex)ᵀ * frameKᵀ)
                (inv triple) (tightDir triple) :=
        Finset.sum_le_sum fun dirIndex _ =>
          ebRowAverage_optimal_le_crossSum (chartPointOfDesign crux.design) (dir dirIndex) hunitV
            hchartV hunitK hcross hcard hnonneg htight hfloor inv hpi (hflat dirIndex)
    _ < 0 := htotal

/-- **THE CROSS-SUM LAW GIVES THE FLAT-CRITICAL TRACE LAW.** -/
theorem flatCriticalTraceLawSixThree_of_crossSum (hlaw : CrossSumNegSixThree) :
    FlatCriticalTraceLawSixThree :=
  flatCriticalTraceLawSixThree_of_EBRowSum (ebRowSumLawSixThree_of_crossSum hlaw)

/-- **THE CROSS-SUM LAW GIVES THE FLAT-CRITICAL DESCENT LAW.** -/
theorem flatCriticalDescentLawSixThree_of_crossSum (hlaw : CrossSumNegSixThree) :
    FlatCriticalDescentLawSixThree :=
  flatCriticalDescentLawSixThree_of_EBRowSum (ebRowSumLawSixThree_of_crossSum hlaw)

/-- **THE AVERAGE LAW FROM THE CROSS-SUM LAW AND THE HIGH-COUNT LAW.** -/
theorem averageDescentLawSixThree_of_crossSum_of_highCount (hlaw : CrossSumNegSixThree)
    (hhigh : HighCountAverageDescentLawSixThree) : AverageDescentLawSixThree :=
  averageDescentLawSixThree_of_EBRowSum_of_highCount (ebRowSumLawSixThree_of_crossSum hlaw) hhigh

end Gtz
