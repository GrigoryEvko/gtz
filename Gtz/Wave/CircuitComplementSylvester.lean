import Gtz.Wave.CircuitComplementTransverseFloor
import Gtz.Wave.SymmetricCollapseFamily
import Gtz.Design.BalancedNormalForm

/-!
# The circuit complement is positive definite as soon as its determinant is

At the `K4` circuit incidence the three plane normals are a basis, and in that
basis the gap of the complement triple has a rigid shape.

* Each diagonal entry is a sum of TWO squared readings less one squared norm,
  and the height law bounds each of those two readings below by that same
  squared norm.
* Each off-diagonal entry is carried by a SINGLE circuit atom, because every
  other atom reads one of the two normals as zero.  Parseval then evaluates the
  norm term of that entry as the weighted square of the same single reading, so
  the entry is `(1 - weight)` times a product of two readings.

The two facts combine: the two-by-two leading minor is at least
`(1 - (1 - weight)^2)` times a positive product, hence strictly positive.  Only
the determinant is left, so the complement triple is positive definite exactly
when its gap determinant is positive.  At a tie no triple is positive definite,
so the gap determinant of the complement triple is nonpositive.
-/

namespace Gtz

open Matrix Finset

/-! ## 1. Parseval at two probes -/

/-- **PARSEVAL AT TWO PROBES.**  The weighted readings of two probes pair to the
inner product of the probes. -/
theorem sum_weight_mul_reading_mul_reading {m k : ℕ} (D : WeightedDesign m k)
    (left right : Fin k → ℝ) :
    ∑ c, D.weight c * (D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right) = left ⬝ᵥ right := by
  have hexpand : ∑ c, D.weight c * (D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right)
      = left ⬝ᵥ ((∑ c, D.weight c • atomMatrix (D.atom c)) *ᵥ right) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine (Finset.sum_congr rfl fun c _ => ?_).symm
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, atomMatrix, vecMulVec_mulVec_eq,
      dotProduct_smul, smul_eq_mul, dotProduct_comm left (D.atom c)]
    ring
  rw [hexpand, D.isParseval, Matrix.one_mulVec]

/-- **A SINGLE ATOM CARRIES A PAIRING.**  If every atom but one reads one of the
two probes as zero, the inner product of the probes is that atom's weighted
product of readings. -/
theorem dotProduct_eq_single_weighted_reading {m k : ℕ} (D : WeightedDesign m k)
    (left right : Fin k → ℝ) (single : Fin m)
    (hvanish : ∀ c : Fin m, c ≠ single →
      D.atom c ⬝ᵥ left = 0 ∨ D.atom c ⬝ᵥ right = 0) :
    left ⬝ᵥ right
      = D.weight single * (D.atom single ⬝ᵥ left) * (D.atom single ⬝ᵥ right) := by
  rw [← sum_weight_mul_reading_mul_reading D left right]
  refine Finset.sum_eq_single single (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ single) h)
  rcases hvanish c hc with h | h <;> rw [h] <;> ring

/-- **THE GAP IS A DIFFERENCE OF TWO WEIGHTED ATOM SUMS.**  Parseval rewrites
the gap of any subset without a chart: the members enter with the complementary
weight `1 - t`, and the outside atoms enter negatively with their own weight. -/
theorem subsetSum_sub_one_eq {m k : ℕ} (D : WeightedDesign m k) (C : Finset (Fin m)) :
    subsetSum D C - 1
      = (∑ c ∈ C, (1 - D.weight c) • atomMatrix (D.atom c))
        - ∑ c ∈ Cᶜ, D.weight c • atomMatrix (D.atom c) := by
  have hsplit := Finset.sum_add_sum_compl C (fun c => D.weight c • atomMatrix (D.atom c))
  have hin : ∑ c ∈ C, (1 - D.weight c) • atomMatrix (D.atom c)
      = (∑ c ∈ C, atomMatrix (D.atom c)) - ∑ c ∈ C, D.weight c • atomMatrix (D.atom c) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [sub_smul, one_smul]
  rw [subsetSum, ← D.isParseval, ← hsplit, hin]
  abel

/-! ## 2. The bilinear gap form of a triple -/

/-- The gap form of a three-label subset, read at two probes. -/
theorem gap_form_triple_pair {m : ℕ} (D : WeightedDesign m 3) {first second third : Fin m}
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third)
    (left right : Fin 3 → ℝ) :
    left ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ right)
      = (D.atom first ⬝ᵥ left) * (D.atom first ⬝ᵥ right)
        + (D.atom second ⬝ᵥ left) * (D.atom second ⬝ᵥ right)
        + (D.atom third ⬝ᵥ left) * (D.atom third ⬝ᵥ right) - left ⬝ᵥ right := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, subsetSum,
    Matrix.sum_mulVec, dotProduct_sum, Finset.sum_insert (by simp [hfs, hft]),
    Finset.sum_insert (by simp [hst]), Finset.sum_singleton]
  have hterm : ∀ c : Fin m, left ⬝ᵥ (atomMatrix (D.atom c) *ᵥ right)
      = (D.atom c ⬝ᵥ left) * (D.atom c ⬝ᵥ right) := by
    intro c
    rw [atomMatrix, vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul,
      dotProduct_comm left (D.atom c)]
    ring
  rw [hterm, hterm, hterm]
  ring

/-! ## 3. The normal frame of a `K4` circuit incidence -/

/-- The three plane normals of a dominating triple, as the rows of a matrix. -/
noncomputable def normalRows {m : ℕ} (D : WeightedDesign m 3) (baseA baseB baseC : Fin m) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![bracketNormal (D.atom baseB) (D.atom baseC),
    bracketNormal (D.atom baseA) (D.atom baseC),
    bracketNormal (D.atom baseA) (D.atom baseB)]

/-- **THE NORMAL FRAME IS A BASIS.**  Its determinant is minus the square of the
bracket of the three base atoms. -/
theorem normalRows_det {m : ℕ} (D : WeightedDesign m 3) (baseA baseB baseC : Fin m) :
    (normalRows D baseA baseB baseC).det
      = -(tripleBracket (D.atom baseA) (D.atom baseB) (D.atom baseC)) ^ 2 := by
  simp only [normalRows, tripleBracket_eq, bracketNormal, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring


/-- The entries of a congruence by the normal frame are the gap readings. -/
theorem normalRows_congruence_entry {m : ℕ} (D : WeightedDesign m 3)
    (baseA baseB baseC : Fin m) (gapMat : Matrix (Fin 3) (Fin 3) ℝ) (row column : Fin 3) :
    (normalRows D baseA baseB baseC * gapMat
        * (normalRows D baseA baseB baseC)ᵀ) row column
      = (normalRows D baseA baseB baseC row)
        ⬝ᵥ (gapMat *ᵥ (normalRows D baseA baseB baseC column)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

/-! ## 4. The complement triple is positive definite as soon as its determinant is -/

/-- **THE SYLVESTER KILL OF A `K4` CIRCUIT INCIDENCE.**  In the frame of the
three plane normals the complement triple has positive diagonal and positive
two-by-two leading minor, both without any hypothesis on the determinant.  Hence
a positive gap determinant makes the complement triple a STRICT dominator. -/
theorem complementTriple_posDef_of_gapDet_pos (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D)
    {baseA baseB baseC circuitAB circuitAC circuitBC : Fin 6}
    (hAB : baseA ≠ baseB) (hAC : baseA ≠ baseC) (hBC : baseB ≠ baseC)
    (hAx : baseA ≠ circuitAB) (hBx : baseB ≠ circuitAB) (hCx : baseC ≠ circuitAB)
    (hAy : baseA ≠ circuitAC) (hBy : baseB ≠ circuitAC) (hCy : baseC ≠ circuitAC)
    (hAz : baseA ≠ circuitBC) (hBz : baseB ≠ circuitBC) (hCz : baseC ≠ circuitBC)
    (hxy : circuitAB ≠ circuitAC) (hxz : circuitAB ≠ circuitBC)
    (hyz : circuitAC ≠ circuitBC)
    (hcompl : ({baseA, baseB, baseC} : Finset (Fin 6))ᶜ
      = {circuitAB, circuitAC, circuitBC})
    (hbase : tripleBracket (D.atom baseA) (D.atom baseB) (D.atom baseC) ≠ 0)
    (hplaneAC : tripleBracket (D.atom baseA) (D.atom baseC) (D.atom circuitAC) = 0)
    (hplaneBC : tripleBracket (D.atom baseB) (D.atom baseC) (D.atom circuitBC) = 0)
    (hfanACx : Dominates D {baseA, baseC, circuitAB})
    (hfanACz : Dominates D {baseA, baseC, circuitBC})
    (hfanBCx : Dominates D {baseB, baseC, circuitAB})
    (hfanBCy : Dominates D {baseB, baseC, circuitAC})
    (hdetHyp : 0 < (subsetSum D {circuitAB, circuitAC, circuitBC} - 1).det) :
    (subsetSum D {circuitAB, circuitAC, circuitBC} - 1).PosDef := by
  classical
  set gapMat := subsetSum D {circuitAB, circuitAC, circuitBC} - 1 with hgapMat
  have hdet : 0 < gapMat.det := hdetHyp
  set rows := normalRows D baseA baseB baseC with hrows
  have hfirstNormal : rows 0 = bracketNormal (D.atom baseB) (D.atom baseC) := rfl
  have hsecondNormal : rows 1 = bracketNormal (D.atom baseA) (D.atom baseC) := rfl
  -- the six vanishing readings
  have hBfirst : D.atom baseB ⬝ᵥ rows 0 = 0 := by
    rw [hfirstNormal, dotProduct_comm]; exact bracketNormal_dotProduct_left _ _
  have hCfirst : D.atom baseC ⬝ᵥ rows 0 = 0 := by
    rw [hfirstNormal, dotProduct_comm]; exact bracketNormal_dotProduct_right _ _
  have hAsecond : D.atom baseA ⬝ᵥ rows 1 = 0 := by
    rw [hsecondNormal, dotProduct_comm]; exact bracketNormal_dotProduct_left _ _
  have hCsecond : D.atom baseC ⬝ᵥ rows 1 = 0 := by
    rw [hsecondNormal, dotProduct_comm]; exact bracketNormal_dotProduct_right _ _
  have hZfirst : D.atom circuitBC ⬝ᵥ rows 0 = 0 := by
    rw [hfirstNormal, dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact hplaneBC
  have hYsecond : D.atom circuitAC ⬝ᵥ rows 1 = 0 := by
    rw [hsecondNormal, dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact hplaneAC
  -- the four height floors
  have hXfirst := sq_reading_ge_of_dominates_of_orthogonal D hBC hBx hCx hfanBCx
    hBfirst hCfirst
  have hYfirst := sq_reading_ge_of_dominates_of_orthogonal D hBC hBy hCy hfanBCy
    hBfirst hCfirst
  have hXsecond := sq_reading_ge_of_dominates_of_orthogonal D hAC hAx hCx hfanACx
    hAsecond hCsecond
  have hZsecond := sq_reading_ge_of_dominates_of_orthogonal D hAC hAz hCz hfanACz
    hAsecond hCsecond
  -- the two normals are nonzero
  have hnormPos : ∀ index : Fin 3, index = 0 ∨ index = 1 →
      0 < rows index ⬝ᵥ rows index := by
    intro index hindex
    have hne : rows index ≠ 0 := by
      rcases hindex with rfl | rfl
      · rw [hfirstNormal]
        exact bracketNormal_ne_zero_of_not_parallel _ _
          (atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprimitive baseB)
          (fun ratio => hprimitive baseB baseC ratio hBC)
      · rw [hsecondNormal]
        exact bracketNormal_ne_zero_of_not_parallel _ _
          (atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprimitive baseA)
          (fun ratio => hprimitive baseA baseC ratio hAC)
    rcases (dotProduct_self_nonneg (rows index)).lt_or_eq with hpos | hzero
    · exact hpos
    · exact absurd (eq_zero_of_dotProduct_self_eq_zero hzero.symm) hne
  have hfirstNorm := hnormPos 0 (Or.inl rfl)
  have hsecondNorm := hnormPos 1 (Or.inr rfl)
  -- the single circuit atom carries the pairing of the two normals
  have hpair : rows 0 ⬝ᵥ rows 1
      = D.weight circuitAB * (D.atom circuitAB ⬝ᵥ rows 0)
        * (D.atom circuitAB ⬝ᵥ rows 1) := by
    refine dotProduct_eq_single_weighted_reading D _ _ circuitAB ?_
    intro label hlabel
    have hmem : label ∈ ({baseA, baseB, baseC} : Finset (Fin 6))
        ∨ label ∈ ({circuitAB, circuitAC, circuitBC} : Finset (Fin 6)) := by
      by_cases hcase : label ∈ ({baseA, baseB, baseC} : Finset (Fin 6))
      · exact Or.inl hcase
      · exact Or.inr (hcompl ▸ Finset.mem_compl.mpr hcase)
    rcases hmem with hin | hin
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with rfl | rfl | rfl
      · exact Or.inr hAsecond
      · exact Or.inl hBfirst
      · exact Or.inl hCfirst
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with rfl | rfl | rfl
      · exact absurd rfl hlabel
      · exact Or.inr hYsecond
      · exact Or.inl hZfirst
  -- the congruence by the normal frame
  have hgapSym : gapMatᵀ = gapMat := by
    rw [hgapMat, Matrix.transpose_sub, Matrix.transpose_one, subsetSum_transpose]
  have hframeSym : (rows * gapMat * rowsᵀ)ᵀ = rows * gapMat * rowsᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hgapSym, Matrix.mul_assoc]
  have hframeHerm : (rows * gapMat * rowsᵀ).IsHermitian := by
    unfold Matrix.IsHermitian
    ext row column
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact congrFun (congrFun hframeSym row) column
  have hentry : ∀ row column : Fin 3,
      (rows * gapMat * rowsᵀ) row column = rows row ⬝ᵥ (gapMat *ᵥ rows column) := by
    intro row column
    rw [hrows]
    exact normalRows_congruence_entry D baseA baseB baseC gapMat row column
  -- the two diagonal entries and the off-diagonal entry
  have hdiag00 : (rows * gapMat * rowsᵀ) 0 0
      = (D.atom circuitAB ⬝ᵥ rows 0) ^ 2 + (D.atom circuitAC ⬝ᵥ rows 0) ^ 2
        - rows 0 ⬝ᵥ rows 0 := by
    rw [hentry 0 0, hgapMat, gap_form_triple_pair D hxy hxz hyz, hZfirst]
    ring
  have hdiag11 : (rows * gapMat * rowsᵀ) 1 1
      = (D.atom circuitAB ⬝ᵥ rows 1) ^ 2 + (D.atom circuitBC ⬝ᵥ rows 1) ^ 2
        - rows 1 ⬝ᵥ rows 1 := by
    rw [hentry 1 1, hgapMat, gap_form_triple_pair D hxy hxz hyz, hYsecond]
    ring
  have hoff01 : (rows * gapMat * rowsᵀ) 0 1
      = (1 - D.weight circuitAB) * (D.atom circuitAB ⬝ᵥ rows 0)
        * (D.atom circuitAB ⬝ᵥ rows 1) := by
    rw [hentry 0 1, hgapMat, gap_form_triple_pair D hxy hxz hyz, hYsecond, hZfirst,
      hpair]
    ring
  -- the circuit weight is strictly between zero and one
  have hweightPos : 0 < D.weight circuitAB := D.weight_pos _
  have hweightLt : D.weight circuitAB < 1 := by
    have hpairSum : D.weight circuitAB + D.weight baseA
        = ∑ label ∈ ({circuitAB, baseA} : Finset (Fin 6)), D.weight label :=
      (Finset.sum_pair (Ne.symm hAx)).symm
    have hle : ∑ label ∈ ({circuitAB, baseA} : Finset (Fin 6)), D.weight label
        ≤ ∑ label, D.weight label :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun label _ _ => (D.weight_pos label).le)
    have hbasePos : 0 < D.weight baseA := D.weight_pos _
    rw [D.weight_sum_one] at hle
    linarith
  -- the two leading minors
  have hreadFirstPos : 0 < (D.atom circuitAB ⬝ᵥ rows 0) ^ 2 :=
    lt_of_lt_of_le hfirstNorm hXfirst
  have hreadSecondPos : 0 < (D.atom circuitAB ⬝ᵥ rows 1) ^ 2 :=
    lt_of_lt_of_le hsecondNorm hXsecond
  have hminor00 : 0 < (rows * gapMat * rowsᵀ) 0 0 := by rw [hdiag00]; linarith
  have hminor11 : 0 < (rows * gapMat * rowsᵀ) 1 1 := by rw [hdiag11]; linarith
  have hge00 : (D.atom circuitAB ⬝ᵥ rows 0) ^ 2 ≤ (rows * gapMat * rowsᵀ) 0 0 := by
    rw [hdiag00]; linarith
  have hge11 : (D.atom circuitAB ⬝ᵥ rows 1) ^ 2 ≤ (rows * gapMat * rowsᵀ) 1 1 := by
    rw [hdiag11]; linarith
  have hminorTwo : 0 < (rows * gapMat * rowsᵀ) 0 0 * (rows * gapMat * rowsᵀ) 1 1
      - (rows * gapMat * rowsᵀ) 0 1 ^ 2 := by
    have hprod : (D.atom circuitAB ⬝ᵥ rows 0) ^ 2 * (D.atom circuitAB ⬝ᵥ rows 1) ^ 2
        ≤ (rows * gapMat * rowsᵀ) 0 0 * (rows * gapMat * rowsᵀ) 1 1 :=
      mul_le_mul hge00 hge11 (le_of_lt hreadSecondPos) (le_of_lt hminor00)
    have hsquare : (rows * gapMat * rowsᵀ) 0 1 ^ 2
        = (1 - D.weight circuitAB) ^ 2 * ((D.atom circuitAB ⬝ᵥ rows 0) ^ 2
          * (D.atom circuitAB ⬝ᵥ rows 1) ^ 2) := by
      rw [hoff01]; ring
    have hfactor : (1 - D.weight circuitAB) ^ 2 < 1 := by nlinarith
    nlinarith [mul_pos hreadFirstPos hreadSecondPos]
  -- the determinant of the congruence
  have hrowsDetNe : rows.det ≠ 0 := by
    rw [hrows, normalRows_det D baseA baseB baseC]
    simpa using pow_ne_zero 2 hbase
  have hframeDet : (rows * gapMat * rowsᵀ).det = rows.det ^ 2 * gapMat.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hdetPos : 0 < (rows * gapMat * rowsᵀ).det := by
    rw [hframeDet]
    have hsq : 0 < rows.det ^ 2 := by positivity
    exact mul_pos hsq hdet
  have hframePosDef : (rows * gapMat * rowsᵀ).PosDef :=
    (posDef_fin_three_iff hframeHerm).mpr ⟨hminor00, hminorTwo, hdetPos⟩
  -- transport the positivity through the congruence
  have hunit : IsUnit (rowsᵀ).det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hrowsDetNe
  have hcongr : ((rowsᵀ)ᵀ * gapMat * rowsᵀ).PosDef ↔ gapMat.PosDef :=
    posDef_congruence_iff hunit
  rw [Matrix.transpose_transpose] at hcongr
  exact hcongr.mp hframePosDef

/-- **AT A TIE THE CIRCUIT COMPLEMENT HAS NONPOSITIVE GAP DETERMINANT.**  A tie
has no strict dominator, so the positive-definiteness above is impossible.  This
is a new sign constraint on the `K4` branch of the three-branch atlas: the
complement of the dominating triple carries the whole obstruction in one
determinant. -/
theorem complementTriple_gapDet_nonpos_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprimitive : IsPrimitiveDesign D)
    {baseA baseB baseC circuitAB circuitAC circuitBC : Fin 6}
    (hAB : baseA ≠ baseB) (hAC : baseA ≠ baseC) (hBC : baseB ≠ baseC)
    (hAx : baseA ≠ circuitAB) (hBx : baseB ≠ circuitAB) (hCx : baseC ≠ circuitAB)
    (hAy : baseA ≠ circuitAC) (hBy : baseB ≠ circuitAC) (hCy : baseC ≠ circuitAC)
    (hAz : baseA ≠ circuitBC) (hBz : baseB ≠ circuitBC) (hCz : baseC ≠ circuitBC)
    (hxy : circuitAB ≠ circuitAC) (hxz : circuitAB ≠ circuitBC)
    (hyz : circuitAC ≠ circuitBC)
    (hcompl : ({baseA, baseB, baseC} : Finset (Fin 6))ᶜ
      = {circuitAB, circuitAC, circuitBC})
    (hbase : tripleBracket (D.atom baseA) (D.atom baseB) (D.atom baseC) ≠ 0)
    (hplaneAC : tripleBracket (D.atom baseA) (D.atom baseC) (D.atom circuitAC) = 0)
    (hplaneBC : tripleBracket (D.atom baseB) (D.atom baseC) (D.atom circuitBC) = 0)
    (hfanACx : Dominates D {baseA, baseC, circuitAB})
    (hfanACz : Dominates D {baseA, baseC, circuitBC})
    (hfanBCx : Dominates D {baseB, baseC, circuitAB})
    (hfanBCy : Dominates D {baseB, baseC, circuitAC}) :
    (subsetSum D {circuitAB, circuitAC, circuitBC} - 1).det ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hposDef := complementTriple_posDef_of_gapDet_pos D hprimitive hAB hAC hBC
    hAx hBx hCx hAy hBy hCy hAz hBz hCz hxy hxz hyz hcompl hbase hplaneAC
    hplaneBC hfanACx hfanACz hfanBCx hfanBCy hpos
  have hcard : ({circuitAB, circuitAC, circuitBC} : Finset (Fin 6)).card = 3 := by
    simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]
  exact htie.2 {circuitAB, circuitAC, circuitBC} hcard hposDef

end Gtz
