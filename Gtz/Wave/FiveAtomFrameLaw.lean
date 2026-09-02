/-
# The five-atom frame law

This module lands the law of ledger addendum forty-five. Fix a design of size
six and rank three, a value `v`, an atom `d`, and a vector `ν` that vanishes at
`d` and is positive at the other five atoms. Put

    θ = Σ_c ν_c (t_c + v),      F = Σ_c ν_c t_c g_c g_cᵀ.

If `0 < θ` and `F − θ • 1` is positive definite, then the chart objective is
strictly above `v` (`lt_chartObjective_of_fiveFrame`). At a crux the objective
equals the value, so `F − θ • 1` is never positive definite there
(`SixThreeCrux.fiveFrame_not_posDef`), and one of its three leading minors is
nonpositive (`SixThreeCrux.fiveFrame_leadingMinor_nonpos`).

## The argument

The five atoms `h_c = √(θ t_c / (t_c + v)) · (Rᵀ g_c)` with the weights
`w_c = ν_c (t_c + v) / θ` form a Parseval design of size five
(`fiveFrameDesign`), where `R` is the congruence with `Rᵀ F R = 1` of
`exists_congruence_to_one`. The proved case `GtzWeighted 5 3`
(`gtzWeighted_of_le_five`) gives a triple `C` of the five atoms whose unweighted
sum dominates the identity. Pulled back through `R`, this is the Loewner bound
`θ • S ⪰ F` for the shifted subset sum `S = Σ_{c ∈ C} (t_c / (t_c + v)) g_c g_cᵀ`
(`exists_posDef_shiftedSubsetSum_of_fiveFrame`). Since `F ≻ θ • 1`, the shifted
sum satisfies `S − 1 ≻ 0`.

The shifted sum is `Mᵀ M` for the square matrix `M` with rows
`√(t_c / (t_c + v)) g_c`, and `Mᵀ M − 1 ≻ 0` holds iff `M Mᵀ − 1 ≻ 0`
(`posDef_transpose_mul_sub_one_comm`). The matrix `M Mᵀ − 1` is the chart gap
block of `C` shifted by `v`, congruated by the diagonal of `√(t_c + v)`
(`diagonal_mul_gapBlock`). So the gap block minus `v • 1` is positive definite,
and `value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective`
puts the value below the chart objective.

## What is consumed

The law consumes the argmax condition of the crux on every triple of the five
atoms at the same time, through the proved `(5,3)` case. The uniform `ν` is the
deflation of `exists_deflatedGapBound` at the level `v`. The sum of `ν` is not
a hypothesis: the law is invariant under a positive scale of `ν`.
-/
import Gtz.Wave.PairAveragingLaw
import Gtz.Reduction.Reductions
import Gtz.Reduction.SplitTransfer
import Gtz.Reduction.Naimark
import Gtz.LinAlg.PsdKit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

variable {activeIndex : Type*}

/-! ### The frame, its level, and the shifted subset sum -/

/-- The frame `Σ_c ν_c t_c g_c g_cᵀ` of a design under the vector `ν`. -/
noncomputable def fiveFrame (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ atomIndex, (nu atomIndex * design.weight atomIndex) • atomMatrix (design.atom atomIndex)

/-- The level `Σ_c ν_c (t_c + v)` of the frame at the value `v`. -/
noncomputable def fiveFrameLevel (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ) (value : ℝ) :
    ℝ :=
  ∑ atomIndex, nu atomIndex * (design.weight atomIndex + value)

/-- The shifted subset sum `Σ_{c ∈ S} (t_c / (t_c + v)) g_c g_cᵀ`. -/
noncomputable def shiftedSubsetSum (design : WeightedDesign 6 3) (value : ℝ)
    (selected : Finset (Fin 6)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ atomIndex ∈ selected,
    (design.weight atomIndex / (design.weight atomIndex + value)) • atomMatrix (design.atom atomIndex)

theorem fiveFrame_transpose (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ) :
    (fiveFrame design nu)ᵀ = fiveFrame design nu := by
  rw [fiveFrame, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun atomIndex _ => by
    rw [Matrix.transpose_smul, transpose_eq_of_isHermitian (posSemidef_atomMatrix _).1]

theorem shiftedSubsetSum_transpose (design : WeightedDesign 6 3) (value : ℝ)
    (selected : Finset (Fin 6)) :
    (shiftedSubsetSum design value selected)ᵀ = shiftedSubsetSum design value selected := by
  rw [shiftedSubsetSum, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun atomIndex _ => by
    rw [Matrix.transpose_smul, transpose_eq_of_isHermitian (posSemidef_atomMatrix _).1]

/-- The frame is the sum over the five atoms off `dropIndex` when `ν` vanishes there. -/
theorem fiveFrame_eq_sum_succAbove (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ)
    (dropIndex : Fin 6) (hdrop : nu dropIndex = 0) :
    fiveFrame design nu
      = ∑ survivor : Fin 5, (nu (dropIndex.succAbove survivor)
          * design.weight (dropIndex.succAbove survivor))
          • atomMatrix (design.atom (dropIndex.succAbove survivor)) := by
  have hsplit := Fin.sum_univ_succAbove
    (fun atomIndex => (nu atomIndex * design.weight atomIndex) • atomMatrix (design.atom atomIndex))
    dropIndex
  rw [hdrop, zero_mul, zero_smul, zero_add] at hsplit
  exact hsplit

/-- The level is the sum over the five atoms off `dropIndex` when `ν` vanishes there. -/
theorem fiveFrameLevel_eq_sum_succAbove (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ)
    (value : ℝ) (dropIndex : Fin 6) (hdrop : nu dropIndex = 0) :
    fiveFrameLevel design nu value
      = ∑ survivor : Fin 5, nu (dropIndex.succAbove survivor)
          * (design.weight (dropIndex.succAbove survivor) + value) := by
  have hsplit := Fin.sum_univ_succAbove
    (fun atomIndex => nu atomIndex * (design.weight atomIndex + value)) dropIndex
  rw [hdrop, zero_mul, zero_add] at hsplit
  exact hsplit

/-! ### The five-atom design -/

/-- **The five-atom design.** The five atoms off `dropIndex`, rescaled by
`√(θ t_c / (t_c + v))` and congruated by `Rᵀ`, with the weights `ν_c (t_c + v) / θ`.
Parseval conjugates exactly through `Rᵀ F R = 1`. -/
noncomputable def fiveFrameDesign (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ) (value : ℝ)
    (dropIndex : Fin 6) (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hdrop : nu dropIndex = 0)
    (hnuPos : ∀ survivor : Fin 5, 0 < nu (dropIndex.succAbove survivor))
    (hshift : ∀ survivor : Fin 5, 0 < design.weight (dropIndex.succAbove survivor) + value)
    (hlevel : 0 < fiveFrameLevel design nu value)
    (hcongruence : congruenceᵀ * fiveFrame design nu * congruence = 1) :
    WeightedDesign 5 3 where
  atom survivor := Real.sqrt (fiveFrameLevel design nu value
      * design.weight (dropIndex.succAbove survivor)
      / (design.weight (dropIndex.succAbove survivor) + value))
    • (congruenceᵀ *ᵥ design.atom (dropIndex.succAbove survivor))
  weight survivor := nu (dropIndex.succAbove survivor)
    * (design.weight (dropIndex.succAbove survivor) + value) / fiveFrameLevel design nu value
  weight_pos survivor := div_pos (mul_pos (hnuPos survivor) (hshift survivor)) hlevel
  weight_sum_one := by
    rw [← Finset.sum_div, ← fiveFrameLevel_eq_sum_succAbove design nu value dropIndex hdrop]
    exact div_self hlevel.ne'
  isParseval := by
    have hterm : ∀ survivor : Fin 5,
        (nu (dropIndex.succAbove survivor)
            * (design.weight (dropIndex.succAbove survivor) + value)
            / fiveFrameLevel design nu value)
          • atomMatrix (Real.sqrt (fiveFrameLevel design nu value
              * design.weight (dropIndex.succAbove survivor)
              / (design.weight (dropIndex.succAbove survivor) + value))
            • (congruenceᵀ *ᵥ design.atom (dropIndex.succAbove survivor)))
        = (nu (dropIndex.succAbove survivor) * design.weight (dropIndex.succAbove survivor))
          • (congruenceᵀ * atomMatrix (design.atom (dropIndex.succAbove survivor))
            * congruence) := by
      intro survivor
      have hshiftPos := hshift survivor
      have hweightPos := design.weight_pos (dropIndex.succAbove survivor)
      have hlevelNe := hlevel.ne'
      have hshiftNe := hshiftPos.ne'
      rw [atomMatrix_smul, Real.sq_sqrt (div_pos (mul_pos hlevel hweightPos) hshiftPos).le,
        smul_smul, ← transpose_mul_atomMatrix_mul]
      congr 1
      field_simp
    rw [Finset.sum_congr rfl fun survivor _ => hterm survivor]
    have hconjugate : ∑ survivor : Fin 5,
          (nu (dropIndex.succAbove survivor) * design.weight (dropIndex.succAbove survivor))
            • (congruenceᵀ * atomMatrix (design.atom (dropIndex.succAbove survivor))
              * congruence)
        = congruenceᵀ * (∑ survivor : Fin 5,
            (nu (dropIndex.succAbove survivor) * design.weight (dropIndex.succAbove survivor))
              • atomMatrix (design.atom (dropIndex.succAbove survivor))) * congruence := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun survivor _ => by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hconjugate, ← fiveFrame_eq_sum_succAbove design nu dropIndex hdrop, hcongruence]

/-- A subset sum read through the order embedding of a subset of the right size. -/
theorem subsetSum_eq_sum_orderEmbOfFin {size rank : ℕ} (design : WeightedDesign size rank)
    (selected : Finset (Fin size)) (hcard : selected.card = rank) :
    subsetSum design selected
      = ∑ index : Fin rank, atomMatrix (design.atom (selected.orderEmbOfFin hcard index)) := by
  rw [subsetSum]
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ selected hcard]
  rw [Finset.sum_image fun _ _ _ _ hab => (selected.orderEmbOfFin hcard).injective hab]

/-- The subset sum of the five-atom design is the congruated, scaled shifted subset sum
over the image of the surviving indices. -/
theorem subsetSum_fiveFrameDesign (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ) (value : ℝ)
    (dropIndex : Fin 6) (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hdrop : nu dropIndex = 0)
    (hnuPos : ∀ survivor : Fin 5, 0 < nu (dropIndex.succAbove survivor))
    (hshift : ∀ survivor : Fin 5, 0 < design.weight (dropIndex.succAbove survivor) + value)
    (hlevel : 0 < fiveFrameLevel design nu value)
    (hcongruence : congruenceᵀ * fiveFrame design nu * congruence = 1)
    (selected : Finset (Fin 5)) :
    subsetSum (fiveFrameDesign design nu value dropIndex congruence hdrop hnuPos hshift hlevel
        hcongruence) selected
      = congruenceᵀ * (fiveFrameLevel design nu value
          • shiftedSubsetSum design value (selected.image dropIndex.succAbove)) * congruence := by
  rw [subsetSum, shiftedSubsetSum,
    Finset.sum_image fun _ _ _ _ hab => Fin.succAbove_right_injective hab, Finset.smul_sum,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun survivor _ => ?_
  have hshiftPos := hshift survivor
  have hweightPos := design.weight_pos (dropIndex.succAbove survivor)
  show atomMatrix (Real.sqrt (fiveFrameLevel design nu value
      * design.weight (dropIndex.succAbove survivor)
      / (design.weight (dropIndex.succAbove survivor) + value))
    • (congruenceᵀ *ᵥ design.atom (dropIndex.succAbove survivor))) = _
  rw [atomMatrix_smul, Real.sq_sqrt (div_pos (mul_pos hlevel hweightPos) hshiftPos).le,
    ← transpose_mul_atomMatrix_mul, smul_smul, Matrix.mul_smul, Matrix.smul_mul, mul_div_assoc]

/-! ### The transport through the proved `(5,3)` case -/

/-- **The Loewner transport.** A positive definite `F − θ • 1` gives a triple of the five
atoms off `dropIndex` whose shifted subset sum is strictly above the identity. -/
theorem exists_posDef_shiftedSubsetSum_of_fiveFrame (design : WeightedDesign 6 3)
    (nu : Fin 6 → ℝ) (value : ℝ) (dropIndex : Fin 6) (hdrop : nu dropIndex = 0)
    (hnuPos : ∀ survivor : Fin 5, 0 < nu (dropIndex.succAbove survivor))
    (hshift : ∀ survivor : Fin 5, 0 < design.weight (dropIndex.succAbove survivor) + value)
    (hlevel : 0 < fiveFrameLevel design nu value)
    (hpd : (fiveFrame design nu - fiveFrameLevel design nu value • 1).PosDef) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ dropIndex ∉ selected
      ∧ (shiftedSubsetSum design value selected - 1).PosDef := by
  have hframePosDef : (fiveFrame design nu).PosDef := by
    have hsum := Matrix.PosDef.add hpd (Matrix.PosDef.smul Matrix.PosDef.one hlevel)
    rwa [sub_add_cancel] at hsum
  obtain ⟨congruence, hdet, hcongruence⟩ := exists_congruence_to_one hframePosDef
  obtain ⟨chosen, hcard, hdominates⟩ := gtzWeighted_of_le_five 5 3 (by norm_num) (le_refl 5)
    (fiveFrameDesign design nu value dropIndex congruence hdrop hnuPos hshift hlevel hcongruence)
  refine ⟨chosen.image dropIndex.succAbove, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hcard]
  · intro hmem
    obtain ⟨survivor, _, hsurvivor⟩ := Finset.mem_image.mp hmem
    exact Fin.succAbove_ne dropIndex survivor hsurvivor
  · have hgapForm : subsetSum (fiveFrameDesign design nu value dropIndex congruence hdrop hnuPos
          hshift hlevel hcongruence) chosen - 1
        = congruenceᵀ * (fiveFrameLevel design nu value
            • shiftedSubsetSum design value (chosen.image dropIndex.succAbove)
            - fiveFrame design nu) * congruence := by
      rw [subsetSum_fiveFrameDesign, Matrix.mul_sub, Matrix.sub_mul, hcongruence]
    rw [Dominates, hgapForm] at hdominates
    have hsymmetric : (fiveFrameLevel design nu value
          • shiftedSubsetSum design value (chosen.image dropIndex.succAbove)
          - fiveFrame design nu)ᵀ
        = fiveFrameLevel design nu value
            • shiftedSubsetSum design value (chosen.image dropIndex.succAbove)
            - fiveFrame design nu := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, shiftedSubsetSum_transpose,
        fiveFrame_transpose]
    have htransported : (fiveFrameLevel design nu value
          • shiftedSubsetSum design value (chosen.image dropIndex.succAbove)
          - fiveFrame design nu).PosSemidef :=
      (posSemidef_congr_right hsymmetric hdet).mpr hdominates
    have hstrict : (fiveFrameLevel design nu value
          • shiftedSubsetSum design value (chosen.image dropIndex.succAbove)
          - fiveFrameLevel design nu value • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
      have hsum := Matrix.PosDef.add_posSemidef hpd htransported
      have hrewrite : fiveFrame design nu - fiveFrameLevel design nu value • (1 : Matrix (Fin 3) (Fin 3) ℝ)
            + (fiveFrameLevel design nu value
              • shiftedSubsetSum design value (chosen.image dropIndex.succAbove)
              - fiveFrame design nu)
          = fiveFrameLevel design nu value
              • shiftedSubsetSum design value (chosen.image dropIndex.succAbove)
              - fiveFrameLevel design nu value • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        abel
      rwa [hrewrite] at hsum
    have hscaled := Matrix.PosDef.smul hstrict (inv_pos.mpr hlevel)
    rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hlevel.ne', one_smul, one_smul]
      at hscaled

/-! ### From the shifted subset sum to the chart gap block -/

/-- The row matrix of a triple: the rows `√(t_c / (t_c + v)) g_c`. -/
noncomputable def shiftedRows (design : WeightedDesign 6 3) (value : ℝ) (pick : Fin 3 → Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun index coord =>
    Real.sqrt (design.weight (pick index) / (design.weight (pick index) + value))
      * design.atom (pick index) coord

/-- The shifted subset sum of a triple is `Mᵀ M` for its row matrix. -/
theorem transpose_mul_shiftedRows (design : WeightedDesign 6 3) (value : ℝ)
    (selected : Finset (Fin 6)) (hcard : selected.card = 3)
    (hshift : ∀ atomIndex ∈ selected, 0 < design.weight atomIndex + value) :
    (shiftedRows design value (selected.orderEmbOfFin hcard))ᵀ
        * shiftedRows design value (selected.orderEmbOfFin hcard)
      = shiftedSubsetSum design value selected := by
  rw [shiftedSubsetSum]
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ selected hcard]
  rw [Finset.sum_image fun _ _ _ _ hab => (selected.orderEmbOfFin hcard).injective hab]
  ext left right
  simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftedRows, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun index _ => ?_
  have hpos : 0 < design.weight (selected.orderEmbOfFin hcard index) + value :=
    hshift _ (Finset.orderEmbOfFin_mem selected hcard index)
  have hnonneg : 0 ≤ design.weight (selected.orderEmbOfFin hcard index)
      / (design.weight (selected.orderEmbOfFin hcard index) + value) :=
    (div_pos (design.weight_pos _) hpos).le
  rw [show Real.sqrt (design.weight (selected.orderEmbOfFin hcard index)
        / (design.weight (selected.orderEmbOfFin hcard index) + value))
        * design.atom (selected.orderEmbOfFin hcard index) left
        * (Real.sqrt (design.weight (selected.orderEmbOfFin hcard index)
          / (design.weight (selected.orderEmbOfFin hcard index) + value))
          * design.atom (selected.orderEmbOfFin hcard index) right)
      = (Real.sqrt (design.weight (selected.orderEmbOfFin hcard index)
          / (design.weight (selected.orderEmbOfFin hcard index) + value))
        * Real.sqrt (design.weight (selected.orderEmbOfFin hcard index)
          / (design.weight (selected.orderEmbOfFin hcard index) + value)))
        * (design.atom (selected.orderEmbOfFin hcard index) left
          * design.atom (selected.orderEmbOfFin hcard index) right) by ring,
    Real.mul_self_sqrt hnonneg]

/-- The diagonal of the square roots of the shifted weights along a triple. -/
noncomputable def shiftedRootDiagonal (design : WeightedDesign 6 3) (value : ℝ)
    (pick : Fin 3 → Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun index => Real.sqrt (design.weight (pick index) + value)

theorem shiftedRootDiagonal_transpose (design : WeightedDesign 6 3) (value : ℝ)
    (pick : Fin 3 → Fin 6) :
    (shiftedRootDiagonal design value pick)ᵀ = shiftedRootDiagonal design value pick := by
  rw [shiftedRootDiagonal, Matrix.diagonal_transpose]

theorem shiftedRootDiagonal_det_isUnit (design : WeightedDesign 6 3) (value : ℝ)
    {pick : Fin 3 → Fin 6} (hshift : ∀ index, 0 < design.weight (pick index) + value) :
    IsUnit (shiftedRootDiagonal design value pick).det := by
  rw [shiftedRootDiagonal, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact (Finset.prod_pos fun index _ => Real.sqrt_pos.mpr (hshift index)).ne'

/-- **The gap block through the diagonal congruence.** `M Mᵀ − 1` congruated by the
diagonal of `√(t_c + v)` is the chart gap block of the triple minus `v • 1`. -/
theorem diagonal_mul_gapBlock (design : WeightedDesign 6 3) (value : ℝ) {pick : Fin 3 → Fin 6}
    (hinjective : Function.Injective pick)
    (hshift : ∀ index, 0 < design.weight (pick index) + value) :
    (shiftedRootDiagonal design value pick)ᵀ
        * (shiftedRows design value pick * (shiftedRows design value pick)ᵀ - 1)
        * shiftedRootDiagonal design value pick
      = (chartPointGap (chartPointOfDesign design)).submatrix pick pick
        - value • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [shiftedRootDiagonal_transpose]
  have hroot : ∀ index, Real.sqrt (design.weight (pick index) + value)
      * Real.sqrt (design.weight (pick index) / (design.weight (pick index) + value))
      = Real.sqrt (design.weight (pick index)) := by
    intro index
    have hpos := hshift index
    rw [← Real.sqrt_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
  have hrow : ∀ left right, ∑ coord, shiftedRows design value pick left coord
        * shiftedRows design value pick right coord
      = Real.sqrt (design.weight (pick left) / (design.weight (pick left) + value))
        * Real.sqrt (design.weight (pick right) / (design.weight (pick right) + value))
        * (design.atom (pick left) ⬝ᵥ design.atom (pick right)) := by
    intro left right
    simp only [shiftedRows, Matrix.of_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun coord _ => by ring
  ext left right
  rw [shiftedRootDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    chartPointGap_chartPointOfDesign_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.transpose_apply]
  rw [hrow]
  have hleft := hroot left
  have hright := hroot right
  rcases eq_or_ne left right with rfl | hne
  · simp only [ite_true]
    have hsq := Real.mul_self_sqrt (hshift left).le
    linear_combination (Real.sqrt (design.weight (pick left) + value)
        * Real.sqrt (design.weight (pick left) / (design.weight (pick left) + value))
        + Real.sqrt (design.weight (pick left)))
      * (design.atom (pick left) ⬝ᵥ design.atom (pick left)) * hleft - hsq
  · simp only [hne, hinjective.ne hne, ite_false]
    calc Real.sqrt (design.weight (pick left) + value)
          * (Real.sqrt (design.weight (pick left) / (design.weight (pick left) + value))
            * Real.sqrt (design.weight (pick right) / (design.weight (pick right) + value))
            * (design.atom (pick left) ⬝ᵥ design.atom (pick right)) - 0)
          * Real.sqrt (design.weight (pick right) + value)
        = (Real.sqrt (design.weight (pick left) + value)
            * Real.sqrt (design.weight (pick left) / (design.weight (pick left) + value)))
          * (Real.sqrt (design.weight (pick right) + value)
            * Real.sqrt (design.weight (pick right) / (design.weight (pick right) + value)))
          * (design.atom (pick left) ⬝ᵥ design.atom (pick right)) := by ring
      _ = _ := by rw [hleft, hright]; ring

/-- A positive definite shifted subset sum of a triple puts the value below the chart
objective. -/
theorem lt_chartObjective_of_posDef_shiftedSubsetSum (design : WeightedDesign 6 3) (value : ℝ)
    (selected : Finset (Fin 6)) (hcard : selected.card = 3)
    (hshift : ∀ atomIndex ∈ selected, 0 < design.weight atomIndex + value)
    (hpd : (shiftedSubsetSum design value selected - 1).PosDef) :
    value < chartObjective (chartPointOfDesign design) := by
  set pick := selected.orderEmbOfFin hcard with hpick
  have hshiftPick : ∀ index, 0 < design.weight (pick index) + value :=
    fun index => hshift _ (Finset.orderEmbOfFin_mem selected hcard index)
  have hrows : ((shiftedRows design value pick)ᵀ * shiftedRows design value pick - 1).PosDef := by
    rw [hpick, transpose_mul_shiftedRows design value selected hcard hshift]
    exact hpd
  have hswapped : (shiftedRows design value pick * (shiftedRows design value pick)ᵀ - 1).PosDef :=
    (posDef_transpose_mul_sub_one_comm _).mp hrows
  have hsymmetric : (shiftedRows design value pick * (shiftedRows design value pick)ᵀ - 1)ᵀ
      = shiftedRows design value pick * (shiftedRows design value pick)ᵀ - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hcongruated := (posDef_congr_right hsymmetric
    (shiftedRootDiagonal_det_isUnit design value hshiftPick)).mp hswapped
  rw [diagonal_mul_gapBlock design value pick.injective hshiftPick] at hcongruated
  exact value_lt_chartObjective_of_posDef_gap_submatrix_sub_smul_of_injective _ pick.injective
    hcongruated

/-! ### The law -/

/-- **THE FIVE-ATOM FRAME LAW.** If the frame of the five atoms off `dropIndex` is
strictly above its level, the chart objective is strictly above the value. -/
theorem lt_chartObjective_of_fiveFrame (design : WeightedDesign 6 3) (nu : Fin 6 → ℝ)
    (value : ℝ) (dropIndex : Fin 6) (hdrop : nu dropIndex = 0)
    (hnuPos : ∀ survivor : Fin 5, 0 < nu (dropIndex.succAbove survivor))
    (hshift : ∀ survivor : Fin 5, 0 < design.weight (dropIndex.succAbove survivor) + value)
    (hlevel : 0 < fiveFrameLevel design nu value)
    (hpd : (fiveFrame design nu - fiveFrameLevel design nu value • 1).PosDef) :
    value < chartObjective (chartPointOfDesign design) := by
  obtain ⟨selected, hcard, hnotmem, hshifted⟩ :=
    exists_posDef_shiftedSubsetSum_of_fiveFrame design nu value dropIndex hdrop hnuPos hshift
      hlevel hpd
  refine lt_chartObjective_of_posDef_shiftedSubsetSum design value selected hcard ?_ hshifted
  intro atomIndex hmem
  have hne : atomIndex ≠ dropIndex := fun heq => hnotmem (by rw [heq] at hmem; exact hmem)
  obtain ⟨survivor, hsurvivor⟩ := Fin.exists_succAbove_eq hne
  rw [← hsurvivor]
  exact hshift survivor

/-! ### The crux consumers -/

/-- **A CRUX HAS NO FRAME ABOVE ITS LEVEL.** At a crux, for every atom `d` and every
vector `ν` positive off `d` and zero at `d` with a positive level, the frame minus the
level times the identity is not positive definite. -/
theorem SixThreeCrux.fiveFrame_not_posDef (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (nu : Fin 6 → ℝ) (dropIndex : Fin 6) (hdrop : nu dropIndex = 0)
    (hnuPos : ∀ survivor : Fin 5, 0 < nu (dropIndex.succAbove survivor))
    (hlevel : 0 < fiveFrameLevel crux.design nu (chartObjective (chartPointOfDesign crux.design))) :
    ¬ Matrix.PosDef (fiveFrame crux.design nu
        - fiveFrameLevel crux.design nu (chartObjective (chartPointOfDesign crux.design))
          • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  intro hpd
  exact lt_irrefl _ (lt_chartObjective_of_fiveFrame crux.design nu _ dropIndex hdrop hnuPos
    (fun survivor => crux.weight_add_value_pos hdata _) hlevel hpd)

/-- **THE SYLVESTER FORM OF THE LAW AT A CRUX.** One of the three leading minors of the
frame minus the level times the identity is nonpositive. -/
theorem SixThreeCrux.fiveFrame_leadingMinor_nonpos (crux : SixThreeCrux)
    {activeSet : Finset activeIndex} {activeSubset : activeIndex → Finset (Fin 6)}
    {activeWeight : activeIndex → ℝ} {tightDir : activeIndex → Fin 6 → ℝ}
    (hdata : IsChartStationaryData 3 (chartPointOfDesign crux.design).chart
      (chartPointOfDesign crux.design).weight (chartObjective (chartPointOfDesign crux.design))
      activeSet activeSubset activeWeight tightDir)
    (nu : Fin 6 → ℝ) (dropIndex : Fin 6) (hdrop : nu dropIndex = 0)
    (hnuPos : ∀ survivor : Fin 5, 0 < nu (dropIndex.succAbove survivor))
    (hlevel : 0 < fiveFrameLevel crux.design nu (chartObjective (chartPointOfDesign crux.design))) :
    let shiftedFrame := fiveFrame crux.design nu
      - fiveFrameLevel crux.design nu (chartObjective (chartPointOfDesign crux.design))
        • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    shiftedFrame 0 0 ≤ 0
      ∨ shiftedFrame 0 0 * shiftedFrame 1 1 - shiftedFrame 0 1 ^ 2 ≤ 0
      ∨ shiftedFrame 0 0 * shiftedFrame 1 1 * shiftedFrame 2 2
          + 2 * shiftedFrame 0 1 * shiftedFrame 0 2 * shiftedFrame 1 2
          - shiftedFrame 0 0 * shiftedFrame 1 2 ^ 2 - shiftedFrame 1 1 * shiftedFrame 0 2 ^ 2
          - shiftedFrame 2 2 * shiftedFrame 0 1 ^ 2 ≤ 0 := by
  intro shiftedFrame
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨hfirst, hsecond, hthird⟩ := hcon
  have hsymmetric : shiftedFrameᵀ = shiftedFrame := by
    show (fiveFrame crux.design nu - _ • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ = _
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, fiveFrame_transpose]
  exact crux.fiveFrame_not_posDef hdata nu dropIndex hdrop hnuPos hlevel
    (posDef_of_leading_minors_three shiftedFrame hsymmetric hfirst hsecond hthird)

end Gtz
