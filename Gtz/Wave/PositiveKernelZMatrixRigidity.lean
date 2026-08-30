/-
# Equality rigidity for the four-label positive-kernel selector

The strict heavy-outside selector leaves one boundary: outside energy exactly
`1/2`.  At that energy the selector's defect quadratic form vanishes.  This
module proves the irreducibility fact needed to read the equality.

A symmetric four-by-four Z-matrix with a strictly positive kernel and all six
off-diagonal entries strictly negative has a one-dimensional kernel.  The proof
is the same six-square Laplacian identity used for positivity, now read at
equality.  Applied to the selector defect, it says that refusing all six
exchanges at energy `1/2` cannot be strict on all six edges: at least one
exchange scalar is exactly zero.
-/
import Gtz.Wave.FourBlockOrientation
import Gtz.Quantitative.ChartSecondOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-! ## 1. An irreducible positive-kernel Z-matrix has one kernel line -/

/-- **STRICT FOUR-LABEL Z-KERNEL RIGIDITY.**  Every kernel vector of a
symmetric `4 x 4` matrix with a strictly positive kernel and six strictly
negative off-diagonal entries is proportional to that positive kernel. -/
theorem kernel_eq_smul_of_offDiag_neg_of_pos_kernel_fin_four
    (form : Matrix (Fin 4) (Fin 4) ℝ)
    (hsymm : formᵀ = form)
    (kernel : Fin 4 → ℝ) (hpos : ∀ index, 0 < kernel index)
    (hkernel : form *ᵥ kernel = 0)
    (hoff : ∀ first second, first ≠ second → form first second < 0)
    (probe : Fin 4 → ℝ) (hprobe : form *ᵥ probe = 0) :
    ∃ scale : ℝ, probe = scale • kernel := by
  have hcomm : ∀ first second, form second first = form first second := by
    intro first second
    exact congrFun (congrFun hsymm first) second
  have hk0 := congrFun hkernel 0
  have hk1 := congrFun hkernel 1
  have hk2 := congrFun hkernel 2
  have hk3 := congrFun hkernel 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
    at hk0 hk1 hk2 hk3
  rw [hcomm 0 1] at hk1
  rw [hcomm 0 2, hcomm 1 2] at hk2
  rw [hcomm 0 3, hcomm 1 3, hcomm 2 3] at hk3
  have hquadZero : probe ⬝ᵥ (form *ᵥ probe) = 0 := by
    rw [hprobe, dotProduct_zero]
  have hform : probe ⬝ᵥ (form *ᵥ probe)
      = form 0 0 * probe 0 ^ 2 + form 1 1 * probe 1 ^ 2
        + form 2 2 * probe 2 ^ 2 + form 3 3 * probe 3 ^ 2
        + 2 * form 0 1 * probe 0 * probe 1
        + 2 * form 0 2 * probe 0 * probe 2
        + 2 * form 0 3 * probe 0 * probe 3
        + 2 * form 1 2 * probe 1 * probe 2
        + 2 * form 1 3 * probe 1 * probe 3
        + 2 * form 2 3 * probe 2 * probe 3 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    rw [hcomm 0 1, hcomm 0 2, hcomm 0 3, hcomm 1 2, hcomm 1 3,
      hcomm 2 3]
    ring
  have hscaled :
      kernel 0 * kernel 1 * kernel 2 * kernel 3
          * (probe ⬝ᵥ (form *ᵥ probe))
        = (-form 0 1) * (kernel 2 * kernel 3)
              * (kernel 1 * probe 0 - kernel 0 * probe 1) ^ 2
          + (-form 0 2) * (kernel 1 * kernel 3)
              * (kernel 2 * probe 0 - kernel 0 * probe 2) ^ 2
          + (-form 0 3) * (kernel 1 * kernel 2)
              * (kernel 3 * probe 0 - kernel 0 * probe 3) ^ 2
          + (-form 1 2) * (kernel 0 * kernel 3)
              * (kernel 2 * probe 1 - kernel 1 * probe 2) ^ 2
          + (-form 1 3) * (kernel 0 * kernel 2)
              * (kernel 3 * probe 1 - kernel 1 * probe 3) ^ 2
          + (-form 2 3) * (kernel 0 * kernel 1)
              * (kernel 3 * probe 2 - kernel 2 * probe 3) ^ 2 := by
    rw [hform]
    linear_combination
      (kernel 1 * kernel 2 * kernel 3 * probe 0 ^ 2) * hk0
        + (kernel 0 * kernel 2 * kernel 3 * probe 1 ^ 2) * hk1
        + (kernel 0 * kernel 1 * kernel 3 * probe 2 ^ 2) * hk2
        + (kernel 0 * kernel 1 * kernel 2 * probe 3 ^ 2) * hk3
  let term01 : ℝ := (-form 0 1) * (kernel 2 * kernel 3)
    * (kernel 1 * probe 0 - kernel 0 * probe 1) ^ 2
  let term02 : ℝ := (-form 0 2) * (kernel 1 * kernel 3)
    * (kernel 2 * probe 0 - kernel 0 * probe 2) ^ 2
  let term03 : ℝ := (-form 0 3) * (kernel 1 * kernel 2)
    * (kernel 3 * probe 0 - kernel 0 * probe 3) ^ 2
  let term12 : ℝ := (-form 1 2) * (kernel 0 * kernel 3)
    * (kernel 2 * probe 1 - kernel 1 * probe 2) ^ 2
  let term13 : ℝ := (-form 1 3) * (kernel 0 * kernel 2)
    * (kernel 3 * probe 1 - kernel 1 * probe 3) ^ 2
  let term23 : ℝ := (-form 2 3) * (kernel 0 * kernel 1)
    * (kernel 3 * probe 2 - kernel 2 * probe 3) ^ 2
  have hterm : ∀ {first second otherOne otherTwo : Fin 4}, first ≠ second →
      0 ≤ (-form first second) * (kernel otherOne * kernel otherTwo)
        * (kernel second * probe first - kernel first * probe second) ^ 2 := by
    intro first second otherOne otherTwo hne
    exact mul_nonneg
      (mul_nonneg (neg_nonneg.mpr (hoff first second hne).le)
        (mul_nonneg (hpos otherOne).le (hpos otherTwo).le))
      (sq_nonneg _)
  have h01Nonneg : 0 ≤ term01 := hterm (by decide)
  have h02Nonneg : 0 ≤ term02 := hterm (by decide)
  have h03Nonneg : 0 ≤ term03 := hterm (by decide)
  have h12Nonneg : 0 ≤ term12 := hterm (by decide)
  have h13Nonneg : 0 ≤ term13 := hterm (by decide)
  have h23Nonneg : 0 ≤ term23 := hterm (by decide)
  have hsumZero : term01 + term02 + term03 + term12 + term13 + term23 = 0 := by
    simpa only [term01, term02, term03, term12, term13, term23, hquadZero,
      mul_zero] using hscaled.symm
  have h01Zero : term01 = 0 := by nlinarith
  have h02Zero : term02 = 0 := by nlinarith
  have h03Zero : term03 = 0 := by nlinarith
  have h01Coeff : 0 < (-form 0 1) * (kernel 2 * kernel 3) :=
    mul_pos (neg_pos.mpr (hoff 0 1 (by decide))) (mul_pos (hpos 2) (hpos 3))
  have h02Coeff : 0 < (-form 0 2) * (kernel 1 * kernel 3) :=
    mul_pos (neg_pos.mpr (hoff 0 2 (by decide))) (mul_pos (hpos 1) (hpos 3))
  have h03Coeff : 0 < (-form 0 3) * (kernel 1 * kernel 2) :=
    mul_pos (neg_pos.mpr (hoff 0 3 (by decide))) (mul_pos (hpos 1) (hpos 2))
  have hdiff01 : kernel 1 * probe 0 - kernel 0 * probe 1 = 0 := by
    have hsquare : (kernel 1 * probe 0 - kernel 0 * probe 1) ^ 2 = 0 := by
      simp only [term01] at h01Zero
      nlinarith
    exact sq_eq_zero_iff.mp hsquare
  have hdiff02 : kernel 2 * probe 0 - kernel 0 * probe 2 = 0 := by
    have hsquare : (kernel 2 * probe 0 - kernel 0 * probe 2) ^ 2 = 0 := by
      simp only [term02] at h02Zero
      nlinarith
    exact sq_eq_zero_iff.mp hsquare
  have hdiff03 : kernel 3 * probe 0 - kernel 0 * probe 3 = 0 := by
    have hsquare : (kernel 3 * probe 0 - kernel 0 * probe 3) ^ 2 = 0 := by
      simp only [term03] at h03Zero
      nlinarith
    exact sq_eq_zero_iff.mp hsquare
  let scale : ℝ := probe 0 / kernel 0
  have hk0Ne : kernel 0 ≠ 0 := ne_of_gt (hpos 0)
  refine ⟨scale, funext fun index => ?_⟩
  fin_cases index
  · change probe 0 = scale * kernel 0
    simp only [scale]
    field_simp [hk0Ne]
  · change probe 1 = scale * kernel 1
    simp only [scale]
    field_simp [hk0Ne]
    nlinarith
  · change probe 2 = scale * kernel 2
    simp only [scale]
    field_simp [hk0Ne]
    nlinarith
  · change probe 3 = scale * kernel 3
    simp only [scale]
    field_simp [hk0Ne]
    nlinarith

/-! ## 2. Equality in the oriented selector exposes a zero edge -/

/-- **HALF-ENERGY EQUALITY FORCES A ZERO EXCHANGE.**  At outside energy
exactly `1/2`, an oriented positive circuit cannot refuse all six exchanges
strictly.  If all six scalars are nonpositive, at least one is zero. -/
theorem exists_zero_heavyOutside_scalar_of_oriented_four_halfEnergy
    (atom : Fin 4 → (Fin 3 → ℝ))
    (dependency : Fin 4 → ℝ)
    (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (hpairNeg : ∀ first second, first ≠ second →
      atom first ⬝ᵥ atom second < 0)
    {outside : Fin 3 → ℝ}
    (hspan : ∃ coefficient : Fin 4 → ℝ,
      atomBlend atom coefficient = outside)
    (houtside : outside ⬝ᵥ outside = 1 / 2)
    (hall : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
          - atom first ⬝ᵥ atom second) ≤ 0) :
    ∃ first second : Fin 4, first ≠ second
      ∧ (atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
            - atom first ⬝ᵥ atom second) = 0 := by
  by_contra hnone
  have hstrictFail : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
          - atom first ⬝ᵥ atom second) < 0 := by
    intro first second hne
    have hneZero : (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
          - atom first ⬝ᵥ atom second) ≠ 0 := by
      intro hzero
      exact hnone ⟨first, second, hne, hzero⟩
    exact lt_of_le_of_ne (hall first second hne) hneZero
  let reading : Fin 4 → ℝ := atomRead atom outside
  let gram : Matrix (Fin 4) (Fin 4) ℝ := fun first second =>
    atomGram atom first second
  let defect : Matrix (Fin 4) (Fin 4) ℝ :=
    gram - (2 : ℝ) • atomMatrix reading
  have hdefectSymm : defectᵀ = defect := by
    ext first second
    change atomGram atom second first - 2 * (reading second * reading first)
      = atomGram atom first second - 2 * (reading first * reading second)
    simp only [atomGram]
    rw [dotProduct_comm (atom second) (atom first)]
    ring
  have hoffStrict : ∀ first second, first ≠ second → defect first second < 0 := by
    intro first second hne
    have hfail := hstrictFail first second hne
    have hp := hpairNeg first second hne
    change atom first ⬝ᵥ atom second
        - 2 * ((atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)) < 0
    nlinarith
  have hreadDependency : ∑ index, dependency index * reading index = 0 := by
    have hdot := atomBlend_dot atom dependency outside
    rw [hdependency, zero_dotProduct] at hdot
    simpa only [reading, atomRead] using hdot.symm
  have hgramDependency : ∀ row,
      ∑ col, atomGram atom row col * dependency col = 0 := by
    intro row
    have hdot := atomBlend_dot atom dependency (atom row)
    rw [hdependency, zero_dotProduct] at hdot
    calc
      ∑ col, atomGram atom row col * dependency col
          = ∑ col, dependency col * (atom col ⬝ᵥ atom row) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              simp only [atomGram]
              rw [dotProduct_comm (atom row) (atom col)]
              ring
      _ = 0 := hdot.symm
  have hdefectKernel : defect *ᵥ dependency = 0 := by
    funext row
    change ∑ col, (atomGram atom row col
      - 2 * (reading row * reading col)) * dependency col = 0
    have hfirst := hgramDependency row
    have hsecond : ∑ col,
        2 * (reading row * reading col) * dependency col = 0 := by
      calc
        ∑ col, 2 * (reading row * reading col) * dependency col
            = 2 * reading row * (∑ col, dependency col * reading col) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun col _ => by ring
        _ = 0 := by rw [hreadDependency]; ring
    calc
      ∑ col, (atomGram atom row col
          - 2 * (reading row * reading col)) * dependency col
          = ∑ col, (atomGram atom row col * dependency col
              - 2 * (reading row * reading col) * dependency col) := by
                exact Finset.sum_congr rfl fun col _ => by ring
      _ = (∑ col, atomGram atom row col * dependency col)
            - ∑ col, 2 * (reading row * reading col) * dependency col := by
              rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hfirst, hsecond]; ring
  have hdefectPsd : defect.PosSemidef :=
    posSemidef_fin_four_of_offDiag_nonpos_of_pos_kernel
      defect hdefectSymm dependency hdependencyPos hdefectKernel
        (fun first second hne => (hoffStrict first second hne).le)
  obtain ⟨coefficient, hblend⟩ := hspan
  have hgramEnergy := atomBlend_energy_eq_gram atom coefficient
  have hreadEnergy : ∑ row, ∑ col,
      coefficient row * coefficient col * (reading row * reading col)
      = (outside ⬝ᵥ outside) ^ 2 := by
    have hdot := atomBlend_dot atom coefficient outside
    rw [hblend] at hdot
    have hsum : ∑ index, coefficient index * reading index
        = outside ⬝ᵥ outside := by
      simpa only [reading, atomRead] using hdot.symm
    calc
      ∑ row, ∑ col,
          coefficient row * coefficient col * (reading row * reading col)
          = ∑ row, (coefficient row * reading row)
              * (∑ col, coefficient col * reading col) := by
                refine Finset.sum_congr rfl fun row _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun col _ => by ring
      _ = (∑ row, coefficient row * reading row)
            * (∑ col, coefficient col * reading col) := by
              rw [Finset.sum_mul]
      _ = (outside ⬝ᵥ outside) ^ 2 := by rw [hsum]; ring
  have hquadShape : coefficient ⬝ᵥ (defect *ᵥ coefficient)
      = outside ⬝ᵥ outside - 2 * (outside ⬝ᵥ outside) ^ 2 := by
    have hgram : ∑ row, ∑ col,
        coefficient row * coefficient col * atomGram atom row col
        = outside ⬝ᵥ outside := by
      rw [← hgramEnergy, hblend]
    have htwo : ∑ row, ∑ col,
        coefficient row * coefficient col *
          (2 * (reading row * reading col))
        = 2 * (∑ row, ∑ col,
          coefficient row * coefficient col * (reading row * reading col)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun row _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun col _ => by ring
    calc
      coefficient ⬝ᵥ (defect *ᵥ coefficient)
          = ∑ row, ∑ col, coefficient row * coefficient col
              * (atomGram atom row col - 2 * (reading row * reading col)) := by
                simp only [dotProduct, Matrix.mulVec]
                refine Finset.sum_congr rfl fun row _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun col _ => by
                  change coefficient row * (defect row col * coefficient col)
                    = coefficient row * coefficient col
                      * (atomGram atom row col - 2 * (reading row * reading col))
                  change coefficient row
                      * ((atomGram atom row col - 2 * (reading row * reading col))
                        * coefficient col) = _
                  ring
      _ = (∑ row, ∑ col,
              coefficient row * coefficient col * atomGram atom row col)
            - 2 * (∑ row, ∑ col,
              coefficient row * coefficient col * (reading row * reading col)) := by
                simp_rw [mul_sub]
                simp_rw [Finset.sum_sub_distrib]
                rw [htwo]
      _ = outside ⬝ᵥ outside - 2 * (outside ⬝ᵥ outside) ^ 2 := by
            rw [hgram, hreadEnergy]
  have hquadZero : coefficient ⬝ᵥ (defect *ᵥ coefficient) = 0 := by
    rw [hquadShape, houtside]
    norm_num
  have hcoefficientKernel : defect *ᵥ coefficient = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_zero hdefectPsd hquadZero
  obtain ⟨scale, hcoefficientScale⟩ :=
    kernel_eq_smul_of_offDiag_neg_of_pos_kernel_fin_four
      defect hdefectSymm dependency hdependencyPos hdefectKernel
        hoffStrict coefficient hcoefficientKernel
  have hblendScale : atomBlend atom (scale • dependency)
      = scale • atomBlend atom dependency := by
    funext coord
    simp only [atomBlend_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun index _ => by ring
  have houtsideZero : outside = 0 := by
    calc
      outside = atomBlend atom coefficient := hblend.symm
      _ = atomBlend atom (scale • dependency) := by rw [hcoefficientScale]
      _ = scale • atomBlend atom dependency := hblendScale
      _ = 0 := by rw [hdependency, smul_zero]
  rw [houtsideZero, zero_dotProduct] at houtside
  norm_num at houtside

/-! ## 3. Return from the orientation -/

/-- At half energy, refusal of all six scalar exchanges for a positive unit
four-block forces equality on one original, un-oriented pair. -/
theorem exists_zero_heavyOutside_scalar_of_unit_totalGap_posDef_halfEnergy
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    {outside : Fin 3 → ℝ} (houtside : outside ⬝ᵥ outside = 1 / 2)
    (hall : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
          - atom first ⬝ᵥ atom second) ≤ 0) :
    ∃ first second : Fin 4, first ≠ second
      ∧ (atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
            - atom first ⬝ᵥ atom second) = 0 := by
  have htriangle := fourUnit_triangle_pairing_products_neg atom hunit hgap
  have hpairNeg := orientedFour_pairing_neg atom htriangle
  obtain ⟨dependency, hdependencyPos, hdependency⟩ :=
    exists_pos_dependency_of_isPairwiseObtuse_fin_four
      (orientedFour atom) hpairNeg
  have hspan := exists_atomBlend_eq_of_isPairwiseObtuse_fin_four
    (orientedFour atom) hpairNeg outside
  have hallOriented : ∀ first second, first ≠ second →
      (orientedFour atom first ⬝ᵥ orientedFour atom second)
        * (2 * (orientedFour atom first ⬝ᵥ outside)
              * (orientedFour atom second ⬝ᵥ outside)
          - orientedFour atom first ⬝ᵥ orientedFour atom second) ≤ 0 := by
    intro first second hne
    rw [orientedFour_exchangeScalar_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (hall first second hne)
  obtain ⟨first, second, hdistinct, hzero⟩ :=
    exists_zero_heavyOutside_scalar_of_oriented_four_halfEnergy
      (orientedFour atom) dependency hdependencyPos hdependency hpairNeg
        hspan houtside hallOriented
  have hscaleNe : orientedFourScale atom first * orientedFourScale atom second ≠ 0 :=
    mul_ne_zero (orientedFourScale_ne_zero atom htriangle first)
      (orientedFourScale_ne_zero atom htriangle second)
  have hscaleSqPos :
      0 < (orientedFourScale atom first * orientedFourScale atom second) ^ 2 :=
    sq_pos_of_ne_zero hscaleNe
  rw [orientedFour_exchangeScalar_eq] at hzero
  refine ⟨first, second, hdistinct, ?_⟩
  nlinarith

/-- **UNIT-SHELL REFUSAL PRODUCES A TIGHT EXCHANGE.**  If the outside vector
has energy one and all full exchange scalars are nonpositive, one full scalar
vanishes. -/
theorem exists_zero_exchangeScalar_of_unit_totalGap_posDef_unitOutside
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    {outside : Fin 3 → ℝ} (houtside : outside ⬝ᵥ outside = 1)
    (hall : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
          - (1 + outside ⬝ᵥ outside) * (atom first ⬝ᵥ atom second)) ≤ 0) :
    ∃ first second : Fin 4, first ≠ second
      ∧ (atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
            - (1 + outside ⬝ᵥ outside) * (atom first ⬝ᵥ atom second)) = 0 := by
  let scale : ℝ := Real.sqrt (1 / 2)
  have hscaleSq : scale ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let halfOutside : Fin 3 → ℝ := scale • outside
  have hhalfEnergy : halfOutside ⬝ᵥ halfOutside = 1 / 2 := by
    simp only [halfOutside, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    calc
      scale * (scale * (outside ⬝ᵥ outside))
          = scale ^ 2 * (outside ⬝ᵥ outside) := by ring
      _ = 1 / 2 := by rw [hscaleSq, houtside]; norm_num
  have hscalarIdentity : ∀ first second,
      2 * ((atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ halfOutside) * (atom second ⬝ᵥ halfOutside)
          - atom first ⬝ᵥ atom second))
        = (atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
            - (1 + outside ⬝ᵥ outside) * (atom first ⬝ᵥ atom second)) := by
    intro first second
    simp only [halfOutside, dotProduct_smul, smul_eq_mul, houtside]
    calc
      2 * ((atom first ⬝ᵥ atom second)
          * (2 * (scale * (atom first ⬝ᵥ outside))
              * (scale * (atom second ⬝ᵥ outside))
            - atom first ⬝ᵥ atom second))
          = 2 * ((atom first ⬝ᵥ atom second)
            * (2 * scale ^ 2 * (atom first ⬝ᵥ outside)
                * (atom second ⬝ᵥ outside)
              - atom first ⬝ᵥ atom second)) := by ring
      _ = (atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
            - (1 + 1) * (atom first ⬝ᵥ atom second)) := by
              rw [hscaleSq]
              ring
  have hallHalf : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ halfOutside) * (atom second ⬝ᵥ halfOutside)
          - atom first ⬝ᵥ atom second) ≤ 0 := by
    intro first second hne
    have hfull := hall first second hne
    rw [← hscalarIdentity first second] at hfull
    linarith
  obtain ⟨first, second, hdistinct, hzero⟩ :=
    exists_zero_heavyOutside_scalar_of_unit_totalGap_posDef_halfEnergy
      atom hunit hgap hhalfEnergy hallHalf
  refine ⟨first, second, hdistinct, ?_⟩
  rw [← hscalarIdentity first second, hzero, mul_zero]

/-- The tight scalar selected on the outside unit shell is a genuine weak
exchange: the exchange matrix is positive semidefinite and singular. -/
theorem exists_posSemidef_exchange_of_unit_totalGap_posDef_unitOutside
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hunit : ∀ index, atom index ⬝ᵥ atom index = 1)
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    {outside : Fin 3 → ℝ} (houtside : outside ⬝ᵥ outside = 1)
    (hall : ∀ first second, first ≠ second →
      (atom first ⬝ᵥ atom second)
        * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
          - (1 + outside ⬝ᵥ outside) * (atom first ⬝ᵥ atom second)) ≤ 0) :
    ∃ first second : Fin 4, first ≠ second
      ∧ ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix outside
          - atomMatrix (atom first) - atomMatrix (atom second)).PosSemidef
      ∧ ((1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix outside
          - atomMatrix (atom first) - atomMatrix (atom second)).det = 0 := by
  obtain ⟨first, second, hdistinct, hscalarZero⟩ :=
    exists_zero_exchangeScalar_of_unit_totalGap_posDef_unitOutside
      atom hunit hgap houtside hall
  have hread : atom first ⬝ᵥ outside ≠ 0 := by
    intro hzero
    rw [hzero, houtside] at hscalarZero
    have hp := orientedFour_pairing_neg_of_unit_totalGap_posDef atom hunit hgap
    have hpairNe : atom first ⬝ᵥ atom second ≠ 0 := by
      intro hpzero
      have horiented := hp first second hdistinct
      rw [orientedFour_eq_scale_smul, orientedFour_eq_scale_smul] at horiented
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hpzero,
        mul_zero] at horiented
      exact (lt_irrefl 0 horiented)
    nlinarith [sq_pos_of_ne_zero hpairNe]
  let firstStep : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix outside
      - atomMatrix (atom first)
  have hfirstStep : firstStep.PosDef := by
    exact posDef_one_add_atomMatrix_sub_one_unit
      outside (atom first) (hunit first) hread
  have hdetZero : (firstStep - atomMatrix (atom second)).det = 0 := by
    rw [show firstStep - atomMatrix (atom second)
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix outside
            - atomMatrix (atom first) - atomMatrix (atom second) from rfl,
      det_one_add_atomMatrix_sub_two_unit outside (atom first) (atom second)
        (hunit first) (hunit second), hscalarZero]
  have hfirstUnit : IsUnit firstStep.det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hfirstStep.det_pos)
  have hsecondReading :
      atom second ⬝ᵥ (firstStep⁻¹ *ᵥ atom second) = 1 := by
    rw [det_sub_atomMatrix hfirstUnit (atom second)] at hdetZero
    rcases mul_eq_zero.mp hdetZero with hbad | hreading
    · exact absurd hbad hfirstUnit.ne_zero
    · linarith
  have hpsd : (firstStep - atomMatrix (atom second)).PosSemidef := by
    simpa only [atomMatrix] using
      (posSemidef_sub_vecMulVec_iff firstStep hfirstStep (atom second)).mpr
        (le_of_eq hsecondReading)
  refine ⟨first, second, hdistinct, ?_, ?_⟩
  · exact hpsd
  · exact hdetZero

/-! ## 4. Pull the equality exchange through an arbitrary four-block -/

/-- A positive four-block whose members and outside atom all lie on its
inverse unit shell has a weak two-for-one exchange, provided every such
exchange is refused strictly. -/
theorem exists_posSemidef_exchange_of_fourBlock_inverseShell_unitOutside
    (atom : Fin 4 → (Fin 3 → ℝ))
    (hgap : ((∑ index, atomMatrix (atom index))
      - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef)
    (hshell : ∀ index, atom index ⬝ᵥ
      (((∑ other, atomMatrix (atom other))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ atom index) = 1)
    {outside : Fin 3 → ℝ}
    (houtside : outside ⬝ᵥ
      (((∑ index, atomMatrix (atom index))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ outside) = 1)
    (hrefusal : ∀ first second, first ≠ second →
      ¬ (((∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ))
        + atomMatrix outside - atomMatrix (atom first)
        - atomMatrix (atom second)).PosDef) :
    ∃ first second : Fin 4, first ≠ second
      ∧ (((∑ index, atomMatrix (atom index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ))
        + atomMatrix outside - atomMatrix (atom first)
        - atomMatrix (atom second)).PosSemidef := by
  let form : Matrix (Fin 3) (Fin 3) ℝ :=
    (∑ index, atomMatrix (atom index)) - 1
  obtain ⟨whitener, hwhitenerUnit, hwhiten⟩ := exists_congruence_to_one hgap
  have hwhitenForm : whitenerᵀ * form * whitener = 1 := by
    simpa only [form] using hwhiten
  have hwhitenerInv : whitener * whitenerᵀ = form⁻¹ :=
    mul_transpose_eq_inv_of_congruence_to_one hwhitenerUnit hwhitenForm
  let normalized : Fin 4 → (Fin 3 → ℝ) := fun index => whitenerᵀ *ᵥ atom index
  let normalizedOutside : Fin 3 → ℝ := whitenerᵀ *ᵥ outside
  have hnormalizedUnit : ∀ index,
      normalized index ⬝ᵥ normalized index = 1 := by
    intro index
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ atom index) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using hshell index
  have hsumConj : (∑ index, atomMatrix (normalized index))
      = whitenerᵀ * (∑ index, atomMatrix (atom index)) * whitener := by
    have hconj := sum_atomMatrix_conj atom whitener (Finset.univ : Finset (Fin 4))
    simpa only [Finset.sum_filter, Finset.mem_univ, ite_true, normalized] using hconj
  have hnormalizedGapShape :
      (∑ index, atomMatrix (normalized index))
          - (1 : Matrix (Fin 3) (Fin 3) ℝ)
        = whitenerᵀ * whitener := by
    rw [hsumConj]
    have hsumShape : (∑ index, atomMatrix (atom index)) = form + 1 := by
      simp only [form]
      abel
    rw [hsumShape, Matrix.mul_add, Matrix.add_mul, hwhitenForm]
    simp only [Matrix.mul_one]
    abel
  have hnormalizedGap :
      ((∑ index, atomMatrix (normalized index))
        - (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    rw [hnormalizedGapShape]
    have hcongr := (posDef_congr_right
      (X := (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (P := whitener) Matrix.transpose_one hwhitenerUnit).mp Matrix.PosDef.one
    simpa only [Matrix.mul_one] using hcongr
  have hnormalizedOutside :
      normalizedOutside ⬝ᵥ normalizedOutside = 1 := by
    rw [← leverageOf_eq_dotProduct]
    change leverageOf (whitenerᵀ *ᵥ outside) = 1
    rw [leverageOf_transpose_mulVec, hwhitenerInv]
    simpa only [form] using houtside
  have hformSymm : formᵀ = form := by
    simpa only [form] using PosDef.transpose_eq hgap
  have hallNormalized : ∀ first second, first ≠ second →
      (normalized first ⬝ᵥ normalized second)
        * (2 * (normalized first ⬝ᵥ normalizedOutside)
              * (normalized second ⬝ᵥ normalizedOutside)
          - (1 + normalizedOutside ⬝ᵥ normalizedOutside)
              * (normalized first ⬝ᵥ normalized second)) ≤ 0 := by
    intro first second hne
    by_contra hnotLe
    have hscalarPos := lt_of_not_ge hnotLe
    have hread : normalized first ⬝ᵥ normalizedOutside ≠ 0 := by
      intro hzero
      rw [hzero, hnormalizedOutside] at hscalarPos
      nlinarith [sq_nonneg (normalized first ⬝ᵥ normalized second)]
    have hstrictNormalized :=
      (posDef_one_add_atomMatrix_sub_two_unit_iff_scalar_pos
        normalizedOutside (normalized first) (normalized second)
        (hnormalizedUnit first) (hnormalizedUnit second) hread).mpr hscalarPos
    let exchange : Matrix (Fin 3) (Fin 3) ℝ :=
      form + atomMatrix outside - atomMatrix (atom first) - atomMatrix (atom second)
    have hexchangeSymm : exchangeᵀ = exchange := by
      simp only [exchange, Matrix.transpose_sub, Matrix.transpose_add,
        hformSymm, transpose_atomMatrix]
    have hcongrShape : whitenerᵀ * exchange * whitener
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix normalizedOutside
            - atomMatrix (normalized first) - atomMatrix (normalized second) := by
      simp only [exchange, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, transpose_mul_atomMatrix_mul, normalized, normalizedOutside]
      rw [hwhitenForm]
    have hstrictRaw : exchange.PosDef :=
      (posDef_congr_right hexchangeSymm hwhitenerUnit).mpr
        (hcongrShape ▸ hstrictNormalized)
    exact hrefusal first second hne (by simpa only [form, exchange] using hstrictRaw)
  obtain ⟨first, second, hdistinct, hpsdNormalized, _hdetZero⟩ :=
    exists_posSemidef_exchange_of_unit_totalGap_posDef_unitOutside
      normalized hnormalizedUnit hnormalizedGap hnormalizedOutside hallNormalized
  let exchange : Matrix (Fin 3) (Fin 3) ℝ :=
    form + atomMatrix outside - atomMatrix (atom first) - atomMatrix (atom second)
  have hexchangeSymm : exchangeᵀ = exchange := by
    simp only [exchange, Matrix.transpose_sub, Matrix.transpose_add,
      hformSymm, transpose_atomMatrix]
  have hcongrShape : whitenerᵀ * exchange * whitener
      = (1 : Matrix (Fin 3) (Fin 3) ℝ) + atomMatrix normalizedOutside
          - atomMatrix (normalized first) - atomMatrix (normalized second) := by
    simp only [exchange, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
      Matrix.add_mul, transpose_mul_atomMatrix_mul, normalized, normalizedOutside]
    rw [hwhitenForm]
  have hpsdRaw : exchange.PosSemidef :=
    (posSemidef_congr_right hexchangeSymm hwhitenerUnit).mpr
      (hcongrShape ▸ hpsdNormalized)
  exact ⟨first, second, hdistinct, by simpa only [form, exchange] using hpsdRaw⟩

/-! ## 5. The exchange is a three-label subset -/

/-- Remove two indexed members of a four-set and insert one outside label. -/
noncomputable def fourBlockExchangeSet
    (F : Finset (Fin 6)) (hcard : F.card = 4) (outside : Fin 6)
    (first second : Fin 4) : Finset (Fin 6) :=
  insert outside
    ((F.erase (subsetPick F hcard first)).erase (subsetPick F hcard second))

theorem fourBlockExchangeSet_card_eq_three
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    {outside : Fin 6} (houtside : outside ∉ F)
    {first second : Fin 4} (hdistinct : first ≠ second) :
    (fourBlockExchangeSet F hcard outside first second).card = 3 := by
  classical
  let left := subsetPick F hcard first
  let right := subsetPick F hcard second
  have hleftMem : left ∈ F := subsetPick_mem F hcard first
  have hrightMem : right ∈ F := subsetPick_mem F hcard second
  have hleftRight : left ≠ right := fun heq =>
    hdistinct (subsetPick_injective F hcard heq)
  have hrightErase : right ∈ F.erase left :=
    Finset.mem_erase.mpr ⟨Ne.symm hleftRight, hrightMem⟩
  have houtsideRest : outside ∉ (F.erase left).erase right := by
    intro hmem
    exact houtside (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
  simp only [fourBlockExchangeSet]
  rw [Finset.card_insert_of_notMem houtsideRest,
    Finset.card_erase_of_mem hrightErase,
    Finset.card_erase_of_mem hleftMem, hcard]

theorem outside_mem_fourBlockExchangeSet
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (outside : Fin 6) (first second : Fin 4) :
    outside ∈ fourBlockExchangeSet F hcard outside first second := by
  classical
  exact Finset.mem_insert_self _ _

theorem fourBlockExchangeSet_subset_insert
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (outside : Fin 6) (first second : Fin 4) :
    fourBlockExchangeSet F hcard outside first second ⊆ insert outside F := by
  classical
  intro label hlabel
  simp only [fourBlockExchangeSet, Finset.mem_insert] at hlabel ⊢
  rcases hlabel with rfl | hrest
  · exact Or.inl rfl
  · exact Or.inr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrest))

/-- The matrix exchange is exactly the gap of the corresponding three-label
subset. -/
theorem fourBlockExchangeSet_gap_eq
    (D : WeightedDesign 6 3)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    {outside : Fin 6} (houtside : outside ∉ F)
    {first second : Fin 4} (hdistinct : first ≠ second) :
    subsetSum D (fourBlockExchangeSet F hcard outside first second) - 1
      = (subsetSum D F - 1) + atomMatrix (D.atom outside)
          - atomMatrix (D.atom (subsetPick F hcard first))
          - atomMatrix (D.atom (subsetPick F hcard second)) := by
  classical
  let left := subsetPick F hcard first
  let right := subsetPick F hcard second
  have hleftMem : left ∈ F := subsetPick_mem F hcard first
  have hrightMem : right ∈ F := subsetPick_mem F hcard second
  have hleftRight : left ≠ right := fun heq =>
    hdistinct (subsetPick_injective F hcard heq)
  have hrightErase : right ∈ F.erase left :=
    Finset.mem_erase.mpr ⟨Ne.symm hleftRight, hrightMem⟩
  have houtsideRest : outside ∉ (F.erase left).erase right := by
    intro hmem
    exact houtside (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
  have hrestSum : subsetSum D ((F.erase left).erase right)
      = subsetSum D F - atomMatrix (D.atom left) - atomMatrix (D.atom right) := by
    rw [subsetSum_erase D hrightErase, subsetSum_erase D hleftMem]
  have hselectedSum :
      subsetSum D (fourBlockExchangeSet F hcard outside first second)
        = atomMatrix (D.atom outside) + subsetSum D ((F.erase left).erase right) := by
    simp only [fourBlockExchangeSet, left, right, subsetSum]
    rw [Finset.sum_insert houtsideRest]
  rw [hselectedSum, hrestSum]
  abel

/-! ## 6. Equality-shell support growth at a tie -/

/-- **AN OUTSIDE UNIT-SHELL ATOM CREATES A WEAK EXCHANGE DOMINATOR.** -/
theorem fourBlock_outside_exists_exchange_dominator_of_isTie_of_invReading_eq_one
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outside : Fin 6} (houtside : outside ∉ F)
    (hreading : D.atom outside ⬝ᵥ
      ((subsetSum D F - 1)⁻¹ *ᵥ D.atom outside) = 1) :
    ∃ selected : Finset (Fin 6), selected.card = 3
      ∧ outside ∈ selected ∧ selected ⊆ insert outside F
      ∧ Dominates D selected := by
  classical
  let pick : Fin 4 → Fin 6 := subsetPick F hcard
  let atom : Fin 4 → (Fin 3 → ℝ) := fun index => D.atom (pick index)
  have hpickInj : Function.Injective pick := subsetPick_injective F hcard
  have hpickMem : ∀ index, pick index ∈ F := subsetPick_mem F hcard
  have himage : Finset.image pick Finset.univ = F := by
    ext label
    constructor
    · intro hmem
      obtain ⟨index, _hindex, rfl⟩ := Finset.mem_image.mp hmem
      exact hpickMem index
    · intro hmem
      obtain ⟨index, hindex⟩ := subsetPick_surjOn F hcard hmem
      exact Finset.mem_image.mpr ⟨index, Finset.mem_univ index, hindex⟩
  have hsumAtom : (∑ index, atomMatrix (atom index)) = subsetSum D F := by
    rw [← himage, subsetSum]
    rw [Finset.sum_image fun first _ second _ heq => hpickInj heq]
  have hdetUnit : IsUnit (subsetSum D F - 1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hgap.det_pos)
  have heraseZero := fourBlock_erase_gapDet_eq_zero_of_isTie D htie F hcard hall
  have hshell : ∀ index, atom index ⬝ᵥ
      (((∑ other, atomMatrix (atom other)) - 1)⁻¹ *ᵥ atom index) = 1 := by
    intro index
    rw [hsumAtom]
    exact fourBlock_member_invReading_eq_one
      D F hdetUnit heraseZero (hpickMem index)
  have houtsideRaw : D.atom outside ⬝ᵥ
      (((∑ index, atomMatrix (atom index)) - 1)⁻¹ *ᵥ D.atom outside) = 1 := by
    rw [hsumAtom]
    exact hreading
  have hrefusal : ∀ first second, first ≠ second →
      ¬ (((∑ index, atomMatrix (atom index)) - 1)
        + atomMatrix (D.atom outside) - atomMatrix (atom first)
        - atomMatrix (atom second)).PosDef := by
    intro first second hdistinct hstrict
    have hselectedCard := fourBlockExchangeSet_card_eq_three
      F hcard houtside hdistinct
    have hshape := fourBlockExchangeSet_gap_eq D F hcard houtside hdistinct
    apply htie.2 (fourBlockExchangeSet F hcard outside first second) hselectedCard
    rw [hshape]
    simpa only [atom, pick, hsumAtom] using hstrict
  obtain ⟨first, second, hdistinct, hpsd⟩ :=
    exists_posSemidef_exchange_of_fourBlock_inverseShell_unitOutside
      atom (hsumAtom ▸ hgap) hshell houtsideRaw hrefusal
  let selected := fourBlockExchangeSet F hcard outside first second
  have hselectedCard := fourBlockExchangeSet_card_eq_three
    F hcard houtside hdistinct
  have hselectedOutside := outside_mem_fourBlockExchangeSet
    F hcard outside first second
  have hselectedSubset := fourBlockExchangeSet_subset_insert
    F hcard outside first second
  have hshape := fourBlockExchangeSet_gap_eq D F hcard houtside hdistinct
  have hdominates : Dominates D selected := by
    rw [Dominates]
    rw [show subsetSum D selected - 1
        = (subsetSum D F - 1) + atomMatrix (D.atom outside)
            - atomMatrix (D.atom (pick first))
            - atomMatrix (D.atom (pick second)) from hshape]
    simpa only [atom, hsumAtom] using hpsd
  exact ⟨selected, hselectedCard, hselectedOutside, hselectedSubset, hdominates⟩

/-- Both complement atoms of a tight positive four-block generate weak
exchange dominators. -/
theorem two_compl_fourBlock_exists_exchange_dominators_of_isTie
    (D : WeightedDesign 6 3) (htie : IsTie D)
    (F : Finset (Fin 6)) (hcard : F.card = 4)
    (hgap : (subsetSum D F - 1).PosDef)
    (hall : ∀ label ∈ F, Dominates D (F.erase label))
    {outsideFirst outsideSecond : Fin 6}
    (houtside : Fᶜ = {outsideFirst, outsideSecond})
    (hdistinct : outsideFirst ≠ outsideSecond) :
    (∃ selected : Finset (Fin 6), selected.card = 3
      ∧ outsideFirst ∈ selected ∧ selected ⊆ insert outsideFirst F
      ∧ Dominates D selected)
      ∧ (∃ selected : Finset (Fin 6), selected.card = 3
        ∧ outsideSecond ∈ selected ∧ selected ⊆ insert outsideSecond F
        ∧ Dominates D selected) := by
  have hfirstCompl : outsideFirst ∈ Fᶜ := by
    rw [houtside]
    simp
  have hsecondCompl : outsideSecond ∈ Fᶜ := by
    rw [houtside]
    simp
  have hfirstOutside : outsideFirst ∉ F := Finset.mem_compl.mp hfirstCompl
  have hsecondOutside : outsideSecond ∉ F := Finset.mem_compl.mp hsecondCompl
  obtain ⟨hfirstReading, hsecondReading⟩ :=
    two_compl_fourBlock_invReading_eq_one_of_isTie
      D htie F hcard hgap hall houtside hdistinct
  exact ⟨
    fourBlock_outside_exists_exchange_dominator_of_isTie_of_invReading_eq_one
      D htie F hcard hgap hall hfirstOutside hfirstReading,
    fourBlock_outside_exists_exchange_dominator_of_isTie_of_invReading_eq_one
      D htie F hcard hgap hall hsecondOutside hsecondReading⟩

end Gtz
