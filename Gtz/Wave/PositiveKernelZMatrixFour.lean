/-
# A positive-kernel Z-matrix on four labels

A symmetric matrix with nonpositive off-diagonal entries and a strictly
positive null vector is a weighted graph Laplacian after diagonal scaling,
hence positive semidefinite.  At four labels this module proves the fact by the
explicit six-square identity, with no graph library and no spectral theory.

The second theorem applies it to four ambient vectors.  If the vectors carry a
strictly positive dependency, all oriented pairings are negative, and every
heavy-outside scalar exchange is refused, then

```
  atomGram u - 2 (atomRead u z)(atomRead u z)^T
```

is a positive-kernel Z-matrix.  Since the vectors span `z`, its quadratic form
at a coefficient representation of `z` is `||z||^2 - 2||z||^4`; positivity
therefore forces `||z||^2 <= 1/2`.  Contrapositively, a direction past one half
forces one of the six scalar exchanges to be positive.
-/
import Gtz.Wave.HeavyOutsideExchangeDeterminant
import Gtz.Wave.AtomGramSelection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-! ## 1. The explicit four-label Laplacian identity -/

/-- **A POSITIVE-KERNEL Z-MATRIX ON FOUR LABELS IS PSD.** -/
theorem posSemidef_fin_four_of_offDiag_nonpos_of_pos_kernel
    (form : Matrix (Fin 4) (Fin 4) ℝ)
    (hsymm : formᵀ = form)
    (kernel : Fin 4 → ℝ) (hpos : ∀ index, 0 < kernel index)
    (hkernel : form *ᵥ kernel = 0)
    (hoff : ∀ first second, first ≠ second → form first second ≤ 0) :
    form.PosSemidef := by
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
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · exact isHermitian_of_transpose_eq hsymm
  · intro probe
    rw [star_trivial]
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
    have hterm : ∀ {first second otherOne otherTwo : Fin 4}, first ≠ second →
        0 ≤ (-form first second) * (kernel otherOne * kernel otherTwo)
          * (kernel second * probe first - kernel first * probe second) ^ 2 := by
      intro first second otherOne otherTwo hne
      exact mul_nonneg
        (mul_nonneg (neg_nonneg.mpr (hoff first second hne))
          (mul_nonneg (hpos otherOne).le (hpos otherTwo).le))
        (sq_nonneg _)
    have h01 : 0 ≤ (-form 0 1) * (kernel 2 * kernel 3)
        * (kernel 1 * probe 0 - kernel 0 * probe 1) ^ 2 := hterm (by decide)
    have h02 : 0 ≤ (-form 0 2) * (kernel 1 * kernel 3)
        * (kernel 2 * probe 0 - kernel 0 * probe 2) ^ 2 := hterm (by decide)
    have h03 : 0 ≤ (-form 0 3) * (kernel 1 * kernel 2)
        * (kernel 3 * probe 0 - kernel 0 * probe 3) ^ 2 := hterm (by decide)
    have h12 : 0 ≤ (-form 1 2) * (kernel 0 * kernel 3)
        * (kernel 2 * probe 1 - kernel 1 * probe 2) ^ 2 := hterm (by decide)
    have h13 : 0 ≤ (-form 1 3) * (kernel 0 * kernel 2)
        * (kernel 3 * probe 1 - kernel 1 * probe 3) ^ 2 := hterm (by decide)
    have h23 : 0 ≤ (-form 2 3) * (kernel 0 * kernel 1)
        * (kernel 3 * probe 2 - kernel 2 * probe 3) ^ 2 := hterm (by decide)
    have hprod : 0 < kernel 0 * kernel 1 * kernel 2 * kernel 3 :=
      mul_pos (mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)) (hpos 3)
    nlinarith

/-! ## 2. The oriented four-vector selector -/

/-- **THE ORIENTED HEAVY-OUTSIDE SELECTOR.**  Four spanning vectors with a
positive dependency and negative pairings cannot refuse all six exchanges once
the outside normalized energy passes one half. -/
theorem exists_heavyOutside_scalar_pos_of_oriented_four
    (atom : Fin 4 → (Fin 3 → ℝ))
    (dependency : Fin 4 → ℝ)
    (hdependencyPos : ∀ index, 0 < dependency index)
    (hdependency : atomBlend atom dependency = 0)
    (hpairNeg : ∀ first second, first ≠ second →
      atom first ⬝ᵥ atom second < 0)
    {outside : Fin 3 → ℝ}
    (hspan : ∃ coefficient : Fin 4 → ℝ,
      atomBlend atom coefficient = outside)
    (houtside : 1 / 2 < outside ⬝ᵥ outside) :
    ∃ first second : Fin 4, first ≠ second
      ∧ 0 < (atom first ⬝ᵥ atom second)
          * (2 * (atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)
            - atom first ⬝ᵥ atom second) := by
  by_contra hnone
  push Not at hnone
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
  have hoff : ∀ first second, first ≠ second → defect first second ≤ 0 := by
    intro first second hne
    have hfail := hnone first second hne
    have hp := hpairNeg first second hne
    change atom first ⬝ᵥ atom second
        - 2 * ((atom first ⬝ᵥ outside) * (atom second ⬝ᵥ outside)) ≤ 0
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
    have hsecond : ∑ col, 2 * (reading row * reading col) * dependency col = 0 := by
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
      defect hdefectSymm dependency hdependencyPos hdefectKernel hoff
  obtain ⟨coefficient, hblend⟩ := hspan
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdefectPsd).2 coefficient
  rw [star_trivial] at hquad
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
                        * coefficient col)
                    = _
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
  rw [hquadShape] at hquad
  nlinarith [dotProduct_self_nonneg outside]

end Gtz
