/-
# Strict pair minors at every four-three tie

For `1-P=c c^T`, the tie diagonal law gives
`t_i (ell_i-1)=2c_i^2`, while an off-diagonal projection entry gives
`t_i t_j (g_i.g_j)^2=c_i^2c_j^2`.  Hence

`t_i t_j pairGapMinor(i,j)=3c_i^2c_j^2>0`.
-/
import Gtz.Wave.DoubleCorrectedMergeLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- **EVERY DISTINCT PAIR OF A FOUR-THREE TIE IS STRICTLY ADMISSIBLE.** -/
theorem pairGapMinor_pos_of_isTie_fourThree
    (design : WeightedDesign 4 3) (htie : IsTie design)
    {first second : Fin 4} (hdistinct : first ≠ second) :
    0 < pairGapMinor (design.atom first) (design.atom second) := by
  obtain ⟨coVector, _hunit, hentry⟩ := exists_coVector_corankOne design
  have hsq (label : Fin 4) :
      3*coVector label^2 = 1-design.weight label := by
    have hdiag := hentry label label
    have hleverage := leverage_of_isTie (by norm_num) design htie label
    rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
      projectionOfDesign_diagonal, hleverage] at hdiag
    have hweightNe := (design.weight_pos label).ne'
    field_simp [hweightNe] at hdiag
    norm_num at hdiag ⊢
    nlinarith
  have hcFirst := fourThree_coVector_ne_zero design.weight coVector
    design.weight_pos design.weight_sum_one hsq first
  have hcSecond := fourThree_coVector_ne_zero design.weight coVector
    design.weight_pos design.weight_sum_one hsq second
  have hdiagFirst := hentry first first
  have hdiagSecond := hentry second second
  have hoff := hentry first second
  rw [complementProjection, Matrix.sub_apply, Matrix.one_apply_eq,
    projectionOfDesign_diagonal] at hdiagFirst hdiagSecond
  rw [complementProjection, Matrix.sub_apply,
    Matrix.one_apply_ne hdistinct, zero_sub, projectionOfDesign_apply] at hoff
  have hrootFirst : Real.sqrt (design.weight first)^2 = design.weight first :=
    Real.sq_sqrt (design.weight_pos first).le
  have hrootSecond : Real.sqrt (design.weight second)^2 = design.weight second :=
    Real.sq_sqrt (design.weight_pos second).le
  have hoffSq : design.weight first*design.weight second
      * (design.atom first ⬝ᵥ design.atom second)^2
        = coVector first^2*coVector second^2 := by
    have hsquare := congrArg (fun value : ℝ => value^2) hoff
    ring_nf at hsquare
    rw [hrootFirst, hrootSecond] at hsquare
    nlinarith
  have hscaled : design.weight first*design.weight second
      * pairGapMinor (design.atom first) (design.atom second)
        = 3*coVector first^2*coVector second^2 := by
    rw [pairGapMinor]
    have hfirst : design.weight first
        * (leverageOf (design.atom first)-1) = 2*coVector first^2 := by
      nlinarith [hsq first]
    have hsecond : design.weight second
        * (leverageOf (design.atom second)-1) = 2*coVector second^2 := by
      nlinarith [hsq second]
    calc
      _ = (design.weight first*(leverageOf (design.atom first)-1))
            *(design.weight second*(leverageOf (design.atom second)-1))
          - design.weight first*design.weight second
            *(design.atom first ⬝ᵥ design.atom second)^2 := by ring
      _ = _ := by rw [hfirst, hsecond, hoffSq]; ring
  have hright : 0 < 3*coVector first^2*coVector second^2 := by positivity
  have hweights : 0 < design.weight first*design.weight second :=
    mul_pos (design.weight_pos first) (design.weight_pos second)
  nlinarith

end Gtz
