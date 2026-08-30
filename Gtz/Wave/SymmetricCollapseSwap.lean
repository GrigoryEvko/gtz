/-
# The `q <-> n` involution of the Klein-symmetric family

The Klein-symmetric family has one more symmetry: the axis swap `q <-> n`.
It maps the spike pair to the ghost pair and interchanges their weights:

```
  (bp, bq, wq, wn, ap, an, ta, tb)  ->  (ap, an, wn, wq, bp, bq, tb, ta).
```

The three Parseval equations of the image are the three equations of the
source, permuted.  On the eight orbits the swap acts by
`{w,g,b} <-> {w,g,a}`, `{b,f,w} <-> {w,a,e}`, `{b,f,a} <-> {b,a,e}`, and it
fixes the two corner orbits `{w,b,a}` and `{w,b,e}`.  For the six block orbits
the exact criteria are literally interchanged (two need the sign argument that
a positive `2 x 2` determinant makes its two diagonal factors agree in sign).
For the two corner orbits the swap replaces the `(p,q)` leading minor by the
`(p,n)` leading minor, so the module first records Sylvester's criterion in the
order `p, n, q` (`posDef_fin_three_iff'`).

The measured enemy value of the family is symmetric under the swap
(`-64 (ta tb)^2` at `(ta, tb)` and at `(tb, ta)`, ledger entry one hundred).
With this module the tube kill of `SymmetricCollapseDetBranch` transports to
the mirror tube around the swapped singular point
(`orbitStrict_of_swap_inTubeSmall`).
-/
import Gtz.Wave.SymmetricCollapseDetBranch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## Sylvester in the order `p, n, q` -/

/-- The transposition of the last two coordinates. -/
def swapQN : Fin 3 ≃ Fin 3 := Equiv.swap 1 2

theorem swapQN_zero : swapQN 0 = 0 := by
  simp [swapQN, Equiv.swap_apply_of_ne_of_ne]

theorem swapQN_one : swapQN 1 = 2 := by
  simp [swapQN]

theorem swapQN_two : swapQN 2 = 1 := by
  simp [swapQN]

theorem submatrix_swapQN_swapQN (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (M.submatrix swapQN swapQN).submatrix swapQN swapQN = M := by
  ext i j
  simp only [Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [swapQN]

theorem posDef_submatrix_swapQN_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    (M.submatrix swapQN swapQN).PosDef ↔ M.PosDef := by
  constructor
  · intro h
    have := h.submatrix swapQN.injective
    rwa [submatrix_swapQN_swapQN] at this
  · intro h
    exact h.submatrix swapQN.injective

/-- **SYLVESTER IN THE ORDER `p, n, q`.** -/
theorem posDef_fin_three_iff' {M : Matrix (Fin 3) (Fin 3) ℝ} (hsym : M.IsHermitian) :
    M.PosDef ↔ 0 < M 0 0 ∧ 0 < M 0 0 * M 2 2 - M 0 2 ^ 2 ∧ 0 < M.det := by
  rw [← posDef_submatrix_swapQN_iff, posDef_fin_three_iff (hsym.submatrix _),
    Matrix.det_submatrix_equiv_self]
  simp only [Matrix.submatrix_apply, swapQN_zero, swapQN_one, swapQN_two]

/-! ## The involution -/

namespace SymmetricCollapseData

variable (d : SymmetricCollapseData)

/-- The axis swap `q <-> n`: spikes and ghosts interchange, with their weights. -/
def swap : SymmetricCollapseData where
  bp := d.ap
  bq := d.an
  wq := d.wn
  wn := d.wq
  ap := d.bp
  an := d.bq
  ta := d.tb
  tb := d.ta
  ta_pos := d.tb_pos
  tb_pos := d.ta_pos
  tw_pos := by have := d.tw_pos; linarith
  parseval_p := by have := d.parseval_p; linarith
  parseval_q := by have := d.parseval_n; linarith
  parseval_n := by have := d.parseval_q; linarith

theorem swap_swap : d.swap.swap = d := by
  cases d
  rfl

theorem gapWGB_swap_posDef_iff : d.swap.gapWGB.PosDef ↔ d.gapWGA.PosDef := by
  rw [gapWGB_posDef_iff, gapWGA_posDef_iff]
  simp only [swap]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, h2⟩

theorem gapWGA_swap_posDef_iff : d.swap.gapWGA.PosDef ↔ d.gapWGB.PosDef := by
  rw [gapWGA_posDef_iff, gapWGB_posDef_iff]
  simp only [swap]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, h2⟩

/-- A positive `2 x 2` determinant of the block form `(x - 1)(y - 1) - z` with
`z >= 0` makes `x - 1` and `y - 1` agree in sign. -/
theorem same_sign_of_block_pos {x y z : ℝ} (hz : 0 ≤ z) (h : 0 < (x - 1) * (y - 1) - z) :
    (1 < x ↔ 1 < y) := by
  have hprod : 0 < (x - 1) * (y - 1) := by linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · exact ⟨fun h1 => by linarith, fun h1 => by linarith⟩

theorem gapBFW_swap_posDef_iff : d.swap.gapBFW.PosDef ↔ d.gapWAE.PosDef := by
  rw [gapBFW_posDef_iff, gapWAE_posDef_iff]
  simp only [swap]
  have hz : 0 ≤ d.wn ^ 2 * d.wq ^ 2 := by positivity
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h3' : 0 < (d.wq ^ 2 - 1) * (d.wn ^ 2 + 2 * d.an ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2 := by
      linarith [h3]
    refine ⟨h1, ?_, h3'⟩
    have hs := same_sign_of_block_pos hz (x := d.wq ^ 2) (y := d.wn ^ 2 + 2 * d.an ^ 2)
      (by linarith [h3'])
    exact hs.mpr (by linarith)
  · rintro ⟨h1, h2, h3⟩
    have h3' : 0 < (2 * d.an ^ 2 + d.wn ^ 2 - 1) * (d.wq ^ 2 - 1) - d.wn ^ 2 * d.wq ^ 2 := by
      linarith [h3]
    refine ⟨h1, ?_, h3'⟩
    have hs := same_sign_of_block_pos hz (x := d.wq ^ 2) (y := d.wn ^ 2 + 2 * d.an ^ 2)
      (by linarith [h3])
    have := hs.mp h2
    linarith

theorem gapWAE_swap_posDef_iff : d.swap.gapWAE.PosDef ↔ d.gapBFW.PosDef := by
  rw [gapWAE_posDef_iff, gapBFW_posDef_iff]
  simp only [swap]
  have hz : 0 ≤ d.wq ^ 2 * d.wn ^ 2 := by positivity
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h3' : 0 < (2 * d.bq ^ 2 + d.wq ^ 2 - 1) * (d.wn ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2 := by
      linarith [h3]
    refine ⟨h1, ?_, h3'⟩
    have hs := same_sign_of_block_pos hz (x := 2 * d.bq ^ 2 + d.wq ^ 2) (y := d.wn ^ 2)
      (by linarith [h3'])
    exact hs.mpr (by linarith)
  · rintro ⟨h1, h2, h3⟩
    have h3' : 0 < (d.wn ^ 2 - 1) * (d.wq ^ 2 + 2 * d.bq ^ 2 - 1) - d.wn ^ 2 * d.wq ^ 2 := by
      linarith [h3]
    refine ⟨h1, ?_, h3'⟩
    have hs := same_sign_of_block_pos hz (x := 2 * d.bq ^ 2 + d.wq ^ 2) (y := d.wn ^ 2)
      (by linarith [h3])
    have := hs.mp h2
    linarith

theorem gapBFA_swap_posDef_iff : d.swap.gapBFA.PosDef ↔ d.gapBAE.PosDef := by
  rw [gapBFA_posDef_iff, gapBAE_posDef_iff]
  simp only [swap]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h3, by linarith⟩

theorem gapBAE_swap_posDef_iff : d.swap.gapBAE.PosDef ↔ d.gapBFA.PosDef := by
  rw [gapBAE_posDef_iff, gapBFA_posDef_iff]
  simp only [swap]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h3, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h2⟩

theorem detWBA_swap : d.swap.detWBA = d.detWBA := by
  unfold detWBA
  simp only [swap]
  ring

theorem detWBE_swap : d.swap.detWBE = d.detWBE := by
  unfold detWBE
  simp only [swap]
  ring

theorem gapWBA_swap_posDef_iff : d.swap.gapWBA.PosDef ↔ d.gapWBA.PosDef := by
  rw [gapWBA_posDef_iff, posDef_fin_three_iff' d.gapWBA_isHermitian, det_gapWBA, detWBA_swap]
  have h00 : d.gapWBA 0 0 = d.bp ^ 2 + d.ap ^ 2 - 1 := by simp [gapWBA]
  have h02 : d.gapWBA 0 2 = d.ap * d.an := by simp [gapWBA]
  have h22 : d.gapWBA 2 2 = d.wn ^ 2 + d.an ^ 2 - 1 := by simp [gapWBA]
  rw [h00, h02, h22]
  simp only [swap]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], h3⟩

theorem gapWBE_swap_posDef_iff : d.swap.gapWBE.PosDef ↔ d.gapWBE.PosDef := by
  rw [gapWBE_posDef_iff, posDef_fin_three_iff' d.gapWBE_isHermitian, det_gapWBE, detWBE_swap]
  have h00 : d.gapWBE 0 0 = d.bp ^ 2 + d.ap ^ 2 - 1 := by simp [gapWBE]
  have h02 : d.gapWBE 0 2 = -(d.ap * d.an) := by simp [gapWBE]
  have h22 : d.gapWBE 2 2 = d.wn ^ 2 + d.an ^ 2 - 1 := by simp [gapWBE]
  rw [h00, h02, h22]
  simp only [swap]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], h3⟩

/-- **THE INVOLUTION PRESERVES STRICTNESS.** -/
theorem orbitStrict_swap_iff : d.swap.OrbitStrict ↔ d.OrbitStrict := by
  unfold OrbitStrict
  rw [gapWGB_swap_posDef_iff, gapWGA_swap_posDef_iff, gapBFW_swap_posDef_iff,
    gapBFA_swap_posDef_iff, gapWBA_swap_posDef_iff, gapWBE_swap_posDef_iff,
    gapWAE_swap_posDef_iff, gapBAE_swap_posDef_iff]
  tauto

/-- **THE MIRROR TUBE IS TIE-FREE.**  A member whose swap lies in the small tube
has a strict orbit. -/
theorem orbitStrict_of_swap_inTubeSmall (h : d.swap.InTubeSmall) : d.OrbitStrict :=
  (d.orbitStrict_swap_iff).mp (d.swap.orbitStrict_of_inTubeSmall h)

theorem not_isTie_of_swap_inTubeSmall (h : d.swap.InTubeSmall) : ¬ IsTie d.design :=
  d.not_isTie_of_orbitStrict (d.orbitStrict_of_swap_inTubeSmall h)

end SymmetricCollapseData

end Gtz
