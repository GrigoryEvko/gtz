/-
# The line of the weights of a pivot frame with two free cross entries (agent LA23)

## What this module does

Six vectors of `ℝ³` are three pivot atoms `h₁, h₂, h₃` and three light atoms `x₁, x₂, x₃` in a
gauge.  The scaled readings of the inverse `N` of the gap of the pivot atoms are the numbers
`L₁₂, L₁₃, L₂₃` (pivot pairs), `K₁₂, K₁₃, K₂₃` (light pairs) and the cross block `cᵢⱼ`.  The
module has three parts.

1. **The pair identities with all readings as symbols** (`PairIds`, `pairIds_of_frame`,
   `pairIds_of_gauge`).  Eleven instances of the pair identity `Gtz.Pivot.pair_identity_reading`
   and the diagonal equation of the place `h₁`.  The cross block is not fixed.  This is the
   kernel form of Lemma G7 of agent R7A (report `r7a_report.txt`, section 2.3): R7A and SH1 have
   it as an exact machine identity only.
2. **The frame of the class 97126** (the cross block `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]` with
   the two free entries `f` at `(h₁, x₃)` and `e` at `(h₂, x₁)`).  The generator of the line of
   the weights (`th1 … th6`, `ps12 … ps16`), the solution of the pair identities
   (`PairIds.solve`), and the bound of the weight sum (`PairIds.le_four`): if the gap
   `16 N₀ - F₀²` of the generator is not negative, then `Σ σ(h) - Σ σ(x) ≤ 4`.  For a
   configuration this is `W ≥ 1`.  The sign of `F₀` is not necessary.
3. **Two relations for the other sign patterns** (`PairIds.r14`, `PairIds.cplus`): the relation
   of the pair `h₁, x₁` with the minor zero, and the relation of the pair `h₁, x₃` for the cross
   block `[[1, 1, f], [e, -1, 1], [1, 1, -1]]` (the pattern `C+` of agent SH1).

## Field status

Each statement is a polynomial identity or an inequality of real numbers.  The identities are
blind to the field.
-/
import Mathlib
import Gtz.Wave.PairIdentity
import Gtz.Wave.LightNineTheoremH

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace ElevenC

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## The pair identities with all readings as symbols -/

/-- **THE PAIR IDENTITIES OF A PIVOT FRAME, WITH ALL READINGS AS SYMBOLS.**  The numbers `θ₁ … θ₆`
and `σ₁ … σ₆` of the places `h₁, h₂, h₃, x₁, x₂, x₃`.  For a partition `k l | m n | c d` of the six
places the pair identity is `D (σ_c + σ_d) + θ_c (μ_c - D) + θ_d (μ_d - D) = 0` with the minor
`D = L_km L_ln - L_kn L_lm` of the readings.  The field `i12a` is the pair `h₁, h₂` with the
partition `h₃ x₁ | x₂ x₃`.  The other fields have the partitions of the proof of
`pairIds_of_frame`.  The field `diag` is the diagonal equation of the place `h₁`.  For a
configuration: `θ = 2 (1 - s) β` and `σ = 1 - 2 s` at a pivot atom, `θ = -2 s τ` and
`σ = 2 s - 1` at a light atom. -/
structure PairIds (L12 L13 L23 K12 K13 K23 c11 c12 c13 c21 c22 c23 c31 c32 c33
    θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ) : Prop where
  i12a : (c32 * K13 - c33 * K12) * (σ1 + σ2) + θ1 * (L13 * (K12 * c13 - K13 * c12) - c11 * (c32 *
    c13 - c33 * c12) - (c32 * K13 - c33 * K12)) + θ2 * (L23 * (K12 * c23 - K13 * c22) - c21 * (c32 *
    c23 - c33 * c22) - (c32 * K13 - c33 * K12)) = 0
  i12b : (c31 * K23 - c33 * K12) * (σ1 + σ2) + θ1 * (L13 * (K12 * c13 - K23 * c11) - c12 * (c31 *
    c13 - c33 * c11) - (c31 * K23 - c33 * K12)) + θ2 * (L23 * (K12 * c23 - K23 * c21) - c22 * (c31 *
    c23 - c33 * c21) - (c31 * K23 - c33 * K12)) = 0
  i13a : (c22 * K13 - c23 * K12) * (σ1 + σ3) + θ1 * (L12 * (K12 * c13 - K13 * c12) - c11 * (c22 *
    c13 - c23 * c12) - (c22 * K13 - c23 * K12)) + θ3 * (L23 * (K12 * c33 - K13 * c32) - c31 * (c22 *
    c33 - c23 * c32) - (c22 * K13 - c23 * K12)) = 0
  i13b : (c21 * K23 - c23 * K12) * (σ1 + σ3) + θ1 * (L12 * (K12 * c13 - K23 * c11) - c12 * (c21 *
    c13 - c23 * c11) - (c21 * K23 - c23 * K12)) + θ3 * (L23 * (K12 * c33 - K23 * c31) - c32 * (c21 *
    c33 - c23 * c31) - (c21 * K23 - c23 * K12)) = 0
  i14a : (c22 * c33 - c23 * c32) * (σ1 + σ4) + θ1 * (L12 * (c32 * c13 - c33 * c12) - L13 * (c22 *
    c13 - c23 * c12) - (c22 * c33 - c23 * c32)) + θ4 * (c21 * (c32 * K13 - c33 * K12) - c31 * (c22 *
    K13 - c23 * K12) - (c22 * c33 - c23 * c32)) = 0
  i14b : (L23 * K23 - c23 * c32) * (σ1 + σ4) + θ1 * (L12 * (c32 * c13 - K23 * L13) - c12 * (L23 *
    c13 - c23 * L13) - (L23 * K23 - c23 * c32)) + θ4 * (c21 * (c32 * K13 - K23 * c31) - K12 * (L23 *
    K13 - c23 * c31) - (L23 * K23 - c23 * c32)) = 0
  i15a : (c21 * c33 - c23 * c31) * (σ1 + σ5) + θ1 * (L12 * (c31 * c13 - c33 * c11) - L13 * (c21 *
    c13 - c23 * c11) - (c21 * c33 - c23 * c31)) + θ5 * (c22 * (c31 * K23 - c33 * K12) - c32 * (c21 *
    K23 - c23 * K12) - (c21 * c33 - c23 * c31)) = 0
  i15b : (L23 * K13 - c23 * c31) * (σ1 + σ5) + θ1 * (L12 * (c31 * c13 - K13 * L13) - c11 * (L23 *
    c13 - c23 * L13) - (L23 * K13 - c23 * c31)) + θ5 * (c22 * (c31 * K23 - K13 * c32) - K12 * (L23 *
    K23 - c23 * c32) - (L23 * K13 - c23 * c31)) = 0
  i16a : (c21 * c32 - c22 * c31) * (σ1 + σ6) + θ1 * (L12 * (c31 * c12 - c32 * c11) - L13 * (c21 *
    c12 - c22 * c11) - (c21 * c32 - c22 * c31)) + θ6 * (c23 * (c31 * K23 - c32 * K13) - c33 * (c21 *
    K23 - c22 * K13) - (c21 * c32 - c22 * c31)) = 0
  i16b : (L23 * K12 - c22 * c31) * (σ1 + σ6) + θ1 * (L12 * (c31 * c12 - K12 * L13) - c11 * (L23 *
    c12 - c22 * L13) - (L23 * K12 - c22 * c31)) + θ6 * (c23 * (c31 * K23 - K12 * c33) - K13 * (L23 *
    K23 - c22 * c33) - (L23 * K12 - c22 * c31)) = 0
  i23 : (c11 * K23 - c12 * K13) * (σ2 + σ3) + θ2 * (L12 * (K13 * c22 - K23 * c21) - c23 * (c11 * c22
    - c12 * c21) - (c11 * K23 - c12 * K13)) + θ3 * (L13 * (K13 * c32 - K23 * c31) - c33 * (c11 * c32
    - c12 * c31) - (c11 * K23 - c12 * K13)) = 0
  diag : 1 = (σ1 - θ1) ^ 2 + θ1 * (L12 ^ 2 * θ2 + L13 ^ 2 * θ3 + c11 ^ 2 * θ4 + c12 ^ 2 * θ5 + c13 ^
    2 * θ6)

/-- **THE PAIR IDENTITIES OF A FRAME OF SIX VECTORS.**  Six vectors `y₁ … y₆` (the scaled atoms
`h₁, h₂, h₃, x₁, x₂, x₃`) and a form `F = Σ tₑ yₑ yₑᵀ` with the symmetric right inverse `N`.  The
readings `yᵢᵀ N yⱼ` are the symbols of `PairIds`, and the diagonal readings are `d₁ … d₆`.  With
`θ = 2 t` and `σ = θ (d + 1) - 1` the eleven pair identities and the diagonal equation of the
place `h₁` hold.  Each pair identity is an instance of `Gtz.Pivot.pair_identity_reading`.  Blind
to the field. -/
theorem pairIds_of_frame {F N : Matrix (Fin 3) (Fin 3) ℝ} {y1 y2 y3 y4 y5 y6 : Fin 3 → ℝ}
    {t1 t2 t3 t4 t5 t6 d1 d2 d3 d4 d5 d6 L12 L13 L23 K12 K13 K23 c11 c12 c13 c21 c22 c23 c31 c32 c33
    θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hF : F = t1 • atomMatrix y1 + t2 • atomMatrix y2 + t3 • atomMatrix y3 + t4 • atomMatrix y4
      + t5 • atomMatrix y5 + t6 • atomMatrix y6)
    (r11 : y1 ⬝ᵥ (N *ᵥ y1) = d1) (r22 : y2 ⬝ᵥ (N *ᵥ y2) = d2) (r33 : y3 ⬝ᵥ (N *ᵥ y3) = d3)
    (r44 : y4 ⬝ᵥ (N *ᵥ y4) = d4) (r55 : y5 ⬝ᵥ (N *ᵥ y5) = d5) (r66 : y6 ⬝ᵥ (N *ᵥ y6) = d6)
    (r12 : y1 ⬝ᵥ (N *ᵥ y2) = L12) (r13 : y1 ⬝ᵥ (N *ᵥ y3) = L13) (r23 : y2 ⬝ᵥ (N *ᵥ y3) = L23)
    (r45 : y4 ⬝ᵥ (N *ᵥ y5) = K12) (r46 : y4 ⬝ᵥ (N *ᵥ y6) = K13) (r56 : y5 ⬝ᵥ (N *ᵥ y6) = K23)
    (r14 : y1 ⬝ᵥ (N *ᵥ y4) = c11) (r15 : y1 ⬝ᵥ (N *ᵥ y5) = c12) (r16 : y1 ⬝ᵥ (N *ᵥ y6) = c13)
    (r24 : y2 ⬝ᵥ (N *ᵥ y4) = c21) (r25 : y2 ⬝ᵥ (N *ᵥ y5) = c22) (r26 : y2 ⬝ᵥ (N *ᵥ y6) = c23)
    (r34 : y3 ⬝ᵥ (N *ᵥ y4) = c31) (r35 : y3 ⬝ᵥ (N *ᵥ y5) = c32) (r36 : y3 ⬝ᵥ (N *ᵥ y6) = c33)
    (hθ1 : θ1 = 2 * t1) (hθ2 : θ2 = 2 * t2) (hθ3 : θ3 = 2 * t3) (hθ4 : θ4 = 2 * t4) (hθ5 : θ5 = 2 *
      t5) (hθ6 : θ6 = 2 * t6)
    (hσ1 : σ1 = 2 * t1 * (d1 + 1) - 1) (hσ2 : σ2 = 2 * t2 * (d2 + 1) - 1) (hσ3 : σ3 = 2 * t3 * (d3 +
      1) - 1) (hσ4 : σ4 = 2 * t4 * (d4 + 1) - 1) (hσ5 : σ5 = 2 * t5 * (d5 + 1) - 1) (hσ6 : σ6 = 2 *
      t6 * (d6 + 1) - 1) :
    PairIds L12 L13 L23 K12 K13 K23 c11 c12 c13 c21 c22 c23 c31 c32 c33
      θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 := by
  subst hθ1 hθ2 hθ3 hθ4 hθ5 hθ6 hσ1 hσ2 hσ3 hσ4 hσ5 hσ6
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm hsym p q
  have r21 := (sw y2 y1).trans r12
  have r31 := (sw y3 y1).trans r13
  have r41 := (sw y4 y1).trans r14
  have r51 := (sw y5 y1).trans r15
  have r61 := (sw y6 y1).trans r16
  have r32 := (sw y3 y2).trans r23
  have r42 := (sw y4 y2).trans r24
  have r52 := (sw y5 y2).trans r25
  have r62 := (sw y6 y2).trans r26
  have r43 := (sw y4 y3).trans r34
  have r53 := (sw y5 y3).trans r35
  have r63 := (sw y6 y3).trans r36
  have r54 := (sw y5 y4).trans r45
  have r64 := (sw y6 y4).trans r46
  have r65 := (sw y6 y5).trans r56
  have p1 := pair_identity_reading hFN hsym (ak := y3) (al := y4) (am := y5) (an := y6)
    (ac := y1) (ad := y2) (wk := t3) (wl := t4) (wm := t5) (wn := t6) (wc := t1) (wd := t2)
    (hF.trans (by abel))
  simp only [r35, r36, r31, r45, r46, r41, r15, r16, r11, r32, r42, r25, r26, r22, det3] at p1
  have p2 := pair_identity_reading hFN hsym (ak := y3) (al := y5) (am := y4) (an := y6)
    (ac := y1) (ad := y2) (wk := t3) (wl := t5) (wm := t4) (wn := t6) (wc := t1) (wd := t2)
    (hF.trans (by abel))
  simp only [r34, r36, r31, r54, r56, r51, r14, r16, r11, r32, r52, r24, r26, r22, det3] at p2
  have p3 := pair_identity_reading hFN hsym (ak := y2) (al := y4) (am := y5) (an := y6)
    (ac := y1) (ad := y3) (wk := t2) (wl := t4) (wm := t5) (wn := t6) (wc := t1) (wd := t3)
    (hF.trans (by abel))
  simp only [r25, r26, r21, r45, r46, r41, r15, r16, r11, r23, r43, r35, r36, r33, det3] at p3
  have p4 := pair_identity_reading hFN hsym (ak := y2) (al := y5) (am := y4) (an := y6)
    (ac := y1) (ad := y3) (wk := t2) (wl := t5) (wm := t4) (wn := t6) (wc := t1) (wd := t3)
    (hF.trans (by abel))
  simp only [r24, r26, r21, r54, r56, r51, r14, r16, r11, r23, r53, r34, r36, r33, det3] at p4
  have p5 := pair_identity_reading hFN hsym (ak := y2) (al := y3) (am := y5) (an := y6)
    (ac := y1) (ad := y4) (wk := t2) (wl := t3) (wm := t5) (wn := t6) (wc := t1) (wd := t4)
    (hF.trans (by abel))
  simp only [r25, r26, r21, r35, r36, r31, r15, r16, r11, r24, r34, r45, r46, r44, det3] at p5
  have p6 := pair_identity_reading hFN hsym (ak := y2) (al := y5) (am := y3) (an := y6)
    (ac := y1) (ad := y4) (wk := t2) (wl := t5) (wm := t3) (wn := t6) (wc := t1) (wd := t4)
    (hF.trans (by abel))
  simp only [r23, r26, r21, r53, r56, r51, r13, r16, r11, r24, r54, r43, r46, r44, det3] at p6
  have p7 := pair_identity_reading hFN hsym (ak := y2) (al := y3) (am := y4) (an := y6)
    (ac := y1) (ad := y5) (wk := t2) (wl := t3) (wm := t4) (wn := t6) (wc := t1) (wd := t5)
    (hF.trans (by abel))
  simp only [r24, r26, r21, r34, r36, r31, r14, r16, r11, r25, r35, r54, r56, r55, det3] at p7
  have p8 := pair_identity_reading hFN hsym (ak := y2) (al := y4) (am := y3) (an := y6)
    (ac := y1) (ad := y5) (wk := t2) (wl := t4) (wm := t3) (wn := t6) (wc := t1) (wd := t5)
    (hF.trans (by abel))
  simp only [r23, r26, r21, r43, r46, r41, r13, r16, r11, r25, r45, r53, r56, r55, det3] at p8
  have p9 := pair_identity_reading hFN hsym (ak := y2) (al := y3) (am := y4) (an := y5)
    (ac := y1) (ad := y6) (wk := t2) (wl := t3) (wm := t4) (wn := t5) (wc := t1) (wd := t6)
    (hF.trans (by abel))
  simp only [r24, r25, r21, r34, r35, r31, r14, r15, r11, r26, r36, r64, r65, r66, det3] at p9
  have p10 := pair_identity_reading hFN hsym (ak := y2) (al := y4) (am := y3) (an := y5)
    (ac := y1) (ad := y6) (wk := t2) (wl := t4) (wm := t3) (wn := t5) (wc := t1) (wd := t6)
    (hF.trans (by abel))
  simp only [r23, r25, r21, r43, r45, r41, r13, r15, r11, r26, r46, r63, r65, r66, det3] at p10
  have p11 := pair_identity_reading hFN hsym (ak := y1) (al := y6) (am := y4) (an := y5)
    (ac := y2) (ad := y3) (wk := t1) (wl := t6) (wm := t4) (wn := t5) (wc := t2) (wd := t3)
    (hF.trans (by abel))
  simp only [r14, r15, r12, r64, r65, r62, r24, r25, r22, r13, r63, r34, r35, r33, det3] at p11
  have hd : (N *ᵥ y1) ⬝ᵥ (F *ᵥ (N *ᵥ y1)) = (N *ᵥ y1) ⬝ᵥ y1 := by
    rw [mulVec_mulVec, hFN, one_mulVec]
  rw [hF] at hd
  simp only [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dot_atomMatrix_mulVec] at hd
  rw [dotProduct_comm (N *ᵥ y1) y1] at hd
  simp only [r11, r21, r31, r41, r51, r61] at hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination 2 * p1
  · linear_combination 2 * p2
  · linear_combination 2 * p3
  · linear_combination 2 * p4
  · linear_combination 2 * p5
  · linear_combination 2 * p6
  · linear_combination 2 * p7
  · linear_combination 2 * p8
  · linear_combination 2 * p9
  · linear_combination 2 * p10
  · linear_combination 2 * p11
  · linear_combination (-4 * t1) * hd

/-- **THE PAIR IDENTITIES OF A CONFIGURATION IN A GAUGE.**  The six atoms have a Parseval identity,
the gap of the pivot atoms has the symmetric right inverse `N`, and the scale factors have
`κ² β = 1` and `μ² τ = 1`.  The scaled readings are the symbols of `PairIds`.  Then the numbers
`θ = 2 (1 - s) β`, `σ = 1 - 2 s` of the pivot atoms and `θ = -2 r τ`, `σ = 2 r - 1` of the light
atoms have the pair identities.  There is no hypothesis on the cross block. -/
theorem pairIds_of_gauge {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 : ℝ}
    {L12 L13 L23 K12 K13 K23 c11 c12 c13 c21 c22 c23 c31 c32 c33 : ℝ}
    (hFN : lightTripleGap h1 h2 h3 * N = 1) (hsym : Nᵀ = N)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (e12 : κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) = L12) (e13 : κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) = L13)
    (e23 : κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) = L23) (f12 : μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) = K12)
    (f13 : μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) = K13) (f23 : μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) = K23)
    (g11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = c11) (g12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = c12)
    (g13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = c13) (g21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = c21)
    (g22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = c22) (g23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = c23)
    (g31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = c31) (g32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = c32)
    (g33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = c33) :
    PairIds L12 L13 L23 K12 K13 K23 c11 c12 c13 c21 c22 c23 c31 c32 c33
      (2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1)))) (2 * ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2))))
      (2 * ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3)))) (2 * (-r1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1))))
      (2 * (-r2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)))) (2 * (-r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3))))
      (1 - 2 * s1) (1 - 2 * s2) (1 - 2 * s3) (2 * r1 - 1) (2 * r2 - 1) (2 * r3 - 1) := by
  have hF : lightTripleGap h1 h2 h3
      = ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))) • atomMatrix (κ1 • h1)
        + ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2))) • atomMatrix (κ2 • h2)
        + ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3))) • atomMatrix (κ3 • h3)
        + (-r1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1))) • atomMatrix (μ1 • x1)
        + (-r2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2))) • atomMatrix (μ2 • x2)
        + (-r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3))) • atomMatrix (μ3 • x3) := by
    rw [gap_eq_of_parseval hpars, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul,
      Frame.smul_atom_scale hκ1, Frame.smul_atom_scale hκ2, Frame.smul_atom_scale hκ3,
      Frame.smul_atom_scale hμ1, Frame.smul_atom_scale hμ2, Frame.smul_atom_scale hμ3]
  exact pairIds_of_frame hFN hsym hF (smul_reading N κ1 κ1 h1 h1) (smul_reading N κ2 κ2 h2 h2)
    (smul_reading N κ3 κ3 h3 h3) (smul_reading N μ1 μ1 x1 x1) (smul_reading N μ2 μ2 x2 x2)
    (smul_reading N μ3 μ3 x3 x3) ((smul_reading N κ1 κ2 h1 h2).trans e12)
    ((smul_reading N κ1 κ3 h1 h3).trans e13) ((smul_reading N κ2 κ3 h2 h3).trans e23)
    ((smul_reading N μ1 μ2 x1 x2).trans f12) ((smul_reading N μ1 μ3 x1 x3).trans f13)
    ((smul_reading N μ2 μ3 x2 x3).trans f23) ((smul_reading N κ1 μ1 h1 x1).trans g11)
    ((smul_reading N κ1 μ2 h1 x2).trans g12) ((smul_reading N κ1 μ3 h1 x3).trans g13)
    ((smul_reading N κ2 μ1 h2 x1).trans g21) ((smul_reading N κ2 μ2 h2 x2).trans g22)
    ((smul_reading N κ2 μ3 h2 x3).trans g23) ((smul_reading N κ3 μ1 h3 x1).trans g31)
    ((smul_reading N κ3 μ2 h3 x2).trans g32) ((smul_reading N κ3 μ3 h3 x3).trans g33)
    rfl rfl rfl rfl rfl rfl
    (by linear_combination (-(2 * (1 - s1) * (h1 ⬝ᵥ (N *ᵥ h1)))) * hκ1)
    (by linear_combination (-(2 * (1 - s2) * (h2 ⬝ᵥ (N *ᵥ h2)))) * hκ2)
    (by linear_combination (-(2 * (1 - s3) * (h3 ⬝ᵥ (N *ᵥ h3)))) * hκ3)
    (by linear_combination (2 * r1 * (x1 ⬝ᵥ (N *ᵥ x1))) * hμ1)
    (by linear_combination (2 * r2 * (x2 ⬝ᵥ (N *ᵥ x2))) * hμ2)
    (by linear_combination (2 * r3 * (x3 ⬝ᵥ (N *ᵥ x3))) * hμ3)

/-! ## The generator of the frame of the class 97126 -/

/-- The number `θ₀` of the place `h₁` of the generator of the frame of the class 97126 (R7A 2.3,
SH1 2.4).  A polynomial in the entries `Pₖ, Qₖ` and the free entries `e, f`. -/
def th1 (P1 Q1 Q2 Q3 e : ℝ) : ℝ :=
  (Q2 + Q3) * (e + 1) * (P1 * Q1 - 1)

/-- The number `θ₀` of the place `h₂` of the generator of the frame of the class 97126 (R7A 2.3,
SH1 2.4).  A polynomial in the entries `Pₖ, Qₖ` and the free entries `e, f`. -/
def th2 (P2 Q1 Q2 Q3 f : ℝ) : ℝ :=
  -P2 * Q1 * Q3 * f + P2 * Q2 * Q3 * f + 2 * P2 * Q1 * Q2 + P2 * Q1 * Q3 + P2 * Q2 * Q3 - Q1 * f
    - Q2 * f - 2 * Q3 * f - Q1 + Q2

/-- The number `θ₀` of the place `h₃` of the generator of the frame of the class 97126 (R7A 2.3,
SH1 2.4).  A polynomial in the entries `Pₖ, Qₖ` and the free entries `e, f`. -/
def th3 (P3 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  P3 * Q1 * Q3 * e * f - P3 * Q1 * Q2 * e + P3 * Q2 * Q3 * f + P3 * Q1 * Q2 + P3 * Q1 * Q3
    + P3 * Q2 * Q3 - Q1 * e * f - Q2 * e * f - Q3 * e * f - Q1 * e + Q3 * f - Q2

/-- The number `θ₀` of the place `x₁` of the generator of the frame of the class 97126 (R7A 2.3,
SH1 2.4).  A polynomial in the entries `Pₖ, Qₖ` and the free entries `e, f`. -/
def th4 (P1 P2 P3 Q1 f : ℝ) : ℝ :=
  -((P2 + P3) * (f + 1) * (P1 * Q1 - 1))

/-- The number `θ₀` of the place `x₂` of the generator of the frame of the class 97126 (R7A 2.3,
SH1 2.4).  A polynomial in the entries `Pₖ, Qₖ` and the free entries `e, f`. -/
def th5 (P1 P2 P3 Q2 e f : ℝ) : ℝ :=
  -P1 * P2 * Q2 * e * f + P1 * P3 * Q2 * f - P2 * P3 * Q2 * e - P1 * P2 * Q2 - P1 * P3 * Q2
    + P1 * e * f - P2 * P3 * Q2 + P2 * e * f + P3 * e * f + P1 * f - P2 * e + P3

/-- The number `θ₀` of the place `x₃` of the generator of the frame of the class 97126 (R7A 2.3,
SH1 2.4).  A polynomial in the entries `Pₖ, Qₖ` and the free entries `e, f`. -/
def th6 (P1 P2 P3 Q3 e : ℝ) : ℝ :=
  P1 * P2 * Q3 * e - P2 * P3 * Q3 * e - P1 * P2 * Q3 - 2 * P1 * P3 * Q3 - P2 * P3 * Q3 + P1 * e
    + 2 * P2 * e + P3 * e + P1 - P3

/-- The pair sum `σ₀ + σ₀` of the places `1, 2` of the generator of the frame of the class 97126
(35 terms). -/
def ps12 (P1 P2 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  P1 * P2 * Q1 * Q3 * e * f - P1 * P2 * Q1 * Q2 * e + P1 * P2 * Q2 * Q3 * f + P1 * P2 * Q1 * Q2
    + P1 * P2 * Q1 * Q3 + P1 * P2 * Q2 * Q3 + P1 * Q1 * Q2 * e + P1 * Q1 * Q3 * e + P1 * Q1 * e * f
    - P2 * Q1 * Q3 * f + P2 * Q2 * Q3 * f - P2 * Q3 * e * f + P1 * Q1 * Q2 + P1 * Q1 * Q3
    + P1 * Q1 * e - P1 * Q2 * f - 2 * P1 * Q3 * f + 2 * P2 * Q1 * Q2 + P2 * Q1 * Q3 + P2 * Q2 * Q3
    + P2 * Q2 * e - P2 * Q3 * f + P1 * Q2 + P2 * Q2 - Q1 * f - Q2 * e - Q2 * f - Q3 * e - 2 * Q3 * f
    - e * f - Q1 - Q3 - e - f - 1

/-- The pair sum `σ₀ + σ₀` of the places `1, 3` of the generator of the frame of the class 97126
(38 terms). -/
def ps13 (P1 P3 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  -P1 * P3 * Q1 * Q3 * f + P1 * P3 * Q2 * Q3 * f + P3 * Q1 * Q3 * e * f + 2 * P1 * P3 * Q1 * Q2
    + P1 * P3 * Q1 * Q3 + P1 * P3 * Q2 * Q3 + P1 * Q1 * Q2 * e + P1 * Q1 * Q3 * e - P1 * Q2 * e * f
    - P1 * Q3 * e * f - P3 * Q1 * Q2 * e + P3 * Q2 * Q3 * f + P3 * Q3 * e * f + P1 * Q1 * Q2
    + P1 * Q1 * Q3 + P1 * Q1 * f + P1 * Q3 * f + P3 * Q1 * Q2 + P3 * Q1 * Q3 + P3 * Q2 * Q3
    - P3 * Q2 * e + P3 * Q3 * f - Q1 * e * f - Q2 * e * f - Q3 * e * f + P1 * Q1 - P1 * Q2 - P3 * Q2
    - Q1 * e - Q2 * e - Q3 * e + Q3 * f - e * f - 2 * Q2 - Q3 - e - f - 1

/-- The pair sum `σ₀ + σ₀` of the places `2, 3` of the generator of the frame of the class 97126
(38 terms). -/
def ps23 (P2 P3 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  P2 * P3 * Q1 * Q2 * e + P2 * P3 * Q1 * Q3 * e + P3 * Q1 * Q3 * e * f + P2 * P3 * Q1 * Q2
    + P2 * P3 * Q1 * Q3 - P2 * Q1 * Q3 * f - P2 * Q1 * e * f + P2 * Q2 * Q3 * f + P2 * Q2 * e * f
    - P3 * Q1 * Q2 * e - P3 * Q1 * e * f + P3 * Q2 * Q3 * f + 2 * P2 * Q1 * Q2 + P2 * Q1 * Q3
    - P2 * Q1 * e + P2 * Q2 * Q3 - P2 * Q3 * e + P3 * Q1 * Q2 + P3 * Q1 * Q3 - P3 * Q1 * e
    + P3 * Q2 * Q3 - P3 * Q2 * f - Q1 * e * f - Q2 * e * f - Q3 * e * f + P2 * Q2 + P2 * Q3
    + P3 * Q2 + 2 * P3 * Q3 - Q1 * e - Q1 * f - Q2 * f - Q3 * f - e * f - Q1 - e - f - 1

/-- The pair sum `σ₀ + σ₀` of the places `1, 4` of the generator of the frame of the class 97126
(40 terms). -/
def ps14 (P1 P2 P3 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  P1 * P2 * Q2 * Q3 * f + P1 * P3 * Q2 * Q3 * f - P2 * P3 * Q1 * Q2 * e - P2 * P3 * Q1 * Q3 * e
    - P1 * P2 * Q1 * f + P1 * P2 * Q2 * Q3 - P1 * P3 * Q1 * f + P1 * P3 * Q2 * Q3 + P1 * Q1 * Q2 * e
    + P1 * Q1 * Q3 * e - P1 * Q2 * e * f - P1 * Q3 * e * f - P2 * P3 * Q1 * Q2 - P2 * P3 * Q1 * Q3
    + P2 * Q1 * e * f - P2 * Q2 * e * f + P3 * Q1 * e * f + P3 * Q3 * e * f - P1 * P2 * Q1
    - P1 * P3 * Q1 + P1 * Q1 * Q2 + P1 * Q1 * Q3 - P1 * Q2 * f - P1 * Q3 * f + P2 * Q1 * e
    + P2 * Q3 * e - P2 * Q3 * f + P3 * Q1 * e - P3 * Q2 * e + P3 * Q2 * f + P2 * Q2 + P2 * f
    - P3 * Q3 + P3 * f - Q2 * e - Q3 * e + P2 + P3 - Q2 - Q3

/-- The pair sum `σ₀ + σ₀` of the places `1, 5` of the generator of the frame of the class 97126
(40 terms). -/
def ps15 (P1 P2 P3 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  P1 * P2 * Q1 * Q3 * e * f - P1 * P2 * Q2 * e * f - P1 * P3 * Q1 * Q3 * f - P2 * P3 * Q1 * Q2 * e
    + P1 * P2 * Q1 * Q3 + P1 * P3 * Q1 * Q3 + P1 * P3 * Q2 * f + P1 * Q1 * Q2 * e + P1 * Q1 * Q3 * e
    + P1 * Q1 * e * f - P2 * P3 * Q1 * Q2 - P2 * P3 * Q2 * e + P2 * Q1 * e * f - P2 * Q2 * e * f
    - P2 * Q3 * e * f + P3 * Q1 * e * f - P1 * P2 * Q2 - P1 * P3 * Q2 + P1 * Q1 * Q2 + P1 * Q1 * Q3
    + P1 * Q1 * f + P1 * e * f - P2 * P3 * Q2 - P2 * Q1 * e + P2 * e * f + P3 * Q2 * f + P3 * Q3 * f
    + P3 * e * f + P1 * f - P2 * Q2 - P2 * Q3 - P2 * e + P3 * Q1 - P3 * Q2 - P3 * Q3 - Q2 * e
    - Q3 * e + P3 - Q2 - Q3

/-- The pair sum `σ₀ + σ₀` of the places `1, 6` of the generator of the frame of the class 97126
(34 terms). -/
def ps16 (P1 P2 P3 Q1 Q2 Q3 e : ℝ) : ℝ :=
  -P1 * P2 * Q1 * Q2 * e - P2 * P3 * Q1 * Q3 * e + P1 * P2 * Q1 * Q2 + P1 * P2 * Q3 * e
    + 2 * P1 * P3 * Q1 * Q2 + P1 * Q1 * Q2 * e + P1 * Q1 * Q3 * e - P2 * P3 * Q1 * Q3
    - P2 * P3 * Q3 * e - P1 * P2 * Q3 - 2 * P1 * P3 * Q3 + P1 * Q1 * Q2 + P1 * Q1 * Q3 + P1 * Q1 * e
    - P2 * P3 * Q3 + 2 * P2 * Q1 * e + P2 * Q2 * e + P2 * Q3 * e + P3 * Q1 * e + P1 * Q1 + P1 * e
    - P2 * Q2 - P2 * Q3 + 2 * P2 * e - P3 * Q1 - 2 * P3 * Q2 - 2 * P3 * Q3 + P3 * e - Q2 * e
    - Q3 * e + P1 - P3 - Q2 - Q3

/-- **The form `μ = σ₀(h₁) - θ₀(h₁)` of the generator of the frame of the class 97126.** -/
noncomputable def lineM (P1 P2 P3 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  ((ps12 P1 P2 Q1 Q2 Q3 e f) + (ps13 P1 P3 Q1 Q2 Q3 e f) - (ps23 P2 P3 Q1 Q2 Q3 e f)) / 2
    - (th1 P1 Q1 Q2 Q3 e)

/-- **The form `Ω = P₃² θ₀(h₂) + P₂² θ₀(h₃) + θ₀(x₁) + θ₀(x₂) + f² θ₀(x₃)` of the generator.** -/
def lineOm (P1 P2 P3 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  P3 ^ 2 * (th2 P2 Q1 Q2 Q3 f) + P2 ^ 2 * (th3 P3 Q1 Q2 Q3 e f) + (th4 P1 P2 P3 Q1 f)
    + (th5 P1 P2 P3 Q2 e f) + f ^ 2 * (th6 P1 P2 P3 Q3 e)

/-- **The form `F₀ = Σ σ₀(h) - Σ σ₀(x)` of the generator of the frame of the class 97126.** -/
def lineF (P1 P2 P3 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  2 * (ps12 P1 P2 Q1 Q2 Q3 e f) + 2 * (ps13 P1 P3 Q1 Q2 Q3 e f) - (ps23 P2 P3 Q1 Q2 Q3 e f)
    - (ps14 P1 P2 P3 Q1 Q2 Q3 e f) - (ps15 P1 P2 P3 Q1 Q2 Q3 e f) - (ps16 P1 P2 P3 Q1 Q2 Q3 e)

/-- **The scale `N₀ = μ² + θ₀(h₁) Ω` of the generator at the place `h₁`.** -/
noncomputable def lineN (P1 P2 P3 Q1 Q2 Q3 e f : ℝ) : ℝ :=
  lineM P1 P2 P3 Q1 Q2 Q3 e f ^ 2 + (th1 P1 Q1 Q2 Q3 e) * lineOm P1 P2 P3 Q1 Q2 Q3 e f

/-! ## The solution of the pair identities -/

/-- **THE SOLUTION OF THE PAIR IDENTITIES OF THE FRAME OF THE CLASS 97126 (Lemma G7 of R7A for this
frame).**  The cross block is `[[-1, 1, f], [e, -1, 1], [1, 1, -1]]` and the entries of the two
sides are `-Pₖ` and `-Qₖ`.  If `θ(h₁)` is `lam` times `θ₀(h₁) = (Q₂ + Q₃) (e + 1) (P₁ Q₁ - 1)` and
the numbers `Q₂ + Q₃`, `Q₁ + Q₂`, `P₁ Q₁ - 1`, `e + 1` are not zero, then the five other numbers
`θ` and the six pair sums are `lam` times the generator.  Blind to the field. -/
theorem PairIds.solve {P1 P2 P3 Q1 Q2 Q3 e f θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 lam : ℝ}
    (h : PairIds (-P3) (-P2) (-P1) (-Q3) (-Q2) (-Q1) (-1) 1 f e (-1) 1 1 1 (-1)
      θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6)
    (hQ23 : Q2 + Q3 ≠ 0) (hQ12 : Q1 + Q2 ≠ 0) (hg1 : P1 * Q1 - 1 ≠ 0) (he : e + 1 ≠ 0)
    (h1 : θ1 = lam * (th1 P1 Q1 Q2 Q3 e)) :
    θ2 = lam * (th2 P2 Q1 Q2 Q3 f)
      ∧ θ3 = lam * (th3 P3 Q1 Q2 Q3 e f)
      ∧ θ4 = lam * (th4 P1 P2 P3 Q1 f)
      ∧ θ5 = lam * (th5 P1 P2 P3 Q2 e f)
      ∧ θ6 = lam * (th6 P1 P2 P3 Q3 e)
      ∧ σ1 + σ2 = lam * (ps12 P1 P2 Q1 Q2 Q3 e f)
      ∧ σ1 + σ3 = lam * (ps13 P1 P3 Q1 Q2 Q3 e f)
      ∧ σ2 + σ3 = lam * (ps23 P2 P3 Q1 Q2 Q3 e f)
      ∧ σ1 + σ4 = lam * (ps14 P1 P2 P3 Q1 Q2 Q3 e f)
      ∧ σ1 + σ5 = lam * (ps15 P1 P2 P3 Q1 Q2 Q3 e f)
      ∧ σ1 + σ6 = lam * (ps16 P1 P2 P3 Q1 Q2 Q3 e) := by
  have ha1 : (th1 P1 Q1 Q2 Q3 e) ≠ 0 := by
    unfold th1
    exact mul_ne_zero (mul_ne_zero hQ23 he) hg1
  have hθ2 : θ2 = lam * (th2 P2 Q1 Q2 Q3 f) := by
    refine mul_left_cancel₀ ha1 ?_
    linear_combination (norm := skip) -((-Q1 - Q3) * h.i12a - (-Q2 - Q3) * h.i12b)
      + (th2 P2 Q1 Q2 Q3 f) * h1
    unfold th1 th2
    ring
  have hθ3 : θ3 = lam * (th3 P3 Q1 Q2 Q3 e f) := by
    refine mul_left_cancel₀ ha1 ?_
    linear_combination (norm := skip) ((-Q1 * e + Q3) * h.i13a - (Q2 + Q3) * h.i13b)
      + (th3 P3 Q1 Q2 Q3 e f) * h1
    unfold th1 th3
    ring
  have hθ5 : θ5 = lam * (th5 P1 P2 P3 Q2 e f) := by
    refine mul_left_cancel₀ ha1 ?_
    linear_combination (norm := skip) ((P1 * Q2 - 1) * h.i15a - (-e - 1) * h.i15b)
      + (th5 P1 P2 P3 Q2 e f) * h1
    unfold th1 th5
    ring
  have hθ6 : θ6 = lam * (th6 P1 P2 P3 Q3 e) := by
    refine mul_left_cancel₀ ha1 ?_
    linear_combination (norm := skip) -((P1 * Q3 + 1) * h.i16a - (e + 1) * h.i16b)
      + (th6 P1 P2 P3 Q3 e) * h1
    unfold th1 th6
    ring
  have hθ4 : θ4 = lam * (th4 P1 P2 P3 Q1 f) := by
    refine mul_left_cancel₀ ha1 ?_
    linear_combination (norm := skip) (-(P1 * Q1 - 1)) * h.i14a + (th4 P1 P2 P3 Q1 f) * h1
    unfold th1 th4
    ring
  refine ⟨hθ2, hθ3, hθ4, hθ5, hθ6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mul_left_cancel₀ (neg_ne_zero.mpr hQ23 : -(Q2 + Q3) ≠ 0) ?_
    linear_combination (norm := skip) h.i12a - (P2 * Q3 * f - P2 * Q2 + Q2 + Q3 + f + 1) * h1
      - (P1 * Q2 + P1 * Q3 + Q2 + Q3) * hθ2
    unfold ps12 th1 th2
    ring
  · refine mul_left_cancel₀ (hQ23 : Q2 + Q3 ≠ 0) ?_
    linear_combination (norm := skip) h.i13a - (P3 * Q3 * f - P3 * Q2 - Q2 - Q3 - f - 1) * h1
      - (-P1 * Q2 - P1 * Q3 - Q2 - Q3) * hθ3
    unfold ps13 th1 th3
    ring
  · refine mul_left_cancel₀ (hQ12 : Q1 + Q2 ≠ 0) ?_
    linear_combination (norm := skip) h.i23 - (-P3 * Q1 * e - P3 * Q2 - Q1 - Q2 + e - 1) * hθ2
      - (-P2 * Q1 + P2 * Q2 - Q1 - Q2 - 2) * hθ3
    unfold ps23 th2 th3
    ring
  · refine mul_left_cancel₀ (hg1 : P1 * Q1 - 1 ≠ 0) ?_
    linear_combination (norm := skip) h.i14b - (P2 * P3 * Q1 - P1 * Q1 + P1 * f - P3 * f - P2
      + 1) * h1 - (P1 * Q2 * Q3 - P1 * Q1 + Q1 * e - Q2 * e - Q3 + 1) * hθ4
    unfold ps14 th1 th4
    ring
  · refine mul_left_cancel₀ (neg_ne_zero.mpr he : -(e + 1) ≠ 0) ?_
    linear_combination (norm := skip) h.i15a - (P2 * e * f - P3 * f + P2 + P3 + e + 1) * h1
      - (Q1 * e + Q1 + e + 1) * hθ5
    unfold ps15 th1 th5
    ring
  · refine mul_left_cancel₀ (he : e + 1 ≠ 0) ?_
    linear_combination (norm := skip) h.i16a - (P2 * e - P2 - 2 * P3 - e - 1) * h1 - (-Q1 * e - Q1
      - e - 1) * hθ6
    unfold ps16 th1 th6
    ring

/-! ## The bound of the weight sum -/

/-- **THE WEIGHT SUM ON THE LINE OF THE FRAME OF THE CLASS 97126 (SH1 1.1, CF10 (1.4)).**
The numbers `θ, σ` have the pair identities of the cross block
`[[-1, 1, f], [e, -1, 1], [1, 1, -1]]`.  The numbers `Q₂ + Q₃`, `Q₁ + Q₂`, `P₁ Q₁ - 1`, `e + 1`
and `θ(h₁)` are positive, and the gap `16 N₀ - F₀²` of the generator is not negative, with
`N₀ = μ² + θ₀(h₁) Ω` at the place `h₁`.  Then `Σ σ(h) - Σ σ(x) ≤ 4`.  For a configuration this is
`W ≥ 1`.

The proof.  With `lam = θ(h₁) / θ₀(h₁) > 0` the numbers `θ` and the pair sums are `lam` times the
generator (`PairIds.solve`).  The diagonal equation is `lam² N₀ = 1`.  So `(lam F₀)² ≤ 16`.
The sign of `F₀` is not used. -/
theorem PairIds.le_four {P1 P2 P3 Q1 Q2 Q3 e f θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (h : PairIds (-P3) (-P2) (-P1) (-Q3) (-Q2) (-Q1) (-1) 1 f e (-1) 1 1 1 (-1)
      θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6)
    (hQ23 : 0 < Q2 + Q3) (hQ12 : 0 < Q1 + Q2) (hg1 : 0 < P1 * Q1 - 1) (he : 0 < e + 1)
    (hθ1 : 0 < θ1)
    (hgap : 0 ≤ 16 * lineN P1 P2 P3 Q1 Q2 Q3 e f - lineF P1 P2 P3 Q1 Q2 Q3 e f ^ 2) :
    σ1 + σ2 + σ3 - σ4 - σ5 - σ6 ≤ 4 := by
  have ha1 : 0 < th1 P1 Q1 Q2 Q3 e := by
    unfold th1
    exact mul_pos (mul_pos hQ23 he) hg1
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = θ1 / th1 P1 Q1 Q2 Q3 e := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos hθ1 ha1
  have hθ1' : θ1 = lam * th1 P1 Q1 Q2 Q3 e := by
    rw [hlam]
    exact ((div_eq_iff ha1.ne').mp rfl)
  obtain ⟨hθ2, hθ3, hθ4, hθ5, hθ6, hS12, hS13, hS23, hS14, hS15, hS16⟩ :=
    h.solve hQ23.ne' hQ12.ne' hg1.ne' he.ne' hθ1'
  have hM : σ1 - θ1 = lam * lineM P1 P2 P3 Q1 Q2 Q3 e f := by
    unfold lineM
    linear_combination (hS12 + hS13 - hS23) / 2 - hθ1'
  have hΩ : P3 ^ 2 * θ2 + P2 ^ 2 * θ3 + θ4 + θ5 + f ^ 2 * θ6
      = lam * lineOm P1 P2 P3 Q1 Q2 Q3 e f := by
    unfold lineOm
    linear_combination P3 ^ 2 * hθ2 + P2 ^ 2 * hθ3 + hθ4 + hθ5 + f ^ 2 * hθ6
  have hF : σ1 + σ2 + σ3 - σ4 - σ5 - σ6 = lam * lineF P1 P2 P3 Q1 Q2 Q3 e f := by
    unfold lineF
    linear_combination 2 * hS12 + 2 * hS13 - hS23 - hS14 - hS15 - hS16
  have hN : lam ^ 2 * lineN P1 P2 P3 Q1 Q2 Q3 e f = 1 := by
    have d := h.diag
    unfold lineN
    linear_combination (-1 : ℝ) * d - (σ1 - θ1 + lam * lineM P1 P2 P3 Q1 Q2 Q3 e f) * hM
      - (lam * lineOm P1 P2 P3 Q1 Q2 Q3 e f) * hθ1' - θ1 * hΩ
  rw [hF]
  by_contra hcon
  rw [not_le] at hcon
  have h16 : 0 < (lam * lineF P1 P2 P3 Q1 Q2 Q3 e f - 4)
      * (lam * lineF P1 P2 P3 Q1 Q2 Q3 e f + 4) :=
    mul_pos (by linarith only [hcon]) (by linarith only [hcon])
  have hnn := mul_nonneg (pow_pos hlam0 2).le hgap
  nlinarith only [h16, hnn, hN]

/-! ## Two relations for the other sign patterns -/

/-- **THE RELATION OF THE PAIR `h₁, x₁` WITH THE MINOR ZERO (the relation (R14) of R7A 2.4, the
identity (TA) of SH1 2.4 in the canonical gauge).**  The rows `h₂, h₃` of the cross block are
`(c₂₁, s, -s)` and `(c₃₁, -s, s)`, and the entry `(h₁, x₂)` is `1`.  Then the minor of the
partition `h₂ h₃ | x₂ x₃` is zero, and
`s ((1 + c₁₃) (P₂ + P₃) θ(h₁) + (c₂₁ + c₃₁) (Q₂ + Q₃) θ(x₁)) = 0`.  Blind to the field. -/
theorem PairIds.r14 {P1 P2 P3 Q1 Q2 Q3 c11 c13 c21 c31 s θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (h : PairIds (-P3) (-P2) (-P1) (-Q3) (-Q2) (-Q1) c11 1 c13 c21 s (-s) c31 (-s) s
      θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6) :
    s * ((1 + c13) * (P2 + P3) * θ1 + (c21 + c31) * (Q2 + Q3) * θ4) = 0 := by
  linear_combination h.i14a

/-- **THE RELATION OF THE PAIR `h₁, x₃` FOR THE CROSS BLOCK `[[1, 1, f], [e, -1, 1], [1, 1, -1]]`
(the pattern `C+` of SH1 2.4 (e)).**  Two pair identities of the pair `h₁, x₃` give
`(Q₂ + Q₃) (P₁ Q₁ - 1) θ(x₃) = (P₁ - P₃) (P₂ Q₃ - 1) θ(h₁)`.  This is the ratio of the two numbers
`θ₀` of the generator of this cross block.  Blind to the field. -/
theorem PairIds.cplus {P1 P2 P3 Q1 Q2 Q3 e f θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (h : PairIds (-P3) (-P2) (-P1) (-Q3) (-Q2) (-Q1) 1 1 f e (-1) 1 1 1 (-1)
      θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6)
    (he : e + 1 ≠ 0) :
    (Q2 + Q3) * (P1 * Q1 - 1) * θ6 = (P1 - P3) * (P2 * Q3 - 1) * θ1 := by
  refine mul_left_cancel₀ he ?_
  linear_combination -((P1 * Q3 + 1) * h.i16a - (e + 1) * h.i16b)

end ElevenC

end Gtz
