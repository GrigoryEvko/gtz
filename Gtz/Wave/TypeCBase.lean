/-
# The frame of the type C: the line of the weights (agent LA20)

## What this module does

Six vectors of `ℝ³` are three pivot atoms `h₁, h₂, h₃` and three light atoms `x₁, x₂, x₃` in a
gauge: the scaled readings of the inverse `N` of the gap of the pivot atoms are the entries of
the matrix of the type C of the campaign reports (CF10 1.2, CF22 1.1).  The two sides have the
entries `-P₃, -P₂, -P₁` and `-Q₃, -Q₂, -Q₁`, and the cross block is

    [[-1, 1, 2 m - 1], [1, -1, 1], [1, 1, -1]]

with the free entry `2 m - 1` at the place `(h₁, x₃)`.  This is the frame of the classes 12.C,
12.E, 12.F and of their children.  The module gives the line of the weights of this frame: the
numbers `θ` and `σ` of the six places are one multiple `lam` of an explicit generator, and the
weight sum is above one if the gap `16 N₀ - F₀²` of the generator is positive.

The source is Lemma G of the type C (CF10 1.2), with the hand derivation of VR5 3.3, 3.4 and
the second read of CF21 section 1.  The Lean text has no Lemma U and no hypothesis on the
dyads: each relation is an instance of the pair identity `Gtz.Pivot.pair_identity_reading`.

## The contents

1. **The generator** (`gB`, `pairSum12`, `pairSum13`, `pairSum23`, `lineMu`, `lineOm`, `lineF`).
2. **One side of the line** (`HalfLine`, `HalfLine.solve`): five pair identities of the three
   places of one side.  The duality `hᵢ ↔ x₍₄₋ᵢ₎`, `Pₖ ↔ Q₍₄₋ₖ₎` maps the matrix to itself, so the
   other side is the same structure at the exchanged arguments.
3. **The line** (`IsLine`, `IsLine.lt_four`): the two sides, one relation of the pair
   `h₃, x₃`, and the diagonal equation of the place `h₂`.
4. **The line of a frame** (`isLine_of_frame`, `frame_line`): eleven pair identities and one
   Parseval line.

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

namespace TypeC

open LightAtom LinkConfig TightFour SpectralChain Light9 Pivot

/-! ## The generator -/

/-- **The polynomial `a₂` of the generator of the type C (CF10 1.2, VR5 3.3).**  The generator of
the pivot side is `a₁ = (Q₂ + Q₃) (P₁ Q₁ - 1)`, `a₂ = gB P₂ Q₁ Q₂ Q₃ m` and
`a₃ = m (Q₁ + Q₂) (P₃ Q₃ - 1)`. -/
def gB (p2 q1 q2 q3 m : ℝ) : ℝ :=
  (q2 + q3) * (p2 * q1 + 1) + m * (p2 * q3 * (q2 - q1) - q1 - q2 - 2 * q3)

/-- **The pair sum `σ₁ + σ₂` of the generator of the type C (VR5 3.4).** -/
def pairSum12 (P1 P2 Q1 Q2 Q3 m : ℝ) : ℝ :=
  (P1 * Q1 - 1) * (-(P2 * Q2) + 2 * P2 * Q3 * m - P2 * Q3 + Q2 + Q3 + 2 * m)
    + (P1 + 1) * gB P2 Q1 Q2 Q3 m

/-- **The pair sum `σ₁ + σ₃` of the generator of the type C (VR5 3.4).** -/
def pairSum13 (P1 P3 Q1 Q2 Q3 m : ℝ) : ℝ :=
  -m * (P3 * Q3 - 1) * (P1 * Q1 - P1 * Q2 - Q1 - Q2 - 2)
    + (P3 + 1) * ((Q2 + Q3) * (P1 * Q1 - 1))

/-- **The pair sum `σ₂ + σ₃` of the generator of the type C (VR5 3.4).** -/
def pairSum23 (P2 P3 Q1 Q2 Q3 m : ℝ) : ℝ :=
  m * (P3 * Q3 - 1) * (P2 * Q1 - P2 * Q2 + Q1 + Q2 + 2) + (P3 + 1) * gB P2 Q1 Q2 Q3 m

/-- **The form `μ = σ₀(h₂) - a₂` of the generator of the type C.** -/
noncomputable def lineMu (P1 P2 P3 Q1 Q2 Q3 m : ℝ) : ℝ :=
  (pairSum12 P1 P2 Q1 Q2 Q3 m + pairSum23 P2 P3 Q1 Q2 Q3 m - pairSum13 P1 P3 Q1 Q2 Q3 m) / 2
    - gB P2 Q1 Q2 Q3 m

/-- **The form `Ω = P₃² a₁ + P₁² a₃ + b₁ + b₂ + b₃` of the generator of the type C.**  The numbers
`b₁, b₂, b₃` of the light places are the images of `a₃, a₂, a₁` with the sign `-1`. -/
def lineOm (P1 P2 P3 Q1 Q2 Q3 m : ℝ) : ℝ :=
  P3 ^ 2 * ((Q2 + Q3) * (P1 * Q1 - 1)) + P1 ^ 2 * (m * (Q1 + Q2) * (P3 * Q3 - 1))
    - m * (P3 + P2) * (Q1 * P1 - 1) - gB Q2 P3 P2 P1 m - (P2 + P1) * (Q3 * P3 - 1)

/-- **The form `F₀ = Σ σ₀(h) - Σ σ₀(x)` of the generator of the type C.** -/
noncomputable def lineF (P1 P2 P3 Q1 Q2 Q3 m : ℝ) : ℝ :=
  (pairSum12 P1 P2 Q1 Q2 Q3 m + pairSum13 P1 P3 Q1 Q2 Q3 m + pairSum23 P2 P3 Q1 Q2 Q3 m) / 2
    + (pairSum12 Q3 Q2 P3 P2 P1 m + pairSum13 Q3 Q1 P3 P2 P1 m + pairSum23 Q2 Q1 P3 P2 P1 m) / 2

/-! ## One side of the line -/

/-- **THE FIVE PAIR IDENTITIES OF ONE SIDE OF THE TYPE C (VR5 3.3, 3.4).**  The numbers `θ₁, θ₂, θ₃`
and `σ₁, σ₂, σ₃` of the three places of one side.  The pair `1, 2` has the partitions with the
minors `-(Q₂ + Q₃)` and `-(Q₁ + Q₃)`, the pair `1, 3` has the minors `Q₂ + Q₃` and `-(Q₁ + Q₂)`,
and the pair `2, 3` has the minor `Q₁ + Q₂`. -/
structure HalfLine (P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3 : ℝ) : Prop where
  r12a : -(Q2 + Q3) * (σ1 + σ2)
    + θ1 * (-(P2 * Q2) + 2 * P2 * Q3 * m - P2 * Q3 + Q2 + Q3 + 2 * m)
    + θ2 * ((P1 + 1) * (Q2 + Q3)) = 0
  r12b : -(Q1 + Q3) * (σ1 + σ2)
    + θ1 * (P2 * Q1 + 2 * P2 * Q3 * m - P2 * Q3 + Q1 + Q3 - 2 * m + 2)
    + θ2 * (-(P1 * Q1) + P1 * Q3 + Q1 + Q3 + 2) = 0
  r13a : (Q2 + Q3) * (σ1 + σ3)
    + θ1 * (-(P3 * Q2) + 2 * P3 * Q3 * m - P3 * Q3 - Q2 - Q3 - 2 * m)
    - θ3 * ((P1 + 1) * (Q2 + Q3)) = 0
  r13b : -(Q1 + Q2) * (σ1 + σ3) + θ1 * ((P3 + 1) * (Q1 + Q2))
    + θ3 * (-(P1 * Q1) + P1 * Q2 + Q1 + Q2 + 2) = 0
  r23 : (Q1 + Q2) * (σ2 + σ3) - θ2 * ((P3 + 1) * (Q1 + Q2))
    + θ3 * (-(P2 * Q1) + P2 * Q2 - Q1 - Q2 - 2) = 0

/-- **THE SOLUTION OF ONE SIDE (the relations (G-12), (G-13) of VR5 3.3 and the pair sums of VR5
3.4).**  If `θ₁` is `lam` times `a₁ = (Q₂ + Q₃) (P₁ Q₁ - 1)` and the three numbers `Q₂ + Q₃`,
`Q₁ + Q₂`, `P₁ Q₁ - 1` are not zero, then `θ₂, θ₃` and the three pair sums are `lam` times the
generator. -/
theorem HalfLine.solve {P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3 lam : ℝ}
    (h : HalfLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3) (hQ23 : Q2 + Q3 ≠ 0)
    (hQ12 : Q1 + Q2 ≠ 0) (hg1 : P1 * Q1 - 1 ≠ 0)
    (h1 : θ1 = lam * ((Q2 + Q3) * (P1 * Q1 - 1))) :
    θ2 = lam * gB P2 Q1 Q2 Q3 m ∧ θ3 = lam * (m * (Q1 + Q2) * (P3 * Q3 - 1))
      ∧ σ1 + σ2 = lam * pairSum12 P1 P2 Q1 Q2 Q3 m
      ∧ σ1 + σ3 = lam * pairSum13 P1 P3 Q1 Q2 Q3 m
      ∧ σ2 + σ3 = lam * pairSum23 P2 P3 Q1 Q2 Q3 m := by
  have ha1 : (Q2 + Q3) * (P1 * Q1 - 1) ≠ 0 := mul_ne_zero hQ23 hg1
  have r12a := h.r12a
  have r12b := h.r12b
  have r13a := h.r13a
  have r13b := h.r13b
  have r23 := h.r23
  have hθ2 : θ2 = lam * gB P2 Q1 Q2 Q3 m := by
    refine mul_left_cancel₀ ha1 ?_
    unfold gB
    linear_combination ((Q1 + Q3) * r12a - (Q2 + Q3) * r12b) / 2
      + ((Q2 + Q3) * (P2 * Q1 + 1) + m * (P2 * Q3 * (Q2 - Q1) - Q1 - Q2 - 2 * Q3)) * h1
  have hθ3 : θ3 = lam * (m * (Q1 + Q2) * (P3 * Q3 - 1)) := by
    refine mul_left_cancel₀ ha1 ?_
    linear_combination (-((Q1 + Q2) * r13a + (Q2 + Q3) * r13b)) / 2
      + (m * (Q1 + Q2) * (P3 * Q3 - 1)) * h1
  refine ⟨hθ2, hθ3, ?_, ?_, ?_⟩
  · refine mul_left_cancel₀ hQ23 ?_
    unfold pairSum12
    linear_combination (-1 : ℝ) * r12a
      + (-(P2 * Q2) + 2 * P2 * Q3 * m - P2 * Q3 + Q2 + Q3 + 2 * m) * h1
      + ((P1 + 1) * (Q2 + Q3)) * hθ2
  · refine mul_left_cancel₀ hQ12 ?_
    unfold pairSum13
    linear_combination (-1 : ℝ) * r13b + ((P3 + 1) * (Q1 + Q2)) * h1
      + (-(P1 * Q1) + P1 * Q2 + Q1 + Q2 + 2) * hθ3
  · refine mul_left_cancel₀ hQ12 ?_
    unfold pairSum23
    linear_combination r23 + ((P3 + 1) * (Q1 + Q2)) * hθ2
      - (-(P2 * Q1) + P2 * Q2 - Q1 - Q2 - 2) * hθ3

/-! ## The line of the weights -/

/-- **THE LINE OF THE WEIGHTS OF THE TYPE C.**  The numbers `θ₁ … θ₆` and `σ₁ … σ₆` of the places
`h₁, h₂, h₃, x₁, x₂, x₃` have the five pair identities of each side, the pair identity of the
pair `h₃, x₃` with the minor zero (the relation (G-III) of VR5 3.3), and the diagonal equation
of the place `h₂` (CF10 (1.2)).  For a configuration: `θ = 2 (1 - s) β` and `σ = 1 - 2 s` at a
pivot atom, `θ = -2 s τ` and `σ = 2 s - 1` at a light atom. -/
structure IsLine (P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ) : Prop where
  heavy : HalfLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3
  light : HalfLine Q3 Q2 Q1 P3 P2 P1 m θ6 θ5 θ4 σ6 σ5 σ4
  cross : (P1 + P2) * θ3 + m * (Q1 + Q2) * θ6 = 0
  diag : 1 = (σ2 - θ2) ^ 2 + θ2 * (P3 ^ 2 * θ1 + P1 ^ 2 * θ3 + θ4 + θ5 + θ6)

/-- **THE WEIGHT SUM ON THE LINE OF THE TYPE C (CF10 (1.4)).**  The numbers `θ, σ` are on the line
of the weights of the type C.  The numbers `P₁ Q₁ - 1`, `P₃ Q₃ - 1`, `Q₂ + Q₃`, `Q₁ + Q₂`,
`P₁ + P₂`, `P₂ + P₃`, `m` and `θ₁` are positive, and the gap `16 N₀ - F₀²` of the generator is
positive, with `N₀ = μ² + a₂ Ω` at the place `h₂`.  Then `Σ σ(h) - Σ σ(x) < 4`.  For a
configuration this is `W > 1`.

The proof.  With `lam = θ₁ / a₁ > 0` the pivot side is `lam` times the generator
(`HalfLine.solve`).  The relation of the pair `h₃, x₃` gives `θ(x₃)`, and the light side is
`-lam` times the generator at the exchanged arguments.  The diagonal equation is `lam² N₀ = 1`.
So `(lam F₀)² < 16`. -/
theorem IsLine.lt_four {P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (h : IsLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6)
    (hg1 : 0 < P1 * Q1 - 1) (hg3 : 0 < P3 * Q3 - 1) (hQ23 : 0 < Q2 + Q3) (hQ12 : 0 < Q1 + Q2)
    (hP12 : 0 < P1 + P2) (hP23 : 0 < P2 + P3) (hm : 0 < m) (hθ1 : 0 < θ1)
    (hgap : 0 < 16 * (lineMu P1 P2 P3 Q1 Q2 Q3 m ^ 2
      + gB P2 Q1 Q2 Q3 m * lineOm P1 P2 P3 Q1 Q2 Q3 m) - lineF P1 P2 P3 Q1 Q2 Q3 m ^ 2) :
    σ1 + σ2 + σ3 - σ4 - σ5 - σ6 < 4 := by
  have ha1 : 0 < (Q2 + Q3) * (P1 * Q1 - 1) := mul_pos hQ23 hg1
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = θ1 / ((Q2 + Q3) * (P1 * Q1 - 1)) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos hθ1 ha1
  have hθ1' : θ1 = lam * ((Q2 + Q3) * (P1 * Q1 - 1)) := by
    rw [hlam]
    exact ((div_eq_iff ha1.ne').mp rfl)
  obtain ⟨hθ2, hθ3, hS12, hS13, hS23⟩ := h.heavy.solve hQ23.ne' hQ12.ne' hg1.ne' hθ1'
  have hθ6 : θ6 = -lam * ((P2 + P1) * (Q3 * P3 - 1)) := by
    refine mul_left_cancel₀ (mul_pos hm hQ12).ne' ?_
    linear_combination h.cross - (P1 + P2) * hθ3
  obtain ⟨hθ5, hθ4, hS65, hS64, hS54⟩ := h.light.solve (by linarith only [hP12] : P2 + P1 ≠ 0)
    (by linarith only [hP23] : P3 + P2 ≠ 0) (by linarith only [hg3] : Q3 * P3 - 1 ≠ 0) hθ6
  -- the three forms of the gap
  have hμ : σ2 - θ2 = lam * lineMu P1 P2 P3 Q1 Q2 Q3 m := by
    unfold lineMu
    linear_combination (hS12 + hS23 - hS13) / 2 - hθ2
  have hΩ : P3 ^ 2 * θ1 + P1 ^ 2 * θ3 + θ4 + θ5 + θ6 = lam * lineOm P1 P2 P3 Q1 Q2 Q3 m := by
    unfold lineOm
    linear_combination P3 ^ 2 * hθ1' + P1 ^ 2 * hθ3 + hθ4 + hθ5 + hθ6
  have hF : σ1 + σ2 + σ3 - σ4 - σ5 - σ6 = lam * lineF P1 P2 P3 Q1 Q2 Q3 m := by
    unfold lineF
    linear_combination (hS12 + hS13 + hS23) / 2 - (hS65 + hS64 + hS54) / 2
  -- the scale
  have hN : lam ^ 2 * (lineMu P1 P2 P3 Q1 Q2 Q3 m ^ 2
      + gB P2 Q1 Q2 Q3 m * lineOm P1 P2 P3 Q1 Q2 Q3 m) = 1 := by
    have d := h.diag
    rw [hμ, hΩ, hθ2] at d
    linear_combination -d
  rw [hF]
  by_contra hcon
  rw [not_lt] at hcon
  have h16 : 0 ≤ (lam * lineF P1 P2 P3 Q1 Q2 Q3 m - 4) * (lam * lineF P1 P2 P3 Q1 Q2 Q3 m + 4) :=
    mul_nonneg (sub_nonneg.mpr hcon) (by linarith)
  have hpos := mul_pos (pow_pos hlam0 2) hgap
  nlinarith

/-! ## The line of the weights from a frame of six vectors -/

/-- **THE LINE OF THE WEIGHTS OF A FRAME OF THE TYPE C (VR5 3.3, 3.4, CF10 (1.2)).**  Six vectors
`y₁ … y₆` (the scaled atoms `h₁, h₂, h₃, x₁, x₂, x₃`) and a form `F = Σ tₑ yₑ yₑᵀ` with the
symmetric right inverse `N`.  The readings `yᵢᵀ N yⱼ` are the entries of the matrix of the type
C: `-P₃, -P₂, -P₁` and `-Q₃, -Q₂, -Q₁` on the two sides, the cross block
`[[-1, 1, 2 m - 1], [1, -1, 1], [1, 1, -1]]`, and the diagonal `d`.  With `θ = 2 t` and
`σ = θ (d + 1) - 1` the eleven pair identities and the diagonal equation of the place `h₂`
hold.  Each pair identity is an instance of `Gtz.Pivot.pair_identity_reading`.  Blind to the
field. -/
theorem isLine_of_frame {F N : Matrix (Fin 3) (Fin 3) ℝ} {y1 y2 y3 y4 y5 y6 : Fin 3 → ℝ}
    {t1 t2 t3 t4 t5 t6 d1 d2 d3 d4 d5 d6 P1 P2 P3 Q1 Q2 Q3 m : ℝ}
    {θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (hFN : F * N = 1) (hsym : Nᵀ = N)
    (hF : F = t1 • atomMatrix y1 + t2 • atomMatrix y2 + t3 • atomMatrix y3 + t4 • atomMatrix y4
      + t5 • atomMatrix y5 + t6 • atomMatrix y6)
    (r11 : y1 ⬝ᵥ (N *ᵥ y1) = d1) (r22 : y2 ⬝ᵥ (N *ᵥ y2) = d2) (r33 : y3 ⬝ᵥ (N *ᵥ y3) = d3)
    (r44 : y4 ⬝ᵥ (N *ᵥ y4) = d4) (r55 : y5 ⬝ᵥ (N *ᵥ y5) = d5) (r66 : y6 ⬝ᵥ (N *ᵥ y6) = d6)
    (r12 : y1 ⬝ᵥ (N *ᵥ y2) = -P3) (r13 : y1 ⬝ᵥ (N *ᵥ y3) = -P2)
    (r23 : y2 ⬝ᵥ (N *ᵥ y3) = -P1) (r45 : y4 ⬝ᵥ (N *ᵥ y5) = -Q3)
    (r46 : y4 ⬝ᵥ (N *ᵥ y6) = -Q2) (r56 : y5 ⬝ᵥ (N *ᵥ y6) = -Q1)
    (r14 : y1 ⬝ᵥ (N *ᵥ y4) = -1) (r15 : y1 ⬝ᵥ (N *ᵥ y5) = 1)
    (r16 : y1 ⬝ᵥ (N *ᵥ y6) = 2 * m - 1) (r24 : y2 ⬝ᵥ (N *ᵥ y4) = 1)
    (r25 : y2 ⬝ᵥ (N *ᵥ y5) = -1) (r26 : y2 ⬝ᵥ (N *ᵥ y6) = 1) (r34 : y3 ⬝ᵥ (N *ᵥ y4) = 1)
    (r35 : y3 ⬝ᵥ (N *ᵥ y5) = 1) (r36 : y3 ⬝ᵥ (N *ᵥ y6) = -1)
    (hθ1 : θ1 = 2 * t1) (hθ2 : θ2 = 2 * t2) (hθ3 : θ3 = 2 * t3) (hθ4 : θ4 = 2 * t4)
    (hθ5 : θ5 = 2 * t5) (hθ6 : θ6 = 2 * t6)
    (hσ1 : σ1 = 2 * t1 * (d1 + 1) - 1) (hσ2 : σ2 = 2 * t2 * (d2 + 1) - 1)
    (hσ3 : σ3 = 2 * t3 * (d3 + 1) - 1) (hσ4 : σ4 = 2 * t4 * (d4 + 1) - 1)
    (hσ5 : σ5 = 2 * t5 * (d5 + 1) - 1) (hσ6 : σ6 = 2 * t6 * (d6 + 1) - 1) :
    IsLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 := by
  subst hθ1 hθ2 hθ3 hθ4 hθ5 hθ6 hσ1 hσ2 hσ3 hσ4 hσ5 hσ6
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm hsym p q
  have r21 := (sw y2 y1).trans r12
  have r31 := (sw y3 y1).trans r13
  have r32 := (sw y3 y2).trans r23
  have r54 := (sw y5 y4).trans r45
  have r64 := (sw y6 y4).trans r46
  have r65 := (sw y6 y5).trans r56
  have r41 := (sw y4 y1).trans r14
  have r51 := (sw y5 y1).trans r15
  have r61 := (sw y6 y1).trans r16
  have r42 := (sw y4 y2).trans r24
  have r52 := (sw y5 y2).trans r25
  have r62 := (sw y6 y2).trans r26
  have r43 := (sw y4 y3).trans r34
  have r53 := (sw y5 y3).trans r35
  have r63 := (sw y6 y3).trans r36
  have p1 := pair_identity_reading hFN hsym (ak := y3) (al := y4) (am := y5) (an := y6)
    (ac := y1) (ad := y2) (wk := t3) (wl := t4) (wm := t5) (wn := t6) (wc := t1) (wd := t2)
    (hF.trans (by abel))
  simp only [r35, r36, r31, r45, r46, r41, r15,
    r16, r11, r32, r42, r25, r26, r22, det3] at p1
  have p2 := pair_identity_reading hFN hsym (ak := y3) (al := y5) (am := y4) (an := y6)
    (ac := y1) (ad := y2) (wk := t3) (wl := t5) (wm := t4) (wn := t6) (wc := t1) (wd := t2)
    (hF.trans (by abel))
  simp only [r34, r36, r31, r54, r56, r51, r14,
    r16, r11, r32, r52, r24, r26, r22, det3] at p2
  have p3 := pair_identity_reading hFN hsym (ak := y2) (al := y4) (am := y5) (an := y6)
    (ac := y1) (ad := y3) (wk := t2) (wl := t4) (wm := t5) (wn := t6) (wc := t1) (wd := t3)
    (hF.trans (by abel))
  simp only [r25, r26, r21, r45, r46, r41, r15,
    r16, r11, r23, r43, r35, r36, r33, det3] at p3
  have p4 := pair_identity_reading hFN hsym (ak := y2) (al := y6) (am := y4) (an := y5)
    (ac := y1) (ad := y3) (wk := t2) (wl := t6) (wm := t4) (wn := t5) (wc := t1) (wd := t3)
    (hF.trans (by abel))
  simp only [r24, r25, r21, r64, r65, r61, r14,
    r15, r11, r23, r63, r34, r35, r33, det3] at p4
  have p5 := pair_identity_reading hFN hsym (ak := y1) (al := y6) (am := y4) (an := y5)
    (ac := y2) (ad := y3) (wk := t1) (wl := t6) (wm := t4) (wn := t5) (wc := t2) (wd := t3)
    (hF.trans (by abel))
  simp only [r14, r15, r12, r64, r65, r62, r24,
    r25, r22, r13, r63, r34, r35, r33, det3] at p5
  have p6 := pair_identity_reading hFN hsym (ak := y4) (al := y3) (am := y2) (an := y1)
    (ac := y6) (ad := y5) (wk := t4) (wl := t3) (wm := t2) (wn := t1) (wc := t6) (wd := t5)
    (hF.trans (by abel))
  simp only [r42, r41, r46, r32, r31, r36, r62,
    r61, r66, r45, r35, r52, r51, r55, det3] at p6
  have p7 := pair_identity_reading hFN hsym (ak := y4) (al := y2) (am := y3) (an := y1)
    (ac := y6) (ad := y5) (wk := t4) (wl := t2) (wm := t3) (wn := t1) (wc := t6) (wd := t5)
    (hF.trans (by abel))
  simp only [r43, r41, r46, r23, r21, r26, r63,
    r61, r66, r45, r25, r53, r51, r55, det3] at p7
  have p8 := pair_identity_reading hFN hsym (ak := y5) (al := y3) (am := y2) (an := y1)
    (ac := y6) (ad := y4) (wk := t5) (wl := t3) (wm := t2) (wn := t1) (wc := t6) (wd := t4)
    (hF.trans (by abel))
  simp only [r52, r51, r56, r32, r31, r36, r62,
    r61, r66, r54, r34, r42, r41, r44, det3] at p8
  have p9 := pair_identity_reading hFN hsym (ak := y5) (al := y1) (am := y3) (an := y2)
    (ac := y6) (ad := y4) (wk := t5) (wl := t1) (wm := t3) (wn := t2) (wc := t6) (wd := t4)
    (hF.trans (by abel))
  simp only [r53, r52, r56, r13, r12, r16, r63,
    r62, r66, r54, r14, r43, r42, r44, det3] at p9
  have p10 := pair_identity_reading hFN hsym (ak := y6) (al := y1) (am := y3) (an := y2)
    (ac := y5) (ad := y4) (wk := t6) (wl := t1) (wm := t3) (wn := t2) (wc := t5) (wd := t4)
    (hF.trans (by abel))
  simp only [r63, r62, r65, r13, r12, r15, r53,
    r52, r55, r64, r14, r43, r42, r44, det3] at p10
  have p11 := pair_identity_reading hFN hsym (ak := y1) (al := y2) (am := y4) (an := y5)
    (ac := y3) (ad := y6) (wk := t1) (wl := t2) (wm := t4) (wn := t5) (wc := t3) (wd := t6)
    (hF.trans (by abel))
  simp only [r14, r15, r13, r24, r25, r23, r34,
    r35, r33, r16, r26, r64, r65, r66, det3] at p11
  -- the diagonal equation of the place `h₂`
  have hd : (N *ᵥ y2) ⬝ᵥ (F *ᵥ (N *ᵥ y2)) = (N *ᵥ y2) ⬝ᵥ y2 := by
    rw [mulVec_mulVec, hFN, one_mulVec]
  rw [hF] at hd
  simp only [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dot_atomMatrix_mulVec] at hd
  rw [dotProduct_comm (N *ᵥ y2) y2] at hd
  simp only [r12, r22, r32, r42, r52, r62] at hd
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
  · linear_combination (-1 : ℝ) * p11
  · linear_combination (-4 * t2) * hd

/-- **THE LINE OF THE WEIGHTS OF A CONFIGURATION IN A GAUGE OF THE TYPE C.**  The six atoms have a
Parseval identity, the gap of the pivot atoms has the symmetric right inverse `N`, and the
scale factors give the cross block `[[-1, 1, 2 m - 1], [1, -1, 1], [1, 1, -1]]` and the entries
`Pₖ, Qₖ` of the two sides.  Then the numbers `θ = 2 (1 - s) β`, `σ = 1 - 2 s` of the pivot atoms
and `θ = -2 r τ`, `σ = 2 r - 1` of the light atoms are on the line of the weights of the type
C. -/
theorem frame_line {h1 h2 h3 x1 x2 x3 : Fin 3 → ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 s3 r1 r2 r3 κ1 κ2 κ3 μ1 μ2 μ3 P1 P2 P3 Q1 Q2 Q3 m : ℝ}
    (hFN : lightTripleGap h1 h2 h3 * N = 1) (hsym : Nᵀ = N)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix x1
      + r2 • atomMatrix x2 + r3 • atomMatrix x3 = 1)
    (hκ1 : κ1 * κ1 * (1 - h1 ⬝ᵥ (N *ᵥ h1)) = 1) (hκ2 : κ2 * κ2 * (1 - h2 ⬝ᵥ (N *ᵥ h2)) = 1)
    (hκ3 : κ3 * κ3 * (1 - h3 ⬝ᵥ (N *ᵥ h3)) = 1)
    (hμ1 : μ1 * μ1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)) = 1) (hμ2 : μ2 * μ2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2)) = 1)
    (hμ3 : μ3 * μ3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c11 : κ1 * μ1 * (h1 ⬝ᵥ (N *ᵥ x1)) = -1) (c12 : κ1 * μ2 * (h1 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c13 : κ1 * μ3 * (h1 ⬝ᵥ (N *ᵥ x3)) = 2 * m - 1) (c21 : κ2 * μ1 * (h2 ⬝ᵥ (N *ᵥ x1)) = 1)
    (c22 : κ2 * μ2 * (h2 ⬝ᵥ (N *ᵥ x2)) = -1) (c23 : κ2 * μ3 * (h2 ⬝ᵥ (N *ᵥ x3)) = 1)
    (c31 : κ3 * μ1 * (h3 ⬝ᵥ (N *ᵥ x1)) = 1) (c32 : κ3 * μ2 * (h3 ⬝ᵥ (N *ᵥ x2)) = 1)
    (c33 : κ3 * μ3 * (h3 ⬝ᵥ (N *ᵥ x3)) = -1)
    (hP1 : κ2 * κ3 * (h2 ⬝ᵥ (N *ᵥ h3)) = -P1) (hP2 : κ1 * κ3 * (h1 ⬝ᵥ (N *ᵥ h3)) = -P2)
    (hP3 : κ1 * κ2 * (h1 ⬝ᵥ (N *ᵥ h2)) = -P3) (hQ1 : μ2 * μ3 * (x2 ⬝ᵥ (N *ᵥ x3)) = -Q1)
    (hQ2 : μ1 * μ3 * (x1 ⬝ᵥ (N *ᵥ x3)) = -Q2) (hQ3 : μ1 * μ2 * (x1 ⬝ᵥ (N *ᵥ x2)) = -Q3) :
    IsLine P1 P2 P3 Q1 Q2 Q3 m (2 * ((1 - s1) * (1 - h1 ⬝ᵥ (N *ᵥ h1))))
      (2 * ((1 - s2) * (1 - h2 ⬝ᵥ (N *ᵥ h2)))) (2 * ((1 - s3) * (1 - h3 ⬝ᵥ (N *ᵥ h3))))
      (2 * (-r1 * (-1 - x1 ⬝ᵥ (N *ᵥ x1)))) (2 * (-r2 * (-1 - x2 ⬝ᵥ (N *ᵥ x2))))
      (2 * (-r3 * (-1 - x3 ⬝ᵥ (N *ᵥ x3)))) (1 - 2 * s1) (1 - 2 * s2) (1 - 2 * s3) (2 * r1 - 1)
      (2 * r2 - 1) (2 * r3 - 1) := by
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
  exact isLine_of_frame hFN hsym hF (smul_reading N κ1 κ1 h1 h1) (smul_reading N κ2 κ2 h2 h2)
    (smul_reading N κ3 κ3 h3 h3) (smul_reading N μ1 μ1 x1 x1) (smul_reading N μ2 μ2 x2 x2)
    (smul_reading N μ3 μ3 x3 x3) ((smul_reading N κ1 κ2 h1 h2).trans hP3)
    ((smul_reading N κ1 κ3 h1 h3).trans hP2) ((smul_reading N κ2 κ3 h2 h3).trans hP1)
    ((smul_reading N μ1 μ2 x1 x2).trans hQ3) ((smul_reading N μ1 μ3 x1 x3).trans hQ2)
    ((smul_reading N μ2 μ3 x2 x3).trans hQ1) ((smul_reading N κ1 μ1 h1 x1).trans c11)
    ((smul_reading N κ1 μ2 h1 x2).trans c12) ((smul_reading N κ1 μ3 h1 x3).trans c13)
    ((smul_reading N κ2 μ1 h2 x1).trans c21) ((smul_reading N κ2 μ2 h2 x2).trans c22)
    ((smul_reading N κ2 μ3 h2 x3).trans c23) ((smul_reading N κ3 μ1 h3 x1).trans c31)
    ((smul_reading N κ3 μ2 h3 x2).trans c32) ((smul_reading N κ3 μ3 h3 x3).trans c33)
    rfl rfl rfl rfl rfl rfl
    (by linear_combination (-(2 * (1 - s1) * (h1 ⬝ᵥ (N *ᵥ h1)))) * hκ1)
    (by linear_combination (-(2 * (1 - s2) * (h2 ⬝ᵥ (N *ᵥ h2)))) * hκ2)
    (by linear_combination (-(2 * (1 - s3) * (h3 ⬝ᵥ (N *ᵥ h3)))) * hκ3)
    (by linear_combination (2 * r1 * (x1 ⬝ᵥ (N *ᵥ x1))) * hμ1)
    (by linear_combination (2 * r2 * (x2 ⬝ᵥ (N *ᵥ x2))) * hμ2)
    (by linear_combination (2 * r3 * (x3 ⬝ᵥ (N *ᵥ x3))) * hμ3)

end TypeC

end Gtz
