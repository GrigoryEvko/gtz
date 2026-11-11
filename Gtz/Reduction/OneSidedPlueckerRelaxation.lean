/-
# The one-sided Pluecker relaxation: the certificate of the cell `(4,2)`, and the weighted cell `(6,3)`

For real vectors each three-term Pluecker relation says that, of three products of absolute
Pluecker coordinates, the largest is the sum of the two others.  The one-sided relaxation keeps
only the inequality `m_long ≥ m₁ + m₂`, with the long product of a fixed chirotope.  In the
coordinates `y = log r` this set is convex.  Over the complex numbers the opposite inequality
holds (the triangle inequality), so the relaxation keeps the real field.

This module gives the rank-two cell `(4,2)` in full.  Four points of the projective line in the
cyclic order `1, 2, 3, 4` have ONE relation, the equality of Ptolemy

    `r₁₃ r₂₄ = r₁₂ r₃₄ + r₁₄ r₂₃`,

and the one-sided set is `r₁₂ r₃₄ + r₁₄ r₂₃ ≤ r₁₃ r₂₄`.  At the uniform weight `1/4` the odds are
`3`, and the determinant of the gap of the pair `C` is the row

    `D_C = 9 r_C² - 3 (the four squares of the pairs that meet C in one label) + r_{Cᶜ}²`.

## The results

* `Gtz.oneSidedPtolemy_certificate`: a polynomial identity
  `∑_C μ_C D_C = q (r₁₃ r₂₄ - r₁₂ r₃₄ - r₁₄ r₂₃)`.  Each `μ_C` and `q` is a cubic polynomial with
  coefficients `≥ 0`.  The multipliers `μ_C` are sums of the triangle products `r_ab r_ac r_bc`,
  and `q` is one half of the sum of the four star products `r_ab r_ac r_ad`.
* `Gtz.oneSidedPtolemy_exists_nonneg_row`: at each positive point of the one-sided set, some row
  `D_C` is nonnegative.  This is the relaxed sign law of the cell `(4,2)`.
* `Gtz.oneSidedPtolemy_square_certificate`: an identity with QUADRATIC multipliers and a square,
  `∑_C μ_C D_C = (1/2) A B (r₁₃ r₂₄ - r₁₂ r₃₄ - r₁₄ r₂₃) + (1/4) A B (r₁₃ - r₂₄)²` with
  `A = r₁₂ + r₃₄`, `B = r₁₄ + r₂₃`.  `Gtz.oneSidedPtolemy_square_lower_bound` is its form on the
  one-sided set.
* `Gtz.planeBracket_threeTerm` and `Gtz.planeGapDet_eq_ptolemyRow`: the relation of Ptolemy for four
  vectors of the plane, and the Cauchy-Binet form of the gap determinant.
* `Gtz.exists_nonneg_planeGapDet_of_cyclic`: four vectors of the plane in the cyclic order (each
  bracket `[i j]` with `i < j` is positive) have a pair with a nonnegative gap determinant.

## Field and size

The certificate uses the relation with ONE sign, so it is not valid for Hermitian vectors: there
the moduli obey `r₁₃ r₂₄ ≤ r₁₂ r₃₄ + r₁₄ r₂₃`.  The result is for the uniform cell `(4,2)` only.
The multipliers come from a linear program (degree three is the least degree that is feasible
with coefficients `≥ 0`).  The forks X1 and X2 found the identity of degree three at the same
time (`Gtz/Reduction/NonnegCoefficientCertificate.lean`).
The same statement at general weights of the cell `(6,3)` is FALSE:
`Gtz.oneSided_weighted_sixThree_false` is an integer witness (a strict point of the one-sided set
of a real chirotope with twenty negative weighted determinants).  The witness has the heaviest
weight `0.443`.  At the uniform weight of the cell `(6,3)` the relaxed statement is open (no
counterexample in 3896 runs of a solver with hard constraints, report of agent X4,
`scratchpad/fakecrux/logs/fresh/forks/x4_report.txt`).
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- The row of a pair of the uniform cell `(4,2)` in the moduli of the six brackets: the pair
`own`, its complement `opp`, and the four pairs that meet the pair in one label.  For real
vectors of the plane this is the determinant of the gap of the pair
(`Gtz.planeGapDet_eq_ptolemyRow`). -/
def ptolemyRow (own opp mixed₁ mixed₂ mixed₃ mixed₄ : ℝ) : ℝ :=
  9 * own ^ 2 - 3 * (mixed₁ ^ 2 + mixed₂ ^ 2 + mixed₃ ^ 2 + mixed₄ ^ 2) + opp ^ 2

/-- **The certificate of the one-sided cell `(4,2)`.**  A polynomial identity.  The six
multipliers on the left and the multiplier on the right have coefficients `≥ 0`. -/
theorem oneSidedPtolemy_certificate (r12 r13 r14 r23 r24 r34 : ℝ) :
    (1 / 16) * (r12 * r13 * r23 + r12 * r14 * r24) * ptolemyRow r12 r34 r13 r14 r23 r24
      + ((1 / 32) * (r12 * r13 * r23) + (3 / 32) * (r12 * r14 * r24)
          + (1 / 32) * (r13 * r14 * r34) + (3 / 32) * (r23 * r24 * r34))
        * ptolemyRow r13 r24 r12 r14 r23 r34
      + (1 / 16) * (r12 * r14 * r24 + r13 * r14 * r34) * ptolemyRow r14 r23 r12 r13 r24 r34
      + (1 / 16) * (r12 * r13 * r23 + r23 * r24 * r34) * ptolemyRow r23 r14 r12 r13 r24 r34
      + ((3 / 32) * (r12 * r13 * r23) + (1 / 32) * (r12 * r14 * r24)
          + (3 / 32) * (r13 * r14 * r34) + (1 / 32) * (r23 * r24 * r34))
        * ptolemyRow r24 r13 r12 r14 r23 r34
      + (1 / 16) * (r13 * r14 * r34 + r23 * r24 * r34) * ptolemyRow r34 r12 r13 r14 r23 r24
      = (1 / 2) * (r12 * r13 * r14 + r12 * r23 * r24 + r13 * r23 * r34 + r14 * r24 * r34)
        * (r13 * r24 - r12 * r34 - r14 * r23) := by
  unfold ptolemyRow
  ring

/-- **The relaxed sign law of the cell `(4,2)`.**  At a positive point of the one-sided set
`r₁₂ r₃₄ + r₁₄ r₂₃ ≤ r₁₃ r₂₄`, one of the six rows is nonnegative. -/
theorem oneSidedPtolemy_exists_nonneg_row {r12 r13 r14 r23 r24 r34 : ℝ}
    (h12 : 0 < r12) (h13 : 0 < r13) (h14 : 0 < r14) (h23 : 0 < r23) (h24 : 0 < r24)
    (h34 : 0 < r34) (hlong : r12 * r34 + r14 * r23 ≤ r13 * r24) :
    0 ≤ ptolemyRow r12 r34 r13 r14 r23 r24 ∨ 0 ≤ ptolemyRow r13 r24 r12 r14 r23 r34
      ∨ 0 ≤ ptolemyRow r14 r23 r12 r13 r24 r34 ∨ 0 ≤ ptolemyRow r23 r14 r12 r13 r24 r34
      ∨ 0 ≤ ptolemyRow r24 r13 r12 r14 r23 r34 ∨ 0 ≤ ptolemyRow r34 r12 r13 r14 r23 r24 := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨hD12, hD13, hD14, hD23, hD24, hD34⟩ := hcon
  have hid := oneSidedPtolemy_certificate r12 r13 r14 r23 r24 r34
  have hright : 0 ≤ (1 / 2) * (r12 * r13 * r14 + r12 * r23 * r24 + r13 * r23 * r34
      + r14 * r24 * r34) * (r13 * r24 - r12 * r34 - r14 * r23) :=
    mul_nonneg (by positivity) (by linarith)
  have t12 : (1 / 16) * (r12 * r13 * r23 + r12 * r14 * r24)
      * ptolemyRow r12 r34 r13 r14 r23 r24 < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hD12
  have t13 : ((1 / 32) * (r12 * r13 * r23) + (3 / 32) * (r12 * r14 * r24)
      + (1 / 32) * (r13 * r14 * r34) + (3 / 32) * (r23 * r24 * r34))
      * ptolemyRow r13 r24 r12 r14 r23 r34 < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hD13
  have t14 : (1 / 16) * (r12 * r14 * r24 + r13 * r14 * r34)
      * ptolemyRow r14 r23 r12 r13 r24 r34 < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hD14
  have t23 : (1 / 16) * (r12 * r13 * r23 + r23 * r24 * r34)
      * ptolemyRow r23 r14 r12 r13 r24 r34 < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hD23
  have t24 : ((3 / 32) * (r12 * r13 * r23) + (1 / 32) * (r12 * r14 * r24)
      + (3 / 32) * (r13 * r14 * r34) + (1 / 32) * (r23 * r24 * r34))
      * ptolemyRow r24 r13 r12 r14 r23 r34 < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hD24
  have t34 : (1 / 16) * (r13 * r14 * r34 + r23 * r24 * r34)
      * ptolemyRow r34 r12 r13 r14 r23 r24 < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hD34
  linarith

/-- **The certificate of degree two, with a square.**  A polynomial identity with quadratic
multipliers.  With `A = r₁₂ + r₃₄` and `B = r₁₄ + r₂₃` (the sums of the two short matchings):

    `∑_C μ_C D_C = (1/2) A B (r₁₃ r₂₄ - r₁₂ r₃₄ - r₁₄ r₂₃) + (1/4) A B (r₁₃ - r₂₄)²`.

The multipliers are `μ₁₃ = μ₂₄ = A B / 16`, and `μ_C = r_C × (the sum of the other short
matching) / 16` for a short pair `C`.  The linear program with nonnegative coefficients has no
solution at this degree: the remainder `(r₁₃ - r₂₄)²` is a term of the arithmetic-geometric
type (a relative entropy certificate found it).  On the real points the first term is zero, so
the positive combination of the six rows is `(1/4) A B (r₁₃ - r₂₄)²`. -/
theorem oneSidedPtolemy_square_certificate (r12 r13 r14 r23 r24 r34 : ℝ) :
    (1 / 16) * (r12 * (r14 + r23)) * ptolemyRow r12 r34 r13 r14 r23 r24
      + (1 / 16) * ((r12 + r34) * (r14 + r23)) * ptolemyRow r13 r24 r12 r14 r23 r34
      + (1 / 16) * (r14 * (r12 + r34)) * ptolemyRow r14 r23 r12 r13 r24 r34
      + (1 / 16) * (r23 * (r12 + r34)) * ptolemyRow r23 r14 r12 r13 r24 r34
      + (1 / 16) * ((r12 + r34) * (r14 + r23)) * ptolemyRow r24 r13 r12 r14 r23 r34
      + (1 / 16) * (r34 * (r14 + r23)) * ptolemyRow r34 r12 r13 r14 r23 r24
      = (1 / 2) * ((r12 + r34) * (r14 + r23)) * (r13 * r24 - r12 * r34 - r14 * r23)
        + (1 / 4) * ((r12 + r34) * (r14 + r23)) * (r13 - r24) ^ 2 := by
  unfold ptolemyRow
  ring

/-- **The quantitative form on the one-sided set.**  At a nonnegative point of the one-sided
set the positive combination of the six rows of `Gtz.oneSidedPtolemy_square_certificate` is at
least `(1/4) (r₁₂ + r₃₄) (r₁₄ + r₂₃) (r₁₃ - r₂₄)²`. -/
theorem oneSidedPtolemy_square_lower_bound {r12 r13 r14 r23 r24 r34 : ℝ}
    (h12 : 0 ≤ r12) (h14 : 0 ≤ r14) (h23 : 0 ≤ r23) (h34 : 0 ≤ r34)
    (hlong : r12 * r34 + r14 * r23 ≤ r13 * r24) :
    (1 / 4) * ((r12 + r34) * (r14 + r23)) * (r13 - r24) ^ 2
      ≤ (1 / 16) * (r12 * (r14 + r23)) * ptolemyRow r12 r34 r13 r14 r23 r24
        + (1 / 16) * ((r12 + r34) * (r14 + r23)) * ptolemyRow r13 r24 r12 r14 r23 r34
        + (1 / 16) * (r14 * (r12 + r34)) * ptolemyRow r14 r23 r12 r13 r24 r34
        + (1 / 16) * (r23 * (r12 + r34)) * ptolemyRow r23 r14 r12 r13 r24 r34
        + (1 / 16) * ((r12 + r34) * (r14 + r23)) * ptolemyRow r24 r13 r12 r14 r23 r34
        + (1 / 16) * (r34 * (r14 + r23)) * ptolemyRow r34 r12 r13 r14 r23 r24 := by
  rw [oneSidedPtolemy_square_certificate]
  have hfirst : 0 ≤ (1 / 2) * ((r12 + r34) * (r14 + r23))
      * (r13 * r24 - r12 * r34 - r14 * r23) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-! ## The real cell: four vectors of the plane -/

/-- The bracket of two vectors of the plane. -/
def planeBracket (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - v.1 * u.2

/-- The determinant of the gap `3 (u uᵀ + v vᵀ) - (w wᵀ + z zᵀ)` of the pair `{u, v}` at the
uniform cell `(4,2)` (the weight is `1/4` and the odds are `3`). -/
def planeGapDet (u v w z : ℝ × ℝ) : ℝ :=
  (3 * (u.1 ^ 2 + v.1 ^ 2) - (w.1 ^ 2 + z.1 ^ 2)) * (3 * (u.2 ^ 2 + v.2 ^ 2) - (w.2 ^ 2 + z.2 ^ 2))
    - (3 * (u.1 * u.2 + v.1 * v.2) - (w.1 * w.2 + z.1 * z.2)) ^ 2

/-- **The relation of Ptolemy.**  The three-term Pluecker relation of four vectors of the
plane.  Over the real numbers and in the cyclic order the three products are nonnegative, so
the largest product is the sum of the two others. -/
theorem planeBracket_threeTerm (a b c d : ℝ × ℝ) :
    planeBracket a c * planeBracket b d
      = planeBracket a b * planeBracket c d + planeBracket a d * planeBracket b c := by
  unfold planeBracket
  ring

/-- **The Cauchy-Binet form of the gap determinant.**  The gap determinant of a pair is its row
in the six brackets. -/
theorem planeGapDet_eq_ptolemyRow (u v w z : ℝ × ℝ) :
    planeGapDet u v w z
      = ptolemyRow (planeBracket u v) (planeBracket w z) (planeBracket u w) (planeBracket u z)
          (planeBracket v w) (planeBracket v z) := by
  unfold planeGapDet ptolemyRow planeBracket
  ring

/-- **The sign law of the real cell `(4,2)` from the one-sided certificate.**  Four vectors of
the plane in the cyclic order have a pair with a nonnegative gap determinant.  The proof uses
the relation of Ptolemy only as the inequality `[12][34] + [14][23] ≤ [13][24]`. -/
theorem exists_nonneg_planeGapDet_of_cyclic {a b c d : ℝ × ℝ}
    (hab : 0 < planeBracket a b) (hac : 0 < planeBracket a c) (had : 0 < planeBracket a d)
    (hbc : 0 < planeBracket b c) (hbd : 0 < planeBracket b d) (hcd : 0 < planeBracket c d) :
    0 ≤ planeGapDet a b c d ∨ 0 ≤ planeGapDet a c b d ∨ 0 ≤ planeGapDet a d b c
      ∨ 0 ≤ planeGapDet b c a d ∨ 0 ≤ planeGapDet b d a c ∨ 0 ≤ planeGapDet c d a b := by
  have hrow := oneSidedPtolemy_exists_nonneg_row hab hac had hbc hbd hcd
    (le_of_eq (planeBracket_threeTerm a b c d).symm)
  have e12 : planeGapDet a b c d = ptolemyRow (planeBracket a b) (planeBracket c d)
      (planeBracket a c) (planeBracket a d) (planeBracket b c) (planeBracket b d) :=
    planeGapDet_eq_ptolemyRow a b c d
  have e13 : planeGapDet a c b d = ptolemyRow (planeBracket a c) (planeBracket b d)
      (planeBracket a b) (planeBracket a d) (planeBracket b c) (planeBracket c d) := by
    unfold planeGapDet ptolemyRow planeBracket
    ring
  have e14 : planeGapDet a d b c = ptolemyRow (planeBracket a d) (planeBracket b c)
      (planeBracket a b) (planeBracket a c) (planeBracket b d) (planeBracket c d) := by
    unfold planeGapDet ptolemyRow planeBracket
    ring
  have e23 : planeGapDet b c a d = ptolemyRow (planeBracket b c) (planeBracket a d)
      (planeBracket a b) (planeBracket a c) (planeBracket b d) (planeBracket c d) := by
    unfold planeGapDet ptolemyRow planeBracket
    ring
  have e24 : planeGapDet b d a c = ptolemyRow (planeBracket b d) (planeBracket a c)
      (planeBracket a b) (planeBracket a d) (planeBracket b c) (planeBracket c d) := by
    unfold planeGapDet ptolemyRow planeBracket
    ring
  have e34 : planeGapDet c d a b = ptolemyRow (planeBracket c d) (planeBracket a b)
      (planeBracket a c) (planeBracket a d) (planeBracket b c) (planeBracket b d) := by
    unfold planeGapDet ptolemyRow planeBracket
    ring
  rw [e12, e13, e14, e23, e24, e34]
  exact hrow

/-! ## The weighted cell `(6,3)`: the one-sided relaxation is FALSE

For six vectors `a_c` of `ℝ³` with the brackets `p_T = det (a_T)` and weights `t` with the odds
`ρ_c = (1 - t_c) / t_c`, the Cauchy-Binet formula gives

    `D_C = det (∑_{c ∈ C} ρ_c a_c a_cᵀ - ∑_{d ∉ C} a_d a_dᵀ)
         = ∑_T (-1)^{|T \ C|} (∏_{c ∈ T ∩ C} ρ_c) p_T²`.

This is the formula of `Gtz.weightedTripleDet_eq_sum` (`Gtz/Reduction/CanonicalStress.lean`), up
to the positive factor `∏_{c ∈ C} t_c`.  The weighted sign law says that some `D_C` is
nonnegative.  The ONE-SIDED RELAXATION replaces the squared brackets by free positive numbers
`r_T²` that obey, in each of the thirty three-term relations, the inequality
`m_long ≥ m₁ + m₂` with the long product of a fixed real configuration.

This section gives an integer witness.  It has
* a real configuration `vec` with integer coordinates and no zero bracket,
* positive integer moduli `r`, with the STRICT inequality `m_long > m₁ + m₂` in each of the
  thirty relations, for the long product of `vec`,
* positive weights `tau v / weightTotal` with the sum one,
* twenty NEGATIVE rows `row C = (∏_{c ∈ C} tau c) · D_C`.

So the relaxed sign law is false at general weights: the one-sided set does not carry the
weighted sign law of the cell `(6,3)`.  A certificate `∑_C μ_C D_C = N + ∑_j q_j g_j` with
`μ_C, N, q_j ≥ 0` on the positive orthant does not exist at general weights for the patterns of
the class of this chirotope (its orbit under the permutations of the labels).  The proofs are
kernel computations with integers (`decide +kernel`).  Agent X4 found the witness with a
nonlinear solver and checked it with rational arithmetic
(`scratchpad/fakecrux/fresh/x4_wcex.jl`, `x4_lean_witness.jl`). -/

namespace OneSidedWitness

/-- The code `2 ^ a + 2 ^ b + 2 ^ c` of a triple of labels.  It is symmetric in the labels. -/
def code (a b c : ℕ) : ℕ :=
  2 ^ a + 2 ^ b + 2 ^ c

/-- The six vectors of a real configuration (integer coordinates).  Its chirotope fixes the long
product of each relation. -/
def vec : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, -16, 3)
  | 1 => (1, 11, -8)
  | 2 => (-13, 6, 4)
  | 3 => (-18, 13, -10)
  | 4 => (-32, -16, 5)
  | 5 => (26, -1, 1)
  | _ => (0, 0, 0)

/-- The moduli of the witness (positive integers), by the code `2 ^ a + 2 ^ b + 2 ^ c` of the triple. -/
def modulus : ℕ → ℤ
  | 7 => 1000
  | 11 => 168249
  | 19 => 348932
  | 35 => 334025
  | 13 => 257385
  | 21 => 364138
  | 37 => 348932
  | 25 => 257385
  | 41 => 168249
  | 49 => 1000
  | 14 => 122514
  | 22 => 257539
  | 38 => 242520
  | 26 => 1589
  | 42 => 78158
  | 50 => 242520
  | 28 => 191820
  | 44 => 1589
  | 52 => 257539
  | 56 => 122514
  | _ => 0

/-- The numerators of the weights.  The weight of the label `v` is `tau v / weightTotal`. -/
def tau : ℕ → ℤ
  | 0 => 443236
  | 1 => 82871
  | 2 => 187501
  | 3 => 16020
  | 4 => 187501
  | 5 => 82871
  | _ => 0

/-- The denominator of the weights. -/
def weightTotal : ℤ := 1000000

/-- The bracket of three vectors of the configuration: a `3 × 3` determinant. -/
def bracket (a b c : ℕ) : ℤ :=
  (vec a).1 * ((vec b).2.1 * (vec c).2.2 - (vec b).2.2 * (vec c).2.1)
    - (vec a).2.1 * ((vec b).1 * (vec c).2.2 - (vec b).2.2 * (vec c).1)
    + (vec a).2.2 * ((vec b).1 * (vec c).2.1 - (vec b).2.1 * (vec c).1)

/-- The modulus of the triple with the labels `a`, `b`, `c`. -/
def r (a b c : ℕ) : ℤ :=
  modulus (code a b c)

/-- The absolute value of the first product `[x a b] [x c d]` of the configuration. -/
def configProdOne (x a b c d : ℕ) : ℕ :=
  (bracket x a b * bracket x c d).natAbs

/-- The absolute value of the second product `[x a c] [x b d]` of the configuration. -/
def configProdTwo (x a b c d : ℕ) : ℕ :=
  (bracket x a c * bracket x b d).natAbs

/-- The absolute value of the third product `[x a d] [x b c]` of the configuration. -/
def configProdThree (x a b c d : ℕ) : ℕ :=
  (bracket x a d * bracket x b c).natAbs

/-- **The strict one-sided relation** with the base `x` and the labels `a, b, c, d`.  The product
that is the largest for the configuration (the long product of its chirotope) is more than the
sum of the two other products of moduli. -/
def OneSidedAt (x a b c d : ℕ) : Prop :=
  (configProdTwo x a b c d < configProdOne x a b c d
      ∧ configProdThree x a b c d < configProdOne x a b c d
      ∧ r x a c * r x b d + r x a d * r x b c < r x a b * r x c d)
    ∨ (configProdOne x a b c d < configProdTwo x a b c d
      ∧ configProdThree x a b c d < configProdTwo x a b c d
      ∧ r x a b * r x c d + r x a d * r x b c < r x a c * r x b d)
    ∨ (configProdOne x a b c d < configProdThree x a b c d
      ∧ configProdTwo x a b c d < configProdThree x a b c d
      ∧ r x a b * r x c d + r x a c * r x b d < r x a d * r x b c)

instance decidableOneSidedAt (x a b c d : ℕ) : Decidable (OneSidedAt x a b c d) := by
  unfold OneSidedAt
  infer_instance

/-- The labels of a relation: four labels `a < b < c < d` and a base `x` that is not one of them. -/
def IsRelation (x a b c d : ℕ) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d

instance decidableIsRelation (x a b c d : ℕ) : Decidable (IsRelation x a b c d) := by
  unfold IsRelation
  infer_instance

/-- The sum of `f 0, …, f (n - 1)`. -/
def sumTo : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- Is the label `v` one of the labels `a`, `b`, `c`? -/
def memTriple (v a b c : ℕ) : Bool :=
  v == a || v == b || v == c

/-- The factor of the label `v` in the coefficient of `r_T²` in the row of `C`: `weightTotal - tau v`
for a label of `T ∩ C`, `tau v` for a label of `C \ T`, `-1` for a label of `T \ C`, and `1` for
the other labels. -/
def factor (inT inC : Bool) (v : ℕ) : ℤ :=
  if inC then (if inT then weightTotal - tau v else tau v) else (if inT then -1 else 1)

/-- The coefficient of the squared modulus of the triple `{i, j, k}` in the row of `{a, b, c}`. -/
def coeff (a b c i j k : ℕ) : ℤ :=
  factor (memTriple 0 i j k) (memTriple 0 a b c) 0 * factor (memTriple 1 i j k) (memTriple 1 a b c) 1
    * factor (memTriple 2 i j k) (memTriple 2 a b c) 2
    * factor (memTriple 3 i j k) (memTriple 3 a b c) 3
    * factor (memTriple 4 i j k) (memTriple 4 a b c) 4
    * factor (memTriple 5 i j k) (memTriple 5 a b c) 5

/-- **The row of the triple `C = {a, b, c}`**: `(∏_{v ∈ C} tau v) · D_C` for the odds
`ρ_v = (weightTotal - tau v) / tau v` and the squared moduli `r_T²`.  It has the sign of the
weighted gap determinant `D_C`. -/
def row (a b c : ℕ) : ℤ :=
  sumTo 6 fun i => sumTo 6 fun j => sumTo 6 fun k =>
    if i < j ∧ j < k then coeff a b c i j k * r i j k ^ 2 else 0

/-- The configuration has no zero bracket: its chirotope is uniform. -/
theorem bracket_ne_zero :
    ∀ a < 6, ∀ b < 6, ∀ c < 6, a < b → b < c → bracket a b c ≠ 0 := by
  decide +kernel

/-- The moduli and the weights are positive, and the weights have the sum one. -/
theorem modulus_pos_and_weight :
    (∀ a < 6, ∀ b < 6, ∀ c < 6, a < b → b < c → 0 < r a b c) ∧ (∀ v < 6, 0 < tau v)
      ∧ sumTo 6 tau = weightTotal := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- **The witness is in the one-sided set of the chirotope of `vec`, with strict slack.**  Each of
the thirty relations (a base `x` and four other labels `a < b < c < d`) holds strictly. -/
theorem oneSidedAt_witness :
    ∀ x < 6, ∀ a < 6, ∀ b < 6, ∀ c < 6, ∀ d < 6, a < b → b < c → c < d →
      x ≠ a → x ≠ b → x ≠ c → x ≠ d → OneSidedAt x a b c d := by
  have hcheck : ∀ x < 6, ∀ a < 6, ∀ b < 6, ∀ c < 6, ∀ d < 6, IsRelation x a b c d →
      OneSidedAt x a b c d := by
    decide +kernel
  intro x hx a ha b hb c hc d hd hab hbc hcd hxa hxb hxc hxd
  exact hcheck x hx a ha b hb c hc d hd ⟨hab, hbc, hcd, hxa, hxb, hxc, hxd⟩

/-- **Each of the twenty weighted determinants of the witness is negative.** -/
theorem row_neg : ∀ a < 6, ∀ b < 6, ∀ c < 6, a < b → b < c → row a b c < 0 := by
  decide +kernel

end OneSidedWitness

/-- **The one-sided relaxation of the weighted sign law of the cell `(6,3)` is false.**  The
integer data of `Gtz.OneSidedWitness` are a strict point of the one-sided set of a real
chirotope, with positive weights of sum one, and each of the twenty weighted determinants is
negative there. -/
theorem oneSided_weighted_sixThree_false :
    (∀ a < 6, ∀ b < 6, ∀ c < 6, a < b → b < c → OneSidedWitness.bracket a b c ≠ 0)
      ∧ ((∀ a < 6, ∀ b < 6, ∀ c < 6, a < b → b < c → 0 < OneSidedWitness.r a b c)
        ∧ (∀ v < 6, 0 < OneSidedWitness.tau v)
        ∧ OneSidedWitness.sumTo 6 OneSidedWitness.tau = OneSidedWitness.weightTotal)
      ∧ (∀ x < 6, ∀ a < 6, ∀ b < 6, ∀ c < 6, ∀ d < 6, a < b → b < c → c < d →
          x ≠ a → x ≠ b → x ≠ c → x ≠ d → OneSidedWitness.OneSidedAt x a b c d)
      ∧ (∀ a < 6, ∀ b < 6, ∀ c < 6, a < b → b < c → OneSidedWitness.row a b c < 0) :=
  ⟨OneSidedWitness.bracket_ne_zero, OneSidedWitness.modulus_pos_and_weight,
    OneSidedWitness.oneSidedAt_witness, OneSidedWitness.row_neg⟩

end Gtz
