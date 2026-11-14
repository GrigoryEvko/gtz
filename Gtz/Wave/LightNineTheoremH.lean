/-
# LIGHT9: Theorem H on the canonical sheet, and no crux has LIGHT9 (agent LA16)

## What this module does

Six vectors of `ℝ³` are three heavy atoms `h₁, h₂, h₃` and three light atoms.  The nine
triples of two heavy atoms and one light atom are tight (LIGHT9), and the gap of the heavy
atoms is not positive semidefinite.  The module `Gtz.Wave.LightNinePairLaw` puts a Parseval
solution with a weight sum of one at most on the canonical sheet.  This module gives the
weight sum on the canonical sheet, and then no crux has the nine triples of LIGHT9 in its
argmax family.

## The contents

1. **The table** (`Gtz.Light9.GapTable`).  The gap polynomial `4 DD - F²` of the kernel in the
   directions `yₖ` and the scales `Tₖ` of CF11, section 3: `Aₖ = 2 Tₖ / (1 + yₖ) - 1` and
   `Bₖ = 2 Tₖ / (1 - yₖ) - 1`.  The polynomial has 56 monomials in the scales
   (`Gtz.Light9.GapTable.calG`), and two `ring` identities connect it to `Gtz.Light9.num` and
   `Gtz.Light9.disc` (`Gtz.Light9.GapTable.gap_eq_calGhat`,
   `Gtz.Light9.GapTable.calGhat_mul`).
2. **The step (C) of CF11 in the difference form** (`Gtz.Light9.GapTable.gbar_mixed`): the
   mixed second difference of `calG / (T₁ T₂ T₃)²` in two scales is not negative for `Tₖ ≥ 1`.
   The mixed second difference is `(T₁ - 1) (T₂ - 1)` times the hand form of the mixed second
   derivative of CF11 with the brackets at `(Eₖ + xₖ) / 2` (`Gtz.Light9.GapTable.calG_mixed`).
   The lemmas `br12_nonneg`, `br32_nonneg`, `k2_nonneg`, `groupD_nonneg`, `hc0_ge`,
   `hc0_min_ge`, `hgam_ge` and `handD_nonneg` are the steps (C1) to (C8).
3. **The step (B) of CF11 in the difference form** (`Gtz.Light9.GapTable.gbar_axis`): on the
   axis of one scale, `calG(T₁, 1, 1) ≥ T₁² calG(1, 1, 1)`.
4. **The chain** (`Gtz.Light9.GapTable.gbar_ge`, `Gtz.Light9.GapTable.calG_pos`): six linear
   inequalities between the values at the corners of a box.  The proof has no derivative.
   The corner is the identity of CF9, step 10 (`Gtz.Light9.GapTable.calG_corner`): the gap
   polynomial at `T₁ = T₂ = T₃ = 1` is `E₁ E₂ E₃` plus three products that are not negative.
5. **Theorem H in the letters of the kernel**
   (`Gtz.Light9.num_sq_lt_four_mul_disc_of_one_le`): `F² < 4 DD` for positive coordinates with
   `Aₖ Bₖ ≥ 1` at the three places.
6. **The slack of a matching triple** (`Gtz.Light9.four_le_of_not_posDef`,
   `Gtz.Light9.Frame.four_le_one`): a matching triple that is not above the level has
   `(mₖ + 1) (lₖ + 1) ≥ 4` on the canonical sheet.
7. **The end** (`Gtz.Light9.Frame.one_lt_of_canonical`, `Gtz.Light9.one_lt_of_family`,
   `Gtz.one_lt_sum_of_light9`, `Gtz.SixThreeCrux.false_of_light9_mem_chartArgmaxFamily`).

## Field status

The polynomial part is field-blind.  The statements on atoms are real-only: the sheets, the
signs of the readings and the slack of a matching triple use the order of `ℝ`.
-/
import Mathlib
import Gtz.Wave.LightNineMatching
import Gtz.Wave.LightNinePairLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace Light9

namespace GapTable

noncomputable section

/-! ## The table of the gap polynomial (CF11, section 3.3)

The gap polynomial has 56 monomials `T₁ᵃ T₂ᵇ T₃ᶜ` of 16 types.  A type has the role variables
`(a, b, c)`: the directions of the three indices in the sequence of the exponents of the type.
The numbers of a role are `qₐ = 1 - y_b y_c` and `Eₐ = 1 - yₐ²`.  The coefficient of a monomial
is the core `kap…` of its type times `E` to the power `2 - e` for each index with an exponent
`e < 2`.  The polynomial `calGhat` has the same cores, and the factor of an index with an
exponent `e > 2` is `E` to the power `e - 2`. -/

/-- The number `E = 1 - y²` of a direction `y`. -/
def esq (y : ℝ) : ℝ := 1 - y ^ 2

/-- The core of the coefficient of `Tₐ⁴ T_b² T_c²`: `12 qₐ²`. -/
def kap422 (_a b c : ℝ) : ℝ := 12 * (1 - b * c) ^ 2

/-- The core of the coefficient of `Tₐ³ T_b³ T_c²`: `24 qₐ q_b`. -/
def kap332 (a b c : ℝ) : ℝ := 24 * (1 - b * c) * (1 - a * c)

/-- The core of the coefficient of `Tₐ⁴ T_b² T_c`: `-8 qₐ`.  The coefficient has the factor
`E_c`. -/
def kap421 (_a b c : ℝ) : ℝ := -8 * (1 - b * c)

/-- The core of the coefficient of `Tₐ³ T_b³ T_c`: `-8 (qₐ + q_b)`.  The coefficient has the
factor `E_c`. -/
def kap331 (a b c : ℝ) : ℝ := -8 * ((1 - b * c) + (1 - a * c))

/-- The core of the coefficient of `Tₐ³ T_b² T_c²`:
`-4 (3 qₐ² + 3 (y_b - y_c)² + 5 q_b E_b + 5 q_c E_c)`. -/
def kap322 (a b c : ℝ) : ℝ :=
  -4 * (3 * (1 - b * c) ^ 2 + 3 * (b - c) ^ 2 + 5 * (1 - a * c) * (1 - b ^ 2)
    + 5 * (1 - a * b) * (1 - c ^ 2))

/-- The core of the coefficient of `Tₐ⁴ T_b T_c`: `2 (1 + qₐ)`.  The coefficient has the
factor `E_b E_c`. -/
def kap411 (_a b c : ℝ) : ℝ := 2 * (1 + (1 - b * c))

/-- The core of the coefficient of `Tₐ⁴ T_b²`: `y_b²`.  The coefficient has the factor
`E_c²`. -/
def kap420 (_a b _c : ℝ) : ℝ := b ^ 2

/-- The core of the coefficient of `Tₐ³ T_b³`: `2 yₐ y_b`.  The coefficient has the factor
`E_c²`. -/
def kap330 (a b _c : ℝ) : ℝ := 2 * a * b

/-- The core of the coefficient of `Tₐ³ T_b² T_c`:
`2 (6 qₐ + 2 q_b + 2 q_c + E_b (1 + q_b))`.  The coefficient has the factor `E_c`. -/
def kap321 (a b c : ℝ) : ℝ :=
  2 * (6 * (1 - b * c) + 2 * (1 - a * c) + 2 * (1 - a * b) + (1 - b ^ 2) * (1 + (1 - a * c)))

/-- The core of the coefficient of `Tₐ³ T_b²`: `-y_b (yₐ + y_b)`.  The coefficient has the
factor `E_c²`. -/
def kap320 (a b _c : ℝ) : ℝ := -(b * (a + b))

/-- The core of the coefficient of `Tₐ³ T_b T_c`: `-(4 + 2 qₐ + q_b + q_c)`.  The coefficient
has the factor `E_b E_c`. -/
def kap311 (a b c : ℝ) : ℝ := -(4 + 2 * (1 - b * c) + (1 - a * c) + (1 - a * b))

/-- The core of the coefficient of `Tₐ² T_b²`: `(yₐ + y_b)² / 4`.  The coefficient has the
factor `E_c²`. -/
def kap220 (a b _c : ℝ) : ℝ := (a + b) ^ 2 / 4

/-- The core of the coefficient of `Tₐ² T_b T_c`: `(4 + 3 Eₐ + qₐ + q_b + q_c) / 2`.  The
coefficient has the factor `E_b E_c`. -/
def kap211 (a b c : ℝ) : ℝ :=
  (4 + 3 * (1 - a ^ 2) + (1 - b * c) + (1 - a * c) + (1 - a * b)) / 2

/-- The core of the coefficient of `Tₐ² T_b² T_c`:
`-(2 q_c² - 2 q_c + q_c (qₐ + q_b) + 4 (qₐ + q_b) + 5 (Eₐ + E_b))`.  The coefficient has the
factor `E_c`. -/
def kap221 (a b c : ℝ) : ℝ :=
  -(2 * (1 - a * b) ^ 2 - 2 * (1 - a * b) + (1 - a * b) * ((1 - b * c) + (1 - a * c))
    + 4 * ((1 - b * c) + (1 - a * c)) + 5 * ((1 - a ^ 2) + (1 - b ^ 2)))

/-- The coefficient of `T₁² T₂² T₃²`: a symmetric polynomial of the three directions. -/
def kap222 (a b c : ℝ) : ℝ :=
  7 * ((1 - b * c) + (1 - a * c) + (1 - a * b)) ^ 2
    - 14 * ((1 - b * c) + (1 - a * c) + (1 - a * b))
    + 14 * ((1 - a ^ 2) + (1 - b ^ 2) + (1 - c ^ 2))
    - 2 * ((1 - b * c) * (1 - a * c) + (1 - b * c) * (1 - a * b) + (1 - a * c) * (1 - a * b))
    + 2 * (1 - b * c) * (1 - a * c) * (1 - a * b)

/-- The coefficient of `T₁ ^ 0` in the polynomial `calG` (6 monomials of the table). -/
def cA0 (y1 y2 y3 T2 T3 : ℝ) : ℝ :=
  kap420 y2 y3 y1 * esq y1 ^ 2 * T2 ^ 4 * T3 ^ 2 + kap330 y2 y3 y1 * esq y1 ^ 2 * T2 ^ 3 * T3 ^ 3
    + kap320 y2 y3 y1 * esq y1 ^ 2 * T2 ^ 3 * T3 ^ 2
    + kap420 y3 y2 y1 * esq y1 ^ 2 * T2 ^ 2 * T3 ^ 4
    + kap320 y3 y2 y1 * esq y1 ^ 2 * T2 ^ 2 * T3 ^ 3
    + kap220 y2 y3 y1 * esq y1 ^ 2 * T2 ^ 2 * T3 ^ 2

/-- The coefficient of `T₁ ^ 1` in the polynomial `calG` (13 monomials of the table). -/
def cA1 (y1 y2 y3 T2 T3 : ℝ) : ℝ :=
  kap421 y2 y3 y1 * esq y1 * T2 ^ 4 * T3 ^ 2 + kap411 y2 y1 y3 * esq y1 * esq y3 * T2 ^ 4 * T3
    + kap331 y2 y3 y1 * esq y1 * T2 ^ 3 * T3 ^ 3 + kap321 y2 y3 y1 * esq y1 * T2 ^ 3 * T3 ^ 2
    + kap311 y2 y1 y3 * esq y1 * esq y3 * T2 ^ 3 * T3 + kap421 y3 y2 y1 * esq y1 * T2 ^ 2 * T3 ^ 4
    + kap321 y3 y2 y1 * esq y1 * T2 ^ 2 * T3 ^ 3 + kap221 y2 y3 y1 * esq y1 * T2 ^ 2 * T3 ^ 2
    + kap211 y2 y1 y3 * esq y1 * esq y3 * T2 ^ 2 * T3
    + kap411 y3 y1 y2 * esq y1 * esq y2 * T2 * T3 ^ 4
    + kap311 y3 y1 y2 * esq y1 * esq y2 * T2 * T3 ^ 3
    + kap211 y3 y1 y2 * esq y1 * esq y2 * T2 * T3 ^ 2 + (-1) * esq y1 * esq y2 * esq y3 * T2 * T3

/-- The coefficient of `T₁ ^ 2` in the polynomial `calG` (19 monomials of the table). -/
def cA2 (y1 y2 y3 T2 T3 : ℝ) : ℝ :=
  kap422 y2 y1 y3 * T2 ^ 4 * T3 ^ 2 + kap421 y2 y1 y3 * esq y3 * T2 ^ 4 * T3
    + kap420 y2 y1 y3 * esq y3 ^ 2 * T2 ^ 4 + kap332 y2 y3 y1 * T2 ^ 3 * T3 ^ 3
    + kap322 y2 y1 y3 * T2 ^ 3 * T3 ^ 2 + kap321 y2 y1 y3 * esq y3 * T2 ^ 3 * T3
    + kap320 y2 y1 y3 * esq y3 ^ 2 * T2 ^ 3 + kap422 y3 y1 y2 * T2 ^ 2 * T3 ^ 4
    + kap322 y3 y1 y2 * T2 ^ 2 * T3 ^ 3 + kap222 y1 y2 y3 * T2 ^ 2 * T3 ^ 2
    + kap221 y1 y2 y3 * esq y3 * T2 ^ 2 * T3 + kap220 y1 y2 y3 * esq y3 ^ 2 * T2 ^ 2
    + kap421 y3 y1 y2 * esq y2 * T2 * T3 ^ 4 + kap321 y3 y1 y2 * esq y2 * T2 * T3 ^ 3
    + kap221 y1 y3 y2 * esq y2 * T2 * T3 ^ 2 + kap211 y1 y2 y3 * esq y2 * esq y3 * T2 * T3
    + kap420 y3 y1 y2 * esq y2 ^ 2 * T3 ^ 4 + kap320 y3 y1 y2 * esq y2 ^ 2 * T3 ^ 3
    + kap220 y1 y3 y2 * esq y2 ^ 2 * T3 ^ 2

/-- The coefficient of `T₁ ^ 3` in the polynomial `calG` (12 monomials of the table). -/
def cA3 (y1 y2 y3 T2 T3 : ℝ) : ℝ :=
  kap332 y1 y2 y3 * T2 ^ 3 * T3 ^ 2 + kap331 y1 y2 y3 * esq y3 * T2 ^ 3 * T3
    + kap330 y1 y2 y3 * esq y3 ^ 2 * T2 ^ 3 + kap332 y1 y3 y2 * T2 ^ 2 * T3 ^ 3
    + kap322 y1 y2 y3 * T2 ^ 2 * T3 ^ 2 + kap321 y1 y2 y3 * esq y3 * T2 ^ 2 * T3
    + kap320 y1 y2 y3 * esq y3 ^ 2 * T2 ^ 2 + kap331 y1 y3 y2 * esq y2 * T2 * T3 ^ 3
    + kap321 y1 y3 y2 * esq y2 * T2 * T3 ^ 2 + kap311 y1 y2 y3 * esq y2 * esq y3 * T2 * T3
    + kap330 y1 y3 y2 * esq y2 ^ 2 * T3 ^ 3 + kap320 y1 y3 y2 * esq y2 ^ 2 * T3 ^ 2

/-- The coefficient of `T₁ ^ 4` in the polynomial `calG` (6 monomials of the table). -/
def cA4 (y1 y2 y3 T2 T3 : ℝ) : ℝ :=
  kap422 y1 y2 y3 * T2 ^ 2 * T3 ^ 2 + kap421 y1 y2 y3 * esq y3 * T2 ^ 2 * T3
    + kap420 y1 y2 y3 * esq y3 ^ 2 * T2 ^ 2 + kap421 y1 y3 y2 * esq y2 * T2 * T3 ^ 2
    + kap411 y1 y2 y3 * esq y2 * esq y3 * T2 * T3 + kap420 y1 y3 y2 * esq y2 ^ 2 * T3 ^ 2

/-- The gap polynomial in the variables `t = T / E` (56 monomials). -/
def calGhat (y1 y2 y3 t1 t2 t3 : ℝ) : ℝ :=
  kap422 y1 y2 y3 * esq y1 ^ 2 * t1 ^ 4 * t2 ^ 2 * t3 ^ 2
    + kap421 y1 y2 y3 * esq y1 ^ 2 * t1 ^ 4 * t2 ^ 2 * t3
    + kap420 y1 y2 y3 * esq y1 ^ 2 * t1 ^ 4 * t2 ^ 2
    + kap421 y1 y3 y2 * esq y1 ^ 2 * t1 ^ 4 * t2 * t3 ^ 2
    + kap411 y1 y2 y3 * esq y1 ^ 2 * t1 ^ 4 * t2 * t3
    + kap420 y1 y3 y2 * esq y1 ^ 2 * t1 ^ 4 * t3 ^ 2
    + kap332 y1 y2 y3 * esq y1 * esq y2 * t1 ^ 3 * t2 ^ 3 * t3 ^ 2
    + kap331 y1 y2 y3 * esq y1 * esq y2 * t1 ^ 3 * t2 ^ 3 * t3
    + kap330 y1 y2 y3 * esq y1 * esq y2 * t1 ^ 3 * t2 ^ 3
    + kap332 y1 y3 y2 * esq y1 * esq y3 * t1 ^ 3 * t2 ^ 2 * t3 ^ 3
    + kap322 y1 y2 y3 * esq y1 * t1 ^ 3 * t2 ^ 2 * t3 ^ 2
    + kap321 y1 y2 y3 * esq y1 * t1 ^ 3 * t2 ^ 2 * t3 + kap320 y1 y2 y3 * esq y1 * t1 ^ 3 * t2 ^ 2
    + kap331 y1 y3 y2 * esq y1 * esq y3 * t1 ^ 3 * t2 * t3 ^ 3
    + kap321 y1 y3 y2 * esq y1 * t1 ^ 3 * t2 * t3 ^ 2
    + kap311 y1 y2 y3 * esq y1 * t1 ^ 3 * t2 * t3
    + kap330 y1 y3 y2 * esq y1 * esq y3 * t1 ^ 3 * t3 ^ 3
    + kap320 y1 y3 y2 * esq y1 * t1 ^ 3 * t3 ^ 2
    + kap422 y2 y1 y3 * esq y2 ^ 2 * t1 ^ 2 * t2 ^ 4 * t3 ^ 2
    + kap421 y2 y1 y3 * esq y2 ^ 2 * t1 ^ 2 * t2 ^ 4 * t3
    + kap420 y2 y1 y3 * esq y2 ^ 2 * t1 ^ 2 * t2 ^ 4
    + kap332 y2 y3 y1 * esq y2 * esq y3 * t1 ^ 2 * t2 ^ 3 * t3 ^ 3
    + kap322 y2 y1 y3 * esq y2 * t1 ^ 2 * t2 ^ 3 * t3 ^ 2
    + kap321 y2 y1 y3 * esq y2 * t1 ^ 2 * t2 ^ 3 * t3 + kap320 y2 y1 y3 * esq y2 * t1 ^ 2 * t2 ^ 3
    + kap422 y3 y1 y2 * esq y3 ^ 2 * t1 ^ 2 * t2 ^ 2 * t3 ^ 4
    + kap322 y3 y1 y2 * esq y3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 3
    + kap222 y1 y2 y3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + kap221 y1 y2 y3 * t1 ^ 2 * t2 ^ 2 * t3
    + kap220 y1 y2 y3 * t1 ^ 2 * t2 ^ 2 + kap421 y3 y1 y2 * esq y3 ^ 2 * t1 ^ 2 * t2 * t3 ^ 4
    + kap321 y3 y1 y2 * esq y3 * t1 ^ 2 * t2 * t3 ^ 3 + kap221 y1 y3 y2 * t1 ^ 2 * t2 * t3 ^ 2
    + kap211 y1 y2 y3 * t1 ^ 2 * t2 * t3 + kap420 y3 y1 y2 * esq y3 ^ 2 * t1 ^ 2 * t3 ^ 4
    + kap320 y3 y1 y2 * esq y3 * t1 ^ 2 * t3 ^ 3 + kap220 y1 y3 y2 * t1 ^ 2 * t3 ^ 2
    + kap421 y2 y3 y1 * esq y2 ^ 2 * t1 * t2 ^ 4 * t3 ^ 2
    + kap411 y2 y1 y3 * esq y2 ^ 2 * t1 * t2 ^ 4 * t3
    + kap331 y2 y3 y1 * esq y2 * esq y3 * t1 * t2 ^ 3 * t3 ^ 3
    + kap321 y2 y3 y1 * esq y2 * t1 * t2 ^ 3 * t3 ^ 2
    + kap311 y2 y1 y3 * esq y2 * t1 * t2 ^ 3 * t3
    + kap421 y3 y2 y1 * esq y3 ^ 2 * t1 * t2 ^ 2 * t3 ^ 4
    + kap321 y3 y2 y1 * esq y3 * t1 * t2 ^ 2 * t3 ^ 3 + kap221 y2 y3 y1 * t1 * t2 ^ 2 * t3 ^ 2
    + kap211 y2 y1 y3 * t1 * t2 ^ 2 * t3 + kap411 y3 y1 y2 * esq y3 ^ 2 * t1 * t2 * t3 ^ 4
    + kap311 y3 y1 y2 * esq y3 * t1 * t2 * t3 ^ 3 + kap211 y3 y1 y2 * t1 * t2 * t3 ^ 2
    + (-1) * t1 * t2 * t3 + kap420 y2 y3 y1 * esq y2 ^ 2 * t2 ^ 4 * t3 ^ 2
    + kap330 y2 y3 y1 * esq y2 * esq y3 * t2 ^ 3 * t3 ^ 3
    + kap320 y2 y3 y1 * esq y2 * t2 ^ 3 * t3 ^ 2 + kap420 y3 y2 y1 * esq y3 ^ 2 * t2 ^ 2 * t3 ^ 4
    + kap320 y3 y2 y1 * esq y3 * t2 ^ 2 * t3 ^ 3 + kap220 y2 y3 y1 * t2 ^ 2 * t3 ^ 2

/-- The gap polynomial in the scales `T₁, T₂, T₃` with the coefficients of the table: it is
`calG / 4` in the notation of CF11. -/
def calG (y1 y2 y3 T1 T2 T3 : ℝ) : ℝ :=
  cA0 y1 y2 y3 T2 T3 + cA1 y1 y2 y3 T2 T3 * T1 + cA2 y1 y2 y3 T2 T3 * T1 ^ 2
    + cA3 y1 y2 y3 T2 T3 * T1 ^ 3 + cA4 y1 y2 y3 T2 T3 * T1 ^ 4

/-- The two forms of the gap polynomial: the variables `t = T / E` and the scales `T`. -/
theorem calGhat_mul (y1 y2 y3 t1 t2 t3 : ℝ) :
    calGhat y1 y2 y3 t1 t2 t3 * (esq y1 * esq y2 * esq y3) ^ 2
      = calG y1 y2 y3 (esq y1 * t1) (esq y2 * t2) (esq y3 * t3) := by
  unfold calGhat calG cA0 cA1 cA2 cA3 cA4
  ring

/-- **THE GAP POLYNOMIAL OF THE KERNEL IS THE TABLE.**  At `Aₖ = 2 (1 - yₖ) tₖ - 1` and
`Bₖ = 2 (1 + yₖ) tₖ - 1` the polynomial `4 DD - F²` is `1024` times the polynomial of the
table. -/
theorem gap_eq_calGhat (y1 y2 y3 t1 t2 t3 : ℝ) :
    4 * disc (2 * (1 - y1) * t1 - 1) (2 * (1 - y2) * t2 - 1) (2 * (1 - y3) * t3 - 1)
        (2 * (1 + y1) * t1 - 1) (2 * (1 + y2) * t2 - 1) (2 * (1 + y3) * t3 - 1)
      - num (2 * (1 - y1) * t1 - 1) (2 * (1 - y2) * t2 - 1) (2 * (1 - y3) * t3 - 1)
        (2 * (1 + y1) * t1 - 1) (2 * (1 + y2) * t2 - 1) (2 * (1 + y3) * t3 - 1) ^ 2
      = 1024 * calGhat y1 y2 y3 t1 t2 t3 := by
  unfold disc mid lead tail num pairNum calGhat kap422 kap332 kap421 kap331 kap322 kap411 kap420
    kap330 kap321 kap320 kap311 kap220 kap211 kap221 kap222 esq
  ring

/-- The gap polynomial does not change under the exchange of the indices one and two. -/
theorem calG_swap12 (y1 y2 y3 T1 T2 T3 : ℝ) :
    calG y2 y1 y3 T2 T1 T3 = calG y1 y2 y3 T1 T2 T3 := by
  unfold calG cA0 cA1 cA2 cA3 cA4 kap422 kap332 kap421 kap331 kap322 kap411 kap420
    kap330 kap321 kap320 kap311 kap220 kap211 kap221 kap222 esq
  ring

/-- The gap polynomial does not change under the exchange of the indices two and three. -/
theorem calG_swap23 (y1 y2 y3 T1 T2 T3 : ℝ) :
    calG y1 y3 y2 T1 T3 T2 = calG y1 y2 y3 T1 T2 T3 := by
  unfold calG cA0 cA1 cA2 cA3 cA4 kap422 kap332 kap421 kap331 kap322 kap411 kap420
    kap330 kap321 kap320 kap311 kap220 kap211 kap221 kap222 esq
  ring

/-! ## Facts on the directions -/

/-- A number with a square of one at most is one at most. -/
theorem le_one_of_sq {y : ℝ} (h : y ^ 2 ≤ 1) : y ≤ 1 := by nlinarith [sq_nonneg (y - 1)]

/-- A number with a square of one at most is `-1` at least. -/
theorem neg_one_le_of_sq {y : ℝ} (h : y ^ 2 ≤ 1) : -1 ≤ y := by nlinarith [sq_nonneg (y + 1)]

/-- The number `q = 1 - a b` of two directions is not negative. -/
theorem one_sub_mul_nonneg {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) : 0 ≤ 1 - a * b := by
  nlinarith [sq_nonneg (a - b)]

/-- The number `1 + a b` of two directions is not negative. -/
theorem one_add_mul_nonneg {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) : 0 ≤ 1 + a * b := by
  nlinarith [sq_nonneg (a + b)]

/-- **The fact (F4) of CF11:** `q₁ + q₃ - q₂ ≥ 0`.  The number is
`((1 + a) (1 - b) (1 + c) + (1 - a) (1 + b) (1 - c)) / 2`. -/
theorem triangle_q {a b c : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) :
    0 ≤ (1 - b * c) + (1 - a * b) - (1 - a * c) := by
  have a1 := le_one_of_sq ha
  have a2 := neg_one_le_of_sq ha
  have b1 := le_one_of_sq hb
  have b2 := neg_one_le_of_sq hb
  have c1 := le_one_of_sq hc
  have c2 := neg_one_le_of_sq hc
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + a) (by linarith : (0 : ℝ) ≤ 1 - b))
      (by linarith : (0 : ℝ) ≤ 1 + c),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - a) (by linarith : (0 : ℝ) ≤ 1 + b))
      (by linarith : (0 : ℝ) ≤ 1 - c)]

/-- **The fact (F5) of CF11:** `q₁ + q₂ - E₃ ≥ 0`.  The number is
`((2 + a + b) (1 - c)² + (2 - a - b) (1 + c)²) / 4`. -/
theorem sum_q_sub_esq {a b c : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) :
    0 ≤ (1 - b * c) + (1 - a * c) - (1 - c ^ 2) := by
  have a1 := le_one_of_sq ha
  have a2 := neg_one_le_of_sq ha
  have b1 := le_one_of_sq hb
  have b2 := neg_one_le_of_sq hb
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (1 + a) + (1 + b)) (sq_nonneg (1 - c)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ (1 - a) + (1 - b)) (sq_nonneg (1 + c))]

/-- The inequality of the arithmetic mean and the geometric mean for three numbers. -/
theorem mul_le_cube {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27 * (u * v * w) ≤ (u + v + w) ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hu hv) hw)
      (add_nonneg (add_nonneg (sq_nonneg (u - v)) (sq_nonneg (v - w))) (sq_nonneg (w - u))),
    mul_nonneg hu (sq_nonneg (v - w)), mul_nonneg hv (sq_nonneg (w - u)),
    mul_nonneg hw (sq_nonneg (u - v))]

/-! ## The hand form of the mixed second difference (CF11, section 6.3) -/

/-- The group `c₀ = 24 q₁ q₂ - 8 (q₁ + q₂) x₃ + 2 y₁ y₂ x₃²` in the role variables. -/
def hc0 (a b c x : ℝ) : ℝ :=
  24 * (1 - b * c) * (1 - a * c) - 8 * ((1 - b * c) + (1 - a * c)) * x + 2 * a * b * x ^ 2

/-- The bracket of the group `c₁₂ = 4 x₂ (4 q₁ - (1 + q₁) x₃ - y₃² x₂)`. -/
def br12 (b c xb xc : ℝ) : ℝ := 4 * (1 - b * c) - (1 + (1 - b * c)) * xc - c ^ 2 * xb

/-- The bracket of the group `c₃₂ = 2 x₂ (4 (q₁ + q₃) - 2 y₁ y₃ x₂ - (1 + q₃) x₃)`. -/
def br32 (a b c xb xc : ℝ) : ℝ :=
  4 * ((1 - b * c) + (1 - a * b)) - 2 * a * c * xb - (1 + (1 - a * b)) * xc

/-- The bracket of the group
`c₂ = x₂ (-2 (6 q₁ + 2 q₂ + 2 q₃) + 2 y₃ (y₁ + y₃) x₂ + (4 + 2 q₁ + q₂ + q₃) x₃)`. -/
def br2 (a b c xb xc : ℝ) : ℝ :=
  -2 * (6 * (1 - b * c) + 2 * (1 - a * c) + 2 * (1 - a * b)) + 2 * c * (a + c) * xb
    + (4 + 2 * (1 - b * c) + (1 - a * c) + (1 - a * b)) * xc

/-- The group `Γ` of CF11, section 6.3, in the role variables:
`Γ = 2 (1 + q₃) T₃² - (4 + 2 q₃ + q₁ + q₂) T₃ + 3 E₃ / 2 + (4 + q₁ + q₂ + q₃) / 2 - x₃`. -/
def hgam (a b c Tc xc : ℝ) : ℝ :=
  2 * (1 + (1 - a * b)) * Tc ^ 2 - (4 + 2 * (1 - a * b) + (1 - b * c) + (1 - a * c)) * Tc
    + 3 * (1 - c ^ 2) / 2 + (4 + (1 - b * c) + (1 - a * c) + (1 - a * b)) / 2 - xc

/-- **The hand form of the mixed second difference `Hd`.**  It is the hand form of the mixed
second derivative `H` of CF11, section 6.3, with three changes: the brackets of the groups
`c₁₂, c₃₂, c₂` are at `zₖ` in the place of `xₖ`, the groups have the factor `xₖ` in the place
of `xₖ / Tₖ`, and `(T + 1) / 2` is in the place of `T`.  The variable `xₖ` is in the place of
`Eₖ / Tₖ`, and `zₖ` is in the place of `(Eₖ + xₖ) / 2`. -/
def handD (y1 y2 y3 T1 T2 T3 x1 x2 x3 z1 z2 : ℝ) : ℝ :=
  hc0 y1 y2 y3 x3
    + x2 * ((T1 + 1) * (2 * br12 y2 y3 z2 x3) + T3 * (2 * br32 y1 y2 y3 z2 x3)
      + br2 y1 y2 y3 z2 x3)
    + x1 * ((T2 + 1) * (2 * br12 y1 y3 z1 x3) + T3 * (2 * br32 y2 y1 y3 z1 x3)
      + br2 y2 y1 y3 z1 x3)
    + x1 * x2 * hgam y1 y2 y3 T3 x3

/-- **(C1) of CF11:** the bracket of `c₁₂` is not negative.  It is
`q₁ (1 + q₁ + y₃²) + (1 + q₁) (E₃ - x₃) + y₃² (E₂ - x₂)`. -/
theorem br12_nonneg {b c xb xc : ℝ} (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) (hxb : xb ≤ 1 - b ^ 2)
    (hxc : xc ≤ 1 - c ^ 2) : 0 ≤ br12 b c xb xc := by
  have hq := one_sub_mul_nonneg hb hc
  unfold br12
  nlinarith [mul_nonneg hq (by nlinarith [sq_nonneg c] : (0 : ℝ) ≤ 1 + (1 - b * c) + c ^ 2),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + (1 - b * c)) (sub_nonneg.mpr hxc),
    mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hxb)]

/-- **(C2) of CF11:** the bracket of `c₃₂` is not negative. -/
theorem br32_nonneg {a b c xb xc : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1)
    (hxb0 : 0 ≤ xb) (hxb : xb ≤ 1 - b ^ 2) (hxc : xc ≤ 1 - c ^ 2) :
    0 ≤ br32 a b c xb xc := by
  have hq2 := one_sub_mul_nonneg ha hc
  have hq3 := one_sub_mul_nonneg ha hb
  unfold br32
  nlinarith [mul_nonneg hxb0 hq2,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + (1 - a * b)) (sub_nonneg.mpr hxc),
    sq_nonneg (b - c), sq_nonneg (a - b), mul_nonneg hq3 (sq_nonneg c)]

/-- **(C3) of CF11:** the sum of the three groups of the index two is `x₂ K₂`, and `K₂` is not
negative.  The two cases are the two signs of `y₃ (y₁ + y₃)`. -/
theorem k2_nonneg {a b c xb xc : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1)
    (hxb0 : 0 ≤ xb) (hxb : xb ≤ 1 - b ^ 2) (hxc : xc ≤ 1 - c ^ 2) :
    0 ≤ 4 * br12 b c xb xc + 2 * br32 a b c xb xc + br2 a b c xb xc := by
  have hq1 := one_sub_mul_nonneg hb hc
  have hd := triangle_q ha hb hc
  have hw : (0 : ℝ) ≤ 2 + 2 * (1 - b * c) + (1 - a * b) - (1 - a * c) := by linarith
  unfold br12 br32 br2
  rcases le_total (c * (a + c)) 0 with hs | hs
  · nlinarith [mul_nonneg hw (sub_nonneg.mpr hxc), mul_nonneg (neg_nonneg.mpr hs) hxb0,
      mul_nonneg (by nlinarith [sq_nonneg c] : (0 : ℝ) ≤ 4 - (1 - c ^ 2)) hd,
      sq_nonneg (b - c), mul_nonneg hq1 (sq_nonneg c)]
  · nlinarith [mul_nonneg hw (sub_nonneg.mpr hxc), mul_nonneg hs (sub_nonneg.mpr hxb),
      mul_nonneg (by nlinarith [sq_nonneg c, sq_nonneg b] :
        (0 : ℝ) ≤ 4 - (1 - c ^ 2) - 2 * (1 - b ^ 2)) hd,
      sq_nonneg (b - c),
      mul_nonneg (sub_nonneg.mpr hc) (one_add_mul_nonneg hb hc),
      mul_nonneg (sub_nonneg.mpr hb)
        (by nlinarith [one_sub_mul_nonneg ha hb] :
          (0 : ℝ) ≤ (1 - b * c) + (1 - a * b) + (1 - c ^ 2))]

/-- **(C5) of CF11, the first part:** the group `c₀` is least at `x₃ = E₃`. -/
theorem hc0_ge {a b c x : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 - c ^ 2) : hc0 a b c (1 - c ^ 2) ≤ hc0 a b c x := by
  have hq3 := one_sub_mul_nonneg ha hb
  have hm := sum_q_sub_esq (c := c) ha hb
  have hE : (0 : ℝ) ≤ 1 - c ^ 2 := sub_nonneg.mpr hc
  have hbr : (0 : ℝ) ≤ 2 * (1 - a * b) * ((1 - c ^ 2) + x) + 2 * ((1 - c ^ 2) - x)
      + 8 * ((1 - b * c) + (1 - a * c) - (1 - c ^ 2)) + 4 * (1 - c ^ 2) := by
    nlinarith [mul_nonneg hq3 (add_nonneg hE hx0)]
  unfold hc0
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) hbr]

/-- **(C5) and (C6) of CF11 for `y₃ ≥ 0`:** `c₀` at `x₃ = E₃` is `E₁ E₂ (q₁ + q₂)` at least.
The proof is the interpolation of `c₀` in `y₁` and `y₂`, and the inequality of the means for
the three numbers `a₁ + a₂`, `2 - a₁`, `2 - a₂`. -/
theorem hc0_min_ge_of_nonneg {a b c : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1)
    (hcn : 0 ≤ c) :
    (1 - a ^ 2) * (1 - b ^ 2) * ((1 - b * c) + (1 - a * c)) ≤ hc0 a b c (1 - c ^ 2) := by
  have a1 := le_one_of_sq ha
  have a2 := neg_one_le_of_sq ha
  have b1 := le_one_of_sq hb
  have b2 := neg_one_le_of_sq hb
  have c1 := le_one_of_sq hc
  have hq3 := one_sub_mul_nonneg ha hb
  have hA : (0 : ℝ) ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have hB : (0 : ℝ) ≤ (1 + a) * (1 + b) := mul_nonneg (by linarith) (by linarith)
  have P1 : (0 : ℝ) ≤ (1 + a) * (1 + b) * ((1 - c) ^ 3 * (5 - c)) :=
    mul_nonneg hB (mul_nonneg (pow_nonneg (by linarith) 3) (by linarith))
  have P2 : (0 : ℝ) ≤ (1 - a) * (1 - b) * (c * (16 + 18 * c + 8 * c ^ 2 + c ^ 3)) :=
    mul_nonneg hA (mul_nonneg hcn (by positivity))
  have hX : (0 : ℝ) ≤ (1 + a) * (1 + b) * ((1 - a) + (1 - b)) := mul_nonneg hB (by linarith)
  have hmean := mul_le_cube (u := (1 - a) + (1 - b)) (v := 1 + a) (w := 1 + b) (by linarith)
    (by linarith) (by linarith)
  have hX' : (1 + a) * (1 + b) * ((1 - a) + (1 - b)) ≤ 64 / 27 := by nlinarith
  have P3 : (0 : ℝ) ≤ (1 - a) * (1 - b)
      * (5 / 2 - c * ((1 + a) * (1 + b) * ((1 - a) + (1 - b)))) := by
    refine mul_nonneg hA ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr c1) hX]
  have P4 : (0 : ℝ) ≤ (1 - c) * ((1 - a * b) * (1 + 3 * c + c ^ 2 + c ^ 3) + (a - b) ^ 2
      + a ^ 2 * (1 - b ^ 2) + b ^ 2 * (1 - a ^ 2)) := by
    refine mul_nonneg (by linarith) ?_
    have e1 : (0 : ℝ) ≤ (1 - a * b) * (1 + 3 * c + c ^ 2 + c ^ 3) :=
      mul_nonneg hq3 (by positivity)
    have e2 : (0 : ℝ) ≤ a ^ 2 * (1 - b ^ 2) := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hb)
    have e3 : (0 : ℝ) ≤ b ^ 2 * (1 - a ^ 2) := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr ha)
    nlinarith [sq_nonneg (a - b)]
  unfold hc0
  nlinarith [P1, P2, P3, P4]

/-- **(C5) and (C6) of CF11:** `c₀` at `x₃ = E₃` is `E₁ E₂ (q₁ + q₂)` at least.  The two sides
do not change under the sign change of the three directions. -/
theorem hc0_min_ge {a b c : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) :
    (1 - a ^ 2) * (1 - b ^ 2) * ((1 - b * c) + (1 - a * c)) ≤ hc0 a b c (1 - c ^ 2) := by
  rcases le_total 0 c with h | h
  · exact hc0_min_ge_of_nonneg ha hb hc h
  · have k := hc0_min_ge_of_nonneg (a := -a) (b := -b) (c := -c) (by simpa using ha)
      (by simpa using hb) (by simpa using hc) (by linarith)
    have e1 : hc0 (-a) (-b) (-c) (1 - (-c) ^ 2) = hc0 a b c (1 - c ^ 2) := by
      unfold hc0
      ring
    have e2 : (1 - (-a) ^ 2) * (1 - (-b) ^ 2) * ((1 - -b * -c) + (1 - -a * -c))
        = (1 - a ^ 2) * (1 - b ^ 2) * ((1 - b * c) + (1 - a * c)) := by ring
    rw [e1, e2] at k
    exact k

/-- **(C7) of CF11:** `Γ ≥ -(q₁ + q₂)`.  The sum `Γ + q₁ + q₂` is
`2 (T₃ - 1 - m / 4)² + m (4 - m) / 8 + q₃ (2 T₃ - 1)² / 2 + (E₃ - x₃) + E₃ / 2` with
`m = q₁ + q₂`. -/
theorem hgam_ge {a b c Tc xc : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1)
    (hxc : xc ≤ 1 - c ^ 2) : -((1 - b * c) + (1 - a * c)) ≤ hgam a b c Tc xc := by
  have hq1 := one_sub_mul_nonneg hb hc
  have hq2 := one_sub_mul_nonneg ha hc
  have hq3 := one_sub_mul_nonneg ha hb
  have hp1 := one_add_mul_nonneg hb hc
  have hp2 := one_add_mul_nonneg ha hc
  have hE : (0 : ℝ) ≤ 1 - c ^ 2 := sub_nonneg.mpr hc
  unfold hgam
  nlinarith [sq_nonneg (Tc - 1 - ((1 - b * c) + (1 - a * c)) / 4),
    mul_nonneg (add_nonneg hq1 hq2) (add_nonneg hp1 hp2),
    mul_nonneg hq3 (sq_nonneg (2 * Tc - 1))]

/-- **(C4) of CF11 in the difference form:** the three groups of one index have a sum that is
not negative.  The scales `Tₐ, T_c` are one at least, and the two first brackets are not
negative. -/
theorem groupD_nonneg {a b c xb zb xc Ta Tc : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1)
    (hc : c ^ 2 ≤ 1) (hxb0 : 0 ≤ xb) (hzb0 : 0 ≤ zb) (hzb : zb ≤ 1 - b ^ 2)
    (hxc : xc ≤ 1 - c ^ 2) (hTa : 1 ≤ Ta) (hTc : 1 ≤ Tc) :
    0 ≤ xb * ((Ta + 1) * (2 * br12 b c zb xc) + Tc * (2 * br32 a b c zb xc)
      + br2 a b c zb xc) := by
  have h12 := br12_nonneg hb hc hzb hxc
  have h32 := br32_nonneg ha hb hc hzb0 hzb hxc
  have hk := k2_nonneg ha hb hc hzb0 hzb hxc
  refine mul_nonneg hxb0 ?_
  linarith [mul_nonneg (sub_nonneg.mpr hTa) h12, mul_nonneg (sub_nonneg.mpr hTc) h32]

/-- **(C8) of CF11 in the difference form: THE HAND FORM OF THE MIXED SECOND DIFFERENCE IS NOT
NEGATIVE.**  The directions have squares of one at most, the scales are one at least, and the
variables `xₖ`, `zₖ` are in the intervals `[0, Eₖ]`. -/
theorem handD_nonneg {y1 y2 y3 T1 T2 T3 x1 x2 x3 z1 z2 : ℝ} (h1 : y1 ^ 2 ≤ 1)
    (h2 : y2 ^ 2 ≤ 1) (h3 : y3 ^ 2 ≤ 1) (hT1 : 1 ≤ T1) (hT2 : 1 ≤ T2) (hT3 : 1 ≤ T3)
    (hx1 : 0 ≤ x1) (hx1' : x1 ≤ 1 - y1 ^ 2) (hx2 : 0 ≤ x2) (hx2' : x2 ≤ 1 - y2 ^ 2)
    (hx3 : 0 ≤ x3) (hx3' : x3 ≤ 1 - y3 ^ 2) (hz1 : 0 ≤ z1) (hz1' : z1 ≤ 1 - y1 ^ 2)
    (hz2 : 0 ≤ z2) (hz2' : z2 ≤ 1 - y2 ^ 2) :
    0 ≤ handD y1 y2 y3 T1 T2 T3 x1 x2 x3 z1 z2 := by
  have g2 := groupD_nonneg h1 h2 h3 hx2 hz2 hz2' hx3' hT1 hT3
  have g1 := groupD_nonneg h2 h1 h3 hx1 hz1 hz1' hx3' hT2 hT3
  have g0 := (hc0_min_ge h1 h2 h3).trans (hc0_ge h1 h2 h3 hx3 hx3')
  have hm : (0 : ℝ) ≤ (1 - y2 * y3) + (1 - y1 * y3) :=
    add_nonneg (one_sub_mul_nonneg h2 h3) (one_sub_mul_nonneg h1 h3)
  have hgm := hgam_ge (Tc := T3) h1 h2 h3 hx3'
  have hw : (0 : ℝ) ≤ x1 * x2 := mul_nonneg hx1 hx2
  have hE1 : (0 : ℝ) ≤ 1 - y1 ^ 2 := sub_nonneg.mpr h1
  have hw' : x1 * x2 ≤ (1 - y1 ^ 2) * (1 - y2 ^ 2) := mul_le_mul hx1' hx2' hx2 hE1
  have g3 : -((1 - y1 ^ 2) * (1 - y2 ^ 2) * ((1 - y2 * y3) + (1 - y1 * y3)))
      ≤ x1 * x2 * hgam y1 y2 y3 T3 x3 := by
    nlinarith [mul_nonneg hw (by linarith : (0 : ℝ) ≤ hgam y1 y2 y3 T3 x3
        + ((1 - y2 * y3) + (1 - y1 * y3))),
      mul_nonneg (sub_nonneg.mpr hw') hm]
  unfold handD
  linarith

/-- **THE MIXED SECOND DIFFERENCE OF THE GAP POLYNOMIAL IN THE HAND FORM.**  The mixed second
difference of `calG / (T₁ T₂)²` between `(1, 1)` and `(T₁, T₂)`, times `(T₁ T₂)²`, is
`(T₁ - 1) (T₂ - 1) (T₁ T₂ T₃)²` times the hand form at `xₖ = Eₖ / Tₖ` and
`zₖ = (Eₖ + xₖ) / 2`.  Only the 23 monomials with exponents of `T₁` and `T₂` that are not two
have a part in the left side. -/
theorem calG_mixed (y1 y2 y3 : ℝ) {T1 T2 T3 : ℝ} (hT1 : T1 ≠ 0) (hT2 : T2 ≠ 0)
    (hT3 : T3 ≠ 0) :
    calG y1 y2 y3 T1 T2 T3 - T1 ^ 2 * calG y1 y2 y3 1 T2 T3 - T2 ^ 2 * calG y1 y2 y3 T1 1 T3
        + T1 ^ 2 * T2 ^ 2 * calG y1 y2 y3 1 1 T3
      = (T1 - 1) * (T2 - 1) * (T1 ^ 2 * T2 ^ 2 * T3 ^ 2)
        * handD y1 y2 y3 T1 T2 T3 ((1 - y1 ^ 2) * T1⁻¹) ((1 - y2 ^ 2) * T2⁻¹)
          ((1 - y3 ^ 2) * T3⁻¹) ((1 - y1 ^ 2 + (1 - y1 ^ 2) * T1⁻¹) / 2)
          ((1 - y2 ^ 2 + (1 - y2 ^ 2) * T2⁻¹) / 2) := by
  unfold calG cA0 cA1 cA2 cA3 cA4 handD hc0 br12 br32 br2 hgam kap422 kap332 kap421 kap331
    kap322 kap411 kap420 kap330 kap321 kap320 kap311 kap220 kap211 kap221 kap222 esq
  field_simp
  ring

/-! ## The step (B) of CF11 in the difference form: the axis of one scale -/

/-- The form (B1a) of CF11 in the numbers `D = (y₂ - y₃)²`, `u = 1 - y₂ y₃` and
`c = (1 ∓ y₂) (1 ∓ y₃)`. -/
def pb1a (D u c : ℝ) : ℝ := 2 * D * (2 * u * (4 + u) + (2 + u) * c) + 8 * u * c

/-- The form (B1b) of CF11, with `w = 1 + y₂ y₃`. -/
def pb1b (D u w c : ℝ) : ℝ :=
  4 * D * (3 * u ^ 2 + 16 * u + 4 + (3 + u) * c) + 16 * u * w + (32 + 8 * u) * c

/-- The form (B1c) of CF11. -/
def pb1c (D u w : ℝ) : ℝ := 4 * D * (3 * u ^ 2 + 22 * u + 12) + 32 * (2 + u * w)

/-- The form (B2a) of CF11. -/
def pb2a (D u c : ℝ) : ℝ := 4 * D * (8 * u * (4 + u) + (6 + 3 * u) * c) + 48 * u * c

/-- The form (B2b) of CF11. -/
def pb2b (D u w c : ℝ) : ℝ :=
  4 * D * (6 * (3 * u ^ 2 + 16 * u + 4) + (8 + 3 * u) * c) + 96 * u * w + (64 + 32 * u) * c

/-- The form (I1) of CF11: the coefficient `β₁₀₃`, with `e = (1 ∓ y₂) + (1 ∓ y₃)`. -/
def pb3 (D u c e : ℝ) : ℝ := 4 * D * (u * (14 + 3 * u) + (2 + u) * e) + 16 * u * c

/-- The form (I0) of CF11: the coefficient `β₀₀₄`. -/
def pb4 (D u : ℝ) : ℝ := 4 * D * (4 + u) * u

/-- The form (B1a) is not negative. -/
theorem pb1a_nonneg {D u c : ℝ} (hD : 0 ≤ D) (hu : 0 ≤ u) (hc : 0 ≤ c) : 0 ≤ pb1a D u c := by
  unfold pb1a
  positivity

/-- The form (B1b) is not negative. -/
theorem pb1b_nonneg {D u w c : ℝ} (hD : 0 ≤ D) (hu : 0 ≤ u) (hw : 0 ≤ w) (hc : 0 ≤ c) :
    0 ≤ pb1b D u w c := by
  unfold pb1b
  positivity

/-- The form (B1c) is not negative. -/
theorem pb1c_nonneg {D u w : ℝ} (hD : 0 ≤ D) (hu : 0 ≤ u) (hw : 0 ≤ w) : 0 ≤ pb1c D u w := by
  unfold pb1c
  positivity

/-- The form (B2a) is not negative. -/
theorem pb2a_nonneg {D u c : ℝ} (hD : 0 ≤ D) (hu : 0 ≤ u) (hc : 0 ≤ c) : 0 ≤ pb2a D u c := by
  unfold pb2a
  positivity

/-- The form (B2b) is not negative. -/
theorem pb2b_nonneg {D u w c : ℝ} (hD : 0 ≤ D) (hu : 0 ≤ u) (hw : 0 ≤ w) (hc : 0 ≤ c) :
    0 ≤ pb2b D u w c := by
  unfold pb2b
  positivity

/-- The form (I1) is not negative. -/
theorem pb3_nonneg {D u c e : ℝ} (hD : 0 ≤ D) (hu : 0 ≤ u) (hc : 0 ≤ c) (he : 0 ≤ e) :
    0 ≤ pb3 D u c e := by
  unfold pb3
  positivity

/-- The form (I0) is not negative. -/
theorem pb4_nonneg {D u : ℝ} (hD : 0 ≤ D) (hu : 0 ≤ u) : 0 ≤ pb4 D u := by
  unfold pb4
  positivity

/-- **The polynomial of the axis.**  With `Q₄ = Σ Pᵢ be^(5-i) al^(i-1)` (the form `B₁ - B₀` of
CF11), `Q₃ = Σ Qᵢ be^(4-i) al^(i-1)` (the form `4 B₂ - B₁`), `R = R₁ be + R₂ al` (the form `B₃`)
and `S` (the form `B₄`), the polynomial is `t (2 Q₄ + (Q₃ + Q₄) t + 8 R t² + 16 S t³)`. -/
def axisForm (P1 P2 P3 P4 P5 Q1 Q2 Q3 Q4 R1 R2 S be al t : ℝ) : ℝ :=
  t * (2 * (P1 * be ^ 4 + P2 * be ^ 3 * al + P3 * be ^ 2 * al ^ 2 + P4 * be * al ^ 3
        + P5 * al ^ 4)
    + ((Q1 * be ^ 3 + Q2 * be ^ 2 * al + Q3 * be * al ^ 2 + Q4 * al ^ 3)
      + (P1 * be ^ 4 + P2 * be ^ 3 * al + P3 * be ^ 2 * al ^ 2 + P4 * be * al ^ 3
        + P5 * al ^ 4)) * t
    + 8 * (R1 * be + R2 * al) * t ^ 2 + 16 * S * t ^ 3)

/-- The polynomial of the axis is not negative, if each coefficient and each variable is not
negative. -/
theorem axisForm_nonneg {P1 P2 P3 P4 P5 Q1 Q2 Q3 Q4 R1 R2 S be al t : ℝ} (hP1 : 0 ≤ P1)
    (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3) (hP4 : 0 ≤ P4) (hP5 : 0 ≤ P5) (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2)
    (hQ3 : 0 ≤ Q3) (hQ4 : 0 ≤ Q4) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (hS : 0 ≤ S) (hbe : 0 ≤ be)
    (hal : 0 ≤ al) (ht : 0 ≤ t) :
    0 ≤ axisForm P1 P2 P3 P4 P5 Q1 Q2 Q3 Q4 R1 R2 S be al t := by
  unfold axisForm
  positivity

/-- **THE GAP POLYNOMIAL ON THE AXIS OF THE INDEX ONE (CF11, section 6.2, in the difference
form).**  At `T₂ = T₃ = 1` the difference `calG(1 + t, 1, 1) - (1 + t)² calG(1, 1, 1)` is the
polynomial of the axis in `1 + y₁`, `1 - y₁` and `t`, and each coefficient is one of the forms
(B1a) to (B2b), (I0), (I1). -/
theorem calG_axis (y1 y2 y3 t : ℝ) :
    64 * (calG y1 y2 y3 (1 + t) 1 1 - (1 + t) ^ 2 * calG y1 y2 y3 1 1 1)
      = axisForm (pb1a ((y2 - y3) ^ 2) (1 - y2 * y3) ((1 - y2) * (1 - y3)))
        (pb1b ((y2 - y3) ^ 2) (1 - y2 * y3) (1 + y2 * y3) ((1 - y2) * (1 - y3)))
        (pb1c ((y2 - y3) ^ 2) (1 - y2 * y3) (1 + y2 * y3))
        (pb1b ((y2 - y3) ^ 2) (1 - y2 * y3) (1 + y2 * y3) ((1 + y2) * (1 + y3)))
        (pb1a ((y2 - y3) ^ 2) (1 - y2 * y3) ((1 + y2) * (1 + y3)))
        (pb2a ((y2 - y3) ^ 2) (1 - y2 * y3) ((1 - y2) * (1 - y3)))
        (pb2b ((y2 - y3) ^ 2) (1 - y2 * y3) (1 + y2 * y3) ((1 - y2) * (1 - y3)))
        (pb2b ((y2 - y3) ^ 2) (1 - y2 * y3) (1 + y2 * y3) ((1 + y2) * (1 + y3)))
        (pb2a ((y2 - y3) ^ 2) (1 - y2 * y3) ((1 + y2) * (1 + y3)))
        (pb3 ((y2 - y3) ^ 2) (1 - y2 * y3) ((1 - y2) * (1 - y3)) ((1 - y2) + (1 - y3)))
        (pb3 ((y2 - y3) ^ 2) (1 - y2 * y3) ((1 + y2) * (1 + y3)) ((1 + y2) + (1 + y3)))
        (pb4 ((y2 - y3) ^ 2) (1 - y2 * y3)) (1 + y1) (1 - y1) t := by
  unfold calG cA0 cA1 cA2 cA3 cA4 kap422 kap332 kap421 kap331 kap322 kap411 kap420 kap330
    kap321 kap320 kap311 kap220 kap211 kap221 kap222 esq axisForm pb1a pb1b pb1c pb2a pb2b pb3
    pb4
  ring

/-! ## The chain of CF11, section 6.1, in the difference form -/

/-- The normalized gap polynomial `calG / (T₁ T₂ T₃)²`. -/
def gbar (y1 y2 y3 T1 T2 T3 : ℝ) : ℝ := calG y1 y2 y3 T1 T2 T3 / (T1 * T2 * T3) ^ 2

/-- The normalized gap polynomial does not change under the exchange of the indices one and
two. -/
theorem gbar_swap12 (y1 y2 y3 T1 T2 T3 : ℝ) :
    gbar y2 y1 y3 T2 T1 T3 = gbar y1 y2 y3 T1 T2 T3 := by
  unfold gbar
  rw [calG_swap12, mul_comm T2 T1]

/-- The normalized gap polynomial does not change under the exchange of the indices two and
three. -/
theorem gbar_swap23 (y1 y2 y3 T1 T2 T3 : ℝ) :
    gbar y1 y3 y2 T1 T3 T2 = gbar y1 y2 y3 T1 T2 T3 := by
  unfold gbar
  rw [calG_swap23, show T1 * T3 * T2 = T1 * T2 * T3 by ring]

/-- The normalized gap polynomial does not change under the cyclic shift of the three
indices. -/
theorem gbar_cycle (y1 y2 y3 T1 T2 T3 : ℝ) :
    gbar y2 y3 y1 T2 T3 T1 = gbar y1 y2 y3 T1 T2 T3 := by
  rw [gbar_swap23 y2 y1 y3 T2 T1 T3, gbar_swap12]

/-- **THE STEP (C) OF CF11 IN THE DIFFERENCE FORM.**  For directions with squares of one at
most and scales that are one at least, the mixed second difference of the normalized gap
polynomial in the scales `T₁` and `T₂` between `(1, 1)` and `(T₁, T₂)` is not negative. -/
theorem gbar_mixed {y1 y2 y3 T1 T2 T3 : ℝ} (h1 : y1 ^ 2 ≤ 1) (h2 : y2 ^ 2 ≤ 1)
    (h3 : y3 ^ 2 ≤ 1) (hT1 : 1 ≤ T1) (hT2 : 1 ≤ T2) (hT3 : 1 ≤ T3) :
    0 ≤ gbar y1 y2 y3 T1 T2 T3 - gbar y1 y2 y3 1 T2 T3 - gbar y1 y2 y3 T1 1 T3
      + gbar y1 y2 y3 1 1 T3 := by
  have p1 : 0 < T1 := by linarith
  have p2 : 0 < T2 := by linarith
  have p3 : 0 < T3 := by linarith
  have i1 : T1⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  have i2 : T2⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT2
  have i3 : T3⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT3
  have j1 : 0 ≤ T1⁻¹ := inv_nonneg.mpr p1.le
  have j2 : 0 ≤ T2⁻¹ := inv_nonneg.mpr p2.le
  have j3 : 0 ≤ T3⁻¹ := inv_nonneg.mpr p3.le
  have E1 : (0 : ℝ) ≤ 1 - y1 ^ 2 := sub_nonneg.mpr h1
  have E2 : (0 : ℝ) ≤ 1 - y2 ^ 2 := sub_nonneg.mpr h2
  have E3 : (0 : ℝ) ≤ 1 - y3 ^ 2 := sub_nonneg.mpr h3
  have x1a : 0 ≤ (1 - y1 ^ 2) * T1⁻¹ := mul_nonneg E1 j1
  have x1b : (1 - y1 ^ 2) * T1⁻¹ ≤ 1 - y1 ^ 2 := mul_le_of_le_one_right E1 i1
  have x2a : 0 ≤ (1 - y2 ^ 2) * T2⁻¹ := mul_nonneg E2 j2
  have x2b : (1 - y2 ^ 2) * T2⁻¹ ≤ 1 - y2 ^ 2 := mul_le_of_le_one_right E2 i2
  have hnn := handD_nonneg h1 h2 h3 hT1 hT2 hT3 x1a x1b x2a x2b (mul_nonneg E3 j3)
    (mul_le_of_le_one_right E3 i3)
    (by linarith : (0 : ℝ) ≤ (1 - y1 ^ 2 + (1 - y1 ^ 2) * T1⁻¹) / 2)
    (by linarith : (1 - y1 ^ 2 + (1 - y1 ^ 2) * T1⁻¹) / 2 ≤ 1 - y1 ^ 2)
    (by linarith : (0 : ℝ) ≤ (1 - y2 ^ 2 + (1 - y2 ^ 2) * T2⁻¹) / 2)
    (by linarith : (1 - y2 ^ 2 + (1 - y2 ^ 2) * T2⁻¹) / 2 ≤ 1 - y2 ^ 2)
  have key := calG_mixed y1 y2 y3 p1.ne' p2.ne' p3.ne'
  have e : gbar y1 y2 y3 T1 T2 T3 - gbar y1 y2 y3 1 T2 T3 - gbar y1 y2 y3 T1 1 T3
      + gbar y1 y2 y3 1 1 T3
      = (calG y1 y2 y3 T1 T2 T3 - T1 ^ 2 * calG y1 y2 y3 1 T2 T3
        - T2 ^ 2 * calG y1 y2 y3 T1 1 T3 + T1 ^ 2 * T2 ^ 2 * calG y1 y2 y3 1 1 T3)
        / (T1 * T2 * T3) ^ 2 := by
    unfold gbar
    field_simp
  rw [e, key]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hT1)
    (sub_nonneg.mpr hT2)) (by positivity)) hnn) (by positivity)

/-- **THE STEP (B) OF CF11 IN THE DIFFERENCE FORM.**  On the axis `T₂ = T₃ = 1` the normalized
gap polynomial at `T₁ ≥ 1` is its value at the corner at least. -/
theorem gbar_axis {y1 y2 y3 T1 : ℝ} (h1 : y1 ^ 2 ≤ 1) (h2 : y2 ^ 2 ≤ 1) (h3 : y3 ^ 2 ≤ 1)
    (hT1 : 1 ≤ T1) : gbar y1 y2 y3 1 1 1 ≤ gbar y1 y2 y3 T1 1 1 := by
  have key := calG_axis y1 y2 y3 (T1 - 1)
  rw [show 1 + (T1 - 1) = T1 by ring] at key
  have a1 := le_one_of_sq h1
  have a2 := neg_one_le_of_sq h1
  have b1 := le_one_of_sq h2
  have b2 := neg_one_le_of_sq h2
  have c1 := le_one_of_sq h3
  have c2 := neg_one_le_of_sq h3
  have hD : (0 : ℝ) ≤ (y2 - y3) ^ 2 := sq_nonneg _
  have hu := one_sub_mul_nonneg h2 h3
  have hw := one_add_mul_nonneg h2 h3
  have hcm : (0 : ℝ) ≤ (1 - y2) * (1 - y3) := mul_nonneg (by linarith) (by linarith)
  have hcp : (0 : ℝ) ≤ (1 + y2) * (1 + y3) := mul_nonneg (by linarith) (by linarith)
  have hem : (0 : ℝ) ≤ (1 - y2) + (1 - y3) := by linarith
  have hep : (0 : ℝ) ≤ (1 + y2) + (1 + y3) := by linarith
  have hnn := axisForm_nonneg (pb1a_nonneg hD hu hcm) (pb1b_nonneg hD hu hw hcm)
    (pb1c_nonneg hD hu hw) (pb1b_nonneg hD hu hw hcp) (pb1a_nonneg hD hu hcp)
    (pb2a_nonneg hD hu hcm) (pb2b_nonneg hD hu hw hcm) (pb2b_nonneg hD hu hw hcp)
    (pb2a_nonneg hD hu hcp) (pb3_nonneg hD hu hcm hem) (pb3_nonneg hD hu hcp hep)
    (pb4_nonneg hD hu) (by linarith : (0 : ℝ) ≤ 1 + y1) (by linarith : (0 : ℝ) ≤ 1 - y1)
    (by linarith : (0 : ℝ) ≤ T1 - 1)
  rw [← key] at hnn
  have p1 : (0 : ℝ) < T1 ^ 2 := by positivity
  unfold gbar
  rw [show (1 * 1 * 1 : ℝ) ^ 2 = 1 by norm_num, show (T1 * 1 * 1) ^ 2 = T1 ^ 2 by ring, div_one,
    le_div_iff₀ p1]
  linarith

/-- **THEOREM H OF CF11 IN THE SCALES: THE CHAIN IN THE DIFFERENCE FORM.**  For directions with
squares of one at most and scales that are one at least, the normalized gap polynomial is its
value at the corner at least.  The chain has three mixed second differences, three axes and
the symmetry of the gap polynomial: the values at the eight corners of the box
`{1, T₁} × {1, T₂} × {1, T₃}` have six linear inequalities. -/
theorem gbar_ge {y1 y2 y3 T1 T2 T3 : ℝ} (h1 : y1 ^ 2 ≤ 1) (h2 : y2 ^ 2 ≤ 1) (h3 : y3 ^ 2 ≤ 1)
    (hT1 : 1 ≤ T1) (hT2 : 1 ≤ T2) (hT3 : 1 ≤ T3) :
    gbar y1 y2 y3 1 1 1 ≤ gbar y1 y2 y3 T1 T2 T3 := by
  have m13 := gbar_mixed h1 h3 h2 hT1 hT3 hT2
  rw [gbar_swap23 y1 y2 y3 T1 T2 T3, gbar_swap23 y1 y2 y3 1 T2 T3,
    gbar_swap23 y1 y2 y3 T1 T2 1, gbar_swap23 y1 y2 y3 1 T2 1] at m13
  have m23 := gbar_mixed h2 h3 h1 hT2 hT3 (le_refl 1)
  rw [gbar_cycle y1 y2 y3 1 T2 T3, gbar_cycle y1 y2 y3 1 1 T3, gbar_cycle y1 y2 y3 1 T2 1,
    gbar_cycle y1 y2 y3 1 1 1] at m23
  have m12 := gbar_mixed h1 h2 h3 hT1 hT2 (le_refl 1)
  have a1 := gbar_axis h1 h2 h3 hT1
  have a2 := gbar_axis h2 h3 h1 hT2
  rw [gbar_cycle y1 y2 y3 1 1 1, gbar_cycle y1 y2 y3 1 T2 1] at a2
  have a3 := gbar_axis h3 h1 h2 hT3
  rw [gbar_cycle y2 y3 y1 1 1 1, gbar_cycle y1 y2 y3 1 1 1, gbar_cycle y2 y3 y1 1 T3 1,
    gbar_cycle y1 y2 y3 1 1 T3] at a3
  linarith

/-! ## The corner (CF9, step 10) and the kernel letters -/

/-- The number `Bᵢ` of the corner in the role variables `(a, b, c) = (yᵢ, yⱼ, yₖ)`:
`Bᵢ = Q² + 6 Q + Eᵢ + yᵢ² (3 qᵢ + qⱼ + qₖ)` with `Q = q₁ + q₂ + q₃`. -/
def cornerB (a b c : ℝ) : ℝ :=
  ((1 - b * c) + (1 - a * c) + (1 - a * b)) ^ 2 + 6 * ((1 - b * c) + (1 - a * c) + (1 - a * b))
    + (1 - a ^ 2) + a ^ 2 * (3 * (1 - b * c) + (1 - a * c) + (1 - a * b))

/-- The number `Bᵢ` of the corner is not negative: each of its four terms is not negative. -/
theorem cornerB_nonneg {a b c : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) :
    0 ≤ cornerB a b c := by
  have hq1 := one_sub_mul_nonneg hb hc
  have hq2 := one_sub_mul_nonneg ha hc
  have hq3 := one_sub_mul_nonneg ha hb
  unfold cornerB
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (by linarith)) (sub_nonneg.mpr ha))
    (mul_nonneg (sq_nonneg a) (by linarith))

/-- **THE CORNER IDENTITY (CF9, step 10).**  At `T₁ = T₂ = T₃ = 1` the gap polynomial is
`E₁ E₂ E₃ + (1 / 8) Σᵢ (yⱼ - yₖ)² Bᵢ`. -/
theorem calG_corner (y1 y2 y3 : ℝ) :
    8 * calG y1 y2 y3 1 1 1 = 8 * ((1 - y1 ^ 2) * (1 - y2 ^ 2) * (1 - y3 ^ 2))
      + (y2 - y3) ^ 2 * cornerB y1 y2 y3 + (y1 - y3) ^ 2 * cornerB y2 y1 y3
      + (y1 - y2) ^ 2 * cornerB y3 y1 y2 := by
  unfold calG cA0 cA1 cA2 cA3 cA4 kap422 kap332 kap421 kap331 kap322 kap411 kap420 kap330
    kap321 kap320 kap311 kap220 kap211 kap221 kap222 esq cornerB
  ring

/-- **THE CORNER IS POSITIVE (CF9, step 10).**  For directions with `yₖ² < 1` the gap
polynomial at `T₁ = T₂ = T₃ = 1` is `E₁ E₂ E₃` at least, and this number is positive. -/
theorem calG_corner_pos {y1 y2 y3 : ℝ} (h1 : y1 ^ 2 < 1) (h2 : y2 ^ 2 < 1) (h3 : y3 ^ 2 < 1) :
    0 < calG y1 y2 y3 1 1 1 := by
  have key := calG_corner y1 y2 y3
  have hE : (0 : ℝ) < (1 - y1 ^ 2) * (1 - y2 ^ 2) * (1 - y3 ^ 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have b1 := mul_nonneg (sq_nonneg (y2 - y3)) (cornerB_nonneg h1.le h2.le h3.le)
  have b2 := mul_nonneg (sq_nonneg (y1 - y3)) (cornerB_nonneg h2.le h1.le h3.le)
  have b3 := mul_nonneg (sq_nonneg (y1 - y2)) (cornerB_nonneg h3.le h1.le h2.le)
  linarith

/-- **THEOREM H OF CF11, SECTION 6.1, IN THE SCALES.**  For directions with squares of one at
most and scales `Tₖ ≥ 1`, the gap polynomial is `(T₁ T₂ T₃)²` times its value at the corner at
least. -/
theorem calG_ge {y1 y2 y3 T1 T2 T3 : ℝ} (h1 : y1 ^ 2 ≤ 1) (h2 : y2 ^ 2 ≤ 1) (h3 : y3 ^ 2 ≤ 1)
    (hT1 : 1 ≤ T1) (hT2 : 1 ≤ T2) (hT3 : 1 ≤ T3) :
    (T1 * T2 * T3) ^ 2 * calG y1 y2 y3 1 1 1 ≤ calG y1 y2 y3 T1 T2 T3 := by
  have hge := gbar_ge h1 h2 h3 hT1 hT2 hT3
  unfold gbar at hge
  rw [show (1 * 1 * 1 : ℝ) ^ 2 = 1 by norm_num, div_one] at hge
  have hT : (0 : ℝ) < (T1 * T2 * T3) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left hge hT.le
  rwa [mul_div_cancel₀ _ hT.ne'] at h

/-- **THEOREM H OF CF11 IN THE SCALES, THE SIGN.**  For directions with `yₖ² < 1` and scales
`Tₖ ≥ 1` the gap polynomial is positive. -/
theorem calG_pos {y1 y2 y3 T1 T2 T3 : ℝ} (h1 : y1 ^ 2 < 1) (h2 : y2 ^ 2 < 1) (h3 : y3 ^ 2 < 1)
    (hT1 : 1 ≤ T1) (hT2 : 1 ≤ T2) (hT3 : 1 ≤ T3) : 0 < calG y1 y2 y3 T1 T2 T3 := by
  have hc := calG_corner_pos h1 h2 h3
  have hT : (0 : ℝ) < (T1 * T2 * T3) ^ 2 := by positivity
  exact lt_of_lt_of_le (mul_pos hT hc) (calG_ge h1.le h2.le h3.le hT1 hT2 hT3)

/-- **The coordinates of a place of the canonical sheet.**  Two positive numbers `A`, `B` with
`A B ≥ 1` are `A = 2 (1 - y) t - 1` and `B = 2 (1 + y) t - 1` for a direction `y` with
`y² < 1` and a number `t` with `(1 - y²) t ≥ 1`: the scale `T = (1 - y²) t` is one at
least. -/
theorem exists_direction_scale {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (h : 1 ≤ A * B) :
    ∃ y t : ℝ, y ^ 2 < 1 ∧ 1 ≤ (1 - y ^ 2) * t ∧ A = 2 * (1 - y) * t - 1
      ∧ B = 2 * (1 + y) * t - 1 := by
  have hn : (0 : ℝ) < 2 + A + B := by linarith
  refine ⟨(B - A) / (2 + A + B), (2 + A + B) / 4, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_lt_one (by positivity)]
    nlinarith [mul_pos hA hB]
  · have e : (1 - ((B - A) / (2 + A + B)) ^ 2) * ((2 + A + B) / 4)
        = (1 + A) * (1 + B) / (2 + A + B) := by
      field_simp
      ring
    rw [e, le_div_iff₀ hn]
    nlinarith
  · field_simp
    ring
  · field_simp
    ring

end

end GapTable

/-- **THEOREM H (CF11, section 6) IN THE LETTERS OF THE KERNEL: THE CERTIFICATE ON THE FULL
CHAMBER OF THE CANONICAL SHEET.**  For positive pivot coordinates with `Aₖ Bₖ ≥ 1` at the
three places, the numerator `F` of the weight sum has `F² < 4 DD`.  The kernel theorem
`Gtz.Light9.num_sq_lt_four_mul_disc` is the stratum `A₂ B₂ = 1 = A₃ B₃`, and this proof does
not use it.

The proof.  The directions `yₖ` and the scales `Tₖ ≥ 1` are coordinates of the chamber
(`Gtz.Light9.GapTable.exists_direction_scale`).  The polynomial `4 DD - F²` is a positive
multiple of the gap polynomial `calG` of the table of CF11
(`Gtz.Light9.GapTable.gap_eq_calGhat`, `Gtz.Light9.GapTable.calGhat_mul`), and `calG` is
positive (`Gtz.Light9.GapTable.calG_pos`): the corner identity, the step (B) on the axes and
the step (C) for the mixed second differences.  The proof has no derivative. -/
theorem num_sq_lt_four_mul_disc_of_one_le {A1 A2 A3 B1 B2 B3 : ℝ} (hA1 : 0 < A1)
    (hA2 : 0 < A2) (hA3 : 0 < A3) (hB1 : 0 < B1) (hB2 : 0 < B2) (hB3 : 0 < B3)
    (h1 : 1 ≤ A1 * B1) (h2 : 1 ≤ A2 * B2) (h3 : 1 ≤ A3 * B3) :
    num A1 A2 A3 B1 B2 B3 ^ 2 < 4 * disc A1 A2 A3 B1 B2 B3 := by
  obtain ⟨y1, t1, hy1, hs1, rfl, rfl⟩ := GapTable.exists_direction_scale hA1 hB1 h1
  obtain ⟨y2, t2, hy2, hs2, rfl, rfl⟩ := GapTable.exists_direction_scale hA2 hB2 h2
  obtain ⟨y3, t3, hy3, hs3, rfl, rfl⟩ := GapTable.exists_direction_scale hA3 hB3 h3
  have hg := GapTable.gap_eq_calGhat y1 y2 y3 t1 t2 t3
  have hm := GapTable.calGhat_mul y1 y2 y3 t1 t2 t3
  have hpos := GapTable.calG_pos hy1 hy2 hy3 hs1 hs2 hs3
  have hΔ : (0 : ℝ) < ((1 - y1 ^ 2) * (1 - y2 ^ 2) * (1 - y3 ^ 2)) ^ 2 := by
    have E1 : (0 : ℝ) < 1 - y1 ^ 2 := by linarith
    have E2 : (0 : ℝ) < 1 - y2 ^ 2 := by linarith
    have E3 : (0 : ℝ) < 1 - y3 ^ 2 := by linarith
    positivity
  unfold GapTable.esq at hm
  rw [← hm, mul_comm] at hpos
  have hhat := pos_of_pos_mul_pos hΔ hpos
  linarith

/-! ## The slack of a matching triple on the canonical sheet -/

open LightAtom LinkConfig TightFour SpectralChain

/-- **THE SLACK OF A MATCHING TRIPLE IN THE PIVOT FORM.**  The form `F` has the symmetric
inverse `N` and a negative determinant.  The vectors `cᵢ, cⱼ, wᵢ, wⱼ` have the readings of the
pivot form with the cross readings `-1, 1, 1, -1`, and the two readings `l`, `κ` of the pairs
are less than `-1`.  The matrix `G = F - βᵢ cᵢ cᵢᵀ - βⱼ cⱼ cⱼᵀ + τᵢ wᵢ wᵢᵀ + τⱼ wⱼ wⱼᵀ` is not
positive definite, and `G + a aᵀ` is positive semidefinite for a vector `a`.  Then
`(κ + 1) (l + 1) ≥ 4`.

The proof.  The determinant of `G` is `det F βᵢ βⱼ τᵢ τⱼ (κ - 1) (l - 1) ((κ + 1) (l + 1) - 4)`
(`Gtz.Light9.det_matching`).  If `(κ + 1) (l + 1) < 4`, the determinant is positive, and
`G` is positive definite (`Gtz.TightFour.posDef_of_det_pos_of_add_atom`). -/
theorem four_le_of_not_posDef {F N G : Matrix (Fin 3) (Fin 3) ℝ} (hFN : F * N = 1)
    (hsym : Nᵀ = N) (hdet : F.det < 0) {ci cj wi wj a : Fin 3 → ℝ} {βi βj τi τj l κ : ℝ}
    (hβi : 0 < βi) (hβj : 0 < βj) (hτi : 0 < τi) (hτj : 0 < τj)
    (hii : βi * (ci ⬝ᵥ (N *ᵥ ci)) = 1 - βi) (hjj : βj * (cj ⬝ᵥ (N *ᵥ cj)) = 1 - βj)
    (hwi : τi * (wi ⬝ᵥ (N *ᵥ wi)) = -(1 + τi)) (hwj : τj * (wj ⬝ᵥ (N *ᵥ wj)) = -(1 + τj))
    (hij : ci ⬝ᵥ (N *ᵥ cj) = l) (hκ : wi ⬝ᵥ (N *ᵥ wj) = κ)
    (e11 : ci ⬝ᵥ (N *ᵥ wi) = -1) (e12 : ci ⬝ᵥ (N *ᵥ wj) = 1) (e21 : cj ⬝ᵥ (N *ᵥ wi) = 1)
    (e22 : cj ⬝ᵥ (N *ᵥ wj) = -1) (hl : l < -1) (hκl : κ < -1)
    (hG : F + (-βi) • atomMatrix ci + (-βj) • atomMatrix cj + τi • atomMatrix wi
      + τj • atomMatrix wj = G)
    (hGsym : Gᵀ = G) (hpsd : (G + atomMatrix a).PosSemidef) (hnot : ¬ G.PosDef) :
    4 ≤ (κ + 1) * (l + 1) := by
  have sw := fun p q : Fin 3 → ℝ => dot_mulVec_comm hsym p q
  have d := det_matching hFN hii hjj hwi hwj hij ((sw cj ci).trans hij) hκ
    ((sw wj wi).trans hκ) e11 ((sw wi ci).trans e11) e12 ((sw wj ci).trans e12) e21
    ((sw wi cj).trans e21) e22 ((sw wj cj).trans e22)
  rw [hG] at d
  have hdetG : G.det ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    exact hnot (posDef_of_det_pos_of_add_atom hGsym hpsd hc)
  have hE : 0 ≤ (κ - 1) * (l - 1) * ((κ + 1) * (l + 1) - 2 * (1 - -1)) := by
    have h := nonneg_of_neg_mul_nonpos hdet (by rw [← d]; exact hdetG)
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have hprod : 0 < (κ - 1) * (l - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_pos hprod (by linarith : (0 : ℝ) < 4 - (κ + 1) * (l + 1))]

namespace Frame

variable {h1 h2 h3 y1 y2 y3 : Fin 3 → ℝ}

/-- The atom of a scaled vector: `β (κ p) (κ p)ᵀ = p pᵀ` for `κ² β = 1`. -/
theorem smul_atom_scale {κ β : ℝ} (h : κ * κ * β = 1) (p : Fin 3 → ℝ) :
    β • atomMatrix (κ • p) = atomMatrix p := by
  rw [atomMatrix_smul, smul_smul, show β * (κ * κ) = 1 by linear_combination h, one_smul]

/-- **THE SLACK OF THE MATCHING TRIPLE OF `h₁` (CF9, step 2e; CF11, Theorem T, step 5).**  On
the canonical sheet the gap of `h₁, y₂, y₃` is not positive definite, and the triple
`h₁, h₂, y₂` has a positive semidefinite gap.  Then `(Q₁ - 1) (P₁ - 1) ≥ 4`, that is
`(m₁ + 1) (l₁ + 1) ≥ 4`. -/
theorem four_le_one (fr : Frame h1 h2 h3 y1 y2 y3) (hl : fr.l1 < -1) (hm : fr.m1 < -1)
    (hpsd : (lightTripleGap h1 h2 y2).PosSemidef)
    (hnot : ¬ (lightTripleGap h1 y2 y3).PosDef) : 4 ≤ (fr.m1 + 1) * (fr.l1 + 1) := by
  refine four_le_of_not_posDef fr.hFN fr.hsym fr.hdet (ci := fr.κ2 • h2) (cj := fr.κ3 • h3)
    (wi := fr.μ2 • y2) (wj := fr.μ3 • y3) (a := h2) (pos_of_scale fr.hκ2)
    (pos_of_scale fr.hκ3) (pos_of_scale fr.hμ2) (pos_of_scale fr.hμ3)
    (by rw [smul_reading]; exact beta_lam fr.hκ2) (by rw [smul_reading]; exact beta_lam fr.hκ3)
    (by rw [smul_reading]; exact tau_nu fr.hμ2) (by rw [smul_reading]; exact tau_nu fr.hμ3)
    (by rw [smul_reading]; rfl) (by rw [smul_reading]; rfl)
    (by rw [smul_reading]; exact fr.e22) (by rw [smul_reading]; exact fr.e23)
    (by rw [smul_reading]; exact fr.e32) (by rw [smul_reading]; exact fr.e33) hl hm ?_
    (gap_transpose h1 y2 y3) ?_ hnot
  · rw [neg_smul, neg_smul, smul_atom_scale fr.hκ2, smul_atom_scale fr.hκ3,
      smul_atom_scale fr.hμ2, smul_atom_scale fr.hμ3]
    simp only [lightTripleGap]
    abel
  · have e : lightTripleGap h1 y2 y3 + atomMatrix h2
        = lightTripleGap h1 h2 y2 + atomMatrix y3 := by
      simp only [lightTripleGap]
      abel
    rw [e]
    exact hpsd.add (posSemidef_atomMatrix y3)

/-- **THE SLACK OF THE MATCHING TRIPLE OF `h₂`.**  On the canonical sheet the gap of
`h₂, y₁, y₃` is not positive definite, and the triple `h₁, h₂, y₁` has a positive semidefinite
gap.  Then `(m₂ + 1) (l₂ + 1) ≥ 4`. -/
theorem four_le_two (fr : Frame h1 h2 h3 y1 y2 y3) (hl : fr.l2 < -1) (hm : fr.m2 < -1)
    (hpsd : (lightTripleGap h1 h2 y1).PosSemidef)
    (hnot : ¬ (lightTripleGap h2 y1 y3).PosDef) : 4 ≤ (fr.m2 + 1) * (fr.l2 + 1) := by
  refine four_le_of_not_posDef fr.hFN fr.hsym fr.hdet (ci := fr.κ1 • h1) (cj := fr.κ3 • h3)
    (wi := fr.μ1 • y1) (wj := fr.μ3 • y3) (a := h1) (pos_of_scale fr.hκ1)
    (pos_of_scale fr.hκ3) (pos_of_scale fr.hμ1) (pos_of_scale fr.hμ3)
    (by rw [smul_reading]; exact beta_lam fr.hκ1) (by rw [smul_reading]; exact beta_lam fr.hκ3)
    (by rw [smul_reading]; exact tau_nu fr.hμ1) (by rw [smul_reading]; exact tau_nu fr.hμ3)
    (by rw [smul_reading]; rfl) (by rw [smul_reading]; rfl)
    (by rw [smul_reading]; exact fr.e11) (by rw [smul_reading]; exact fr.e13)
    (by rw [smul_reading]; exact fr.e31) (by rw [smul_reading]; exact fr.e33) hl hm ?_
    (gap_transpose h2 y1 y3) ?_ hnot
  · rw [neg_smul, neg_smul, smul_atom_scale fr.hκ1, smul_atom_scale fr.hκ3,
      smul_atom_scale fr.hμ1, smul_atom_scale fr.hμ3]
    simp only [lightTripleGap]
    abel
  · have e : lightTripleGap h2 y1 y3 + atomMatrix h1
        = lightTripleGap h1 h2 y1 + atomMatrix y3 := by
      simp only [lightTripleGap]
      abel
    rw [e]
    exact hpsd.add (posSemidef_atomMatrix y3)

/-- **THE SLACK OF THE MATCHING TRIPLE OF `h₃`.**  On the canonical sheet the gap of
`h₃, y₁, y₂` is not positive definite, and the triple `h₁, h₃, y₁` has a positive semidefinite
gap.  Then `(m₃ + 1) (l₃ + 1) ≥ 4`. -/
theorem four_le_three (fr : Frame h1 h2 h3 y1 y2 y3) (hl : fr.l3 < -1) (hm : fr.m3 < -1)
    (hpsd : (lightTripleGap h1 h3 y1).PosSemidef)
    (hnot : ¬ (lightTripleGap h3 y1 y2).PosDef) : 4 ≤ (fr.m3 + 1) * (fr.l3 + 1) := by
  refine four_le_of_not_posDef fr.hFN fr.hsym fr.hdet (ci := fr.κ1 • h1) (cj := fr.κ2 • h2)
    (wi := fr.μ1 • y1) (wj := fr.μ2 • y2) (a := h1) (pos_of_scale fr.hκ1)
    (pos_of_scale fr.hκ2) (pos_of_scale fr.hμ1) (pos_of_scale fr.hμ2)
    (by rw [smul_reading]; exact beta_lam fr.hκ1) (by rw [smul_reading]; exact beta_lam fr.hκ2)
    (by rw [smul_reading]; exact tau_nu fr.hμ1) (by rw [smul_reading]; exact tau_nu fr.hμ2)
    (by rw [smul_reading]; rfl) (by rw [smul_reading]; rfl)
    (by rw [smul_reading]; exact fr.e11) (by rw [smul_reading]; exact fr.e12)
    (by rw [smul_reading]; exact fr.e21) (by rw [smul_reading]; exact fr.e22) hl hm ?_
    (gap_transpose h3 y1 y2) ?_ hnot
  · rw [neg_smul, neg_smul, smul_atom_scale fr.hκ1, smul_atom_scale fr.hκ2,
      smul_atom_scale fr.hμ1, smul_atom_scale fr.hμ2]
    simp only [lightTripleGap]
    abel
  · have e : lightTripleGap h3 y1 y2 + atomMatrix h1
        = lightTripleGap h1 h3 y1 + atomMatrix y2 := by
      simp only [lightTripleGap]
      abel
    rw [e]
    exact hpsd.add (posSemidef_atomMatrix y2)

/-! ## The end: the weight sum on the canonical sheet -/

/-- **THEOREM L9 ON THE CANONICAL SHEET (CF11, section 6.4).**  The six atoms of a frame have a
Parseval identity with weights `sᵢ < 1` on the heavy atoms and `rⱼ > 0` on the light atoms.
The frame is on the canonical sheet, and the three matching triples have the slack
`(mₖ + 1) (lₖ + 1) ≥ 4`.  Then the weight sum is above one.

The proof.  The readings of the frame are pivot data (`Gtz.Light9.Frame.isPivot`), the
coordinates `Aₖ = -(1 + lₖ) / 2`, `Bₖ = -(1 + mₖ) / 2` are positive with `Aₖ Bₖ ≥ 1`,
Theorem H gives the certificate (`Gtz.Light9.num_sq_lt_four_mul_disc_of_one_le`), and
`Gtz.Light9.one_lt_weight_sum` gives the sum of the six weights of the two completions. -/
theorem one_lt_of_canonical (fr : Frame h1 h2 h3 y1 y2 y3) {s1 s2 s3 r1 r2 r3 : ℝ}
    (hs1 : s1 < 1) (hs2 : s2 < 1) (hs3 : s3 < 1) (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3 + r1 • atomMatrix y1
      + r2 • atomMatrix y2 + r3 • atomMatrix y3 = 1)
    (hl1 : fr.l1 < -1) (hl2 : fr.l2 < -1) (hl3 : fr.l3 < -1) (hm1 : fr.m1 < -1)
    (hm2 : fr.m2 < -1) (hm3 : fr.m3 < -1) (k1 : 4 ≤ (fr.m1 + 1) * (fr.l1 + 1))
    (k2 : 4 ≤ (fr.m2 + 1) * (fr.l2 + 1)) (k3 : 4 ≤ (fr.m3 + 1) * (fr.l3 + 1)) :
    1 < s1 + s2 + s3 + r1 + r2 + r3 := by
  have hpiv := fr.isPivot hs1 hs2 hs3 hr1 hr2 hr3 hpars
  have hA1 : 0 < -(1 + fr.l1) / 2 := by linarith
  have hA2 : 0 < -(1 + fr.l2) / 2 := by linarith
  have hA3 : 0 < -(1 + fr.l3) / 2 := by linarith
  have hB1 : 0 < -(1 + fr.m1) / 2 := by linarith
  have hB2 : 0 < -(1 + fr.m2) / 2 := by linarith
  have hB3 : 0 < -(1 + fr.m3) / 2 := by linarith
  have hAB1 : 1 ≤ -(1 + fr.l1) / 2 * (-(1 + fr.m1) / 2) := by linarith
  have hAB2 : 1 ≤ -(1 + fr.l2) / 2 * (-(1 + fr.m2) / 2) := by linarith
  have hAB3 : 1 ≤ -(1 + fr.l3) / 2 * (-(1 + fr.m3) / 2) := by linarith
  have hcert := num_sq_lt_four_mul_disc_of_one_le hA1 hA2 hA3 hB1 hB2 hB3 hAB1 hAB2 hAB3
  have hsum := one_lt_weight_sum hA1 hA2 hA3 hB1 hB2 hB3 hcert hpiv.comp hpiv.comp'
    (by have h := hpiv.hp1; linarith) (by have h := hpiv.hp2; linarith)
    (by have h := hpiv.hp3; linarith)
  have w1 := (heavyWeight_eq hpiv.hp1.ne' (x := fr.lam1)).symm.trans
    (heavyWeight_frame fr.hκ1 (s := s1))
  have w2 := (heavyWeight_eq hpiv.hp2.ne' (x := fr.lam2)).symm.trans
    (heavyWeight_frame fr.hκ2 (s := s2))
  have w3 := (heavyWeight_eq hpiv.hp3.ne' (x := fr.lam3)).symm.trans
    (heavyWeight_frame fr.hκ3 (s := s3))
  have v1 := (lightWeight_eq fr.nu1 (r1 * (-1 - y1 ⬝ᵥ (fr.N *ᵥ y1)))⁻¹).symm.trans
    (lightWeight_frame fr.hμ1 (r := r1))
  have v2 := (lightWeight_eq fr.nu2 (r2 * (-1 - y2 ⬝ᵥ (fr.N *ᵥ y2)))⁻¹).symm.trans
    (lightWeight_frame fr.hμ2 (r := r2))
  have v3 := (lightWeight_eq fr.nu3 (r3 * (-1 - y3 ⬝ᵥ (fr.N *ᵥ y3)))⁻¹).symm.trans
    (lightWeight_frame fr.hμ3 (r := r3))
  rw [w1, v1, w2, v2, w3, v3] at hsum
  linarith

end Frame

/-- **THEOREM L9 FOR A FAMILY OF LIGHT ATOMS.**  The hypotheses of
`Gtz.Light9.canonical_or_one_lt_of_family`, and no gap of one heavy atom and two light atoms
is positive definite.  Then the weight sum is above one.  On the nine sheets that are not
canonical this is the pair law of `Gtz.Light9.canonical_or_one_lt_of_family`.  On the
canonical sheet the three matching triples have a slack (`Gtz.Light9.Frame.four_le_one`), and
`Gtz.Light9.Frame.one_lt_of_canonical` gives the sum.  Real-only. -/
theorem one_lt_of_family {h1 h2 h3 : Fin 3 → ℝ} {xs : Fin 3 → Fin 3 → ℝ} {s1 s2 s3 : ℝ}
    {rs : Fin 3 → ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hs1' : s1 < 1)
    (hs2' : s2 < 1) (hs3' : s3 < 1) (hr : ∀ j, 0 < rs j)
    (hpars : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3
      + ∑ j, rs j • atomMatrix (xs j) = 1)
    (hh1 : 1 < h1 ⬝ᵥ h1) (hh2 : 1 < h2 ⬝ᵥ h2) (hh3 : 1 < h3 ⬝ᵥ h3)
    (hxx : ∀ j, 1 < xs j ⬝ᵥ xs j)
    (t12 : ∀ j, IsTightGap (lightTripleGap h1 h2 (xs j)))
    (t13 : ∀ j, IsTightGap (lightTripleGap h1 h3 (xs j)))
    (t23 : ∀ j, IsTightGap (lightTripleGap h2 h3 (xs j)))
    (hH : ¬ (lightTripleGap h1 h2 h3).PosSemidef)
    (hquad : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S → h1 ⬝ᵥ (S *ᵥ h1) = 0 →
      h2 ⬝ᵥ (S *ᵥ h2) = 0 → h3 ⬝ᵥ (S *ᵥ h3) = 0 → (∀ j, xs j ⬝ᵥ (S *ᵥ xs j) = 0) → S = 0)
    (hpar : ∀ j k, j ≠ k → ∀ ρ : ℝ, xs k ≠ ρ • xs j)
    (hn1 : ∀ j k, j ≠ k → ¬ (lightTripleGap h1 (xs j) (xs k)).PosDef)
    (hn2 : ∀ j k, j ≠ k → ¬ (lightTripleGap h2 (xs j) (xs k)).PosDef)
    (hn3 : ∀ j k, j ≠ k → ¬ (lightTripleGap h3 (xs j) (xs k)).PosDef) :
    1 < s1 + s2 + s3 + ∑ j, rs j := by
  rcases canonical_or_one_lt_of_family hs1 hs2 hs3 hs1' hs2' hs3' hr hpars hh1 hh2 hh3 hxx t12
    t13 t23 hH hquad hpar with ⟨σ, fr, c1, c2, c3, c4, c5, c6⟩ | hW
  · have hsum : ∑ j, rs (σ j) = ∑ j, rs j := Equiv.sum_comp σ rs
    have hsumA : ∑ j, rs (σ j) • atomMatrix (xs (σ j)) = ∑ j, rs j • atomMatrix (xs j) :=
      Equiv.sum_comp σ (fun j => rs j • atomMatrix (xs j))
    rw [Fin.sum_univ_three] at hsum hsumA
    have hparsσ : s1 • atomMatrix h1 + s2 • atomMatrix h2 + s3 • atomMatrix h3
        + rs (σ 0) • atomMatrix (xs (σ 0)) + rs (σ 1) • atomMatrix (xs (σ 1))
        + rs (σ 2) • atomMatrix (xs (σ 2)) = 1 := by
      rw [← hpars, ← hsumA]
      abel
    have d01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have d02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have d12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have k1 := fr.four_le_one c1 c4 (t12 (σ 1)).1 (hn1 _ _ d12)
    have k2 := fr.four_le_two c2 c5 (t12 (σ 0)).1 (hn2 _ _ d02)
    have k3 := fr.four_le_three c3 c6 (t13 (σ 0)).1 (hn3 _ _ d01)
    have h := fr.one_lt_of_canonical hs1' hs2' hs3' (hr _) (hr _) (hr _) hparsσ c1 c2 c3 c4 c5
      c6 k1 k2 k3
    linarith
  · exact hW

end Light9

open Light9 LightAtom TightFour in
/-- **THEOREM L9: THE LIGHT9 LEMMA, THE FORM WITH SIX LABELS (CF11 section 6.4 with the pair law
of CF17).**  Six vectors `a 0, …, a 5` of `ℝ³` have the weights `0 < s c < 1` of a Parseval
identity `Σ s c (a c) (a c)ᵀ = 1`, each vector has a square norm above one, and the six atom
matrices are linearly independent.  The heavy atoms are `a 0, a 2, a 3` and the light atoms
are `a 1, a 4, a 5`.  The nine triples of two heavy atoms and one light atom are tight, the
gap of the three heavy atoms is not positive semidefinite, and no gap of three distinct atoms
is positive definite.  Then the weight sum is above one.

The statement has no hypothesis on the sheet or on a basis.  No matching triple and no light
triple must be tight: the hypothesis on the triples outside LIGHT9 is that no gap is positive
definite.  Real-only. -/
theorem one_lt_sum_of_light9 {a : Fin 6 → Fin 3 → ℝ} {s : Fin 6 → ℝ}
    (hs : ∀ c, 0 < s c) (hs1 : ∀ c, s c < 1) (hpars : ∑ c, s c • atomMatrix (a c) = 1)
    (hheavy : ∀ c, 1 < a c ⬝ᵥ a c) (hindep : LinearIndependent ℝ fun c => atomMatrix (a c))
    (h123 : IsTightGap (lightTripleGap (a 0) (a 1) (a 2)))
    (h124 : IsTightGap (lightTripleGap (a 0) (a 1) (a 3)))
    (h234 : IsTightGap (lightTripleGap (a 1) (a 2) (a 3)))
    (h135 : IsTightGap (lightTripleGap (a 0) (a 2) (a 4)))
    (h145 : IsTightGap (lightTripleGap (a 0) (a 3) (a 4)))
    (h345 : IsTightGap (lightTripleGap (a 2) (a 3) (a 4)))
    (h136 : IsTightGap (lightTripleGap (a 0) (a 2) (a 5)))
    (h146 : IsTightGap (lightTripleGap (a 0) (a 3) (a 5)))
    (h346 : IsTightGap (lightTripleGap (a 2) (a 3) (a 5)))
    (hH : ¬ (lightTripleGap (a 0) (a 2) (a 3)).PosSemidef)
    (hnpd : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      ¬ (lightTripleGap (a i) (a j) (a k)).PosDef) : 1 < ∑ c, s c := by
  have hpars' : s 0 • atomMatrix (a 0) + s 2 • atomMatrix (a 2) + s 3 • atomMatrix (a 3)
      + ∑ j, (![s 1, s 4, s 5] : Fin 3 → ℝ) j
        • atomMatrix ((![a 1, a 4, a 5] : Fin 3 → Fin 3 → ℝ) j) = 1 := by
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_six] at hpars
    show s 0 • atomMatrix (a 0) + s 2 • atomMatrix (a 2) + s 3 • atomMatrix (a 3)
      + (s 1 • atomMatrix (a 1) + s 4 • atomMatrix (a 4) + s 5 • atomMatrix (a 5)) = 1
    rw [← hpars]
    abel
  have hW := one_lt_of_family (h1 := a 0) (h2 := a 2) (h3 := a 3)
    (xs := ![a 1, a 4, a 5]) (rs := ![s 1, s 4, s 5]) (hs 0) (hs 2) (hs 3) (hs1 0) (hs1 2)
    (hs1 3)
    (fun j => by
      fin_cases j
      exacts [hs 1, hs 4, hs 5])
    hpars' (hheavy 0) (hheavy 2) (hheavy 3)
    (fun j => by
      fin_cases j
      exacts [hheavy 1, hheavy 4, hheavy 5])
    (fun j => by
      fin_cases j
      exacts [isTightGap_of_eq h123 (show lightTripleGap (a 0) (a 1) (a 2)
        = lightTripleGap (a 0) (a 2) (a 1) by simp only [lightTripleGap]; abel), h135, h136])
    (fun j => by
      fin_cases j
      exacts [isTightGap_of_eq h124 (show lightTripleGap (a 0) (a 1) (a 3)
        = lightTripleGap (a 0) (a 3) (a 1) by simp only [lightTripleGap]; abel), h145, h146])
    (fun j => by
      fin_cases j
      exacts [isTightGap_of_eq h234 (show lightTripleGap (a 1) (a 2) (a 3)
        = lightTripleGap (a 2) (a 3) (a 1) by simp only [lightTripleGap]; abel), h345, h346])
    hH
    (fun S hS q0 q2 q3 q => no_common_quadric_of_linearIndependent hindep hS (fun c => by
      fin_cases c
      exacts [q0, q 0, q2, q3, q 1, q 2]))
    (fun j k hjk ρ => by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact not_parallel_of_linearIndependent hindep (c := 1) (d := 4) (by decide) ρ
      · exact not_parallel_of_linearIndependent hindep (c := 1) (d := 5) (by decide) ρ
      · exact not_parallel_of_linearIndependent hindep (c := 4) (d := 1) (by decide) ρ
      · exact absurd rfl hjk
      · exact not_parallel_of_linearIndependent hindep (c := 4) (d := 5) (by decide) ρ
      · exact not_parallel_of_linearIndependent hindep (c := 5) (d := 1) (by decide) ρ
      · exact not_parallel_of_linearIndependent hindep (c := 5) (d := 4) (by decide) ρ
      · exact absurd rfl hjk)
    (fun j k hjk => by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact hnpd 0 1 4 (by decide) (by decide) (by decide)
      · exact hnpd 0 1 5 (by decide) (by decide) (by decide)
      · exact hnpd 0 4 1 (by decide) (by decide) (by decide)
      · exact absurd rfl hjk
      · exact hnpd 0 4 5 (by decide) (by decide) (by decide)
      · exact hnpd 0 5 1 (by decide) (by decide) (by decide)
      · exact hnpd 0 5 4 (by decide) (by decide) (by decide)
      · exact absurd rfl hjk)
    (fun j k hjk => by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact hnpd 2 1 4 (by decide) (by decide) (by decide)
      · exact hnpd 2 1 5 (by decide) (by decide) (by decide)
      · exact hnpd 2 4 1 (by decide) (by decide) (by decide)
      · exact absurd rfl hjk
      · exact hnpd 2 4 5 (by decide) (by decide) (by decide)
      · exact hnpd 2 5 1 (by decide) (by decide) (by decide)
      · exact hnpd 2 5 4 (by decide) (by decide) (by decide)
      · exact absurd rfl hjk)
    (fun j k hjk => by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact hnpd 3 1 4 (by decide) (by decide) (by decide)
      · exact hnpd 3 1 5 (by decide) (by decide) (by decide)
      · exact hnpd 3 4 1 (by decide) (by decide) (by decide)
      · exact absurd rfl hjk
      · exact hnpd 3 4 5 (by decide) (by decide) (by decide)
      · exact hnpd 3 5 1 (by decide) (by decide) (by decide)
      · exact hnpd 3 5 4 (by decide) (by decide) (by decide)
      · exact absurd rfl hjk)
  rw [Fin.sum_univ_three] at hW
  rw [Fin.sum_univ_six]
  have e : (![s 1, s 4, s 5] : Fin 3 → ℝ) 0 + (![s 1, s 4, s 5] : Fin 3 → ℝ) 1
      + (![s 1, s 4, s 5] : Fin 3 → ℝ) 2 = s 1 + s 4 + s 5 := rfl
  rw [e] at hW
  linarith

open Light9 LightAtom TightFour in
/-- **NO CRUX HAS A LIGHT9 CONFIGURATION IN ITS ARGMAX FAMILY (THEOREM L9, the crux form).**
Six distinct labels `b₁, …, b₆` do not have the nine triples
`123 124 234 135 145 345 136 146 346` of LIGHT9 in the argmax family of a crux.

The proof.  If the triple `b₁ b₃ b₄` is in the family, the labels `b₁, b₂, b₃, b₄` are a tight
four-set, against `Gtz.SixThreeCrux.false_of_isTightFourSet`.  If not, the scaled atoms of the
crux have each hypothesis of `Gtz.one_lt_sum_of_light9`: the six atom matrices are linearly
independent, and no gap of a crux is positive definite
(`Gtz.SixThreeCrux.not_posDef_cruxScaledGap`).  Then the weight sum is above one, against
`Σ (t_c + v) = 1 + 6 v < 1`.

Each family that holds the nine triples is excluded: LIGHT9 alone, LIGHT9 with one or more
matching triples, LIGHT9 with the light triple.  Real-only. -/
theorem SixThreeCrux.false_of_light9_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsLight9Configuration (chartArgmaxFamily (chartPointOfDesign crux.design))
      b₁ b₂ b₃ b₄ b₅ b₆) : False := by
  obtain ⟨hinj, m123, m124, m234, m135, m145, m345, m136, m146, m346⟩ := hconfig
  have d : ∀ i j : Fin 6, i ≠ j →
      (![b₁, b₂, b₃, b₄, b₅, b₆] : Fin 6 → Fin 6) i ≠ ![b₁, b₂, b₃, b₄, b₅, b₆] j :=
    fun i j h => hinj.ne h
  have d12 : b₁ ≠ b₂ := d 0 1 (by decide)
  have d13 : b₁ ≠ b₃ := d 0 2 (by decide)
  have d14 : b₁ ≠ b₄ := d 0 3 (by decide)
  have d15 : b₁ ≠ b₅ := d 0 4 (by decide)
  have d16 : b₁ ≠ b₆ := d 0 5 (by decide)
  have d23 : b₂ ≠ b₃ := d 1 2 (by decide)
  have d24 : b₂ ≠ b₄ := d 1 3 (by decide)
  have d34 : b₃ ≠ b₄ := d 2 3 (by decide)
  have d35 : b₃ ≠ b₅ := d 2 4 (by decide)
  have d36 : b₃ ≠ b₆ := d 2 5 (by decide)
  have d45 : b₄ ≠ b₅ := d 3 4 (by decide)
  have d46 : b₄ ≠ b₆ := d 3 5 (by decide)
  by_cases hH : ({b₁, b₃, b₄} : Finset (Fin 6))
      ∈ chartArgmaxFamily (chartPointOfDesign crux.design)
  · exact crux.false_of_isTightFourSet ⟨d12, d13, d14, d23, d24, d34, m123, m124, hH, m234⟩
  · obtain ⟨multiplier, selection, hdata⟩ := crux.exists_multiplier_isChartStationaryData
    have hvneg := crux.hasNegativeChartValue
    have hpos : ∀ c, 0 < crux.design.weight c
        + chartObjective (chartPointOfDesign crux.design) :=
      fun c => crux.weight_add_value_pos hdata c
    have hlt : ∀ c, crux.design.weight c
        + chartObjective (chartPointOfDesign crux.design) < 1 := by
      intro c
      have h1 : crux.design.weight c ≤ ∑ c', crux.design.weight c' :=
        Finset.single_le_sum (fun i _ => (crux.design.weight_pos i).le) (Finset.mem_univ c)
      rw [crux.design.weight_sum_one] at h1
      linarith
    have hP := crux.sum_smul_atomMatrix_cruxScaledAtom
    rw [sum_six_labels hinj] at hP
    have hW := crux.sum_weight_add_value
    rw [sum_six_labels hinj] at hW
    have hpars : ∑ i : Fin 6,
        (fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
          + chartObjective (chartPointOfDesign crux.design)) i
        • atomMatrix ((fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i)) i)
        = 1 := by
      rw [Fin.sum_univ_six]
      exact hP
    have hWsum : ∑ i : Fin 6,
        (fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
          + chartObjective (chartPointOfDesign crux.design)) i ≤ 1 := by
      rw [Fin.sum_univ_six]
      exact hW.le.trans (by linarith)
    have hgt := one_lt_sum_of_light9
      (a := fun i : Fin 6 => cruxScaledAtom crux (![b₁, b₂, b₃, b₄, b₅, b₆] i))
      (s := fun i : Fin 6 => crux.design.weight (![b₁, b₂, b₃, b₄, b₅, b₆] i)
        + chartObjective (chartPointOfDesign crux.design))
      (fun i => hpos _) (fun i => hlt _) hpars (fun i => crux.one_lt_cruxScaledAtom_dot _)
      (crux.linearIndependent_atomMatrix_cruxScaledAtom hinj)
      (crux.isTightGap_cruxScaledAtom d12 d13 d23 m123)
      (crux.isTightGap_cruxScaledAtom d12 d14 d24 m124)
      (crux.isTightGap_cruxScaledAtom d23 d24 d34 m234)
      (crux.isTightGap_cruxScaledAtom d13 d15 d35 m135)
      (crux.isTightGap_cruxScaledAtom d14 d15 d45 m145)
      (crux.isTightGap_cruxScaledAtom d34 d35 d45 m345)
      (crux.isTightGap_cruxScaledAtom d13 d16 d36 m136)
      (crux.isTightGap_cruxScaledAtom d14 d16 d46 m146)
      (crux.isTightGap_cruxScaledAtom d34 d36 d46 m346)
      (crux.not_posSemidef_cruxScaledGap_of_notMem d13 d14 d34 hH)
      (fun i j k hij hik hjk => crux.not_posDef_cruxScaledGap (hinj.ne hij) (hinj.ne hik)
        (hinj.ne hjk))
    exact absurd hgt (not_lt.mpr hWsum)

/-! ## The four classes with the nine triples of LIGHT9 -/

/-- LIGHT9 with one triple of one heavy label and two light labels in a family of triples of
`Fin 6`: a LIGHT9 configuration and the triple `b₁ b₅ b₆`.  In the campaign reports this is
the class with the mask 7422. -/
def IsLight9MatchingConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  IsLight9Configuration family b₁ b₂ b₃ b₄ b₅ b₆ ∧ {b₁, b₅, b₆} ∈ family

/-- LIGHT9 with the triple of the light labels in a family of triples of `Fin 6`: a LIGHT9
configuration and the triple `b₂ b₅ b₆`.  In the campaign reports this is the class with the
mask 119623. -/
def IsLight9LightConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  IsLight9Configuration family b₁ b₂ b₃ b₄ b₅ b₆ ∧ {b₂, b₅, b₆} ∈ family

/-- LIGHT9 with the triple of the light labels and one triple of one heavy label and two light
labels: a LIGHT9 configuration and the triples `b₂ b₅ b₆` and `b₁ b₅ b₆`.  In the campaign
reports this is the class with the mask 119639. -/
def IsLight9LightMatchingConfiguration (family : Finset (Finset (Fin 6)))
    (b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6) : Prop :=
  IsLight9Configuration family b₁ b₂ b₃ b₄ b₅ b₆ ∧ {b₂, b₅, b₆} ∈ family
    ∧ {b₁, b₅, b₆} ∈ family

/-- **NO CRUX HAS LIGHT9 WITH ONE MATCHING TRIPLE IN ITS ARGMAX FAMILY** (the class with the
mask 7422).  The nine triples of LIGHT9 are sufficient
(`Gtz.SixThreeCrux.false_of_light9_mem_chartArgmaxFamily`). -/
theorem SixThreeCrux.false_of_light9Matching_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsLight9MatchingConfiguration
      (chartArgmaxFamily (chartPointOfDesign crux.design)) b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_light9_mem_chartArgmaxFamily hconfig.1

/-- **NO CRUX HAS LIGHT9 WITH THE LIGHT TRIPLE IN ITS ARGMAX FAMILY** (the class with the mask
119623).  The nine triples of LIGHT9 are sufficient
(`Gtz.SixThreeCrux.false_of_light9_mem_chartArgmaxFamily`). -/
theorem SixThreeCrux.false_of_light9Light_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsLight9LightConfiguration
      (chartArgmaxFamily (chartPointOfDesign crux.design)) b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_light9_mem_chartArgmaxFamily hconfig.1

/-- **NO CRUX HAS LIGHT9 WITH THE LIGHT TRIPLE AND ONE MATCHING TRIPLE IN ITS ARGMAX FAMILY**
(the class with the mask 119639).  The nine triples of LIGHT9 are sufficient
(`Gtz.SixThreeCrux.false_of_light9_mem_chartArgmaxFamily`). -/
theorem SixThreeCrux.false_of_light9LightMatching_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsLight9LightMatchingConfiguration
      (chartArgmaxFamily (chartPointOfDesign crux.design)) b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_light9_mem_chartArgmaxFamily hconfig.1

end Gtz
