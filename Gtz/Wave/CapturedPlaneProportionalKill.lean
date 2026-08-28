/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The captured plane: the proportional branch is empty

The capture theorem gives a dependent triple `{x, y, z}` at a primitive `(6,3)`
tie under the support law and the strict pair minors.  The sibling frame module
derives a dichotomy at that triple: the out-shadows are collinear, or the two
conic forms are proportional.  This module closes the SECOND branch.  The
headline `Gtz.captured_proportional_branch_false` reads `Q2 = rho . Q1` with
`rho` not zero, and it concludes `False`.

## The chart matrices, entry by entry

The chart is the basis `(g_x, g_y)` of the captured plane.  This module
rebuilds the two conic forms from raw vectors, with no import of the sibling.
`Gtz.capturedAdjPolar gi gj u v` is the polar of the pair adjugate form:

    `(l_j - 1)(g_i . u)(g_i . v) - (g_i . g_j)[(g_i . u)(g_j . v) + (g_i . v)(g_j . u)]
       + (l_i - 1)(g_j . u)(g_j . v)` .

`Gtz.capturedAdjChart u v gi gj` is the `2 x 2` chart matrix of that form in
the basis `(u, v)`.  Its entries are the polar values at the basis pairs:

    `[[ P(u,u), P(u,v) ], [ P(u,v), P(v,v) ]]` .

The two conics carry the verbatim scaling of the frame module:

    `Q1 = pairGapMinor g_x g_z . adjChart(x,y) - pairGapMinor g_x g_y . adjChart(x,z)`
    `Q2 = pairGapMinor g_y g_z . adjChart(x,y) - pairGapMinor g_x g_y . adjChart(y,z)` .

The scalars agree with the sibling definitions: `Gtz.capturedAdjPolar` matches
`Gtz.adjPolarForm` through `Gtz.heavyExcess` and `Gtz.atomPairing`, entry by
entry.  A one-line bridge is available to a wiring module that imports the two
files.

## The route

The dependency writes `g_z = alpha g_x + beta g_y`.  Primitivity makes `alpha`
and `beta` nonzero.  The three entry equations of `Q2 = rho . Q1` become three
polynomial equations, LINEAR in the squares `alpha^2`, `beta^2`, `alpha beta`.
The adjugate congruence by `[[b, -p], [-p, a]]` compresses them to a compact
system `X1, X2, X3`.  Cramer resolution gives exact values:

    `tau delta alpha^2 = y + rho x + 2 rho m`
    `tau delta beta^2  = rho (y + 2 m + rho x)`
    `tau delta alpha beta = 2 rho p`

with `tau = 1 - rho`, `delta = y - rho x`, `x = l_x - 1`, `y = l_y - 1` and
`m` the pair minor of `(g_x, g_y)`.  The consistency of the three values is
one quadratic in `rho`:

    `x(2m+x) rho^2 + 2(2m^2 + m(x+y) + 2m - xy) rho + y(2m+y) = 0` .

The discriminant argument makes the middle coefficient positive.  Every real
root then has `rho < 0`.  Then `tau delta > 0`, and the two square values
give `y + rho(x + 2m) > 0` and `y + 2m + rho x < 0` at the same time.  The
two windows are disjoint, because `(y+2m)(x+2m) - xy = 2m(x+y+2m) > 0`.  The
degenerate cases `tau = 0`, `p = 0` and `delta = 0` close on their own short
subsystems.  Heaviness of the two base atoms comes from the landed
`Gtz.allHeavy_of_isPrimitiveDesign_of_isTie_sixThree`.  The proof uses only
the base pair minor from `hminor`.  The proof does not use the hypothesis
`rho /= 0`: the system itself rejects `rho = 0`.
-/
import Mathlib
import Gtz.Core.Basic
import Gtz.Certificates.ResidueDissolution
import Gtz.Design.PrimitiveTightClassification
import Gtz.Design.TripleGramSylvester
import Gtz.Design.LiftCriterion
import Gtz.Wave.PrimitiveTiePackage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## 1. The chart matrices, rebuilt from raw vectors -/

/-- **The polar of the pair adjugate form**, on raw vectors.  The scalar agrees
with the sibling `Gtz.adjPolarForm` through `Gtz.heavyExcess` and
`Gtz.atomPairing`. -/
noncomputable def capturedAdjPolar (gi gj u v : Fin 3 → ℝ) : ℝ :=
  (leverageOf gj - 1) * ((gi ⬝ᵥ u) * (gi ⬝ᵥ v))
    - (gi ⬝ᵥ gj) * ((gi ⬝ᵥ u) * (gj ⬝ᵥ v) + (gi ⬝ᵥ v) * (gj ⬝ᵥ u))
    + (leverageOf gi - 1) * ((gj ⬝ᵥ u) * (gj ⬝ᵥ v))

/-- **The chart matrix of a pair adjugate form** in the plane basis `(u, v)`.
The two off-diagonal entries are one expression.  The matrix is symmetric by
construction. -/
noncomputable def capturedAdjChart (u v gi gj : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![capturedAdjPolar gi gj u u, capturedAdjPolar gi gj u v;
     capturedAdjPolar gi gj u v, capturedAdjPolar gi gj v v]

theorem capturedAdjChart_apply_zero_zero (u v gi gj : Fin 3 → ℝ) :
    capturedAdjChart u v gi gj 0 0 = capturedAdjPolar gi gj u u := rfl

theorem capturedAdjChart_apply_zero_one (u v gi gj : Fin 3 → ℝ) :
    capturedAdjChart u v gi gj 0 1 = capturedAdjPolar gi gj u v := rfl

theorem capturedAdjChart_apply_one_zero (u v gi gj : Fin 3 → ℝ) :
    capturedAdjChart u v gi gj 1 0 = capturedAdjPolar gi gj u v := rfl

theorem capturedAdjChart_apply_one_one (u v gi gj : Fin 3 → ℝ) :
    capturedAdjChart u v gi gj 1 1 = capturedAdjPolar gi gj v v := rfl

/-- **The first conic form** `Q1` at the captured plane, in the basis `(u, v)`
with third atom `gz`. -/
noncomputable def capturedQOne (u v gz : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pairGapMinor u gz • capturedAdjChart u v u v
    - pairGapMinor u v • capturedAdjChart u v u gz

/-- **The second conic form** `Q2` at the captured plane, in the basis `(u, v)`
with third atom `gz`. -/
noncomputable def capturedQTwo (u v gz : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pairGapMinor v gz • capturedAdjChart u v u v
    - pairGapMinor u v • capturedAdjChart u v v gz

/-! ## 2. The plane decomposition of a dependent third atom -/

/-- **A dependent third vector is a plane combination.**  A pair area that is
not zero and a zero bracket give the two plane coefficients. -/
theorem exists_planeCoeff_of_tripleBracket_eq_zero (u v z : Fin 3 → ℝ)
    (hN : leverageOf u * leverageOf v - (u ⬝ᵥ v) ^ 2 ≠ 0)
    (hdep : tripleBracket u v z = 0) :
    ∃ alpha beta : ℝ, z = alpha • u + beta • v := by
  have hd := hdep
  rw [tripleBracket_eq] at hd
  have hcomp : ∀ i : Fin 3,
      (leverageOf u * leverageOf v - (u ⬝ᵥ v) ^ 2) * z i
        = (leverageOf v * (u ⬝ᵥ z) - (u ⬝ᵥ v) * (v ⬝ᵥ z)) * u i
          + (leverageOf u * (v ⬝ᵥ z) - (u ⬝ᵥ v) * (u ⬝ᵥ z)) * v i := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, leverageOf, dotProduct, Fin.sum_univ_three]
      linear_combination (u 1 * v 2 - u 2 * v 1) * hd
    · simp only [Fin.mk_one, Fin.isValue, leverageOf, dotProduct, Fin.sum_univ_three]
      linear_combination (u 2 * v 0 - u 0 * v 2) * hd
    · simp only [Fin.reduceFinMk, Fin.isValue, leverageOf, dotProduct, Fin.sum_univ_three]
      linear_combination (u 0 * v 1 - u 1 * v 0) * hd
  refine ⟨(leverageOf v * (u ⬝ᵥ z) - (u ⬝ᵥ v) * (v ⬝ᵥ z))
      / (leverageOf u * leverageOf v - (u ⬝ᵥ v) ^ 2),
    (leverageOf u * (v ⬝ᵥ z) - (u ⬝ᵥ v) * (u ⬝ᵥ z))
      / (leverageOf u * leverageOf v - (u ⬝ᵥ v) ^ 2), ?_⟩
  funext i
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hN]
  linear_combination hcomp i

/-! ## 3. The scalar frame system is empty

The three equations are the compressed entries of `Q2 - rho . Q1 = 0`, read in
the letters `x = l_x - 1`, `y = l_y - 1`, `p`, `m` and the plane coefficients.
The proof resolves the system by Cramer rows, lands one quadratic in `rho`,
and closes every branch by sign arithmetic. -/

/-- **The frame kill.**  The three compressed entry equations of the
proportional branch have no solution with positive `x`, `y`, `m` and nonzero
plane coefficients. -/
theorem captured_proportional_frame_false (x y p ρ α β m : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hm : 0 < m) (hmdef : m = x * y - p ^ 2)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hX1 : (α ^ 2 * (y + m + ρ * (x + 1)) - β ^ 2 * (y + 1 + ρ * (x + m))
        - 2 * (1 - ρ) * p * (α * β) - (y - ρ * x)) * y
      = m * (α ^ 2 * y + ρ * (α ^ 2 + 1) - ρ * β ^ 2 * (y + 1)))
    (hX2 : (α ^ 2 * (y + m + ρ * (x + 1)) - β ^ 2 * (y + 1 + ρ * (x + m))
        - 2 * (1 - ρ) * p * (α * β) - (y - ρ * x)) * x
      = m * (α ^ 2 * (x + 1) - β ^ 2 - 1 - ρ * β ^ 2 * x))
    (hX3 : (α ^ 2 * (y + m + ρ * (x + 1)) - β ^ 2 * (y + 1 + ρ * (x + m))
        - 2 * (1 - ρ) * p * (α * β) - (y - ρ * x)) * p
      = m * ((α * β) * (1 - ρ) + p * (α ^ 2 - ρ * β ^ 2))) : False := by
  have hmne : m ≠ 0 := ne_of_gt hm
  -- the two theta-free row combinations
  have hY1 : ρ * p * (α ^ 2 - β ^ 2 + 1) - (1 - ρ) * y * (α * β) = 0 := by
    have h : m * (ρ * p * (α ^ 2 - β ^ 2 + 1) - (1 - ρ) * y * (α * β)) = 0 := by
      linear_combination y * hX3 - p * hX1
    exact (mul_eq_zero.mp h).resolve_left hmne
  have hY2 : p * (α ^ 2 - β ^ 2 - 1) - (1 - ρ) * x * (α * β) = 0 := by
    have h : m * (p * (α ^ 2 - β ^ 2 - 1) - (1 - ρ) * x * (α * β)) = 0 := by
      linear_combination x * hX3 - p * hX2
    exact (mul_eq_zero.mp h).resolve_left hmne
  by_cases hτ : (1 : ℝ) - ρ = 0
  · -- the case rho = 1
    have hρ1 : ρ = 1 := by linarith
    subst hρ1
    by_cases hp : p = 0
    · -- rho = 1 and p = 0: the two diagonal rows pin the square gap two ways
      subst hp
      have hmxy : m = x * y := by linear_combination hmdef
      rw [hmxy] at hX1 hX2
      have h1 : y * ((y + 1) * (α ^ 2 - β ^ 2)) = y * y := by
        linear_combination hX1
      have h2 : x * ((x + 1) * (α ^ 2 - β ^ 2)) = x * (-x) := by
        linear_combination hX2
      have hd1 : (y + 1) * (α ^ 2 - β ^ 2) = y := mul_left_cancel₀ (ne_of_gt hy) h1
      have hd2 : (x + 1) * (α ^ 2 - β ^ 2) = -x := mul_left_cancel₀ (ne_of_gt hx) h2
      have hone : (0 : ℝ) < y + 1 := by linarith
      have htwo : (0 : ℝ) < x + 1 := by linarith
      have hgt : 0 < α ^ 2 - β ^ 2 := by nlinarith [hd1, hone, hy]
      have hlt : α ^ 2 - β ^ 2 < 0 := by nlinarith [hd2, htwo, hx]
      linarith
    · -- rho = 1 and p /= 0: the two Y rows force the square gap to -1 and 1
      have h1 : p * (α ^ 2 - β ^ 2 + 1) = 0 := by linear_combination hY1
      have h2 : p * (α ^ 2 - β ^ 2 - 1) = 0 := by linear_combination hY2
      have e1 := (mul_eq_zero.mp h1).resolve_left hp
      have e2 := (mul_eq_zero.mp h2).resolve_left hp
      linarith
  · -- the case tau /= 0
    by_cases hp : p = 0
    · -- p = 0: the off-diagonal row kills the product of the coefficients
      subst hp
      have h : m * ((α * β) * (1 - ρ)) = 0 := by linear_combination -hX3
      have h2 := (mul_eq_zero.mp h).resolve_left hmne
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact hα h4
        · exact hβ h4
      · exact hτ h3
    · -- the main case: tau /= 0 and p /= 0
      have hdd : (α ^ 2 - β ^ 2) * (y - ρ * x) - (y + ρ * x) = 0 := by
        have h : p * ((α ^ 2 - β ^ 2) * (y - ρ * x) - (y + ρ * x)) = 0 := by
          linear_combination y * hY2 - x * hY1
        exact (mul_eq_zero.mp h).resolve_left hp
      have hδ : y - ρ * x ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_sub, neg_eq_zero] at hdd
        have hρx : ρ * x = y := by linarith
        linarith [hdd, hρx, hy]
      have hs' : (α * β) * ((1 - ρ) * (y - ρ * x)) - 2 * ρ * p = 0 := by
        have h : x * ((α * β) * ((1 - ρ) * (y - ρ * x)) - 2 * ρ * p) = 0 := by
          linear_combination (-(y - ρ * x)) * hY2 + p * hdd
        exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hx)
      have hρ0 : ρ ≠ 0 := by
        intro h0
        subst h0
        have h : (α * β) * y = 0 := by linear_combination hs'
        rcases mul_eq_zero.mp h with h3 | h3
        · rcases mul_eq_zero.mp h3 with h4 | h4
          · exact hα h4
          · exact hβ h4
        · exact absurd h3 (ne_of_gt hy)
      -- Cramer resolution of the two squares
      have hm2 : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hmne
      have hcu : m ^ 2 * ((1 - ρ) * ((1 - ρ) * ((y - ρ * x) * α ^ 2)))
          = m ^ 2 * ((1 - ρ)
            * (y + ρ * x + 4 * ρ * x * y - 4 * ρ * p ^ 2 - 2 * ρ * m)) := by
        linear_combination
          (m * (1 - ρ) * (ρ * x ^ 2 + x * y + x - m - 2 * p ^ 2)) * hX1
            + (m * (1 - ρ) * (m * ρ + 2 * p ^ 2 * ρ - ρ * x * y - y ^ 2 - y)) * hX2
            + (2 * m * p * (1 - ρ) * (y - ρ * x)) * hX3
      have hcu2 : (1 - ρ) * ((y - ρ * x) * α ^ 2)
          = y + ρ * x + 4 * ρ * x * y - 4 * ρ * p ^ 2 - 2 * ρ * m :=
        mul_left_cancel₀ hτ (mul_left_cancel₀ hm2 hcu)
      have hu : (1 - ρ) * ((y - ρ * x) * α ^ 2) = y + ρ * x + 2 * ρ * m := by
        linear_combination hcu2 - 4 * ρ * hmdef
      have hcw : m ^ 2 * ((1 - ρ) * ((1 - ρ) * ((y - ρ * x) * β ^ 2)))
          = m ^ 2 * ((1 - ρ)
            * (ρ * (y + ρ * x + 4 * x * y - 4 * p ^ 2 - 2 * m))) := by
        linear_combination
          (m * (1 - ρ) * (ρ * x ^ 2 + ρ * x + x * y - m - 2 * p ^ 2)) * hX1
            + (m * (1 - ρ) * (m * ρ + 2 * p ^ 2 * ρ - ρ * x * y - ρ * y - y ^ 2)) * hX2
            + (2 * m * p * (1 - ρ) * (y - ρ * x)) * hX3
      have hcw2 : (1 - ρ) * ((y - ρ * x) * β ^ 2)
          = ρ * (y + ρ * x + 4 * x * y - 4 * p ^ 2 - 2 * m) :=
        mul_left_cancel₀ hτ (mul_left_cancel₀ hm2 hcw)
      have hw : (1 - ρ) * ((y - ρ * x) * β ^ 2) = ρ * (y + 2 * m + ρ * x) := by
        linear_combination hcw2 - 4 * ρ * hmdef
      -- the consistency quadratic
      have hUW : 4 * ρ ^ 2 * p ^ 2
          = (y + ρ * x + 2 * ρ * m) * (ρ * (y + 2 * m + ρ * x)) := by
        linear_combination
          (-(2 * ρ * p + (α * β) * ((1 - ρ) * (y - ρ * x)))) * hs'
            + ((1 - ρ) * ((y - ρ * x) * β ^ 2)) * hu
            + (y + ρ * x + 2 * ρ * m) * hw
      have hΦρ : ρ * (x * (2 * m + x) * ρ ^ 2
          + 2 * (2 * m ^ 2 + m * (x + y) + 2 * m - x * y) * ρ
          + y * (2 * m + y)) = 0 := by
        linear_combination (-1 : ℝ) * hUW + 4 * ρ ^ 2 * hmdef
      have hΦ : x * (2 * m + x) * ρ ^ 2
          + 2 * (2 * m ^ 2 + m * (x + y) + 2 * m - x * y) * ρ
          + y * (2 * m + y) = 0 :=
        (mul_eq_zero.mp hΦρ).resolve_left hρ0
      -- the frame equations are not necessary from here: remove them
      clear hX1 hX2 hX3 hY1 hY2 hdd hs' hcu hcw hcu2 hcw2 hUW hΦρ hmdef hδ hp hρ0 hm2 hτ
      -- the middle coefficient is positive, by the discriminant argument
      have hmid : (0 : ℝ) < 2 * m ^ 2 + m * (x + y) + 2 * m := by
        nlinarith [mul_pos hm (add_pos hx hy), sq_nonneg m, hm]
      have hc1 : 0 < 2 * m ^ 2 + m * (x + y) + 2 * m - x * y := by
        by_contra hle
        push Not at hle
        have hspos : 0 ≤ x * y - (2 * m ^ 2 + m * (x + y) + 2 * m) := by linarith
        have hkey : (x * (2 * m + x) * ρ - (x * y - (2 * m ^ 2 + m * (x + y) + 2 * m))) ^ 2
            = (x * y - (2 * m ^ 2 + m * (x + y) + 2 * m)) ^ 2
              - x * (2 * m + x) * (y * (2 * m + y)) := by
          linear_combination (x * (2 * m + x)) * hΦ
        have hsq := sq_nonneg
          (x * (2 * m + x) * ρ - (x * y - (2 * m ^ 2 + m * (x + y) + 2 * m)))
        have hxy_pos : 0 < x * y := mul_pos hx hy
        have e1 : 0 ≤ (x * y - (2 * m ^ 2 + m * (x + y) + 2 * m))
            * (2 * m ^ 2 + m * (x + y) + 2 * m) := mul_nonneg hspos hmid.le
        have e3 : 0 ≤ (2 * m ^ 2 + m * (x + y) + 2 * m) * (x * y) :=
          mul_nonneg hmid.le hxy_pos.le
        have e2 : 0 < x * y * (2 * m * (x + y) + 4 * m ^ 2) :=
          mul_pos hxy_pos (by nlinarith [mul_pos hm (add_pos hx hy), sq_nonneg m, hm])
        have hfin : (x * y - (2 * m ^ 2 + m * (x + y) + 2 * m)) ^ 2
            < x * (2 * m + x) * (y * (2 * m + y)) := by
          nlinarith [e1, e2, e3, hspos]
        rw [hkey] at hsq
        linarith [hsq, hfin]
      -- every real root is negative
      have hρneg : ρ < 0 := by
        by_contra h
        push Not at h
        nlinarith [hΦ,
          mul_nonneg (mul_nonneg hx.le (by linarith : (0 : ℝ) ≤ 2 * m + x)) (sq_nonneg ρ),
          mul_nonneg h hc1.le,
          mul_pos hy (by linarith : (0 : ℝ) < 2 * m + y)]
      have hτpos : (0 : ℝ) < 1 - ρ := by linarith
      have hδpos : 0 < y - ρ * x := by nlinarith [mul_pos (neg_pos.mpr hρneg) hx]
      have hα2 : 0 < α ^ 2 :=
        lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 hα))
      have hβ2 : 0 < β ^ 2 :=
        lt_of_le_of_ne (sq_nonneg β) (Ne.symm (pow_ne_zero 2 hβ))
      -- the two square values put rho into two disjoint windows
      have hUpos : 0 < y + ρ * x + 2 * ρ * m := by
        nlinarith [hu, mul_pos (mul_pos hτpos hδpos) hα2]
      have hWpos : 0 < ρ * (y + 2 * m + ρ * x) := by
        nlinarith [hw, mul_pos (mul_pos hτpos hδpos) hβ2]
      clear hu hw hΦ hc1 hmid hα2 hβ2 hδpos hτpos
      have hneg : y + 2 * m + ρ * x < 0 := by
        by_contra hge
        push Not at hge
        nlinarith [hWpos, mul_nonneg (neg_nonneg.mpr hρneg.le) hge]
      have hx2m : (0 : ℝ) < x + 2 * m := by linarith
      have c1 := mul_pos hx hUpos
      have c2 : (y + 2 * m + ρ * x) * (x + 2 * m) < 0 :=
        mul_neg_of_neg_of_pos hneg hx2m
      nlinarith [c1, c2, mul_pos hm (add_pos hx hy), sq_nonneg m, hm]

/-! ## 4. The headline: the proportional branch concludes `False` -/

/-- **THE PROPORTIONAL BRANCH IS EMPTY.**  At a primitive `(6,3)` tie under
the support law and the strict pair minors, read a dependent triple
`{x, y, z}`.  If the second conic form is a nonzero multiple of the first,
`False` follows.  The plane decomposition rewrites the three entry equations
as the scalar frame system, and `Gtz.captured_proportional_frame_false`
closes it. -/
theorem captured_proportional_branch_false
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (_hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    (hminor : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0)
    (ρ : ℝ) (_hρ : ρ ≠ 0)
    (hprop : capturedQTwo (D.atom x) (D.atom y) (D.atom z)
      = ρ • capturedQOne (D.atom x) (D.atom y) (D.atom z)) : False := by
  -- heaviness of the two base atoms
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie
  have ha : 1 < leverageOf (D.atom x) := hheavy x
  have hb : 1 < leverageOf (D.atom y) := hheavy y
  -- the base pair minor, unfolded
  have hm : 0 < (leverageOf (D.atom x) - 1) * (leverageOf (D.atom y) - 1)
      - (D.atom x ⬝ᵥ D.atom y) ^ 2 := by
    have h := hminor x y hxy
    simpa only [pairGapMinor] using h
  have hN : 0 < leverageOf (D.atom x) * leverageOf (D.atom y)
      - (D.atom x ⬝ᵥ D.atom y) ^ 2 := by nlinarith [hm, ha, hb]
  -- the plane decomposition of the dependent atom
  obtain ⟨alpha, beta, hz⟩ := exists_planeCoeff_of_tripleBracket_eq_zero
    (D.atom x) (D.atom y) (D.atom z) (ne_of_gt hN) hdep
  have hane : alpha ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hz
    exact hprim y z beta hyz hz
  have hbne : beta ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hz
    exact hprim x z alpha hxz hz
  -- the dot dictionary
  have hdxx : D.atom x ⬝ᵥ D.atom x = leverageOf (D.atom x) :=
    dotProduct_self_eq_leverageOf (D.atom x)
  have hdyy : D.atom y ⬝ᵥ D.atom y = leverageOf (D.atom y) :=
    dotProduct_self_eq_leverageOf (D.atom y)
  have hdyx : D.atom y ⬝ᵥ D.atom x = D.atom x ⬝ᵥ D.atom y := dotProduct_comm _ _
  have hdxz : D.atom x ⬝ᵥ D.atom z
      = alpha * leverageOf (D.atom x) + beta * (D.atom x ⬝ᵥ D.atom y) := by
    rw [hz, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hdxx]
  have hdzx : D.atom z ⬝ᵥ D.atom x
      = alpha * leverageOf (D.atom x) + beta * (D.atom x ⬝ᵥ D.atom y) := by
    rw [dotProduct_comm]; exact hdxz
  have hdyz : D.atom y ⬝ᵥ D.atom z
      = alpha * (D.atom x ⬝ᵥ D.atom y) + beta * leverageOf (D.atom y) := by
    rw [hz, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hdyy, hdyx]
  have hdzy : D.atom z ⬝ᵥ D.atom y
      = alpha * (D.atom x ⬝ᵥ D.atom y) + beta * leverageOf (D.atom y) := by
    rw [dotProduct_comm]; exact hdyz
  have hdlz : leverageOf (D.atom z)
      = alpha ^ 2 * leverageOf (D.atom x)
        + 2 * alpha * beta * (D.atom x ⬝ᵥ D.atom y)
        + beta ^ 2 * leverageOf (D.atom y) := by
    rw [← dotProduct_self_eq_leverageOf (D.atom z), hz]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hdxx, hdyy, hdyx]
    ring
  -- the three entry equations, in scalar letters
  have h00 := congrFun (congrFun hprop 0) 0
  have h01 := congrFun (congrFun hprop 0) 1
  have h11 := congrFun (congrFun hprop 1) 1
  simp only [capturedQTwo, capturedQOne, capturedAdjChart, capturedAdjPolar,
    pairGapMinor, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.of_apply] at h00 h01 h11
  simp only [hdxx, hdyy, hdyx, hdxz, hdzx, hdyz, hdzy, hdlz] at h00 h01 h11
  -- apply the frame lemma
  set a := leverageOf (D.atom x) with hadef
  set b := leverageOf (D.atom y) with hbdef
  set pxy := D.atom x ⬝ᵥ D.atom y with hpdef
  have hN2 : ((a * b - pxy ^ 2) ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (ne_of_gt hN)
  refine captured_proportional_frame_false (a - 1) (b - 1) pxy ρ alpha beta
    ((a - 1) * (b - 1) - pxy ^ 2) (by linarith) (by linarith) hm (by ring)
    hane hbne ?_ ?_ ?_
  · refine mul_left_cancel₀ hN2 ?_
    linear_combination b ^ 2 * h00 - 2 * b * pxy * h01 + pxy ^ 2 * h11
  · refine mul_left_cancel₀ hN2 ?_
    linear_combination pxy ^ 2 * h00 - 2 * a * pxy * h01 + a ^ 2 * h11
  · refine mul_left_cancel₀ hN2 ?_
    linear_combination b * pxy * h00 - (a * b + pxy ^ 2) * h01 + a * pxy * h11

end Gtz
