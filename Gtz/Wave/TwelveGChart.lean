/-
# The chart of the type (3,-) of the class 12.G: the polynomial identities (agent LA19)

## What this module does

The script `scratchpad/fakecrux/fresh/la19_gen.py` made this file.  The script checks each
identity as an exact identity of polynomials before it writes the Lean text.

The chart is the chart of CF16, step 11, in the form of VR4, section 2.3: the cosine of each
pair of the six scaled atoms is the cosine of a form `k a + l x + m y` of three angles.  The
six real variables `ca sa cx sx cy sy` are the cosines and the sines of `a`, `x`, `y`.

## The contents

1. **The forms** (`Gtz.TwelveG.sZ`, `Gtz.TwelveG.sAX`, ...): the cosines and the sines of the
   forms of the chart as polynomials, and the number `Gtz.TwelveG.phi` of Lemma Phi.
2. **The product forms**: for each of ten pair identities the minor `D` and the two
   determinants `μ` (`Gtz.TwelveG.I1_D`, `Gtz.TwelveG.I1_mu1`, ...), the two cross
   determinants of the scale (`Gtz.TwelveG.X12`, `Gtz.TwelveG.X21`), and the determinants of
   six triples that are not in the family (`Gtz.TwelveG.detC_123`, ...).
3. **Product formulas and the two closing identities** (`Gtz.TwelveG.PF1`, ...,
   `Gtz.TwelveG.CLa`, `Gtz.TwelveG.CLb`).
4. **The chart of six vectors** (`Gtz.TwelveG.IsChart`) and the instances of the pair identity
   (`Gtz.TwelveG.IsChart.pair_I1`, ...), and the scale relation (`Gtz.TwelveG.IsChart.scale`).

## The method of the proofs

An identity of the forms holds on the three unit circles.  The script puts a power of
`ca² + sa²`, `cx² + sx²`, `cy² + sy²` at each term.  The result is an identity of polynomials
in six free variables, and `ring` proves it (the name ends with `_hom`).  The identity on the
unit circles follows when the three square norms are one.

## Field status

Each identity is a polynomial identity: blind to the field.
-/
import Mathlib
import Gtz.Wave.AngleModel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

namespace TwelveG

open Pivot AngleModel LightAtom LinkConfig TightFour SpectralChain Light9

/-! ## The forms of the chart -/

/-- The cosine of `z = x + y`. -/
def cZ (cx sx cy sy : ℝ) : ℝ :=
  cx * cy - sx * sy

/-- The sine of `z = x + y`. -/
def sZ (cx sx cy sy : ℝ) : ℝ :=
  cx * sy + cy * sx

/-- The cosine of `a + x`. -/
def cAX (ca sa cx sx : ℝ) : ℝ :=
  ca * cx - sa * sx

/-- The sine of `a + x`. -/
def sAX (ca sa cx sx : ℝ) : ℝ :=
  ca * sx + cx * sa

/-- The cosine of `a - x`. -/
def cAmX (ca sa cx sx : ℝ) : ℝ :=
  ca * cx + sa * sx

/-- The sine of `a - x`. -/
def sAmX (ca sa cx sx : ℝ) : ℝ :=
  -ca * sx + cx * sa

/-- The cosine of `a + y`. -/
def cAY (ca sa cy sy : ℝ) : ℝ :=
  ca * cy - sa * sy

/-- The sine of `a + y`. -/
def sAY (ca sa cy sy : ℝ) : ℝ :=
  ca * sy + cy * sa

/-- The cosine of `a - y`. -/
def cAmY (ca sa cy sy : ℝ) : ℝ :=
  ca * cy + sa * sy

/-- The sine of `a - y`. -/
def sAmY (ca sa cy sy : ℝ) : ℝ :=
  -ca * sy + cy * sa

/-- The cosine of `a + z`. -/
def cAZ (ca sa cx sx cy sy : ℝ) : ℝ :=
  cZ cx sx cy sy * ca - sZ cx sx cy sy * sa

/-- The sine of `a + z`. -/
def sAZ (ca sa cx sx cy sy : ℝ) : ℝ :=
  cZ cx sx cy sy * sa + ca * sZ cx sx cy sy

/-- The sine of `z - a`. -/
def sZmA (ca sa cx sx cy sy : ℝ) : ℝ :=
  -cZ cx sx cy sy * sa + ca * sZ cx sx cy sy

/-- The cosine of `2 a`. -/
def c2A (ca sa : ℝ) : ℝ :=
  ca ^ 2 - sa ^ 2

/-- The sine of `2 a`. -/
def s2A (ca sa : ℝ) : ℝ :=
  2 * ca * sa

/-- The sine of `2 a - x`. -/
def s2AmX (ca sa cx sx : ℝ) : ℝ :=
  -c2A ca sa * sx + cx * s2A ca sa

/-- The sine of `2 a + z`. -/
def s2AZ (ca sa cx sx cy sy : ℝ) : ℝ :=
  c2A ca sa * sZ cx sx cy sy + cZ cx sx cy sy * s2A ca sa

/-- The cosine of `2 a + y`. -/
def c2AY (ca sa cy sy : ℝ) : ℝ :=
  c2A ca sa * cy - s2A ca sa * sy

/-- The sine of `2 a + y`. -/
def s2AY (ca sa cy sy : ℝ) : ℝ :=
  c2A ca sa * sy + cy * s2A ca sa

/-- The cosine of `a + 2 x + y`. -/
def cA2XY (ca sa cx sx cy sy : ℝ) : ℝ :=
  cAX ca sa cx sx * cZ cx sx cy sy - sAX ca sa cx sx * sZ cx sx cy sy

/-- The sine of `a + z + y`. -/
def sAZY (ca sa cx sx cy sy : ℝ) : ℝ :=
  cAZ ca sa cx sx cy sy * sy + cy * sAZ ca sa cx sx cy sy

/-- The number `Φ = sin 2a sin (a + z) - sin y sin (a + z + y)` of Lemma Phi (CF16, step 11). -/
def phi (ca sa cx sx cy sy : ℝ) : ℝ :=
  s2A ca sa * sAZ ca sa cx sx cy sy - sAZY ca sa cx sx cy sy * sy

/-! ## The product forms of the pair identities -/

/-- The homogeneous form of `Gtz.TwelveG.I1_D`: an identity of polynomials. -/
theorem I1_D_hom (ca sa cx sx cy sy : ℝ) :
    ((ca ^ 2 + sa ^ 2) * ca) * (cZ cx sx cy sy) - (c2AY ca sa cy sy) * (cAmX ca sa cx sx) = s2AmX
      ca sa cx sx * sAY ca sa cy sy := by
  simp only [cZ, cAmX, sAY, c2A, s2A, s2AmX, c2AY]
  ring

/-- The minor `D` of the pair identity `12 | 35 | 46` in the product form. -/
theorem I1_D (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) :
    ca * (cZ cx sx cy sy) - (c2AY ca sa cy sy) * (cAmX ca sa cx sx) = s2AmX ca sa cx sx * sAY ca sa
      cy sy := by
  have key := I1_D_hom ca sa cx sx cy sy
  rw [ha] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I1_mu1`: an identity of polynomials. -/
theorem I1_mu1_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * ca) (c2AY ca sa cy sy) (c2A ca sa) (cAmX ca sa cx sx) (cZ cx sx cy
      sy) cx ca cy 1 = 0 := by
  simp only [det3, cZ, cAmX, c2A, s2A, c2AY]
  ring

/-- The determinant `μ_1` of the pair identity `12 | 35 | 46` in the product form. -/
theorem I1_mu1 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) :
    det3 ca (c2AY ca sa cy sy) (c2A ca sa) (cAmX ca sa cx sx) (cZ cx sx cy sy) cx ca cy 1 = 0 := by
  have key := I1_mu1_hom ca sa cx sx cy sy
  rw [ha] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I1_mu2`: an identity of polynomials. -/
theorem I1_mu2_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * ca) (c2AY ca sa cy sy) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY
      ca sa cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy)
      ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * ca)
      ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2)) = (ca ^ 2 + sa ^ 2) * (cx ^ 2
      + sx ^ 2) ^ 2 * (2 * sAY ca sa cy sy ^ 2 * sZ cx sx cy sy * sa) := by
  simp only [det3, cZ, sZ, cAmX, cAY, sAY, cAZ, c2A, s2A, c2AY]
  ring

/-- The determinant `μ_2` of the pair identity `12 | 35 | 46` in the product form. -/
theorem I1_mu2 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 ca (c2AY ca sa cy sy) (cAY ca sa cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy) (cAZ ca sa cx
      sx cy sy) cy ca 1 = 2 * sAY ca sa cy sy ^ 2 * sZ cx sx cy sy * sa := by
  have key := I1_mu2_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I2_D`: an identity of polynomials. -/
theorem I2_D_hom (ca sa cx sx cy sy : ℝ) :
    ((ca ^ 2 + sa ^ 2) * ca) * (cZ cx sx cy sy) - ((ca ^ 2 + sa ^ 2) * cx) * (cAmY ca sa cy sy) =
      (ca ^ 2 + sa ^ 2) * (-sAX ca sa cx sx * sy) := by
  simp only [cZ, sAX, cAmY]
  ring

/-- The minor `D` of the pair identity `12 | 36 | 45` in the product form. -/
theorem I2_D (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) :
    ca * (cZ cx sx cy sy) - cx * (cAmY ca sa cy sy) = -sAX ca sa cx sx * sy := by
  have key := I2_D_hom ca sa cx sx cy sy
  rw [ha] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I2_mu1`: an identity of polynomials. -/
theorem I2_mu1_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * ca) ((ca ^ 2 + sa ^ 2) * cx) (c2A ca sa) (cAmY ca sa cy sy) (cZ cx sx
      cy sy) cy ca cx 1 = -2 * sAX ca sa cx sx * sa ^ 2 * sy := by
  simp only [det3, cZ, sAX, cAmY, c2A]
  ring

/-- The determinant `μ_1` of the pair identity `12 | 36 | 45` in the product form. -/
theorem I2_mu1 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) :
    det3 ca cx (c2A ca sa) (cAmY ca sa cy sy) (cZ cx sx cy sy) cy ca cx 1 = -2 * sAX ca sa cx sx *
      sa ^ 2 * sy := by
  have key := I2_mu1_hom ca sa cx sx cy sy
  rw [ha] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I2_mu2`: an identity of polynomials. -/
theorem I2_mu2_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * ca) ((ca ^ 2 + sa ^ 2) * cx) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) *
      cAY ca sa cy sy) (cAmY ca sa cy sy) (cZ cx sx cy sy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) *
      ca) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy)
      ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2)) = 0 := by
  simp only [det3, cZ, sZ, cAY, cAmY, cAZ]
  ring

/-- The determinant `μ_2` of the pair identity `12 | 36 | 45` in the product form. -/
theorem I2_mu2 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 ca cx (cAY ca sa cy sy) (cAmY ca sa cy sy) (cZ cx sx cy sy) ca cy (cAZ ca sa cx sx cy sy)
      1 = 0 := by
  have key := I2_mu2_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I3_D`: an identity of polynomials. -/
theorem I3_D_hom (ca sa cx sx cy sy : ℝ) :
    ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) * (cZ cx sx cy sy) - ((cx ^ 2 + sx ^ 2) * (cy ^ 2
      + sy ^ 2) * ca) * (cAmX ca sa cx sx) = (cx ^ 2 + sx ^ 2) * (-sAY ca sa cy sy * sZmA ca sa cx
      sx cy sy) := by
  simp only [cZ, sZ, cAmX, sAY, sZmA]
  ring

/-- The minor `D` of the pair identity `13 | 25 | 46` in the product form. -/
theorem I3_D (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy
      ^ 2 + sy ^ 2 = 1) :
    cy * (cZ cx sx cy sy) - ca * (cAmX ca sa cx sx) = -sAY ca sa cy sy * sZmA ca sa cx sx cy sy
      := by
  have key := I3_D_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I3_mu1`: an identity of polynomials. -/
theorem I3_mu1_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * ca)
      (cA2XY ca sa cx sx cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy) cx ca cy 1 = -2 * sAX ca sa cx
      sx * sAY ca sa cy sy * sZ cx sx cy sy * sx := by
  simp only [det3, cZ, sZ, cAX, sAX, cAmX, sAY, cA2XY]
  ring

/-- The determinant `μ_1` of the pair identity `13 | 25 | 46` in the product form. -/
theorem I3_mu1 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 cy ca (cA2XY ca sa cx sx cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy) cx ca cy 1 = -2 * sAX
      ca sa cx sx * sAY ca sa cy sy * sZ cx sx cy sy * sx := by
  have key := I3_mu1_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I3_mu3`: an identity of polynomials. -/
theorem I3_mu3_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * ca)
      ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY ca sa cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy)
      ((ca ^ 2 + sa ^ 2) * cx) ((ca ^ 2 + sa ^ 2) * ca) (c2AY ca sa cy sy) ((ca ^ 2 + sa ^ 2) ^ 2)
      = (ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * (2 * sAY ca sa cy sy ^ 2 * sAmX ca sa cx sx * sa)
      := by
  simp only [det3, cZ, cAmX, sAmX, cAY, sAY, c2A, s2A, c2AY]
  ring

/-- The determinant `μ_3` of the pair identity `13 | 25 | 46` in the product form. -/
theorem I3_mu3 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 cy ca (cAY ca sa cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy) cx ca (c2AY ca sa cy sy) 1 = 2
      * sAY ca sa cy sy ^ 2 * sAmX ca sa cx sx * sa := by
  have key := I3_mu3_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I4_D`: an identity of polynomials. -/
theorem I4_D_hom (ca sa cx sx cy sy : ℝ) :
    ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) * (cZ cx sx cy sy) - ((cx ^ 2 + sx ^ 2) * cAZ ca
      sa cx sx cy sy) * (cAmY ca sa cy sy) = (cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * (sAX ca sa cx
      sx * sa) := by
  simp only [cZ, sZ, sAX, cAmY, cAZ]
  ring

/-- The minor `D` of the pair identity `13 | 26 | 45` in the product form. -/
theorem I4_D (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy
      ^ 2 + sy ^ 2 = 1) :
    cy * (cZ cx sx cy sy) - (cAZ ca sa cx sx cy sy) * (cAmY ca sa cy sy) = sAX ca sa cx sx * sa
      := by
  have key := I4_D_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I4_mu1`: an identity of polynomials. -/
theorem I4_mu1_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy)
      (cA2XY ca sa cx sx cy sy) (cAmY ca sa cy sy) (cZ cx sx cy sy) cy ca cx 1 = -2 * sAX ca sa cx
      sx * sAZ ca sa cx sx cy sy * sx * sy := by
  simp only [det3, cZ, sZ, cAX, sAX, cAmY, cAZ, sAZ, cA2XY]
  ring

/-- The determinant `μ_1` of the pair identity `13 | 26 | 45` in the product form. -/
theorem I4_mu1 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) :
    det3 cy (cAZ ca sa cx sx cy sy) (cA2XY ca sa cx sx cy sy) (cAmY ca sa cy sy) (cZ cx sx cy sy)
      cy ca cx 1 = -2 * sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sx * sy := by
  have key := I4_mu1_hom ca sa cx sx cy sy
  rw [ha, hx] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I4_mu3`: an identity of polynomials. -/
theorem I4_mu3_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy)
      ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY ca sa cy sy) (cAmY ca sa cy sy) (cZ cx sx cy sy)
      (c2AY ca sa cy sy) ((ca ^ 2 + sa ^ 2) * ca) ((ca ^ 2 + sa ^ 2) * cx) ((ca ^ 2 + sa ^ 2) ^ 2)
      = (ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * (2 * sAX ca sa cx sx * sAY ca sa cy sy ^ 2 * sa)
      := by
  simp only [det3, cZ, sZ, sAX, cAY, sAY, cAmY, cAZ, c2A, s2A, c2AY]
  ring

/-- The determinant `μ_3` of the pair identity `13 | 26 | 45` in the product form. -/
theorem I4_mu3 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) :
    det3 cy (cAZ ca sa cx sx cy sy) (cAY ca sa cy sy) (cAmY ca sa cy sy) (cZ cx sx cy sy) (c2AY ca
      sa cy sy) ca cx 1 = 2 * sAX ca sa cx sx * sAY ca sa cy sy ^ 2 * sa := by
  have key := I4_mu3_hom ca sa cx sx cy sy
  rw [ha, hx] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The minor `D` of the pair identity `23 | 16 | 45` in the product form. -/
theorem I7_D (ca sa cx sx cy sy : ℝ) :
    ca * (cZ cx sx cy sy) - cx * (cAmY ca sa cy sy) = -sAX ca sa cx sx * sy := by
  simp only [cZ, sAX, cAmY]
  ring

/-- The homogeneous form of `Gtz.TwelveG.I7_mu2`: an identity of polynomials. -/
theorem I7_mu2_hom (ca sa cx sx cy sy : ℝ) :
    det3 ca cx (cA2XY ca sa cx sx cy sy) (cAmY ca sa cy sy) (cZ cx sx cy sy) ((cx ^ 2 + sx ^ 2) *
      (cy ^ 2 + sy ^ 2) * ca) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * cAZ
      ca sa cx sx cy sy) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2)) = (cx ^ 2
      + sx ^ 2) * (cy ^ 2 + sy ^ 2) * (2 * sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sa * sx) := by
  simp only [det3, cZ, sZ, cAX, sAX, cAmY, cAZ, sAZ, cA2XY]
  ring

/-- The determinant `μ_2` of the pair identity `23 | 16 | 45` in the product form. -/
theorem I7_mu2 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 ca cx (cA2XY ca sa cx sx cy sy) (cAmY ca sa cy sy) (cZ cx sx cy sy) ca cy (cAZ ca sa cx sx
      cy sy) 1 = 2 * sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sa * sx := by
  have key := I7_mu2_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I7_mu3`: an identity of polynomials. -/
theorem I7_mu3_hom (ca sa cx sx cy sy : ℝ) :
    det3 ca cx (c2A ca sa) (cAmY ca sa cy sy) (cZ cx sx cy sy) (c2AY ca sa cy sy) ((ca ^ 2 + sa ^
      2) * ca) ((ca ^ 2 + sa ^ 2) * cx) ((ca ^ 2 + sa ^ 2) ^ 2) = (ca ^ 2 + sa ^ 2) * (-2 * sAX ca
      sa cx sx * sa ^ 2 * sy) := by
  simp only [det3, cZ, sAX, cAmY, c2A, s2A, c2AY]
  ring

/-- The determinant `μ_3` of the pair identity `23 | 16 | 45` in the product form. -/
theorem I7_mu3 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) :
    det3 ca cx (c2A ca sa) (cAmY ca sa cy sy) (cZ cx sx cy sy) (c2AY ca sa cy sy) ca cx 1 = -2 *
      sAX ca sa cx sx * sa ^ 2 * sy := by
  have key := I7_mu3_hom ca sa cx sx cy sy
  rw [ha] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I13_D`: an identity of polynomials. -/
theorem I13_D_hom (ca sa cx sx cy sy : ℝ) :
    ca * ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy) - cx * ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2)
      * cy) = (cx ^ 2 + sx ^ 2) * (-sAX ca sa cx sx * sAY ca sa cy sy) := by
  simp only [cZ, sZ, sAX, sAY, cAZ]
  ring

/-- The minor `D` of the pair identity `36 | 12 | 45` in the product form. -/
theorem I13_D (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) :
    ca * (cAZ ca sa cx sx cy sy) - cx * cy = -sAX ca sa cx sx * sAY ca sa cy sy := by
  have key := I13_D_hom ca sa cx sx cy sy
  rw [ha, hx] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I13_mu3`: an identity of polynomials. -/
theorem I13_mu3_hom (ca sa cx sx cy sy : ℝ) :
    det3 ca cx (c2A ca sa) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * cAZ ca
      sa cx sx cy sy) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY ca sa cy sy) ((ca ^ 2 + sa ^ 2)
      * ca) ((ca ^ 2 + sa ^ 2) * cx) ((ca ^ 2 + sa ^ 2) ^ 2) = (ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^
      2) * (-2 * sAX ca sa cx sx * sAY ca sa cy sy * sa ^ 2) := by
  simp only [det3, cZ, sZ, sAX, cAY, sAY, cAZ, c2A]
  ring

/-- The determinant `μ_3` of the pair identity `36 | 12 | 45` in the product form. -/
theorem I13_mu3 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) :
    det3 ca cx (c2A ca sa) cy (cAZ ca sa cx sx cy sy) (cAY ca sa cy sy) ca cx 1 = -2 * sAX ca sa cx
      sx * sAY ca sa cy sy * sa ^ 2 := by
  have key := I13_mu3_hom ca sa cx sx cy sy
  rw [ha, hx] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I13_mu6`: an identity of polynomials. -/
theorem I13_mu6_hom (ca sa cx sx cy sy : ℝ) :
    det3 ca cx cy ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx
      cy sy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * ca) (cAmY ca sa cy sy) (cZ cx sx cy sy) ((cy
      ^ 2 + sy ^ 2)) = 0 := by
  simp only [det3, cZ, sZ, cAmY, cAZ]
  ring

/-- The determinant `μ_6` of the pair identity `36 | 12 | 45` in the product form. -/
theorem I13_mu6 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 ca cx cy cy (cAZ ca sa cx sx cy sy) ca (cAmY ca sa cy sy) (cZ cx sx cy sy) 1 = 0 := by
  have key := I13_mu6_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I12_D`: an identity of polynomials. -/
theorem I12_D_hom (ca sa cx sx cy sy : ℝ) :
    ca * ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * ca) - cy * ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2)
      * cy) = (cx ^ 2 + sx ^ 2) * (-sAY ca sa cy sy * sAmY ca sa cy sy) := by
  simp only [sAY, sAmY]
  ring

/-- The minor `D` of the pair identity `35 | 12 | 46` in the product form. -/
theorem I12_D (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    ca * ca - cy * cy = -sAY ca sa cy sy * sAmY ca sa cy sy := by
  have key := I12_D_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I12_mu3`: an identity of polynomials. -/
theorem I12_mu3_hom (ca sa cx sx cy sy : ℝ) :
    det3 ca cy (c2A ca sa) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * (cy ^
      2 + sy ^ 2) * ca) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY ca sa cy sy) ((ca ^ 2 + sa ^
      2) * ca) (c2AY ca sa cy sy) ((ca ^ 2 + sa ^ 2) ^ 2) = 0 := by
  simp only [det3, cAY, c2A, s2A, c2AY]
  ring

/-- The determinant `μ_3` of the pair identity `35 | 12 | 46` in the product form. -/
theorem I12_mu3 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 ca cy (c2A ca sa) cy ca (cAY ca sa cy sy) ca (c2AY ca sa cy sy) 1 = 0 := by
  have key := I12_mu3_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I12_mu5`: an identity of polynomials. -/
theorem I12_mu5_hom (ca sa cx sx cy sy : ℝ) :
    det3 ca cy cx ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^
      2) * ca) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy) ((cx
      ^ 2 + sx ^ 2)) = (cx ^ 2 + sx ^ 2) * (-2 * sAY ca sa cy sy * sZ cx sx cy sy * sa * sx) := by
  simp only [det3, cZ, sZ, cAmX, sAY, cAZ]
  ring

/-- The determinant `μ_5` of the pair identity `35 | 12 | 46` in the product form. -/
theorem I12_mu5 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 ca cy cx cy ca (cAZ ca sa cx sx cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy) 1 = -2 * sAY ca
      sa cy sy * sZ cx sx cy sy * sa * sx := by
  have key := I12_mu5_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I5_D`: an identity of polynomials. -/
theorem I5_D_hom (ca sa cx sx cy sy : ℝ) :
    ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) * (c2AY ca sa cy sy) - ((cx ^ 2 + sx ^ 2) * (cy ^
      2 + sy ^ 2) * ca) * ((ca ^ 2 + sa ^ 2) * ca) = (ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * (-sAY
      ca sa cy sy ^ 2) := by
  simp only [sAY, c2A, s2A, c2AY]
  ring

/-- The minor `D` of the pair identity `15 | 23 | 46` in the product form. -/
theorem I5_D (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy
      ^ 2 + sy ^ 2 = 1) :
    cy * (c2AY ca sa cy sy) - ca * ca = -sAY ca sa cy sy ^ 2 := by
  have key := I5_D_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I5_mu1`: an identity of polynomials. -/
theorem I5_mu1_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * ca)
      (cA2XY ca sa cx sx cy sy) ((ca ^ 2 + sa ^ 2) * ca) (c2AY ca sa cy sy) (c2A ca sa) ca cy 1 =
      -4 * ca * sAX ca sa cx sx * sAY ca sa cy sy * sZ cx sx cy sy * sa := by
  simp only [det3, cZ, sZ, cAX, sAX, sAY, c2A, s2A, c2AY, cA2XY]
  ring

/-- The determinant `μ_1` of the pair identity `15 | 23 | 46` in the product form. -/
theorem I5_mu1 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 cy ca (cA2XY ca sa cx sx cy sy) ca (c2AY ca sa cy sy) (c2A ca sa) ca cy 1 = -4 * ca * sAX
      ca sa cx sx * sAY ca sa cy sy * sZ cx sx cy sy * sa := by
  have key := I5_mu1_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I5_mu5`: an identity of polynomials. -/
theorem I5_mu5_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * ca)
      ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy) ((ca ^ 2 + sa ^ 2) * ca) (c2AY ca sa cy sy) ((ca
      ^ 2 + sa ^ 2) * cx) (cAmX ca sa cx sx) (cZ cx sx cy sy) ((cx ^ 2 + sx ^ 2)) = (cx ^ 2 + sx ^
      2) ^ 2 * (-2 * sAY ca sa cy sy ^ 2 * sa ^ 2) := by
  simp only [det3, cZ, sZ, cAmX, sAY, cAZ, c2A, s2A, c2AY]
  ring

/-- The determinant `μ_5` of the pair identity `15 | 23 | 46` in the product form. -/
theorem I5_mu5 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 cy ca (cAZ ca sa cx sx cy sy) ca (c2AY ca sa cy sy) cx (cAmX ca sa cx sx) (cZ cx sx cy sy)
      1 = -2 * sAY ca sa cy sy ^ 2 * sa ^ 2 := by
  have key := I5_mu5_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The minor `D` of the pair identity `24 | 16 | 35` in the product form. -/
theorem I8_D (ca sa cx sx cy sy : ℝ) :
    (c2A ca sa) * (cZ cx sx cy sy) - cx * (c2AY ca sa cy sy) = s2AmX ca sa cx sx * sy := by
  simp only [cZ, c2A, s2A, s2AmX, c2AY]
  ring

/-- The homogeneous form of `Gtz.TwelveG.I8_mu2`: an identity of polynomials. -/
theorem I8_mu2_hom (ca sa cx sx cy sy : ℝ) :
    det3 (c2A ca sa) cx (cA2XY ca sa cx sx cy sy) (c2AY ca sa cy sy) (cZ cx sx cy sy) ((cx ^ 2 + sx
      ^ 2) * (cy ^ 2 + sy ^ 2) * ca) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY ca sa cy sy) ((cx
      ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) ^ 2 * (cy ^ 2 +
      sy ^ 2)) = (cx ^ 2 + sx ^ 2) * (2 * s2AZ ca sa cx sx cy sy * sAZ ca sa cx sx cy sy * sZ cx sx
      cy sy * sa) := by
  simp only [det3, cZ, sZ, cAX, sAX, cAY, cAZ, sAZ, c2A, s2A, s2AZ, c2AY, cA2XY]
  ring

/-- The determinant `μ_2` of the pair identity `24 | 16 | 35` in the product form. -/
theorem I8_mu2 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 (c2A ca sa) cx (cA2XY ca sa cx sx cy sy) (c2AY ca sa cy sy) (cZ cx sx cy sy) ca (cAY ca sa
      cy sy) (cAZ ca sa cx sx cy sy) 1 = 2 * s2AZ ca sa cx sx cy sy * sAZ ca sa cx sx cy sy * sZ cx
      sx cy sy * sa := by
  have key := I8_mu2_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I8_mu4`: an identity of polynomials. -/
theorem I8_mu4_hom (ca sa cx sx cy sy : ℝ) :
    det3 (c2A ca sa) cx ca (c2AY ca sa cy sy) (cZ cx sx cy sy) (cAmY ca sa cy sy) ((ca ^ 2 + sa ^
      2) * ca) (cAmX ca sa cx sx) ((ca ^ 2 + sa ^ 2)) = 2 * s2AmX ca sa cx sx * sa ^ 2 * sy := by
  simp only [det3, cZ, cAmX, cAmY, c2A, s2A, s2AmX, c2AY]
  ring

/-- The determinant `μ_4` of the pair identity `24 | 16 | 35` in the product form. -/
theorem I8_mu4 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) :
    det3 (c2A ca sa) cx ca (c2AY ca sa cy sy) (cZ cx sx cy sy) (cAmY ca sa cy sy) ca (cAmX ca sa cx
      sx) 1 = 2 * s2AmX ca sa cx sx * sa ^ 2 * sy := by
  have key := I8_mu4_hom ca sa cx sx cy sy
  rw [ha] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I11_D`: an identity of polynomials. -/
theorem I11_D_hom (ca sa cx sx cy sy : ℝ) :
    cx * ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * ca) - cy * ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx
      cy sy) = (cx ^ 2 + sx ^ 2) * (sAY ca sa cy sy * sZ cx sx cy sy) := by
  simp only [cZ, sZ, sAY, cAZ]
  ring

/-- The minor `D` of the pair identity `34 | 12 | 56` in the product form. -/
theorem I11_D (ca sa cx sx cy sy : ℝ) (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) :
    cx * ca - cy * (cAZ ca sa cx sx cy sy) = sAY ca sa cy sy * sZ cx sx cy sy := by
  have key := I11_D_hom ca sa cx sx cy sy
  rw [hx, hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I11_mu3`: an identity of polynomials. -/
theorem I11_mu3_hom (ca sa cx sx cy sy : ℝ) :
    det3 cx cy (c2A ca sa) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2
      + sy ^ 2) * ca) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY ca sa cy sy) ((ca ^ 2 + sa ^ 2)
      * cx) (c2AY ca sa cy sy) ((ca ^ 2 + sa ^ 2) ^ 2) = (cx ^ 2 + sx ^ 2) * (2 * s2AY ca sa cy sy
      * sAX ca sa cx sx * sAY ca sa cy sy * sa) := by
  simp only [det3, cZ, sZ, sAX, cAY, sAY, cAZ, c2A, s2A, c2AY, s2AY]
  ring

/-- The determinant `μ_3` of the pair identity `34 | 12 | 56` in the product form. -/
theorem I11_mu3 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 cx cy (c2A ca sa) (cAZ ca sa cx sx cy sy) ca (cAY ca sa cy sy) cx (c2AY ca sa cy sy) 1 = 2
      * s2AY ca sa cy sy * sAX ca sa cx sx * sAY ca sa cy sy * sa := by
  have key := I11_mu3_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.I11_mu4`: an identity of polynomials. -/
theorem I11_mu4_hom (ca sa cx sx cy sy : ℝ) :
    det3 cx cy ca ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^
      2) * ca) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) (cAmX ca sa cx sx) (cAmY ca sa cy sy)
      ((ca ^ 2 + sa ^ 2)) = (cx ^ 2 + sx ^ 2) * (2 * sAY ca sa cy sy * sAmY ca sa cy sy * sa * sx)
      := by
  simp only [det3, cZ, sZ, cAmX, sAY, cAmY, sAmY, cAZ]
  ring

/-- The determinant `μ_4` of the pair identity `34 | 12 | 56` in the product form. -/
theorem I11_mu4 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy :
      cy ^ 2 + sy ^ 2 = 1) :
    det3 cx cy ca (cAZ ca sa cx sx cy sy) ca cy (cAmX ca sa cx sx) (cAmY ca sa cy sy) 1 = 2 * sAY
      ca sa cy sy * sAmY ca sa cy sy * sa * sx := by
  have key := I11_mu4_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-! ## The cross determinants of the scale -/

/-- The homogeneous form of `Gtz.TwelveG.X12`: an identity of polynomials. -/
theorem X12_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * ca) (c2AY ca sa cy sy) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY
      ca sa cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy)
      ca cy (cA2XY ca sa cx sx cy sy) = (ca ^ 2 + sa ^ 2) * (-2 * sAY ca sa cy sy * sAmX ca sa cx
      sx * sZ cx sx cy sy * sx) := by
  simp only [det3, cZ, sZ, cAX, sAX, cAmX, sAmX, cAY, sAY, cAZ, c2A, s2A, c2AY, cA2XY]
  ring

/-- The cross determinant of the rows `3, 5, 1` and the columns `4, 6, 2` in the product form. -/
theorem X12 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) :
    det3 ca (c2AY ca sa cy sy) (cAY ca sa cy sy) (cAmX ca sa cx sx) (cZ cx sx cy sy) (cAZ ca sa cx
      sx cy sy) ca cy (cA2XY ca sa cx sx cy sy) = -2 * sAY ca sa cy sy * sAmX ca sa cx sx * sZ cx
      sx cy sy * sx := by
  have key := X12_hom ca sa cx sx cy sy
  rw [ha, hx] at key
  simp only [det3] at key ⊢
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.X21`: an identity of polynomials. -/
theorem X21_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * ca) (c2AY ca sa cy sy) (c2A ca sa) (cAmX ca sa cx sx) (cZ cx sx cy
      sy) cx ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) *
      ca) (cA2XY ca sa cx sx cy sy) = -2 * s2AmX ca sa cx sx * sAX ca sa cx sx * sAY ca sa cy sy *
      sZ cx sx cy sy := by
  simp only [det3, cZ, sZ, cAX, sAX, cAmX, sAY, c2A, s2A, s2AmX, c2AY, cA2XY]
  ring

/-- The cross determinant of the rows `3, 5, 2` and the columns `4, 6, 1` in the product form. -/
theorem X21 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy
      ^ 2 + sy ^ 2 = 1) :
    det3 ca (c2AY ca sa cy sy) (c2A ca sa) (cAmX ca sa cx sx) (cZ cx sx cy sy) cx cy ca (cA2XY ca
      sa cx sx cy sy) = -2 * s2AmX ca sa cx sx * sAX ca sa cx sx * sAY ca sa cy sy * sZ cx sx cy sy
      := by
  have key := X21_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key ⊢
  linear_combination key

/-! ## The determinants of the triples that are not in the family -/

/-- The homogeneous form of `Gtz.TwelveG.detC_123`: an identity of polynomials. -/
theorem detC_123_hom (ca sa cx sx cy sy : ℝ) :
    det3 1 (cA2XY ca sa cx sx cy sy) (c2A ca sa) (cA2XY ca sa cx sx cy sy) ((ca ^ 2 + sa ^ 2) * (cx
      ^ 2 + sx ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2)) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY ca sa cy
      sy) (c2A ca sa) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cAY ca sa cy sy) ((ca ^ 2 + sa ^ 2)
      ^ 2) = (ca ^ 2 + sa ^ 2) * (4 * s2AZ ca sa cx sx cy sy * sAX ca sa cx sx * sAmX ca sa cx sx *
      sZ cx sx cy sy) := by
  simp only [det3, cZ, sZ, cAX, sAX, sAmX, cAY, c2A, s2A, s2AZ, cA2XY]
  ring

/-- The determinant of the triple `123` of the chart in the product form (CF16, step 9). -/
theorem detC_123 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy
      : cy ^ 2 + sy ^ 2 = 1) :
    detC (cA2XY ca sa cx sx cy sy) (c2A ca sa) (cAY ca sa cy sy) = 4 * s2AZ ca sa cx sx cy sy * sAX
      ca sa cx sx * sAmX ca sa cx sx * sZ cx sx cy sy := by
  have key := detC_123_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key
  simp only [detC]
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.detC_124`: an identity of polynomials. -/
theorem detC_124_hom (ca sa cx sx cy sy : ℝ) :
    det3 1 (cA2XY ca sa cx sx cy sy) ca (cA2XY ca sa cx sx cy sy) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx
      ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2)) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * cy) ca ((ca ^ 2 + sa ^
      2) * (cx ^ 2 + sx ^ 2) * cy) ((ca ^ 2 + sa ^ 2)) = (ca ^ 2 + sa ^ 2) * (-4 * sAX ca sa cx sx
      * sAZ ca sa cx sx cy sy * sZ cx sx cy sy * sx) := by
  simp only [det3, cZ, sZ, cAX, sAX, sAZ, cA2XY]
  ring

/-- The determinant of the triple `124` of the chart in the product form (CF16, step 9). -/
theorem detC_124 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy
      : cy ^ 2 + sy ^ 2 = 1) :
    detC (cA2XY ca sa cx sx cy sy) ca cy = -4 * sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZ cx sx
      cy sy * sx := by
  have key := detC_124_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key
  simp only [detC]
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.detC_135`: an identity of polynomials. -/
theorem detC_135_hom (ca sa cx sx : ℝ) :
    det3 1 (c2A ca sa) cx (c2A ca sa) ((ca ^ 2 + sa ^ 2) ^ 2) ((ca ^ 2 + sa ^ 2) * cx) cx ((ca ^ 2
      + sa ^ 2) * cx) ((cx ^ 2 + sx ^ 2)) = -4 * sAX ca sa cx sx * sAmX ca sa cx sx * sa ^ 2 := by
  simp only [det3, sAX, sAmX, c2A]
  ring

/-- The determinant of the triple `135` of the chart in the product form (CF16, step 9). -/
theorem detC_135 (ca sa cx sx : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) :
    detC (c2A ca sa) cx cx = -4 * sAX ca sa cx sx * sAmX ca sa cx sx * sa ^ 2 := by
  have key := detC_135_hom ca sa cx sx
  rw [ha, hx] at key
  simp only [det3] at key
  simp only [detC]
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.detC_245`: an identity of polynomials. -/
theorem detC_245_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2)) ((ca ^ 2 + sa ^ 2) * (cx ^
      2 + sx ^ 2) * cy) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy sy) ((ca ^ 2 + sa ^ 2) * (cx ^ 2 +
      sx ^ 2) * cy) ((ca ^ 2 + sa ^ 2)) (cAmX ca sa cx sx) ((cx ^ 2 + sx ^ 2) * cAZ ca sa cx sx cy
      sy) (cAmX ca sa cx sx) ((cx ^ 2 + sx ^ 2)) = (ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) ^ 2 * (-4
      * sAY ca sa cy sy * sZ cx sx cy sy * sa * sx) := by
  simp only [det3, cZ, sZ, cAmX, sAY, cAZ]
  ring

/-- The determinant of the triple `245` of the chart in the product form (CF16, step 9). -/
theorem detC_245 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy
      : cy ^ 2 + sy ^ 2 = 1) :
    detC cy (cAZ ca sa cx sx cy sy) (cAmX ca sa cx sx) = -4 * sAY ca sa cy sy * sZ cx sx cy sy * sa
      * sx := by
  have key := detC_245_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key
  simp only [detC]
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.detC_346`: an identity of polynomials. -/
theorem detC_346_hom (ca sa cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2) ^ 2) ((ca ^ 2 + sa ^ 2) * ca) (c2AY ca sa cy sy) ((ca ^ 2 + sa ^ 2) *
      ca) ((ca ^ 2 + sa ^ 2)) (cAmY ca sa cy sy) (c2AY ca sa cy sy) (cAmY ca sa cy sy) ((cy ^ 2 +
      sy ^ 2)) = (ca ^ 2 + sa ^ 2) * (-8 * ca * sAY ca sa cy sy * sa ^ 2 * sy) := by
  simp only [det3, sAY, cAmY, c2A, s2A, c2AY]
  ring

/-- The determinant of the triple `346` of the chart in the product form (CF16, step 9). -/
theorem detC_346 (ca sa cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) :
    detC ca (c2AY ca sa cy sy) (cAmY ca sa cy sy) = -8 * ca * sAY ca sa cy sy * sa ^ 2 * sy := by
  have key := detC_346_hom ca sa cy sy
  rw [ha, hy] at key
  simp only [det3] at key
  simp only [detC]
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.detC_456`: an identity of polynomials. -/
theorem detC_456_hom (ca sa cx sx cy sy : ℝ) :
    det3 ((ca ^ 2 + sa ^ 2)) (cAmX ca sa cx sx) (cAmY ca sa cy sy) (cAmX ca sa cx sx) ((cx ^ 2 + sx
      ^ 2)) (cZ cx sx cy sy) (cAmY ca sa cy sy) (cZ cx sx cy sy) ((cy ^ 2 + sy ^ 2)) = -4 * sZmA ca
      sa cx sx cy sy * sa * sx * sy := by
  simp only [det3, cZ, sZ, cAmX, cAmY, sZmA]
  ring

/-- The determinant of the triple `456` of the chart in the product form (CF16, step 9). -/
theorem detC_456 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy
      : cy ^ 2 + sy ^ 2 = 1) :
    detC (cAmX ca sa cx sx) (cAmY ca sa cy sy) (cZ cx sx cy sy) = -4 * sZmA ca sa cx sx cy sy * sa
      * sx * sy := by
  have key := detC_456_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  simp only [det3] at key
  simp only [detC]
  linear_combination key

/-! ## Product formulas and the closing identities -/

/-- The homogeneous form of `Gtz.TwelveG.PF1`: an identity of polynomials. -/
theorem PF1_hom (ca sa cx sx cy sy : ℝ) :
    -(ca ^ 2 + sa ^ 2) * sZ cx sx cy sy * sy + (cy ^ 2 + sy ^ 2) * sAmX ca sa cx sx * sa + sAY ca
      sa cy sy * sZmA ca sa cx sx cy sy = 0 := by
  simp only [cZ, sZ, sAmX, sAY, sZmA]
  ring

/-- A product formula: `sin a sin (a - x) + sin (z - a) sin (a + y) = sin y sin z`. -/
theorem PF1 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) :
    sAY ca sa cy sy * sZmA ca sa cx sx cy sy + sAmX ca sa cx sx * sa - sZ cx sx cy sy * sy = 0 := by
  have key := PF1_hom ca sa cx sx cy sy
  rw [ha, hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.PFB`: an identity of polynomials. -/
theorem PFB_hom (ca sa cx sx cy sy : ℝ) :
    -(ca ^ 2 + sa ^ 2) * sZ cx sx cy sy ^ 2 * sy + (cy ^ 2 + sy ^ 2) * sAX ca sa cx sx * sZ cx sx
      cy sy * sa - (cy ^ 2 + sy ^ 2) * sAZ ca sa cx sx cy sy * sa * sx + sAZ ca sa cx sx cy sy *
      sZmA ca sa cx sx cy sy * sy = 0 := by
  simp only [cZ, sZ, sAX, sAZ, sZmA]
  ring

/-- A product formula for the number `B` of CF19, step 10 (b). -/
theorem PFB (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) :
    sAX ca sa cx sx * sZ cx sx cy sy * sa + sAZ ca sa cx sx cy sy * sZmA ca sa cx sx cy sy * sy -
      sAZ ca sa cx sx cy sy * sa * sx - sZ cx sx cy sy ^ 2 * sy = 0 := by
  have key := PFB_hom ca sa cx sx cy sy
  rw [ha, hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.PF3`: an identity of polynomials. -/
theorem PF3_hom (ca sa cx sx cy sy : ℝ) :
    (ca ^ 2 + sa ^ 2) * sZ cx sx cy sy * sx - (cx ^ 2 + sx ^ 2) * sAmY ca sa cy sy * sa - sAX ca sa
      cx sx * sZmA ca sa cx sx cy sy = 0 := by
  simp only [cZ, sZ, sAX, sAmY, sZmA]
  ring

/-- A product formula: `sin x sin z - sin a sin (a - y) = sin (a + x) sin (z - a)`. -/
theorem PF3 (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) :
    -sAX ca sa cx sx * sZmA ca sa cx sx cy sy - sAmY ca sa cy sy * sa + sZ cx sx cy sy * sx = 0
      := by
  have key := PF3_hom ca sa cx sx cy sy
  rw [ha, hx] at key
  linear_combination key

/-- A product formula: `sin a sin z - sin x sin (a - y) = sin y sin (a + x)`. -/
theorem PF4 (ca sa cx sx cy sy : ℝ) :
    -sAX ca sa cx sx * sy - sAmY ca sa cy sy * sx + sZ cx sx cy sy * sa = 0 := by
  simp only [sZ, sAX, sAmY]
  ring

/-- A product formula: `sin (2 a - x) = sin a cos (a - x) + cos a sin (a - x)`. -/
theorem PFK (ca sa cx sx : ℝ) :
    -cAmX ca sa cx sx * sa - ca * sAmX ca sa cx sx + s2AmX ca sa cx sx = 0 := by
  simp only [cAmX, sAmX, c2A, s2A, s2AmX]
  ring

/-- The homogeneous form of `Gtz.TwelveG.PFO1`: an identity of polynomials. -/
theorem PFO1_hom (ca sa cx sx : ℝ) :
    (ca ^ 2 + sa ^ 2) * cx - c2A ca sa * cx - s2A ca sa * sx - 2 * sAmX ca sa cx sx * sa = 0 := by
  simp only [sAmX, c2A, s2A]
  ring

/-- The open pair of the hub `1` in the product form. -/
theorem PFO1 (ca sa cx sx : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) :
    -c2A ca sa * cx + cx - s2A ca sa * sx - 2 * sAmX ca sa cx sx * sa = 0 := by
  have key := PFO1_hom ca sa cx sx
  rw [ha] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.PFO2`: an identity of polynomials. -/
theorem PFO2_hom (ca sa cx sx cy sy : ℝ) :
    (cy ^ 2 + sy ^ 2) * cAmX ca sa cx sx - 2 * (cy ^ 2 + sy ^ 2) * sa * sx - cAZ ca sa cx sx cy sy
      * cy - sAZ ca sa cx sx cy sy * sy = 0 := by
  simp only [cZ, sZ, cAmX, cAZ, sAZ]
  ring

/-- The open pair of the hub `2` in the product form. -/
theorem PFO2 (ca sa cx sx cy sy : ℝ) (hy : cy ^ 2 + sy ^ 2 = 1) :
    -cAZ ca sa cx sx cy sy * cy + cAmX ca sa cx sx - sAZ ca sa cx sx cy sy * sy - 2 * sa * sx = 0
      := by
  have key := PFO2_hom ca sa cx sx cy sy
  rw [hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.PFPhi`: an identity of polynomials. -/
theorem PFPhi_hom (ca sa cx sx cy sy : ℝ) :
    -(ca ^ 2 + sa ^ 2) * (cy ^ 2 + sy ^ 2) * sZ cx sx cy sy * sa - (ca ^ 2 + sa ^ 2) * sAZY ca sa
      cx sx cy sy * sy + 2 * (cy ^ 2 + sy ^ 2) * ca * sAZ ca sa cx sx cy sy * sa - c2A ca sa * cZ
      cx sx cy sy * sAmY ca sa cy sy * sy - cy * s2AZ ca sa cx sx cy sy * sAmY ca sa cy sy + s2A ca
      sa * sAmY ca sa cy sy * sZ cx sx cy sy * sy = 0 := by
  simp only [cZ, sZ, sAmY, cAZ, sAZ, c2A, s2A, s2AZ, sAZY]
  ring

/-- The second form of the number `Φ`: `sin a sin z + sin (a - y) sin (2 a + z + y)`. -/
theorem PFPhi (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) :
    -c2A ca sa * cZ cx sx cy sy * sAmY ca sa cy sy * sy + 2 * ca * sAZ ca sa cx sx cy sy * sa - cy
      * s2AZ ca sa cx sx cy sy * sAmY ca sa cy sy + s2A ca sa * sAmY ca sa cy sy * sZ cx sx cy sy *
      sy - sAZY ca sa cx sx cy sy * sy - sZ cx sx cy sy * sa = 0 := by
  have key := PFPhi_hom ca sa cx sx cy sy
  rw [ha, hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.CLa`: an identity of polynomials. -/
theorem CLa_hom (ca sa cx sx cy sy : ℝ) :
    -(ca ^ 2 + sa ^ 2) ^ 2 * (cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * sAmY ca sa cy sy * sZ cx sx cy
      sy ^ 2 * sa ^ 2 * sx * sy ^ 2 - (ca ^ 2 + sa ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2) * sAX ca sa cx sx *
      sZ cx sx cy sy ^ 2 * sZmA ca sa cx sx cy sy * sa * sx * sy ^ 2 + (ca ^ 2 + sa ^ 2) ^ 2 * sAY
      ca sa cy sy ^ 2 * sZ cx sx cy sy ^ 3 * sZmA ca sa cx sx cy sy * sx * sy - (ca ^ 2 + sa ^ 2) ^
      2 * sAY ca sa cy sy * sAZ ca sa cx sx cy sy * sZ cx sx cy sy ^ 2 * sZmA ca sa cx sx cy sy *
      sx * sy ^ 2 + (ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2) * sAY ca sa cy sy
      * sAmY ca sa cy sy * sZ cx sx cy sy * sa ^ 3 * sy ^ 2 - (ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2)
      * (cy ^ 2 + sy ^ 2) ^ 2 * sAZ ca sa cx sx cy sy * sAmY ca sa cy sy * sa ^ 3 * sx ^ 2 * sy - 2
      * (ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * ca * sAX ca sa cx sx * sAmY ca
      sa cy sy * sZ cx sx cy sy ^ 2 * sa ^ 2 * sy ^ 2 - (ca ^ 2 + sa ^ 2) * (cx ^ 2 + sx ^ 2) * (cy
      ^ 2 + sy ^ 2) * sAY ca sa cy sy * sZ cx sx cy sy ^ 2 * sZmA ca sa cx sx cy sy * sa ^ 3 * sy -
      (ca ^ 2 + sa ^ 2) * (cy ^ 2 + sy ^ 2) ^ 2 * sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZmA ca
      sa cx sx cy sy * sa ^ 2 * sx ^ 2 * sy - 2 * (ca ^ 2 + sa ^ 2) * (cy ^ 2 + sy ^ 2) * ca * sAX
      ca sa cx sx ^ 2 * sZ cx sx cy sy ^ 2 * sZmA ca sa cx sx cy sy * sa * sy ^ 2 - (ca ^ 2 + sa ^
      2) * (cy ^ 2 + sy ^ 2) * s2AY ca sa cy sy * sAX ca sa cx sx * sZ cx sx cy sy ^ 2 * sZmA ca sa
      cx sx cy sy * sa * sx * sy + 2 * (ca ^ 2 + sa ^ 2) * (cy ^ 2 + sy ^ 2) * sAX ca sa cx sx ^ 2
      * sAY ca sa cy sy * sZ cx sx cy sy ^ 2 * sZmA ca sa cx sx cy sy * sa * sy + (ca ^ 2 + sa ^ 2)
      * (cy ^ 2 + sy ^ 2) * sAY ca sa cy sy ^ 2 * sAZ ca sa cx sx cy sy * sZ cx sx cy sy * sZmA ca
      sa cx sx cy sy * sa * sx ^ 2 + (cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) ^ 2 * s2AmX ca sa cx sx
      * sAZ ca sa cx sx cy sy * sAmY ca sa cy sy * sa ^ 3 * sx * sy - (cy ^ 2 + sy ^ 2) ^ 2 * s2AY
      ca sa cy sy * sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZmA ca sa cx sx cy sy * sa ^ 2 * sx
      ^ 2 - (cy ^ 2 + sy ^ 2) * s2AZ ca sa cx sx cy sy * sAX ca sa cx sx * sAZ ca sa cx sx cy sy *
      sZ cx sx cy sy * sZmA ca sa cx sx cy sy * sa ^ 2 * sy + (cy ^ 2 + sy ^ 2) * s2AZ ca sa cx sx
      cy sy * sAZ ca sa cx sx cy sy * sZ cx sx cy sy ^ 2 * sZmA ca sa cx sx cy sy * sa ^ 3 = 0 := by
  simp only [cZ, sZ, sAX, sAY, sAmY, sAZ, sZmA, c2A, s2A, s2AmX, s2AZ, s2AY]
  ring

/-- THE CLOSING IDENTITY OF THE LINE OF THE WEIGHTS: it gives `sin y (3 - W) = 4 sin a sin z sin (a
+ x) q₁` (the identity (IQ) of VR4 and CF19 in the route of the pairs `15`, `24`, `36`). -/
theorem CLa (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy
      ^ 2 + sy ^ 2 = 1) :
    -2 * ca * sAX ca sa cx sx ^ 2 * sZ cx sx cy sy ^ 2 * sZmA ca sa cx sx cy sy * sa * sy ^ 2 - 2 *
      ca * sAX ca sa cx sx * sAmY ca sa cy sy * sZ cx sx cy sy ^ 2 * sa ^ 2 * sy ^ 2 - s2AY ca sa
      cy sy * sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZmA ca sa cx sx cy sy * sa ^ 2 * sx ^ 2 -
      s2AY ca sa cy sy * sAX ca sa cx sx * sZ cx sx cy sy ^ 2 * sZmA ca sa cx sx cy sy * sa * sx *
      sy - s2AZ ca sa cx sx cy sy * sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZ cx sx cy sy * sZmA
      ca sa cx sx cy sy * sa ^ 2 * sy + s2AZ ca sa cx sx cy sy * sAZ ca sa cx sx cy sy * sZ cx sx
      cy sy ^ 2 * sZmA ca sa cx sx cy sy * sa ^ 3 + s2AmX ca sa cx sx * sAZ ca sa cx sx cy sy *
      sAmY ca sa cy sy * sa ^ 3 * sx * sy + 2 * sAX ca sa cx sx ^ 2 * sAY ca sa cy sy * sZ cx sx cy
      sy ^ 2 * sZmA ca sa cx sx cy sy * sa * sy - sAX ca sa cx sx * sAZ ca sa cx sx cy sy * sZmA ca
      sa cx sx cy sy * sa ^ 2 * sx ^ 2 * sy - sAX ca sa cx sx * sZ cx sx cy sy ^ 2 * sZmA ca sa cx
      sx cy sy * sa * sx * sy ^ 2 + sAY ca sa cy sy ^ 2 * sAZ ca sa cx sx cy sy * sZ cx sx cy sy *
      sZmA ca sa cx sx cy sy * sa * sx ^ 2 + sAY ca sa cy sy ^ 2 * sZ cx sx cy sy ^ 3 * sZmA ca sa
      cx sx cy sy * sx * sy - sAY ca sa cy sy * sAZ ca sa cx sx cy sy * sZ cx sx cy sy ^ 2 * sZmA
      ca sa cx sx cy sy * sx * sy ^ 2 + sAY ca sa cy sy * sAmY ca sa cy sy * sZ cx sx cy sy * sa ^
      3 * sy ^ 2 - sAY ca sa cy sy * sZ cx sx cy sy ^ 2 * sZmA ca sa cx sx cy sy * sa ^ 3 * sy -
      sAZ ca sa cx sx cy sy * sAmY ca sa cy sy * sa ^ 3 * sx ^ 2 * sy - sAmY ca sa cy sy * sZ cx sx
      cy sy ^ 2 * sa ^ 2 * sx * sy ^ 2 = 0 := by
  have key := CLa_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  linear_combination key

/-- The homogeneous form of `Gtz.TwelveG.CLb`: an identity of polynomials. -/
theorem CLb_hom (ca sa cx sx cy sy : ℝ) :
    -2 * (ca ^ 2 + sa ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2) * sAmX ca sa cx sx * sZ cx sx cy sy * sa * sx *
      sy ^ 2 + (ca ^ 2 + sa ^ 2) ^ 2 * (cy ^ 2 + sy ^ 2) * sZ cx sx cy sy ^ 2 * sa ^ 2 * sx * sy -
      (ca ^ 2 + sa ^ 2) ^ 2 * sAY ca sa cy sy ^ 2 * sZ cx sx cy sy ^ 2 * sx * sy + (ca ^ 2 + sa ^
      2) ^ 2 * sAY ca sa cy sy * sAZ ca sa cx sx cy sy * sZ cx sx cy sy * sx * sy ^ 2 - (ca ^ 2 +
      sa ^ 2) * (cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * sAY ca sa cy sy * sZ cx sx cy sy * sa ^ 3 *
      sy + (ca ^ 2 + sa ^ 2) * (cy ^ 2 + sy ^ 2) ^ 2 * sAZ ca sa cx sx cy sy * sa ^ 3 * sx ^ 2 +
      (ca ^ 2 + sa ^ 2) * (cy ^ 2 + sy ^ 2) * sAX ca sa cx sx * sAY ca sa cy sy * sZ cx sx cy sy ^
      2 * sa ^ 2 - (ca ^ 2 + sa ^ 2) * (cy ^ 2 + sy ^ 2) * sAY ca sa cy sy ^ 2 * sAZ ca sa cx sx cy
      sy * sa * sx ^ 2 - (ca ^ 2 + sa ^ 2) * (cy ^ 2 + sy ^ 2) * sAZY ca sa cx sx cy sy * sAmX ca
      sa cx sx * sa ^ 2 * sx * sy + 2 * (cy ^ 2 + sy ^ 2) ^ 2 * ca * sAZ ca sa cx sx cy sy * sAmX
      ca sa cx sx * sa ^ 3 * sx - (cy ^ 2 + sy ^ 2) ^ 2 * s2AmX ca sa cx sx * sAZ ca sa cx sx cy sy
      * sa ^ 3 * sx = 0 := by
  simp only [cZ, sZ, sAX, sAmX, sAY, cAZ, sAZ, c2A, s2A, s2AmX, sAZY]
  ring

/-- THE IDENTITY (IW) OF CF19, step 11 (b): it gives the weight `s₁` on the line. -/
theorem CLb (ca sa cx sx cy sy : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy
      ^ 2 + sy ^ 2 = 1) :
    2 * ca * sAZ ca sa cx sx cy sy * sAmX ca sa cx sx * sa ^ 3 * sx - s2AmX ca sa cx sx * sAZ ca sa
      cx sx cy sy * sa ^ 3 * sx + sAX ca sa cx sx * sAY ca sa cy sy * sZ cx sx cy sy ^ 2 * sa ^ 2 -
      sAY ca sa cy sy ^ 2 * sAZ ca sa cx sx cy sy * sa * sx ^ 2 - sAY ca sa cy sy ^ 2 * sZ cx sx cy
      sy ^ 2 * sx * sy + sAY ca sa cy sy * sAZ ca sa cx sx cy sy * sZ cx sx cy sy * sx * sy ^ 2 -
      sAY ca sa cy sy * sZ cx sx cy sy * sa ^ 3 * sy + sAZ ca sa cx sx cy sy * sa ^ 3 * sx ^ 2 -
      sAZY ca sa cx sx cy sy * sAmX ca sa cx sx * sa ^ 2 * sx * sy - 2 * sAmX ca sa cx sx * sZ cx
      sx cy sy * sa * sx * sy ^ 2 + sZ cx sx cy sy ^ 2 * sa ^ 2 * sx * sy = 0 := by
  have key := CLb_hom ca sa cx sx cy sy
  rw [ha, hx, hy] at key
  linear_combination key

/-! ## The chart of six vectors -/

/-- **The chart of the type (3,-) (CF16, step 11, in the form of VR4, section 2.3).**  The vectors
`b₁, …, b₆` are the scaled atoms, with the weights `q_c` in the Parseval identity and the square
norms `1 + E_c`.  The weight of the atom `c` in the Parseval identity of the atoms is `s_c = q_c
E_c`.  The dot product of each pair is the cosine of a form of the angles `a`, `x`, `y`. -/
structure IsChart (b1 b2 b3 b4 b5 b6 : Fin 3 → ℝ)
    (q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx sx cy sy : ℝ) : Prop where
  /-- The Parseval identity of the six scaled atoms. -/
  pars : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q3 • atomMatrix b3 + q4 • atomMatrix b4 + q5 •
    atomMatrix b5 + q6 • atomMatrix b6 = 1
  /-- The pair of the angle `a` is a unit pair. -/
  ha : ca ^ 2 + sa ^ 2 = 1
  /-- The pair of the angle `x` is a unit pair. -/
  hx : cx ^ 2 + sx ^ 2 = 1
  /-- The pair of the angle `y` is a unit pair. -/
  hy : cy ^ 2 + sy ^ 2 = 1
  /-- The square norm of the scaled atom `1`. -/
  d1 : b1 ⬝ᵥ b1 = 1 + E1
  /-- The square norm of the scaled atom `2`. -/
  d2 : b2 ⬝ᵥ b2 = 1 + E2
  /-- The square norm of the scaled atom `3`. -/
  d3 : b3 ⬝ᵥ b3 = 1 + E3
  /-- The square norm of the scaled atom `4`. -/
  d4 : b4 ⬝ᵥ b4 = 1 + E4
  /-- The square norm of the scaled atom `5`. -/
  d5 : b5 ⬝ᵥ b5 = 1 + E5
  /-- The square norm of the scaled atom `6`. -/
  d6 : b6 ⬝ᵥ b6 = 1 + E6
  /-- The cosine of the pair `12`. -/
  g12 : b1 ⬝ᵥ b2 = cA2XY ca sa cx sx cy sy
  /-- The cosine of the pair `13`. -/
  g13 : b1 ⬝ᵥ b3 = c2A ca sa
  /-- The cosine of the pair `14`. -/
  g14 : b1 ⬝ᵥ b4 = ca
  /-- The cosine of the pair `15`. -/
  g15 : b1 ⬝ᵥ b5 = cx
  /-- The cosine of the pair `16`. -/
  g16 : b1 ⬝ᵥ b6 = cy
  /-- The cosine of the pair `23`. -/
  g23 : b2 ⬝ᵥ b3 = cAY ca sa cy sy
  /-- The cosine of the pair `24`. -/
  g24 : b2 ⬝ᵥ b4 = cy
  /-- The cosine of the pair `25`. -/
  g25 : b2 ⬝ᵥ b5 = cAZ ca sa cx sx cy sy
  /-- The cosine of the pair `26`. -/
  g26 : b2 ⬝ᵥ b6 = ca
  /-- The cosine of the pair `34`. -/
  g34 : b3 ⬝ᵥ b4 = ca
  /-- The cosine of the pair `35`. -/
  g35 : b3 ⬝ᵥ b5 = cx
  /-- The cosine of the pair `36`. -/
  g36 : b3 ⬝ᵥ b6 = c2AY ca sa cy sy
  /-- The cosine of the pair `45`. -/
  g45 : b4 ⬝ᵥ b5 = cAmX ca sa cx sx
  /-- The cosine of the pair `46`. -/
  g46 : b4 ⬝ᵥ b6 = cAmY ca sa cy sy
  /-- The cosine of the pair `56`. -/
  g56 : b5 ⬝ᵥ b6 = cZ cx sx cy sy

variable {b1 b2 b3 b4 b5 b6 : Fin 3 → ℝ}
  {q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx sx cy sy : ℝ}

/-- The pair identity `12 | 35 | 46` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I1 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx
      sx cy sy) :
    (s2AmX ca sa cx sx * sAY ca sa cy sy) * (q1 * E1 + q2 * E2 - 1) + (2 * sAY ca sa cy sy ^ 2 * sZ
      cx sx cy sy * sa) * q2 = 0 := by
  have hp : q3 • atomMatrix b3 + q5 • atomMatrix b5 + q4 • atomMatrix b4 + q6 • atomMatrix b6 + q1
      • atomMatrix b1 + q2 • atomMatrix b2 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [dotProduct_comm b3 b1, dotProduct_comm b5 b4, dotProduct_comm b5 b1, dotProduct_comm b3 b2,
      dotProduct_comm b5 b2, h.g34, h.g36, h.g13, h.g45, h.g56, h.g15, h.g14, h.g16, h.g23, h.g25,
      h.g24, h.g26, h.d1, h.d2] at e
  have hD := I1_D ca sa cx sx cy sy h.ha
  have hm1 := I1_mu1 ca sa cx sx cy sy h.ha
  have hm2 := I1_mu2 ca sa cx sx cy sy h.ha h.hx h.hy
  simp only [det3] at e hm1 hm2
  linear_combination e - (q1 * E1 + q2 * E2 - 1) * hD - q1 * hm1 - q2 * hm2

/-- The pair identity `12 | 36 | 45` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I2 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx
      sx cy sy) :
    (-sAX ca sa cx sx * sy) * (q1 * E1 + q2 * E2 - 1) + (-2 * sAX ca sa cx sx * sa ^ 2 * sy) * q1 =
      0 := by
  have hp : q3 • atomMatrix b3 + q6 • atomMatrix b6 + q4 • atomMatrix b4 + q5 • atomMatrix b5 + q1
      • atomMatrix b1 + q2 • atomMatrix b2 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [dotProduct_comm b3 b1, dotProduct_comm b6 b4, dotProduct_comm b6 b5, dotProduct_comm b6 b1,
      dotProduct_comm b3 b2, dotProduct_comm b6 b2, h.g34, h.g35, h.g13, h.g46, h.g56, h.g16,
      h.g14, h.g15, h.g23, h.g26, h.g24, h.g25, h.d1, h.d2] at e
  have hD := I2_D ca sa cx sx cy sy h.ha
  have hm1 := I2_mu1 ca sa cx sx cy sy h.ha
  have hm2 := I2_mu2 ca sa cx sx cy sy h.ha h.hx h.hy
  simp only [det3] at e hm1 hm2
  linear_combination e - (q1 * E1 + q2 * E2 - 1) * hD - q1 * hm1 - q2 * hm2

/-- The pair identity `13 | 25 | 46` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I3 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx
      sx cy sy) :
    (-sAY ca sa cy sy * sZmA ca sa cx sx cy sy) * (q1 * E1 + q3 * E3 - 1) + (-2 * sAX ca sa cx sx *
      sAY ca sa cy sy * sZ cx sx cy sy * sx) * q1 + (2 * sAY ca sa cy sy ^ 2 * sAmX ca sa cx sx *
      sa) * q3 = 0 := by
  have hp : q2 • atomMatrix b2 + q5 • atomMatrix b5 + q4 • atomMatrix b4 + q6 • atomMatrix b6 + q1
      • atomMatrix b1 + q3 • atomMatrix b3 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [dotProduct_comm b2 b1, dotProduct_comm b5 b4, dotProduct_comm b5 b1, dotProduct_comm b5 b3,
      h.g24, h.g26, h.g12, h.g45, h.g56, h.g15, h.g14, h.g16, h.g23, h.g35, h.g34, h.g36, h.d1,
      h.d3] at e
  have hD := I3_D ca sa cx sx cy sy h.ha h.hx h.hy
  have hm1 := I3_mu1 ca sa cx sx cy sy h.ha h.hx h.hy
  have hm3 := I3_mu3 ca sa cx sx cy sy h.ha h.hx h.hy
  simp only [det3] at e hm1 hm3
  linear_combination e - (q1 * E1 + q3 * E3 - 1) * hD - q1 * hm1 - q3 * hm3

/-- The pair identity `13 | 26 | 45` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I4 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx
      sx cy sy) :
    (sAX ca sa cx sx * sa) * (q1 * E1 + q3 * E3 - 1) + (-2 * sAX ca sa cx sx * sAZ ca sa cx sx cy
      sy * sx * sy) * q1 + (2 * sAX ca sa cx sx * sAY ca sa cy sy ^ 2 * sa) * q3 = 0 := by
  have hp : q2 • atomMatrix b2 + q6 • atomMatrix b6 + q4 • atomMatrix b4 + q5 • atomMatrix b5 + q1
      • atomMatrix b1 + q3 • atomMatrix b3 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [dotProduct_comm b2 b1, dotProduct_comm b6 b4, dotProduct_comm b6 b5, dotProduct_comm b6 b1,
      dotProduct_comm b6 b3, h.g24, h.g25, h.g12, h.g46, h.g56, h.g16, h.g14, h.g15, h.g23, h.g36,
      h.g34, h.g35, h.d1, h.d3] at e
  have hD := I4_D ca sa cx sx cy sy h.ha h.hx h.hy
  have hm1 := I4_mu1 ca sa cx sx cy sy h.ha h.hx
  have hm3 := I4_mu3 ca sa cx sx cy sy h.ha h.hx
  simp only [det3] at e hm1 hm3
  linear_combination e - (q1 * E1 + q3 * E3 - 1) * hD - q1 * hm1 - q3 * hm3

/-- The pair identity `23 | 16 | 45` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I7 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx
      sx cy sy) :
    (-sAX ca sa cx sx * sy) * (q2 * E2 + q3 * E3 - 1) + (2 * sAX ca sa cx sx * sAZ ca sa cx sx cy
      sy * sa * sx) * q2 + (-2 * sAX ca sa cx sx * sa ^ 2 * sy) * q3 = 0 := by
  have hp : q1 • atomMatrix b1 + q6 • atomMatrix b6 + q4 • atomMatrix b4 + q5 • atomMatrix b5 + q2
      • atomMatrix b2 + q3 • atomMatrix b3 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [dotProduct_comm b6 b4, dotProduct_comm b6 b5, dotProduct_comm b6 b2, dotProduct_comm b6 b3,
      h.g14, h.g15, h.g12, h.g46, h.g56, h.g26, h.g24, h.g25, h.g13, h.g36, h.g34, h.g35, h.d2,
      h.d3] at e
  have hD := I7_D ca sa cx sx cy sy
  have hm2 := I7_mu2 ca sa cx sx cy sy h.ha h.hx h.hy
  have hm3 := I7_mu3 ca sa cx sx cy sy h.ha
  simp only [det3] at e hm2 hm3
  linear_combination e - (q2 * E2 + q3 * E3 - 1) * hD - q2 * hm2 - q3 * hm3

/-- The pair identity `36 | 12 | 45` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I13 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa
      cx sx cy sy) :
    (-sAX ca sa cx sx * sAY ca sa cy sy) * (q3 * E3 + q6 * E6 - 1) + (-2 * sAX ca sa cx sx * sAY ca
      sa cy sy * sa ^ 2) * q3 = 0 := by
  have hp : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q4 • atomMatrix b4 + q5 • atomMatrix b5 + q3
      • atomMatrix b3 + q6 • atomMatrix b6 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [dotProduct_comm b6 b4, dotProduct_comm b6 b5, h.g14, h.g15, h.g13, h.g24, h.g25, h.g23,
      h.g34, h.g35, h.g16, h.g26, h.g46, h.g56, h.d3, h.d6] at e
  have hD := I13_D ca sa cx sx cy sy h.ha h.hx
  have hm3 := I13_mu3 ca sa cx sx cy sy h.ha h.hx
  have hm6 := I13_mu6 ca sa cx sx cy sy h.ha h.hx h.hy
  simp only [det3] at e hm3 hm6
  linear_combination e - (q3 * E3 + q6 * E6 - 1) * hD - q3 * hm3 - q6 * hm6

/-- The pair identity `35 | 12 | 46` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I12 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa
      cx sx cy sy) :
    (-sAY ca sa cy sy * sAmY ca sa cy sy) * (q3 * E3 + q5 * E5 - 1) + (-2 * sAY ca sa cy sy * sZ cx
      sx cy sy * sa * sx) * q5 = 0 := by
  have hp : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q4 • atomMatrix b4 + q6 • atomMatrix b6 + q3
      • atomMatrix b3 + q5 • atomMatrix b5 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [dotProduct_comm b5 b4, h.g14, h.g16, h.g13, h.g24, h.g26, h.g23, h.g34, h.g36, h.g15, h.g25,
      h.g45, h.g56, h.d3, h.d5] at e
  have hD := I12_D ca sa cx sx cy sy h.ha h.hx h.hy
  have hm3 := I12_mu3 ca sa cx sx cy sy h.ha h.hx h.hy
  have hm5 := I12_mu5 ca sa cx sx cy sy h.ha h.hx h.hy
  simp only [det3] at e hm3 hm5
  linear_combination e - (q3 * E3 + q5 * E5 - 1) * hD - q3 * hm3 - q5 * hm5

/-- The pair identity `15 | 23 | 46` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I5 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx
      sx cy sy) :
    (-sAY ca sa cy sy ^ 2) * (q1 * E1 + q5 * E5 - 1) + (-4 * ca * sAX ca sa cx sx * sAY ca sa cy sy
      * sZ cx sx cy sy * sa) * q1 + (-2 * sAY ca sa cy sy ^ 2 * sa ^ 2) * q5 = 0 := by
  have hp : q2 • atomMatrix b2 + q3 • atomMatrix b3 + q4 • atomMatrix b4 + q6 • atomMatrix b6 + q1
      • atomMatrix b1 + q5 • atomMatrix b5 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [dotProduct_comm b2 b1, dotProduct_comm b3 b1, dotProduct_comm b5 b4, h.g24, h.g26, h.g12,
      h.g34, h.g36, h.g13, h.g14, h.g16, h.g25, h.g35, h.g45, h.g56, h.d1, h.d5] at e
  have hD := I5_D ca sa cx sx cy sy h.ha h.hx h.hy
  have hm1 := I5_mu1 ca sa cx sx cy sy h.ha h.hx h.hy
  have hm5 := I5_mu5 ca sa cx sx cy sy h.ha h.hx h.hy
  simp only [det3] at e hm1 hm5
  linear_combination e - (q1 * E1 + q5 * E5 - 1) * hD - q1 * hm1 - q5 * hm5

/-- The pair identity `24 | 16 | 35` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I8 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx
      sx cy sy) :
    (s2AmX ca sa cx sx * sy) * (q2 * E2 + q4 * E4 - 1) + (2 * s2AZ ca sa cx sx cy sy * sAZ ca sa cx
      sx cy sy * sZ cx sx cy sy * sa) * q2 + (2 * s2AmX ca sa cx sx * sa ^ 2 * sy) * q4 = 0 := by
  have hp : q1 • atomMatrix b1 + q6 • atomMatrix b6 + q3 • atomMatrix b3 + q5 • atomMatrix b5 + q2
      • atomMatrix b2 + q4 • atomMatrix b4 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [dotProduct_comm b6 b3, dotProduct_comm b6 b5, dotProduct_comm b6 b2, dotProduct_comm b6 b4,
      dotProduct_comm b4 b3, h.g13, h.g15, h.g12, h.g36, h.g56, h.g26, h.g23, h.g25, h.g14, h.g46,
      h.g34, h.g45, h.d2, h.d4] at e
  have hD := I8_D ca sa cx sx cy sy
  have hm2 := I8_mu2 ca sa cx sx cy sy h.ha h.hx h.hy
  have hm4 := I8_mu4 ca sa cx sx cy sy h.ha
  simp only [det3] at e hm2 hm4
  linear_combination e - (q2 * E2 + q4 * E4 - 1) * hD - q2 * hm2 - q4 * hm4

/-- The pair identity `34 | 12 | 56` of the chart in the product form (VR4, section 2.3). -/
theorem IsChart.pair_I11 (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa
      cx sx cy sy) :
    (sAY ca sa cy sy * sZ cx sx cy sy) * (q3 * E3 + q4 * E4 - 1) + (2 * s2AY ca sa cy sy * sAX ca
      sa cx sx * sAY ca sa cy sy * sa) * q3 + (2 * sAY ca sa cy sy * sAmY ca sa cy sy * sa * sx) *
      q4 = 0 := by
  have hp : q1 • atomMatrix b1 + q2 • atomMatrix b2 + q5 • atomMatrix b5 + q6 • atomMatrix b6 + q3
      • atomMatrix b3 + q4 • atomMatrix b4 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_identity hp
  rw [h.g15, h.g16, h.g13, h.g25, h.g26, h.g23, h.g35, h.g36, h.g14, h.g24, h.g45, h.g46, h.d3,
      h.d4] at e
  have hD := I11_D ca sa cx sx cy sy h.hx h.hy
  have hm3 := I11_mu3 ca sa cx sx cy sy h.ha h.hx h.hy
  have hm4 := I11_mu4 ca sa cx sx cy sy h.ha h.hx h.hy
  simp only [det3] at e hm3 hm4
  linear_combination e - (q3 * E3 + q4 * E4 - 1) * hD - q3 * hm3 - q4 * hm4

/-- **THE SCALE RELATION (Lemma N of CF19, section 2.2, for the pair identity `12 | 35 | 46`).** 
An instance of `Gtz.AngleModel.pair_normalization`: the determinant of the label `1` is `E₁ D`, and
the two cross determinants are products of sines.  With `s₁ = q₁ E₁` this is `D² s₁ (1 - s₁) = q₁
q₂ Δ₁₂ Δ₂₁`. -/
theorem IsChart.scale (h : IsChart b1 b2 b3 b4 b5 b6 q1 q2 q3 q4 q5 q6 E1 E2 E3 E4 E5 E6 ca sa cx
      sx cy sy) :
    (s2AmX ca sa cx sx * sAY ca sa cy sy) ^ 2 * (q1 * E1) * (1 - q1 * E1) = q1 * q2 * ((-2 * sAY ca
      sa cy sy * sAmX ca sa cx sx * sZ cx sx cy sy * sx) * (-2 * s2AmX ca sa cx sx * sAX ca sa cx
      sx * sAY ca sa cy sy * sZ cx sx cy sy)) := by
  have hp : q3 • atomMatrix b3 + q5 • atomMatrix b5 + q4 • atomMatrix b4 + q6 • atomMatrix b6 + q1
      • atomMatrix b1 + q2 • atomMatrix b2 = 1 := by
    rw [← h.pars]
    abel
  have e := pair_normalization hp
  rw [dotProduct_comm b3 b1, dotProduct_comm b5 b4, dotProduct_comm b5 b1, dotProduct_comm b3 b2,
      dotProduct_comm b5 b2, dotProduct_comm b2 b1, h.g34, h.g36, h.g13, h.g45, h.g56, h.g15,
      h.g14, h.g16, h.d1, h.g23, h.g25, h.g12, h.g24, h.g26] at e
  rw [X12 ca sa cx sx cy sy h.ha h.hx, X21 ca sa cx sx cy sy h.ha h.hx h.hy] at e
  have hD := I1_D ca sa cx sx cy sy h.ha
  have hm1 := I1_mu1 ca sa cx sx cy sy h.ha
  have c1 : det3 ca (c2AY ca sa cy sy) (c2A ca sa) (cAmX ca sa cx sx) (cZ cx sx cy sy) cx ca cy (1
      + E1) = E1 * (s2AmX ca sa cx sx * sAY ca sa cy sy) := by
    simp only [det3] at hm1 ⊢
    linear_combination E1 * hD + hm1
  rw [c1, hD] at e
  linear_combination e

end TwelveG

end Gtz
