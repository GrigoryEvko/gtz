/-
# The class 79486: Theorem P and the two new regions of Theorem F11 (agent LA19)

## What this module does

The class with the mask 79486 is the family of the eleven triples
`123 124 135 136 145 146 156 234 236 246 345` (the class 12.F minus the triple `256`).  Agent
CF22 (report `cf22_report.txt`, section 3) proves Theorem F11 for it.  This module has the parts
of that proof that are new in CF22, in the frame of the type C of `Gtz.Wave.TypeCBase`:

1. **Theorem P** (`Gtz.ElevenF.polyP_pos`, `Gtz.ElevenF.gap_identity`, `Gtz.ElevenF.gap_pos`):
   on the stratum of the three tight matching triples `Ta`, `Tb`, `Td`, where the triples `Tc`
   and `Te` are not above, the gap `16 N₀ - F₀²` of the generator of the type C is positive.
2. **The region (a)** (`Gtz.ElevenF.lt_four_of_region_a`, step F11.7): the weight sum of a line of
   the type C is above one.
3. **The region (+-)** (`Gtz.ElevenF.gB_neg`, `Gtz.ElevenF.false_of_region_pm`, step F11.6): the
   number `a₂` of the generator is negative and `a₁` is positive, against two positive numbers
   `θ` of the pivot atoms.

The module does NOT have Theorem F11 on six vectors and it does NOT have a crux form.  The steps
F11.0 to F11.5 (the pivot form, the gauge, the regions (c) and (++) of CF15) are not in a Lean
file.

## The identity (P1)

The report gives (P1) as a machine identity for the generator of Lemma G.  Here it is the
identity `Gtz.ElevenF.gap_identity` for the generator of `Gtz.Wave.TypeCBase` (the form at the
place `h₂` with the diagonal equation), with the variables `ρ` and `τ = (p q - 1) t`.  The script
`la19_f11_check1.py` checked it exactly before the Lean text.  The definitions of this module
come from the script `la19_f11_gen.py`.

## Field status

Each statement is a polynomial identity or an inequality of real numbers.
-/
import Mathlib
import Gtz.Wave.TypeCBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

namespace ElevenF

/-! ## The polynomials of Theorem P -/

/-- The polynomial `Π_00` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi00 (p q : ℝ) : ℝ :=
  2 * p ^ 3 * q ^ 2 + 2 * p ^ 3 * q + 2 * p ^ 2 * q ^ 3 + 8 * p ^ 2 * q ^ 2 + 6 * p ^ 2 * q + p ^
    2 + 2 * p * q ^ 3 + 6 * p * q ^ 2 + 2 * p * q + q ^ 2

/-- The polynomial `Π_01` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi01 (p q : ℝ) : ℝ :=
  p ^ 3 * q ^ 2 + p ^ 3 * q + 2 * p ^ 2 * q ^ 2 + 3 * p ^ 2 * q + 2 * p ^ 2 + 2 * p * q ^ 2 + 3 *
    p * q + p + q

/-- The polynomial `Π_02` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi02 (p q : ℝ) : ℝ :=
  2 * p ^ 2 * q + 3 * p ^ 2 + 2 * p * q + 1

/-- The polynomial `Π_10` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi10 (p q : ℝ) : ℝ :=
  p ^ 4 * q ^ 4 + p ^ 4 * q ^ 3 - p ^ 3 * q ^ 4 - 2 * p ^ 3 * q ^ 3 + 2 * p ^ 3 * q ^ 2 + 2 * p ^
    3 * q + 7 * p ^ 2 * q ^ 3 + 20 * p ^ 2 * q ^ 2 + 12 * p ^ 2 * q + 2 * p ^ 2 + 3 * p * q ^ 4 +
    10 * p * q ^ 3 + 14 * p * q ^ 2 + 4 * p * q + q ^ 4 + 2 * q ^ 3 + 2 * q ^ 2

/-- The polynomial `Π_11` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi11 (p q : ℝ) : ℝ :=
  6 * p ^ 4 * q ^ 4 + 10 * p ^ 4 * q ^ 3 + 3 * p ^ 4 * q ^ 2 + 5 * p ^ 3 * q ^ 4 + 4 * p ^ 3 * q
    ^ 3 + 5 * p ^ 3 * q ^ 2 + 4 * p ^ 3 * q + 6 * p ^ 2 * q ^ 4 + 4 * p ^ 2 * q ^ 3 + 12 * p ^ 2
    * q ^ 2 + 7 * p ^ 2 * q + p ^ 2 + 2 * p * q ^ 4 + p * q ^ 3 + 7 * p * q ^ 2 + 2 * p * q + q ^
    2

/-- The polynomial `Π_12` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi12 (p q : ℝ) : ℝ :=
  2 * p ^ 3 * q ^ 3 + 9 * p ^ 3 * q ^ 2 + 4 * p ^ 3 * q + 3 * p ^ 2 * q ^ 3 + p ^ 2 * q ^ 2 - 3 *
    p ^ 2 * q + p * q ^ 3 - p * q ^ 2 + 2 * p * q + p + q

/-- The polynomial `Π_20` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi20 (p q : ℝ) : ℝ :=
  14 * p ^ 4 * q ^ 5 + 31 * p ^ 4 * q ^ 4 + 20 * p ^ 4 * q ^ 3 + 4 * p ^ 4 * q ^ 2 + 12 * p ^ 3 *
    q ^ 5 + 14 * p ^ 3 * q ^ 4 - 8 * p ^ 3 * q ^ 3 - 6 * p ^ 3 * q ^ 2 - 6 * p ^ 2 * q ^ 5 - 6 *
    p ^ 2 * q ^ 4 + 30 * p ^ 2 * q ^ 3 + 66 * p ^ 2 * q ^ 2 + 36 * p ^ 2 * q + 6 * p ^ 2 - 4 * p
    * q ^ 5 + 10 * p * q ^ 4 + 44 * p * q ^ 3 + 46 * p * q ^ 2 + 12 * p * q + 5 * q ^ 4 + 10 * q
    ^ 3 + 6 * q ^ 2

/-- The polynomial `Π_21` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi21 (p q : ℝ) : ℝ :=
  20 * p ^ 4 * q ^ 5 + 54 * p ^ 4 * q ^ 4 + 40 * p ^ 4 * q ^ 3 + 9 * p ^ 4 * q ^ 2 + 12 * p ^ 3 *
    q ^ 5 + 20 * p ^ 3 * q ^ 4 - 16 * p ^ 3 * q ^ 3 - 16 * p ^ 3 * q ^ 2 - 2 * p ^ 3 * q + p ^ 2
    * q ^ 5 - 6 * p ^ 2 * q ^ 4 - 15 * p ^ 2 * q ^ 3 + 17 * p ^ 2 * q ^ 2 + 16 * p ^ 2 * q + 3 *
    p ^ 2 - 2 * p * q ^ 4 + 4 * p * q ^ 3 + 18 * p * q ^ 2 + 6 * p * q + 2 * q ^ 3 + 3 * q ^ 2

/-- The polynomial `Π_22` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi22 (p q : ℝ) : ℝ :=
  48 * p ^ 4 * q ^ 4 + 54 * p ^ 4 * q ^ 3 + 15 * p ^ 4 * q ^ 2 + 32 * p ^ 3 * q ^ 4 - 16 * p ^ 3
    * q ^ 3 - 30 * p ^ 3 * q ^ 2 - 6 * p ^ 3 * q + 4 * p ^ 2 * q ^ 4 - 26 * p ^ 2 * q ^ 3 - 3 * p
    ^ 2 * q ^ 2 + 6 * p ^ 2 * q + p ^ 2 - 4 * p * q ^ 3 + 6 * p * q ^ 2 + 2 * p * q + q ^ 2

/-- The polynomial `Π_30` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi30 (p q : ℝ) : ℝ :=
  7 * p ^ 3 * q ^ 3 + 4 * p ^ 3 * q ^ 2 + 10 * p ^ 2 * q ^ 3 - 2 * p ^ 2 * q + 3 * p * q ^ 3 - 2
    * p * q ^ 2 + 4 * p * q + 2 * p + 2 * q

/-- The polynomial `Π_31` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi31 (p q : ℝ) : ℝ :=
  16 * p ^ 3 * q ^ 4 + 32 * p ^ 3 * q ^ 3 + 13 * p ^ 3 * q ^ 2 + 10 * p ^ 2 * q ^ 4 + 10 * p ^ 2
    * q ^ 3 - 16 * p ^ 2 * q ^ 2 - 8 * p ^ 2 * q + p * q ^ 4 - 4 * p * q ^ 3 - 9 * p * q ^ 2 + 6
    * p * q + 3 * p - q ^ 3 + 3 * q

/-- The polynomial `Π_32` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi32 (p q : ℝ) : ℝ :=
  16 * p ^ 3 * q ^ 3 + 9 * p ^ 3 * q ^ 2 + 10 * p ^ 2 * q ^ 3 - 10 * p ^ 2 * q ^ 2 - 6 * p ^ 2 *
    q + p * q ^ 3 - 8 * p * q ^ 2 + p * q + p - q ^ 2 + q

/-- The polynomial `Π_40` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi40 (p q : ℝ) : ℝ :=
  4 * p ^ 2 * q ^ 2 + 6 * p * q ^ 2 - 2 * p * q + 2 * q ^ 2 - q + 1

/-- The polynomial `Π_41` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi41 (p q : ℝ) : ℝ :=
  4 * p ^ 2 * q ^ 3 + 6 * p ^ 2 * q ^ 2 + 2 * p * q ^ 3 + 2 * p * q ^ 2 - 4 * p * q - q + 1

/-- The polynomial `Π_42` of Theorem P (CF22, section 3.1, the statement (P1)). -/
def Pi42 (p q : ℝ) : ℝ :=
  (2 * p * q - 1) * (4 * p * q + 2 * q - 1)

/-! ## The signs (P2) -/

/-- The polynomial `Π_00` is positive: it has no negative term. -/
theorem Pi00_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < Pi00 p q := by
  unfold Pi00
  positivity

/-- The polynomial `Π_01` is positive: it has no negative term. -/
theorem Pi01_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < Pi01 p q := by
  unfold Pi01
  positivity

/-- The polynomial `Π_02` is positive: it has no negative term. -/
theorem Pi02_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < Pi02 p q := by
  unfold Pi02
  positivity

/-- The polynomial `Π_11` is positive: it has no negative term. -/
theorem Pi11_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < Pi11 p q := by
  unfold Pi11
  positivity

/-- The polynomial `Π_10` is positive (CF22 (P2), the rule D). -/
theorem Pi10_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < Pi10 p q := by
  have key : Pi10 p q = 2 * p ^ 3 * q ^ 2 + 2 * p ^ 3 * q + 20 * p ^ 2 * q ^ 2 + 12 * p ^ 2 * q +
      2 * p ^ 2 + 10 * p * q ^ 3 + 14 * p * q ^ 2 + 4 * p * q + q ^ 4 + 2 * q ^ 3 + 2 * q ^ 2 + p
      * q ^ 4 * ((p + 1) * (p - 1) ^ 2 + p + 2) + p ^ 2 * q ^ 3 * ((p - 1) ^ 2 + 6) := by
    unfold Pi10
    ring
  rw [key]
  positivity

/-- The polynomial `Π_12` is positive (CF22 (P2), the rule D). -/
theorem Pi12_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) : 0 < Pi12 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi12 p q = 2 * p ^ 3 * q ^ 3 + 6 * p ^ 3 * q ^ 2 + 4 * p ^ 3 * q + 2 * p ^ 2 * q ^ 3
      + p ^ 2 * q ^ 2 + p * q ^ 3 + 2 * p * q + p + q + 3 * (p ^ 2 * q) * w + 1 * (p * q ^ 2) * w
      := by
    rw [ew]
    unfold Pi12
    ring
  rw [key]
  positivity

/-- The polynomial `Π_21` is positive (CF22 (P2), the rule D). -/
theorem Pi21_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) : 0 < Pi21 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi21 p q = 20 * p ^ 4 * q ^ 5 + 38 * p ^ 4 * q ^ 4 + 24 * p ^ 4 * q ^ 3 + 7 * p ^ 4
      * q ^ 2 + 6 * p ^ 3 * q ^ 5 + 5 * p ^ 3 * q ^ 4 + 17 * p ^ 2 * q ^ 2 + 16 * p ^ 2 * q + 3 *
      p ^ 2 + 4 * p * q ^ 3 + 18 * p * q ^ 2 + 6 * p * q + 3 * q ^ 2 + 16 * (p ^ 3 * q ^ 3) * w +
      16 * (p ^ 3 * q ^ 2) * w + 2 * (p ^ 3 * q) * w + 6 * (p ^ 2 * q ^ 4) * w + 15 * (p ^ 2 * q
      ^ 3) * w + q ^ 3 * (w ^ 2 + 1) := by
    rw [ew]
    unfold Pi21
    ring
  rw [key]
  positivity

/-- The polynomial `Π_22` is positive (CF22 (P2), the rule D). -/
theorem Pi22_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) : 0 < Pi22 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi22 p q = 29 * p ^ 4 * q ^ 4 + 24 * p ^ 4 * q ^ 3 + 9 * p ^ 4 * q ^ 2 + 6 * p ^ 3 *
      q ^ 4 + 6 * p ^ 2 * q + p ^ 2 + 6 * p * q ^ 2 + 2 * p * q + q ^ 2 + 16 * (p ^ 3 * q ^ 3) *
      w + 30 * (p ^ 3 * q ^ 2) * w + 6 * (p ^ 3 * q) * w + 26 * (p ^ 2 * q ^ 3) * w + 4 * (p * q
      ^ 3) * w + 3 * (p ^ 2 * q ^ 2) * (w * (w + 2)) := by
    rw [ew]
    unfold Pi22
    ring
  rw [key]
  positivity

/-- The polynomial `Π_30` is positive (CF22 (P2), the rule D). -/
theorem Pi30_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) : 0 < Pi30 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi30 p q = 7 * p ^ 3 * q ^ 3 + 2 * p ^ 3 * q ^ 2 + 8 * p ^ 2 * q ^ 3 + 3 * p * q ^ 3
      + 4 * p * q + 2 * p + 2 * q + 2 * (p ^ 2 * q) * w + 2 * (p * q ^ 2) * w := by
    rw [ew]
    unfold Pi30
    ring
  rw [key]
  positivity

/-- The polynomial `Π_31` is positive (CF22 (P2), the rule D). -/
theorem Pi31_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) : 0 < Pi31 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi31 p q = 16 * p ^ 3 * q ^ 4 + 16 * p ^ 3 * q ^ 3 + 5 * p ^ 3 * q ^ 2 + 6 * p ^ 2 *
      q ^ 4 + p ^ 2 * q ^ 3 + 6 * p * q + 3 * p + 3 * q + 16 * (p ^ 2 * q ^ 2) * w + 8 * (p ^ 2 *
      q) * w + 4 * (p * q ^ 3) * w + 9 * (p * q ^ 2) * w + 1 * (q ^ 3) * w := by
    rw [ew]
    unfold Pi31
    ring
  rw [key]
  positivity

/-- The polynomial `Π_32` is positive (CF22 (P2), the rule D). -/
theorem Pi32_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) : 0 < Pi32 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi32 p q = 6 * p ^ 3 * q ^ 3 + 3 * p ^ 3 * q ^ 2 + 2 * p ^ 2 * q ^ 3 + p * q + p + q
      + 10 * (p ^ 2 * q ^ 2) * w + 6 * (p ^ 2 * q) * w + 8 * (p * q ^ 2) * w + 1 * (q ^ 2) * w :=
      by
    rw [ew]
    unfold Pi32
    ring
  rw [key]
  positivity

/-- The polynomial `Π_40` is positive (CF22 (P2), the rule D). -/
theorem Pi40_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) : 0 < Pi40 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi40 p q = 2 * p ^ 2 * q ^ 2 + 6 * p * q ^ 2 + 2 * (p * q) * w + ((q - 1) ^ 2 + q ^
      2 + q) := by
    rw [ew]
    unfold Pi40
    ring
  rw [key]
  positivity

/-- The polynomial `Π_41` is positive (CF22 (P2), the rule D). -/
theorem Pi41_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) : 0 < Pi41 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi41 p q = 4 * p ^ 2 * q ^ 3 + 2 * p ^ 2 * q ^ 2 + 2 * p * q ^ 3 + p * q ^ 2 + 1 + 4
      * (p * q) * w + 1 * (q) * w := by
    rw [ew]
    unfold Pi41
    ring
  rw [key]
  positivity

/-- The polynomial `Π_42 = (2 p q - 1) (4 p q + 2 q - 1)` is positive. -/
theorem Pi42_pos {p q : ℝ} (hq : 0 < q) (hm : 1 < p * q) : 0 < Pi42 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi42 p q = (2 * w + 1) * (4 * w + 2 * q + 3) := by
    rw [ew]
    unfold Pi42
    ring
  rw [key]
  positivity

/-! ## The sign (P3) -/

/-- **The lower bound (a) of CF22 (P3).**  After three steps of the rule D the polynomial `Π_20`
has only the two negative terms `-6 p² q⁵` and `-4 p q⁵`. -/
theorem Pi20_lower {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) :
    -((6 * p ^ 2 + 4 * p) * q ^ 5) ≤ Pi20 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi20 p q + (6 * p ^ 2 + 4 * p) * q ^ 5 = 23 * p ^ 4 * q ^ 4 + 14 * p ^ 4 * q ^ 3 + 4
      * p ^ 4 * q ^ 2 + 14 * p ^ 3 * q ^ 4 + 30 * p ^ 2 * q ^ 3 + 66 * p ^ 2 * q ^ 2 + 36 * p ^ 2
      * q + 6 * p ^ 2 + 10 * p * q ^ 4 + 44 * p * q ^ 3 + 46 * p * q ^ 2 + 12 * p * q + 5 * q ^ 4
      + 10 * q ^ 3 + 6 * q ^ 2 + 8 * (p ^ 3 * q ^ 3) * w + 6 * (p ^ 3 * q ^ 2) * w + 6 * (p ^ 2 *
      q ^ 4) * w + q ^ 5 * (14 * p ^ 4 + 6 * p ^ 3) := by
    rw [ew]
    unfold Pi20
    ring
  have h : 0 ≤ Pi20 p q + (6 * p ^ 2 + 4 * p) * q ^ 5 := by
    rw [key]
    positivity
  linarith only [h]

/-- **The polynomial `Π_20` is nonnegative for `p ≥ 1` (CF22 (P3), the first case).** -/
theorem Pi20_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) (h1 : 1 ≤ p) :
    0 ≤ Pi20 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  obtain ⟨u, eu⟩ : ∃ u : ℝ, u = p - 1 := ⟨_, rfl⟩
  have hu : 0 ≤ u := by
    rw [eu]
    exact sub_nonneg.mpr h1
  have key : Pi20 p q = 23 * p ^ 4 * q ^ 4 + 14 * p ^ 4 * q ^ 3 + 4 * p ^ 4 * q ^ 2 + 14 * p ^ 3
      * q ^ 4 + 30 * p ^ 2 * q ^ 3 + 66 * p ^ 2 * q ^ 2 + 36 * p ^ 2 * q + 6 * p ^ 2 + 10 * p * q
      ^ 4 + 44 * p * q ^ 3 + 46 * p * q ^ 2 + 12 * p * q + 5 * q ^ 4 + 10 * q ^ 3 + 6 * q ^ 2 + 8
      * (p ^ 3 * q ^ 3) * w + 6 * (p ^ 3 * q ^ 2) * w + 6 * (p ^ 2 * q ^ 4) * w + q ^ 5 * (6 * p
      ^ 2 * u * (p + 1) + 8 * p ^ 4 + 4 * p * u * (p + 1) + 2 * p ^ 3) := by
    rw [ew, eu]
    unfold Pi20
    ring
  rw [key]
  positivity

/-- **A lower bound of `Π_10` for `p < 1` (CF22 (P3), the second case).** -/
theorem Pi10_lower {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : p < 1) :
    (1 + 2 * p) * q ^ 4 ≤ Pi10 p q := by
  obtain ⟨v, ev⟩ : ∃ v : ℝ, v = 1 - p := ⟨_, rfl⟩
  have hv : 0 < v := by
    rw [ev]
    exact sub_pos.mpr h1
  have key : Pi10 p q - (1 + 2 * p) * q ^ 4 = 2 * p ^ 3 * q ^ 2 + 2 * p ^ 3 * q + 20 * p ^ 2 * q
      ^ 2 + 12 * p ^ 2 * q + 2 * p ^ 2 + 10 * p * q ^ 3 + 14 * p * q ^ 2 + 4 * p * q + 2 * q ^ 3
      + 2 * q ^ 2 + p * q ^ 4 * (p ^ 3 + v * (1 + p)) + p ^ 2 * q ^ 3 * ((p - 1) ^ 2 + 6) := by
    rw [ev]
    unfold Pi10
    ring
  have h : 0 ≤ Pi10 p q - (1 + 2 * p) * q ^ 4 := by
    rw [key]
    positivity
  linarith only [h]

/-- **A lower bound of `Π_30` (CF22 (P3), the second case): two steps of the rule D.** -/
theorem Pi30_lower {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) :
    p * q ^ 3 * (3 + 8 * p) ≤ Pi30 p q := by
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = p * q - 1 := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [ew]
    exact sub_pos.mpr hm
  have key : Pi30 p q - p * q ^ 3 * (3 + 8 * p) = 7 * p ^ 3 * q ^ 3 + 2 * p ^ 3 * q ^ 2 + 4 * p *
      q + 2 * p + 2 * q + 2 * (p ^ 2 * q) * w + 2 * (p * q ^ 2) * w := by
    rw [ew]
    unfold Pi30
    ring
  have h : 0 ≤ Pi30 p q - p * q ^ 3 * (3 + 8 * p) := by
    rw [key]
    positivity
  linarith only [h]

/-- **The inequality of the means in the form of a discriminant.**  A quadratic form
`X - Y ρ + Z ρ²` with `X > 0` and `Y² ≤ 4 X Z` is nonnegative. -/
theorem quad_nonneg {X Y Z ρ : ℝ} (hX : 0 < X) (hd : Y ^ 2 ≤ 4 * X * Z) :
    0 ≤ X - Y * ρ + Z * ρ ^ 2 := by
  have e : 4 * X * (X - Y * ρ + Z * ρ ^ 2) = (2 * X - Y * ρ) ^ 2 + (4 * X * Z - Y ^ 2) * ρ ^ 2 := by
    ring
  have h : 0 ≤ 4 * X * (X - Y * ρ + Z * ρ ^ 2) := by
    rw [e]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))
  have h4 : 0 < 4 * X := by linarith only [hX]
  by_contra hcon
  have hneg := mul_neg_of_pos_of_neg h4 (not_le.mp hcon)
  linarith only [h, hneg]

/-- The polynomial `T (ρ) / ρ` of CF22 (P3): `2 be S Π_10 + Π_20 ρ + 2 be Π_30 ρ²`. -/
def TP (p q ρ : ℝ) : ℝ :=
  2 * (1 + q) * (2 * p * q + p + q) * Pi10 p q + Pi20 p q * ρ + 2 * (1 + q) * Pi30 p q * ρ ^ 2

/-- **THE SIGN (P3) (CF22, section 3.1).**  For `p, q > 0`, `p q > 1` and `ρ ≥ 0` the polynomial
`T (ρ) / ρ` is nonnegative.  For `p ≥ 1` each term is nonnegative.  For `p < 1` the two outer
terms pay the two negative terms of `Π_20`: the discriminant condition is
`(6 p² + 4 p)² q¹⁰ ≤ 16 be² S Π_10 Π_30`. -/
theorem TP_nonneg {p q ρ : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) (hρ : 0 ≤ ρ) :
    0 ≤ TP p q ρ := by
  have h10 := Pi10_pos hp hq
  have h30 := Pi30_pos hp hq hm
  rcases le_or_gt 1 p with h1 | h1
  · have h20 := Pi20_nonneg hp hq hm h1
    unfold TP
    positivity
  · have hl := Pi20_lower hp hq hm
    obtain ⟨δ1, e1⟩ : ∃ δ1 : ℝ, Pi10 p q = (1 + 2 * p) * q ^ 4 + δ1 :=
      ⟨Pi10 p q - (1 + 2 * p) * q ^ 4, by ring⟩
    have hδ1 : 0 ≤ δ1 := by linarith only [e1, Pi10_lower hp hq h1]
    obtain ⟨δ2, e2⟩ : ∃ δ2 : ℝ, Pi30 p q = p * q ^ 3 * (3 + 8 * p) + δ2 :=
      ⟨Pi30 p q - p * q ^ 3 * (3 + 8 * p), by ring⟩
    have hδ2 : 0 ≤ δ2 := by linarith only [e2, Pi30_lower hp hq hm]
    obtain ⟨v, ev⟩ : ∃ v : ℝ, v = 1 - p := ⟨_, rfl⟩
    have hv : 0 < v := by
      rw [ev]
      exact sub_pos.mpr h1
    have hdisc : ((6 * p ^ 2 + 4 * p) * q ^ 5) ^ 2
        ≤ 4 * (2 * (1 + q) * (2 * p * q + p + q) * Pi10 p q) * (2 * (1 + q) * Pi30 p q) := by
      have key : 4 * (2 * (1 + q) * (2 * p * q + p + q) * Pi10 p q) * (2 * (1 + q) * Pi30 p q)
          - ((6 * p ^ 2 + 4 * p) * q ^ 5) ^ 2
          = 16 * (q ^ 3 * ((1 + 2 * p) * q ^ 4 * δ2 + δ1 * (p * q ^ 3 * (3 + 8 * p)) + δ1 * δ2)
              + ((1 + q) ^ 2 * (2 * p * q + p) + (1 + 2 * q) * q) * ((1 + 2 * p) * q ^ 4 + δ1)
                * (p * q ^ 3 * (3 + 8 * p) + δ2))
            + q ^ 10 * (4 * p) * (12 + 52 * p + p ^ 2 * (43 + 9 * v)) := by
        rw [e1, e2, ev]
        ring
      have h : 0 ≤ 4 * (2 * (1 + q) * (2 * p * q + p + q) * Pi10 p q) * (2 * (1 + q) * Pi30 p q)
          - ((6 * p ^ 2 + 4 * p) * q ^ 5) ^ 2 := by
        rw [key]
        positivity
      linarith only [h]
    have hX : 0 < 2 * (1 + q) * (2 * p * q + p + q) * Pi10 p q := by positivity
    have hquad := quad_nonneg (ρ := ρ) hX hdisc
    have hpay : 0 ≤ (Pi20 p q + (6 * p ^ 2 + 4 * p) * q ^ 5) * ρ :=
      mul_nonneg (by linarith only [hl]) hρ
    have e : TP p q ρ = 2 * (1 + q) * (2 * p * q + p + q) * Pi10 p q
        - (6 * p ^ 2 + 4 * p) * q ^ 5 * ρ + 2 * (1 + q) * Pi30 p q * ρ ^ 2
        + (Pi20 p q + (6 * p ^ 2 + 4 * p) * q ^ 5) * ρ := by
      unfold TP
      ring
    rw [e]
    exact add_nonneg hquad hpay

/-! ## Theorem P: the sign (P4) -/

/-- The coefficient of `τ⁰` of the polynomial of (P1) (CF22, section 3.1): the sum of
`C_j0 ρʲ`. -/
def cP0 (p q ρ : ℝ) : ℝ :=
  256 * p ^ 2 * q ^ 2
    * ((1 + q) ^ 2 * (2 * p * q + p + q) ^ 2 * Pi00 p q + ρ * TP p q ρ
      + (1 + q) * Pi40 p q * ρ ^ 4)

/-- The coefficient of `τ¹` of the polynomial of (P1): the sum of `C_j1 ρʲ / (p q - 1)`. -/
def cP1 (p q ρ : ℝ) : ℝ :=
  512 * (1 + q) ^ 2 * p ^ 2 * q ^ 2 * (2 * p * q + p + q) ^ 2 * Pi01 p q
    + 512 * (1 + q) * p * q * (2 * p * q + p + q) * Pi11 p q * ρ
    + 512 * p * q * Pi21 p q * ρ ^ 2 + 512 * p * q * Pi31 p q * ρ ^ 3
    + 512 * p * q * Pi41 p q * ρ ^ 4

/-- The coefficient of `τ²` of the polynomial of (P1): the sum of `C_j2 ρʲ / (p q - 1)²`. -/
def cP2 (p q ρ : ℝ) : ℝ :=
  256 * (1 + q) ^ 2 * p ^ 2 * q ^ 2 * (2 * p * q + p + q) ^ 2 * Pi02 p q
    + 512 * (1 + q) * p * q * (2 * p * q + p + q) * Pi12 p q * ρ + 256 * Pi22 p q * ρ ^ 2
    + 512 * Pi32 p q * ρ ^ 3 + 256 * Pi42 p q * ρ ^ 4

/-- **The polynomial of (P1) (CF22, section 3.1).**  The sum of `C_jk ρʲ tᵏ` with `τ = (p q - 1) t`
in the place of `t`: each coefficient `C_j1` has the factor `p q - 1`, and each coefficient
`C_j2` has the factor `(p q - 1)²`. -/
def polyP (p q ρ τ : ℝ) : ℝ :=
  cP0 p q ρ + τ * cP1 p q ρ + τ ^ 2 * cP2 p q ρ

/-- **THEOREM P, THE SIGN (CF22 (P2), (P3), (P4)).**  For `p, q > 0` with `p q > 1` and two slacks
`ρ, τ ≥ 0` the polynomial of (P1) is positive. -/
theorem polyP_pos {p q ρ τ : ℝ} (hp : 0 < p) (hq : 0 < q) (hm : 1 < p * q) (hρ : 0 ≤ ρ)
    (hτ : 0 ≤ τ) : 0 < polyP p q ρ τ := by
  have h00 := Pi00_pos hp hq
  have h01 := Pi01_pos hp hq
  have h02 := Pi02_pos hp hq
  have h11 := Pi11_pos hp hq
  have h12 := Pi12_pos hp hq hm
  have h21 := Pi21_pos hp hq hm
  have h22 := Pi22_pos hp hq hm
  have h31 := Pi31_pos hp hq hm
  have h32 := Pi32_pos hp hq hm
  have h40 := Pi40_pos hp hq hm
  have h41 := Pi41_pos hp hq hm
  have h42 := Pi42_pos hq hm
  have hT := TP_nonneg hp hq hm hρ
  unfold polyP cP0 cP1 cP2
  positivity

/-! ## Theorem P: the identity (P1)

The four forms `μ`, `a₂`, `Ω`, `F₀` of the generator of the type C on the stratum are fractions
with numerators that are linear in `τ`.  The identity (P1) is three identities of polynomials
in `p`, `q`, `ρ`: one for each power of `τ`. -/

/-- The coefficient of `τ^0` in the numerator of the form `μ` of the generator on the stratum of Theorem P. -/
def M0 (p q ρ : ℝ) : ℝ :=
  8 * p ^ 5 * q ^ 5 + 20 * p ^ 5 * q ^ 4 + 16 * p ^ 5 * q ^ 3 + 4 * p ^ 5 * q ^ 2 + 12 * p ^ 4 *
    q ^ 5 + 16 * p ^ 4 * q ^ 4 * ρ + 28 * p ^ 4 * q ^ 4 + 28 * p ^ 4 * q ^ 3 * ρ + 28 * p ^ 4 * q
    ^ 3 + 8 * p ^ 4 * q ^ 2 * ρ + 16 * p ^ 4 * q ^ 2 + 4 * p ^ 4 * q + 4 * p ^ 3 * q ^ 5 + 24 * p
    ^ 3 * q ^ 4 * ρ + 8 * p ^ 3 * q ^ 4 + 8 * p ^ 3 * q ^ 3 * ρ ^ 2 + 40 * p ^ 3 * q ^ 3 * ρ + 24
    * p ^ 3 * q ^ 3 + 8 * p ^ 3 * q ^ 2 * ρ ^ 2 + 8 * p ^ 3 * q ^ 2 * ρ + 28 * p ^ 3 * q ^ 2 + 4
    * p ^ 3 * q * ρ + 8 * p ^ 3 * q + 8 * p ^ 2 * q ^ 4 * ρ + 12 * p ^ 2 * q ^ 3 * ρ ^ 2 + 12 * p
    ^ 2 * q ^ 3 * ρ + 16 * p ^ 2 * q ^ 3 + 12 * p ^ 2 * q ^ 2 * ρ ^ 2 + 20 * p ^ 2 * q ^ 2 + 8 *
    p ^ 2 * q * ρ + 4 * p ^ 2 * q + 4 * p * q ^ 3 * ρ ^ 2 + 4 * p * q ^ 3 + 4 * p * q ^ 2 * ρ ^ 2
    + 4 * p * q ^ 2 + 4 * p * q * ρ

/-- The coefficient of `τ^1` in the numerator of the form `μ` of the generator on the stratum of Theorem P. -/
def M1 (p q ρ : ℝ) : ℝ :=
  8 * p ^ 4 * q ^ 4 + 28 * p ^ 4 * q ^ 3 + 28 * p ^ 4 * q ^ 2 + 8 * p ^ 4 * q + 4 * p ^ 3 * q ^ 4
    + 16 * p ^ 3 * q ^ 3 * ρ + 12 * p ^ 3 * q ^ 3 + 40 * p ^ 3 * q ^ 2 * ρ + 8 * p ^ 3 * q ^ 2 +
    12 * p ^ 3 * q * ρ + 8 * p ^ 2 * q ^ 3 * ρ + 8 * p ^ 2 * q ^ 2 * ρ ^ 2 + 16 * p ^ 2 * q ^ 2 *
    ρ + 8 * p ^ 2 * q ^ 2 + 12 * p ^ 2 * q * ρ ^ 2 - 20 * p ^ 2 * q * ρ + 12 * p ^ 2 * q + 4 * p
    ^ 2 + 4 * p * q ^ 2 * ρ ^ 2 + 4 * p * q ^ 2 + 4 * p * q * ρ ^ 2 - 8 * p * q * ρ + 4 * p * q -
    4 * p * ρ ^ 2 + 12 * p * ρ + 4 * ρ

/-- The coefficient of `τ^0` in the numerator of the form `a₂` of the generator on the stratum of Theorem P. -/
def A0 (p q ρ : ℝ) : ℝ :=
  8 * p ^ 3 * q ^ 3 - 4 * p ^ 3 * q ^ 2 * ρ + 12 * p ^ 3 * q ^ 2 + 4 * p ^ 3 * q + 12 * p ^ 2 * q
    ^ 3 - 4 * p ^ 2 * q ^ 2 * ρ + 16 * p ^ 2 * q ^ 2 + 4 * p ^ 2 * q * ρ + 4 * p ^ 2 * q + 4 * p
    * q ^ 3 + 4 * p * q ^ 2 + 4 * p * q * ρ

/-- The coefficient of `τ^1` in the numerator of the form `a₂` of the generator on the stratum of Theorem P. -/
def A1 (p q ρ : ℝ) : ℝ :=
  8 * p ^ 2 * q ^ 2 - 8 * p ^ 2 * q * ρ + 12 * p ^ 2 * q + 4 * p ^ 2 + 4 * p * q ^ 2 - 4 * p * q
    * ρ + 4 * p * q + 8 * p * ρ + 4 * ρ

/-- The part 1 of the polynomial `O0`. -/
def O0_1 (p q ρ : ℝ) : ℝ :=
  16 * p ^ 6 * q ^ 7 + 56 * p ^ 6 * q ^ 6 + 72 * p ^ 6 * q ^ 5 + 40 * p ^ 6 * q ^ 4 + 8 * p ^ 6 *
    q ^ 3 + 32 * p ^ 5 * q ^ 7 + 44 * p ^ 5 * q ^ 6 * ρ + 124 * p ^ 5 * q ^ 6 + 104 * p ^ 5 * q ^
    5 * ρ + 204 * p ^ 5 * q ^ 5 + 60 * p ^ 5 * q ^ 4 * ρ + 180 * p ^ 5 * q ^ 4 - 8 * p ^ 5 * q ^
    3 * ρ + 84 * p ^ 5 * q ^ 3 - 8 * p ^ 5 * q ^ 2 * ρ + 16 * p ^ 5 * q ^ 2 + 20 * p ^ 4 * q ^ 7
    + 84 * p ^ 4 * q ^ 6 * ρ + 104 * p ^ 4 * q ^ 6 + 40 * p ^ 4 * q ^ 5 * ρ ^ 2 + 204 * p ^ 4 * q
    ^ 5 * ρ + 248 * p ^ 4 * q ^ 5 + 56 * p ^ 4 * q ^ 4 * ρ ^ 2 + 148 * p ^ 4 * q ^ 4 * ρ + 280 *
    p ^ 4 * q ^ 4 + 60 * p ^ 4 * q ^ 3 * ρ + 124 * p ^ 4 * q ^ 3 - 16 * p ^ 4 * q ^ 2 * ρ ^ 2 +
    40 * p ^ 4 * q ^ 2 * ρ + 8 * p ^ 4 * q * ρ

/-- The part 2 of the polynomial `O0`. -/
def O0_2 (p q ρ : ℝ) : ℝ :=
  -8 * p ^ 4 * q + 4 * p ^ 3 * q ^ 7 + 48 * p ^ 3 * q ^ 6 * ρ + 44 * p ^ 3 * q ^ 6 + 72 * p ^ 3 *
    q ^ 5 * ρ ^ 2 + 140 * p ^ 3 * q ^ 5 * ρ + 156 * p ^ 3 * q ^ 5 + 12 * p ^ 3 * q ^ 4 * ρ ^ 3 +
    92 * p ^ 3 * q ^ 4 * ρ ^ 2 + 156 * p ^ 3 * q ^ 4 * ρ + 184 * p ^ 3 * q ^ 4 + 8 * p ^ 3 * q ^
    3 * ρ ^ 3 + 4 * p ^ 3 * q ^ 3 * ρ ^ 2 + 132 * p ^ 3 * q ^ 3 * ρ + 44 * p ^ 3 * q ^ 3 - 4 * p
    ^ 3 * q ^ 2 * ρ ^ 3 - 4 * p ^ 3 * q ^ 2 * ρ ^ 2 + 68 * p ^ 3 * q ^ 2 * ρ - 36 * p ^ 3 * q ^ 2
    + 12 * p ^ 3 * q * ρ ^ 2 - 12 * p ^ 3 * q + 8 * p ^ 2 * q ^ 6 * ρ + 8 * p ^ 2 * q ^ 6 + 36 *
    p ^ 2 * q ^ 5 * ρ ^ 2 + 48 * p ^ 2 * q ^ 5 * ρ + 44 * p ^ 2 * q ^ 5 + 20 * p ^ 2 * q ^ 4 * ρ
    ^ 3 + 40 * p ^ 2 * q ^ 4 * ρ ^ 2 + 84 * p ^ 2 * q ^ 4 * ρ + 48 * p ^ 2 * q ^ 4

/-- The part 3 of the polynomial `O0`. -/
def O0_3 (p q ρ : ℝ) : ℝ :=
  12 * p ^ 2 * q ^ 3 * ρ ^ 3 + 8 * p ^ 2 * q ^ 3 * ρ ^ 2 + 76 * p ^ 2 * q ^ 3 * ρ - 8 * p ^ 2 * q
    ^ 3 - 4 * p ^ 2 * q ^ 2 * ρ ^ 3 + 16 * p ^ 2 * q ^ 2 * ρ ^ 2 + 20 * p ^ 2 * q ^ 2 * ρ - 24 *
    p ^ 2 * q ^ 2 + 4 * p ^ 2 * q * ρ ^ 3 + 12 * p ^ 2 * q * ρ ^ 2 - 12 * p ^ 2 * q * ρ - 4 * p ^
    2 * q + 4 * p * q ^ 5 * ρ ^ 2 + 8 * p * q ^ 5 * ρ + 4 * p * q ^ 5 + 8 * p * q ^ 4 * ρ ^ 3 + 4
    * p * q ^ 4 * ρ ^ 2 + 16 * p * q ^ 4 * ρ + 4 * p * q ^ 4 + 4 * p * q ^ 3 * ρ ^ 3 + 4 * p * q
    ^ 3 * ρ ^ 2 + 12 * p * q ^ 3 * ρ - 4 * p * q ^ 3 + 4 * p * q ^ 2 * ρ ^ 2 - 4 * p * q ^ 2 + 4
    * p * q * ρ ^ 3 - 4 * p * q * ρ

/-- The coefficient of `τ^0` in the numerator of the form `Ω` of the generator on the stratum of Theorem P. -/
def O0 (p q ρ : ℝ) : ℝ :=
  O0_1 p q ρ + O0_2 p q ρ + O0_3 p q ρ

/-- The part 1 of the polynomial `O1`. -/
def O1_1 (p q ρ : ℝ) : ℝ :=
  16 * p ^ 5 * q ^ 6 + 104 * p ^ 5 * q ^ 5 + 192 * p ^ 5 * q ^ 4 + 136 * p ^ 5 * q ^ 3 + 32 * p ^
    5 * q ^ 2 + 16 * p ^ 4 * q ^ 6 + 40 * p ^ 4 * q ^ 5 * ρ + 124 * p ^ 4 * q ^ 5 + 200 * p ^ 4 *
    q ^ 4 * ρ + 196 * p ^ 4 * q ^ 4 + 224 * p ^ 4 * q ^ 3 * ρ + 68 * p ^ 4 * q ^ 3 + 64 * p ^ 4 *
    q ^ 2 * ρ - 36 * p ^ 4 * q ^ 2 - 16 * p ^ 4 * q + 4 * p ^ 3 * q ^ 6 + 36 * p ^ 3 * q ^ 5 * ρ
    + 52 * p ^ 3 * q ^ 5 + 32 * p ^ 3 * q ^ 4 * ρ ^ 2 + 200 * p ^ 3 * q ^ 4 * ρ + 84 * p ^ 3 * q
    ^ 4 + 120 * p ^ 3 * q ^ 3 * ρ ^ 2 + 84 * p ^ 3 * q ^ 3 * ρ + 28 * p ^ 3 * q ^ 3 + 64 * p ^ 3
    * q ^ 2 * ρ ^ 2 - 112 * p ^ 3 * q ^ 2 * ρ - 8 * p ^ 3 * q ^ 2 - 8 * p ^ 3 * q * ρ ^ 2 - 32 *
    p ^ 3 * q * ρ + 8 * p ^ 2 * q ^ 5 * ρ

/-- The part 2 of the polynomial `O1`. -/
def O1_2 (p q ρ : ℝ) : ℝ :=
  8 * p ^ 2 * q ^ 5 + 24 * p ^ 2 * q ^ 4 * ρ ^ 2 + 68 * p ^ 2 * q ^ 4 * ρ + 24 * p ^ 2 * q ^ 4 +
    8 * p ^ 2 * q ^ 3 * ρ ^ 3 + 92 * p ^ 2 * q ^ 3 * ρ ^ 2 - 32 * p ^ 2 * q ^ 3 * ρ + 20 * p ^ 2
    * q ^ 3 + 24 * p ^ 2 * q ^ 2 * ρ ^ 3 - 52 * p ^ 2 * q ^ 2 * ρ ^ 2 - 44 * p ^ 2 * q ^ 2 * ρ -
    4 * p ^ 2 * q ^ 2 - 68 * p ^ 2 * q * ρ ^ 2 + 48 * p ^ 2 * q * ρ - 12 * p ^ 2 * q + 4 * p ^ 2
    * ρ ^ 2 - 4 * p ^ 2 + 4 * p * q ^ 4 * ρ ^ 2 + 8 * p * q ^ 4 * ρ + 4 * p * q ^ 4 + 4 * p * q ^
    3 * ρ ^ 3 + 20 * p * q ^ 3 * ρ ^ 2 - 12 * p * q ^ 3 * ρ + 4 * p * q ^ 3 + 16 * p * q ^ 2 * ρ
    ^ 3 - 52 * p * q ^ 2 * ρ ^ 2 + 16 * p * q ^ 2 * ρ - 4 * p * q ^ 2 - 20 * p * q * ρ ^ 3 - 4 *
    p * q * ρ ^ 2

/-- The part 3 of the polynomial `O1`. -/
def O1_3 (p q ρ : ℝ) : ℝ :=
  20 * p * q * ρ - 4 * p * q + 16 * p * ρ ^ 2 - 16 * p * ρ + 4 * q ^ 2 * ρ ^ 3 - 8 * q ^ 2 * ρ ^
    2 + 4 * q ^ 2 * ρ - 8 * q * ρ ^ 3 + 8 * q * ρ ^ 2 + 4 * ρ ^ 3 - 4 * ρ

/-- The coefficient of `τ^1` in the numerator of the form `Ω` of the generator on the stratum of Theorem P. -/
def O1 (p q ρ : ℝ) : ℝ :=
  O1_1 p q ρ + O1_2 p q ρ + O1_3 p q ρ

/-- The coefficient of `τ^0` in the numerator of the form `F₀` of the generator on the stratum of Theorem P. -/
def F0 (p q ρ : ℝ) : ℝ :=
  32 * p ^ 5 * q ^ 5 + 80 * p ^ 5 * q ^ 4 + 64 * p ^ 5 * q ^ 3 + 16 * p ^ 5 * q ^ 2 + 80 * p ^ 4
    * q ^ 5 + 48 * p ^ 4 * q ^ 4 * ρ + 192 * p ^ 4 * q ^ 4 + 80 * p ^ 4 * q ^ 3 * ρ + 144 * p ^ 4
    * q ^ 3 + 32 * p ^ 4 * q ^ 2 * ρ + 32 * p ^ 4 * q ^ 2 + 64 * p ^ 3 * q ^ 5 + 112 * p ^ 3 * q
    ^ 4 * ρ + 144 * p ^ 3 * q ^ 4 + 16 * p ^ 3 * q ^ 3 * ρ ^ 2 + 176 * p ^ 3 * q ^ 3 * ρ + 96 * p
    ^ 3 * q ^ 3 + 16 * p ^ 3 * q ^ 2 * ρ ^ 2 + 64 * p ^ 3 * q ^ 2 * ρ + 16 * p ^ 3 * q ^ 2 + 16 *
    p ^ 2 * q ^ 5 + 80 * p ^ 2 * q ^ 4 * ρ + 32 * p ^ 2 * q ^ 4 + 32 * p ^ 2 * q ^ 3 * ρ ^ 2 +
    112 * p ^ 2 * q ^ 3 * ρ + 16 * p ^ 2 * q ^ 3 + 32 * p ^ 2 * q ^ 2 * ρ ^ 2 + 32 * p ^ 2 * q ^
    2 * ρ + 16 * p * q ^ 4 * ρ + 16 * p * q ^ 3 * ρ ^ 2 + 16 * p * q ^ 3 * ρ + 16 * p * q ^ 2 * ρ
    ^ 2

/-- The coefficient of `τ^1` in the numerator of the form `F₀` of the generator on the stratum of Theorem P. -/
def F1 (p q ρ : ℝ) : ℝ :=
  32 * p ^ 4 * q ^ 4 + 80 * p ^ 4 * q ^ 3 + 64 * p ^ 4 * q ^ 2 + 16 * p ^ 4 * q + 48 * p ^ 3 * q
    ^ 4 + 32 * p ^ 3 * q ^ 3 * ρ + 112 * p ^ 3 * q ^ 3 + 64 * p ^ 3 * q ^ 2 * ρ + 80 * p ^ 3 * q
    ^ 2 + 32 * p ^ 3 * q * ρ + 16 * p ^ 3 * q + 16 * p ^ 2 * q ^ 4 + 48 * p ^ 2 * q ^ 3 * ρ + 32
    * p ^ 2 * q ^ 3 + 96 * p ^ 2 * q ^ 2 * ρ + 16 * p ^ 2 * q ^ 2 + 16 * p ^ 2 * q * ρ ^ 2 + 48 *
    p ^ 2 * q * ρ + 16 * p * q ^ 3 * ρ + 32 * p * q ^ 2 * ρ + 32 * p * q * ρ ^ 2 + 16 * p * q * ρ
    + 16 * q * ρ ^ 2

/-- The form `μ` of the generator of the type C on the stratum of Theorem P. -/
theorem face_mu {p q ρ : ℝ} (hal : 1 + p ≠ 0) (hbe : 1 + q ≠ 0) (hw : p * q - 1 ≠ 0)
    (hy : p * q - 1 + ρ ≠ 0) (τ : ℝ) :
    (1 + p) * (1 + q) * (p * q - 1) * (p * q - 1 + ρ)
        * TypeC.lineMu (1 + 2 * (1 + p) / (p * q - 1 + ρ)) (1 + 2 * p)
          (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
          (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q)
      = M0 p q ρ + M1 p q ρ * τ := by
  simp only [TypeC.lineMu, TypeC.pairSum12, TypeC.pairSum13, TypeC.pairSum23, TypeC.gB, M0, M1]
  field_simp
  ring

/-- The number `a₂` of the generator of the type C on the stratum of Theorem P. -/
theorem face_a {p q : ℝ} (hal : 1 + p ≠ 0) (hw : p * q - 1 ≠ 0) (ρ τ : ℝ) :
    (1 + p) * (p * q - 1)
        * TypeC.gB (1 + 2 * p) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
          (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q)
      = A0 p q ρ + A1 p q ρ * τ := by
  simp only [TypeC.gB, A0, A1]
  field_simp
  ring

/-- The form `Ω` of the generator of the type C on the stratum of Theorem P. -/
theorem face_om {p q ρ : ℝ} (hal : 1 + p ≠ 0) (hbe : 1 + q ≠ 0) (hw : p * q - 1 ≠ 0)
    (hy : p * q - 1 + ρ ≠ 0) (τ : ℝ) :
    (1 + p) * (1 + q) ^ 2 * (p * q - 1) * (p * q - 1 + ρ) ^ 2
        * TypeC.lineOm (1 + 2 * (1 + p) / (p * q - 1 + ρ)) (1 + 2 * p)
          (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
          (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q)
      = O0 p q ρ + O1 p q ρ * τ := by
  simp only [TypeC.lineOm, TypeC.gB, O0, O0_1, O0_2, O0_3, O1, O1_1, O1_2, O1_3]
  field_simp
  ring

/-- The form `F₀` of the generator of the type C on the stratum of Theorem P. -/
theorem face_f {p q ρ : ℝ} (hal : 1 + p ≠ 0) (hbe : 1 + q ≠ 0) (hw : p * q - 1 ≠ 0)
    (hy : p * q - 1 + ρ ≠ 0) (τ : ℝ) :
    (1 + p) * (1 + q) * (p * q - 1) * (p * q - 1 + ρ)
        * TypeC.lineF (1 + 2 * (1 + p) / (p * q - 1 + ρ)) (1 + 2 * p)
          (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
          (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q)
      = F0 p q ρ + F1 p q ρ * τ := by
  simp only [TypeC.lineF, TypeC.pairSum12, TypeC.pairSum13, TypeC.pairSum23, TypeC.gB, F0, F1]
  field_simp
  ring

/-- The identity (P1) at the power `τ⁰`. -/
theorem coef0 (p q ρ : ℝ) :
    16 * (M0 p q ρ ^ 2 + A0 p q ρ * O0 p q ρ) - F0 p q ρ ^ 2 = (1 + p) ^ 2 * cP0 p q ρ := by
  unfold M0 A0 O0 O0_1 O0_2 O0_3 F0 cP0 TP Pi00 Pi10 Pi20 Pi30 Pi40
  ring

/-- The identity (P1) at the power `τ¹`. -/
theorem coef1 (p q ρ : ℝ) :
    32 * M0 p q ρ * M1 p q ρ + 16 * (A0 p q ρ * O1 p q ρ + A1 p q ρ * O0 p q ρ)
        - 2 * F0 p q ρ * F1 p q ρ
      = (1 + p) ^ 2 * cP1 p q ρ := by
  unfold M0 M1 A0 A1 O0 O0_1 O0_2 O0_3 O1 O1_1 O1_2 O1_3 F0 F1 cP1 Pi01 Pi11 Pi21 Pi31 Pi41
  ring

/-- The identity (P1) at the power `τ²`. -/
theorem coef2 (p q ρ : ℝ) :
    16 * (M1 p q ρ ^ 2 + A1 p q ρ * O1 p q ρ) - F1 p q ρ ^ 2 = (1 + p) ^ 2 * cP2 p q ρ := by
  unfold M1 A1 O1 O1_1 O1_2 O1_3 F1 cP2 Pi02 Pi12 Pi22 Pi32 Pi42
  ring

/-- **THEOREM P, THE IDENTITY (CF22 (P1)).**  The entries of the matrix of the type C are
`Pₖ = 1 + 2 Aₖ` and `Qₖ = 1 + 2 Bₖ` with `A = (1 / B₁, p, w / be)`, `B = (B₁, q, (be + τ) / w)`,
`B₁ = (w + ρ) / al`, `w = p q - 1`, `al = 1 + p`, `be = 1 + q` and `m = p q`.  Then the gap
`16 N₀ - F₀²` of the generator of the type C times `(be w (w + ρ))²` is the polynomial of (P1).
Blind to the field. -/
theorem gap_identity {p q ρ τ : ℝ} (hal : 1 + p ≠ 0) (hbe : 1 + q ≠ 0) (hw : p * q - 1 ≠ 0)
    (hy : p * q - 1 + ρ ≠ 0) :
    ((1 + q) * (p * q - 1) * (p * q - 1 + ρ)) ^ 2
        * (16 * (TypeC.lineMu (1 + 2 * (1 + p) / (p * q - 1 + ρ)) (1 + 2 * p)
              (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
              (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q) ^ 2
            + TypeC.gB (1 + 2 * p) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
                (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q)
              * TypeC.lineOm (1 + 2 * (1 + p) / (p * q - 1 + ρ)) (1 + 2 * p)
                (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
                (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q))
          - TypeC.lineF (1 + 2 * (1 + p) / (p * q - 1 + ρ)) (1 + 2 * p)
              (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
              (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q) ^ 2)
      = polyP p q ρ τ := by
  have eM := face_mu hal hbe hw hy τ
  have eA := face_a hal hw ρ τ
  have eO := face_om hal hbe hw hy τ
  have eF := face_f hal hbe hw hy τ
  have c0 := coef0 p q ρ
  have c1 := coef1 p q ρ
  have c2 := coef2 p q ρ
  refine mul_left_cancel₀ (pow_ne_zero 2 hal) ?_
  unfold polyP
  linear_combination
    (16 * ((1 + p) * (1 + q) * (p * q - 1) * (p * q - 1 + ρ)
        * TypeC.lineMu (1 + 2 * (1 + p) / (p * q - 1 + ρ)) (1 + 2 * p)
          (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
          (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q)
        + (M0 p q ρ + M1 p q ρ * τ))) * eM
    + (16 * ((1 + p) * (1 + q) ^ 2 * (p * q - 1) * (p * q - 1 + ρ) ^ 2
        * TypeC.lineOm (1 + 2 * (1 + p) / (p * q - 1 + ρ)) (1 + 2 * p)
          (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
          (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q))) * eA
    + (16 * (A0 p q ρ + A1 p q ρ * τ)) * eO
    - ((1 + p) * (1 + q) * (p * q - 1) * (p * q - 1 + ρ)
        * TypeC.lineF (1 + 2 * (1 + p) / (p * q - 1 + ρ)) (1 + 2 * p)
          (1 + 2 * (p * q - 1) / (1 + q)) (1 + 2 * (p * q - 1 + ρ) / (1 + p)) (1 + 2 * q)
          (1 + 2 * (1 + q + τ) / (p * q - 1)) (p * q)
        + (F0 p q ρ + F1 p q ρ * τ)) * eF
    + c0 + τ * c1 + τ ^ 2 * c2

/-! ## Theorem P in the frame of the type C -/

/-- **THEOREM P (CF22, section 3.1), THE FAMILY `LIGHT8 + Ta Tb Td` WHERE `Tc` AND `Te` ARE NOT
ABOVE.**  The entries `Pₖ = 1 + 2 Aₖ` and `Qₖ = 1 + 2 Bₖ` of the matrix of the type C have
`A₁ B₁ = 1`, `A₂ B₂ = m` and `A₃ (1 + B₂) = m - 1` (the three tight matching triples), with
`A₂, B₂ > 0` and `m > 1`.  The two other matching triples are not above:
`B₁ (1 + A₂) ≥ m - 1` and `A₃ B₃ ≥ 1`.  Then the gap `16 N₀ - F₀²` of the generator of the type
C is positive, with `N₀ = μ² + a₂ Ω` at the place `h₂`.  There is no weight.  Blind to the
field. -/
theorem gap_pos {P1 P2 P3 Q1 Q2 Q3 m : ℝ} (hP2 : 1 < P2) (hQ2 : 1 < Q2) (hm : 1 < m)
    (ha : (P1 - 1) * (Q1 - 1) = 4) (hb : (P2 - 1) * (Q2 - 1) = 4 * m)
    (hd : (P3 - 1) * (Q2 + 1) = 4 * (m - 1)) (he : 4 * (m - 1) ≤ (Q1 - 1) * (P2 + 1))
    (hc : 4 ≤ (P3 - 1) * (Q3 - 1)) :
    0 < 16 * (TypeC.lineMu P1 P2 P3 Q1 Q2 Q3 m ^ 2
      + TypeC.gB P2 Q1 Q2 Q3 m * TypeC.lineOm P1 P2 P3 Q1 Q2 Q3 m)
      - TypeC.lineF P1 P2 P3 Q1 Q2 Q3 m ^ 2 := by
  obtain ⟨p, rfl⟩ : ∃ p : ℝ, P2 = 1 + 2 * p := ⟨(P2 - 1) / 2, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℝ, Q2 = 1 + 2 * q := ⟨(Q2 - 1) / 2, by ring⟩
  have hp : 0 < p := by linarith only [hP2]
  have hq : 0 < q := by linarith only [hQ2]
  have em : m = p * q := by linear_combination (-1 / 4 : ℝ) * hb
  subst em
  have hal : 0 < 1 + p := by linarith only [hp]
  have hbe : 0 < 1 + q := by linarith only [hq]
  have hw : 0 < p * q - 1 := sub_pos.mpr hm
  -- the slack of the triple `Te`
  obtain ⟨ρ, eρ⟩ : ∃ ρ : ℝ, ρ = (Q1 - 1) * (1 + p) / 2 - (p * q - 1) := ⟨_, rfl⟩
  have hρ : 0 ≤ ρ := by
    rw [eρ]
    linarith only [he]
  have hy : 0 < p * q - 1 + ρ := by linarith only [hw, hρ]
  have eQ1 : Q1 = 1 + 2 * (p * q - 1 + ρ) / (1 + p) := by
    have h : (Q1 - 1) * (1 + p) = 2 * (p * q - 1 + ρ) := by
      rw [eρ]
      ring
    have h' : Q1 - 1 = 2 * (p * q - 1 + ρ) / (1 + p) := (eq_div_iff hal.ne').mpr h
    linarith only [h']
  have eP1 : P1 = 1 + 2 * (1 + p) / (p * q - 1 + ρ) := by
    have h : (P1 - 1) * (p * q - 1 + ρ) = 2 * (1 + p) := by
      have h0 : (P1 - 1) * ((Q1 - 1) * (1 + p)) = 4 * (1 + p) := by
        rw [← mul_assoc, ha]
      rw [eρ]
      linear_combination h0 / 2
    have h' : P1 - 1 = 2 * (1 + p) / (p * q - 1 + ρ) := (eq_div_iff hy.ne').mpr h
    linarith only [h']
  have eP3 : P3 = 1 + 2 * (p * q - 1) / (1 + q) := by
    have h : (P3 - 1) * (1 + q) = 2 * (p * q - 1) := by linear_combination hd / 2
    have h' : P3 - 1 = 2 * (p * q - 1) / (1 + q) := (eq_div_iff hbe.ne').mpr h
    linarith only [h']
  -- the slack of the triple `Tc`
  obtain ⟨τ, eτ⟩ : ∃ τ : ℝ, τ = (p * q - 1) * (Q3 - 1) / 2 - (1 + q) := ⟨_, rfl⟩
  have hτ : 0 ≤ τ := by
    have h0 := mul_le_mul_of_nonneg_right hc hbe.le
    have e : (P3 - 1) * (Q3 - 1) * (1 + q) = 2 * (p * q - 1) * (Q3 - 1) := by
      linear_combination ((Q3 - 1) / 2) * hd
    rw [e] at h0
    rw [eτ]
    linarith only [h0]
  have eQ3 : Q3 = 1 + 2 * (1 + q + τ) / (p * q - 1) := by
    have h : (Q3 - 1) * (p * q - 1) = 2 * (1 + q + τ) := by
      rw [eτ]
      ring
    have h' : Q3 - 1 = 2 * (1 + q + τ) / (p * q - 1) := (eq_div_iff hw.ne').mpr h
    linarith only [h']
  rw [eP1, eP3, eQ1, eQ3]
  refine (mul_pos_iff_of_pos_left
    (show (0 : ℝ) < ((1 + q) * (p * q - 1) * (p * q - 1 + ρ)) ^ 2 by positivity)).mp ?_
  rw [gap_identity hal.ne' hbe.ne' hw.ne' hy.ne']
  exact polyP_pos hp hq hm hρ hτ

/-! ## The region (a) of Theorem F11 -/

/-- **THE REGION (a) OF THEOREM F11 HAS `W > 1` (CF22, step F11.7).**  The numbers `θ, σ` are on
the line of the weights of the type C.  The half entries have the relations of the three tight
matching triples, `A₂, B₂ > 0`, `m > 1`, the two other matching triples are not above, and the
number `θ` of the pivot atom `h₁` is positive.  Then `Σ σ(h) - Σ σ(x) < 4`.  For a
configuration this is `W > 1`. -/
theorem lt_four_of_region_a {P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6 : ℝ}
    (h : TypeC.IsLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 θ4 θ5 θ6 σ1 σ2 σ3 σ4 σ5 σ6)
    (hP2 : 1 < P2) (hQ2 : 1 < Q2) (hm : 1 < m)
    (ha : (P1 - 1) * (Q1 - 1) = 4) (hb : (P2 - 1) * (Q2 - 1) = 4 * m)
    (hd : (P3 - 1) * (Q2 + 1) = 4 * (m - 1)) (he : 4 * (m - 1) ≤ (Q1 - 1) * (P2 + 1))
    (hc : 4 ≤ (P3 - 1) * (Q3 - 1)) (hθ1 : 0 < θ1) :
    σ1 + σ2 + σ3 - σ4 - σ5 - σ6 < 4 := by
  have hw : 0 < 4 * (m - 1) := by linarith only [hm]
  have hQ1 : 0 < Q1 - 1 :=
    (mul_pos_iff_of_pos_right (by linarith only [hP2] : (0 : ℝ) < P2 + 1)).mp
      (lt_of_lt_of_le hw he)
  have hP1 : 0 < P1 - 1 := by
    refine (mul_pos_iff_of_pos_right hQ1).mp ?_
    rw [ha]
    norm_num
  have hP3 : 0 < P3 - 1 := by
    refine (mul_pos_iff_of_pos_right (by linarith only [hQ2] : (0 : ℝ) < Q2 + 1)).mp ?_
    rw [hd]
    exact hw
  have hQ3 : 0 < Q3 - 1 :=
    (mul_pos_iff_of_pos_left hP3).mp (lt_of_lt_of_le (by norm_num) hc)
  have hg1 : 0 < P1 * Q1 - 1 := by
    have e : P1 * Q1 - 1 = (P1 - 1) * (Q1 - 1) + (P1 - 1) + (Q1 - 1) := by ring
    rw [e]
    linarith only [mul_pos hP1 hQ1, hP1, hQ1]
  have hg3 : 0 < P3 * Q3 - 1 := by
    have e : P3 * Q3 - 1 = (P3 - 1) * (Q3 - 1) + (P3 - 1) + (Q3 - 1) := by ring
    rw [e]
    linarith only [mul_pos hP3 hQ3, hP3, hQ3]
  exact h.lt_four hg1 hg3 (by linarith only [hQ2, hQ3]) (by linarith only [hQ1, hQ2])
    (by linarith only [hP1, hP2]) (by linarith only [hP2, hP3]) (by linarith only [hm]) hθ1
    (gap_pos hP2 hQ2 hm ha hb hd he hc)

/-! ## The region (+-) of Theorem F11 -/

/-- **The number `a₂` of the generator is negative in the region (+-) (CF22, step F11.6).**  The
half entries are `A₂ = -α` with `α > 1`, `B₂ = b > 0`, `B₃ > 0`, `B₁ > B₂` and `m = A₂ B₂`.
Then `a₂ = -4 (a sum of positive terms)` in `α - 1`, `b`, `B₁ - b`, `B₃`.  The hand text has the
form `a₂ = 4 (num - (1 + B₃) den)` with `den > num ≥ 0`. -/
theorem gB_neg {P2 Q1 Q2 Q3 m : ℝ} (hP2 : P2 < -1) (hQ2 : 1 < Q2) (hQ3 : 1 < Q3)
    (hQ12 : Q2 < Q1) (hb : (P2 - 1) * (Q2 - 1) = 4 * m) : TypeC.gB P2 Q1 Q2 Q3 m < 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : ℝ, P2 = -1 - 2 * e := ⟨-(P2 + 1) / 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℝ, Q2 = 1 + 2 * b := ⟨(Q2 - 1) / 2, by ring⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℝ, Q1 = 1 + 2 * (b + d) := ⟨(Q1 - 1) / 2 - b, by ring⟩
  obtain ⟨B3, rfl⟩ : ∃ B3 : ℝ, Q3 = 1 + 2 * B3 := ⟨(Q3 - 1) / 2, by ring⟩
  have he : 0 < e := by linarith only [hP2]
  have hb0 : 0 < b := by linarith only [hQ2]
  have hd : 0 < d := by linarith only [hQ12]
  have hB3 : 0 < B3 := by linarith only [hQ3]
  have em : m = -(1 + e) * b := by linear_combination (-1 / 4 : ℝ) * hb
  subst em
  have key : TypeC.gB (-1 - 2 * e) (1 + 2 * (b + d)) (1 + 2 * b) (1 + 2 * B3) (-(1 + e) * b)
      = -(4 * (2 * B3 * b * e ^ 2 * d + 3 * B3 * b * e * d + B3 * b * e + B3 * b * d
        + 2 * B3 * e * d + B3 * e + B3 * d + b ^ 2 * e + b * e ^ 2 * d + 3 * b * e * d
        + 2 * b * e + b * d + 2 * e * d + e + d)) := by
    unfold TypeC.gB
    ring
  rw [key]
  have hpos : 0 < 4 * (2 * B3 * b * e ^ 2 * d + 3 * B3 * b * e * d + B3 * b * e + B3 * b * d
      + 2 * B3 * e * d + B3 * e + B3 * d + b ^ 2 * e + b * e ^ 2 * d + 3 * b * e * d
      + 2 * b * e + b * d + 2 * e * d + e + d) := by positivity
  linarith only [hpos]

/-- **THE REGION (+-) OF THEOREM F11 IS NOT POSSIBLE (CF22, step F11.6).**  The pivot side of the
line of the weights has two positive numbers `θ` at the places `h₁` and `h₂`.  The half entries
have `A₁ B₁ = 1` with `B₁ > 0`, `A₂ < -1`, `B₂ > 0`, `B₃ > 0`, `m = A₂ B₂`, and the matching
triple `Te` is not above: `B₁ (1 + A₂) ≤ m - 1`.  Then `B₁ > B₂`, the number `a₁` of the
generator is positive and `a₂` is negative, against the relation `a₂ θ(h₁) = a₁ θ(h₂)`. -/
theorem false_of_region_pm {P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3 : ℝ}
    (h : TypeC.HalfLine P1 P2 P3 Q1 Q2 Q3 m θ1 θ2 θ3 σ1 σ2 σ3) (hθ1 : 0 < θ1) (hθ2 : 0 < θ2)
    (hQ1 : 1 < Q1) (hP2 : P2 < -1) (hQ2 : 1 < Q2) (hQ3 : 1 < Q3)
    (ha : (P1 - 1) * (Q1 - 1) = 4) (hb : (P2 - 1) * (Q2 - 1) = 4 * m)
    (he : (Q1 - 1) * (P2 + 1) ≤ 4 * (m - 1)) : False := by
  have hQ12 : Q2 < Q1 := by
    have e : (Q1 - 1) * (P2 + 1) - 4 * (m - 1)
        = -(P2 + 1) * (Q2 - Q1) + 2 * (Q2 + 1) := by linear_combination hb
    by_contra hcon
    have h1 : 0 ≤ -(P2 + 1) * (Q2 - Q1) :=
      mul_nonneg (by linarith only [hP2]) (by linarith only [not_lt.mp hcon])
    linarith only [e, h1, he, hQ2]
  have hP1 : 0 < P1 - 1 := by
    refine (mul_pos_iff_of_pos_right (sub_pos.mpr hQ1)).mp ?_
    rw [ha]
    norm_num
  have hg1 : 0 < P1 * Q1 - 1 := by
    have e : P1 * Q1 - 1 = (P1 - 1) * (Q1 - 1) + (P1 - 1) + (Q1 - 1) := by ring
    rw [e]
    linarith only [ha, hP1, hQ1]
  have hQ23 : 0 < Q2 + Q3 := by linarith only [hQ2, hQ3]
  have ha1 : 0 < (Q2 + Q3) * (P1 * Q1 - 1) := mul_pos hQ23 hg1
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = θ1 / ((Q2 + Q3) * (P1 * Q1 - 1)) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos hθ1 ha1
  have hθ1' : θ1 = lam * ((Q2 + Q3) * (P1 * Q1 - 1)) := by
    rw [hlam]
    exact ((div_eq_iff ha1.ne').mp rfl)
  obtain ⟨hθ2', -, -, -, -⟩ :=
    h.solve hQ23.ne' (by linarith only [hQ1, hQ2] : Q1 + Q2 ≠ 0) hg1.ne' hθ1'
  have hneg := mul_neg_of_pos_of_neg hlam0 (gB_neg hP2 hQ2 hQ3 hQ12 hb)
  linarith only [hθ2, hθ2', hneg]

end ElevenF

end Gtz
