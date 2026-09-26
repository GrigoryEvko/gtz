/-
# The class of the word `58`, and the `K4` chart designs

The word `58` is `Delta(P5)`. Its class is one of the eight classes of the class layer
(`Gtz.ClassLayer.LinkClassReduction`). The class statement at `58` is
`Gtz.ClassDominatorStatement 58`. The per-class reduction
`Gtz.classDominatorStatement_of_noPrimitivePinnedTieOnClass` gives it from
`Gtz.NoPrimitivePinnedTieOnClass 58`.

## The word `58` has no fully coherent edge

Each edge of the word `58` is in an incoherent triangle
(`Gtz.exists_sectorIncoherent_fiftyEight`). At fifteen nonzero pairings, a parallel pair is a
fully coherent edge of the link word (`Gtz.isFullyCoherentEdge_linkWordOf_of_parallel`). A design
with fifteen nonzero pairings in the class of `58` is primitive
(`Gtz.isPrimitiveDesign_of_inLinkClass_58`). At `58`, the other hypotheses of
`Gtz.NoPrimitivePinnedTieOnClass` give its primitive hypothesis.

## The `K4` chart designs

`Gtz.kFourChartDesign` makes a weighted `(6,3)` design from a chart point of the `K4` direction
(six masses and six weights). Its atoms are `sqrt(m_c / w_c) Rᵀ v_c`, with `v_c` the edge vector
of `K4` and `Rᵀ M R = 1` for the mass moment `M = Σ m_c v_c v_cᵀ`. The pairing of two atoms is
the product of a positive number and the adjugate reading `v_c ⬝ adj(M) v_d`
(`Gtz.atomPairing_kFourChartDesign`).

The mass moment is the Laplacian of `K4` with one vertex grounded. Its adjugate readings are
quadratic polynomials in the masses (`Gtz.kFourAdjReading_eq_table`):

* At a pair of adjacent edges, the reading is a sum of four products of masses. Its sign is the
  same at all positive masses.
* At the three pairs of opposite edges, the reading is a difference of two of the three bridge
  products `X = m_0 m_5`, `Y = m_1 m_4` and `Z = m_2 m_3`. It is `Y - Z` at `{0,5}`, `X - Z` at
  `{1,4}` and `X - Y` at `{2,3}`.

Only the signs of `Y - Z`, `X - Z` and `X - Y` change the link word. Two of the eight sign
patterns are the cycle `X < Y < Z < X` and the opposite cycle. No real masses give a cycle. The
six other patterns give six words, and each word is in the class of `58`
(`Gtz.kFourChartDesign_classFiftyEight`). A zero reading gives the sign `+1`. The statement has
no hypothesis on the pairings.

## The fixed-graph statement on `K4`

The pairings of a `K4` chart design are not zero if and only if no two of the three bridge
products are equal (`Gtz.kFourChartDesign_nonvanishing_iff`). The class statement at `58` gives
a dominating triple at each such chart design
(`Gtz.dominates_kFourChartDesign_of_classDominatorStatement`). The graph `K4` is the excluded
minor of the fixed-graph theorem of Nesterenko. The class statement at `58` contains the
fixed-graph statement on `K4`.

## The limits of this module

This module gives no proof of `Gtz.ClassDominatorStatement 58` or of
`Gtz.NoPrimitivePinnedTieOnClass 58`. It gives no converse of the per-class reduction. The sharp
Naimark dual of a tie of the class can be in a different class.
-/
import Mathlib
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Wave.KFourChartDesignBridge

namespace Gtz

open Matrix

/-! ## 1. The word `58` has no fully coherent edge -/

/-- **EACH EDGE OF THE WORD `58` IS IN AN INCOHERENT TRIANGLE.** The word `58` is `Delta(P5)`.
No edge of it is fully coherent. `Gtz.isFullyCoherentEdge_representatives_iff` gives the same
fact in the negative form. -/
theorem exists_sectorIncoherent_fiftyEight :
    ∀ first second : Fin 6, first ≠ second →
      ∃ third : Fin 6, third ≠ first ∧ third ≠ second
        ∧ sectorIncoherent 58 first second third = true := by
  decide

/-! ## 2. The mass moment and its adjugate readings -/

/-- The ADJUGATE READING `v_c ⬝ adj(M) v_d` of two `K4` edge vectors at the mass moment `M`. -/
noncomputable def kFourAdjReading (mass : Fin 6 → ℝ) (first second : Fin 6) : ℝ :=
  kFourDirection first ⬝ᵥ ((kFourMassMoment mass).adjugate *ᵥ kFourDirection second)

/-- The table of the adjugate readings. Each entry is a quadratic polynomial in the masses. -/
noncomputable def kFourAdjTable (mass : Fin 6 → ℝ) : Fin 6 → Fin 6 → ℝ :=
  ![![mass 1 * mass 3 + mass 1 * mass 4 + mass 1 * mass 5 + mass 2 * mass 3 + mass 2 * mass 4
        + mass 2 * mass 5 + mass 3 * mass 5 + mass 4 * mass 5,
      mass 2 * mass 3 + mass 2 * mass 4 + mass 2 * mass 5 + mass 4 * mass 5,
      -(mass 1 * mass 3 + mass 1 * mass 4 + mass 1 * mass 5 + mass 3 * mass 5),
      mass 1 * mass 4 + mass 2 * mass 4 + mass 2 * mass 5 + mass 4 * mass 5,
      -(mass 1 * mass 3 + mass 1 * mass 5 + mass 2 * mass 3 + mass 3 * mass 5),
      mass 1 * mass 4 - mass 2 * mass 3],
    ![mass 2 * mass 3 + mass 2 * mass 4 + mass 2 * mass 5 + mass 4 * mass 5,
      mass 0 * mass 3 + mass 0 * mass 4 + mass 0 * mass 5 + mass 2 * mass 3 + mass 2 * mass 4
        + mass 2 * mass 5 + mass 3 * mass 4 + mass 4 * mass 5,
      mass 0 * mass 3 + mass 0 * mass 4 + mass 0 * mass 5 + mass 3 * mass 4,
      mass 0 * mass 5 + mass 2 * mass 4 + mass 2 * mass 5 + mass 4 * mass 5,
      mass 0 * mass 5 - mass 2 * mass 3,
      -(mass 0 * mass 3 + mass 0 * mass 4 + mass 2 * mass 3 + mass 3 * mass 4)],
    ![-(mass 1 * mass 3 + mass 1 * mass 4 + mass 1 * mass 5 + mass 3 * mass 5),
      mass 0 * mass 3 + mass 0 * mass 4 + mass 0 * mass 5 + mass 3 * mass 4,
      mass 0 * mass 3 + mass 0 * mass 4 + mass 0 * mass 5 + mass 1 * mass 3 + mass 1 * mass 4
        + mass 1 * mass 5 + mass 3 * mass 4 + mass 3 * mass 5,
      mass 0 * mass 5 - mass 1 * mass 4,
      mass 0 * mass 5 + mass 1 * mass 3 + mass 1 * mass 5 + mass 3 * mass 5,
      -(mass 0 * mass 3 + mass 0 * mass 4 + mass 1 * mass 4 + mass 3 * mass 4)],
    ![mass 1 * mass 4 + mass 2 * mass 4 + mass 2 * mass 5 + mass 4 * mass 5,
      mass 0 * mass 5 + mass 2 * mass 4 + mass 2 * mass 5 + mass 4 * mass 5,
      mass 0 * mass 5 - mass 1 * mass 4,
      mass 0 * mass 1 + mass 0 * mass 2 + mass 0 * mass 5 + mass 1 * mass 2 + mass 1 * mass 4
        + mass 2 * mass 4 + mass 2 * mass 5 + mass 4 * mass 5,
      mass 0 * mass 1 + mass 0 * mass 2 + mass 0 * mass 5 + mass 1 * mass 2,
      mass 0 * mass 1 + mass 0 * mass 2 + mass 1 * mass 2 + mass 1 * mass 4],
    ![-(mass 1 * mass 3 + mass 1 * mass 5 + mass 2 * mass 3 + mass 3 * mass 5),
      mass 0 * mass 5 - mass 2 * mass 3,
      mass 0 * mass 5 + mass 1 * mass 3 + mass 1 * mass 5 + mass 3 * mass 5,
      mass 0 * mass 1 + mass 0 * mass 2 + mass 0 * mass 5 + mass 1 * mass 2,
      mass 0 * mass 1 + mass 0 * mass 2 + mass 0 * mass 5 + mass 1 * mass 2 + mass 1 * mass 3
        + mass 1 * mass 5 + mass 2 * mass 3 + mass 3 * mass 5,
      mass 0 * mass 1 + mass 0 * mass 2 + mass 1 * mass 2 + mass 2 * mass 3],
    ![mass 1 * mass 4 - mass 2 * mass 3,
      -(mass 0 * mass 3 + mass 0 * mass 4 + mass 2 * mass 3 + mass 3 * mass 4),
      -(mass 0 * mass 3 + mass 0 * mass 4 + mass 1 * mass 4 + mass 3 * mass 4),
      mass 0 * mass 1 + mass 0 * mass 2 + mass 1 * mass 2 + mass 1 * mass 4,
      mass 0 * mass 1 + mass 0 * mass 2 + mass 1 * mass 2 + mass 2 * mass 3,
      mass 0 * mass 1 + mass 0 * mass 2 + mass 0 * mass 3 + mass 0 * mass 4 + mass 1 * mass 2
        + mass 1 * mass 4 + mass 2 * mass 3 + mass 3 * mass 4]]

/-- **THE ADJUGATE READINGS IN CLOSED FORM.** The mass moment is the Laplacian of `K4` with the
vertex `d` grounded, in the labelling `0 = ab, 1 = ac, 2 = bc, 3 = ad, 4 = bd, 5 = cd`
(`Gtz.sum_smul_atomMatrix_kFourDirection`). -/
theorem kFourAdjReading_eq_table (mass : Fin 6 → ℝ) (first second : Fin 6) :
    kFourAdjReading mass first second = kFourAdjTable mass first second := by
  rw [kFourAdjReading, kFourMassMoment, sum_smul_atomMatrix_kFourDirection]
  fin_cases first <;> fin_cases second <;>
    simp [kFourAdjTable, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      kFourDirection_zero, kFourDirection_one, kFourDirection_two, kFourDirection_three,
      kFourDirection_four, kFourDirection_five] <;> ring

/-! ## 3. The pairing of a chart design is a positive multiple of the reading -/

/-- **THE WHITENER GIVES THE INVERSE OF THE MASS MOMENT.** If `Rᵀ M R = 1`, then
`R Rᵀ = (det M)⁻¹ • adj M`. -/
theorem kFourWhitener_mul_transpose (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1) :
    R * Rᵀ = (kFourMassMoment point.mass).det⁻¹ • (kFourMassMoment point.mass).adjugate := by
  set M := kFourMassMoment point.mass
  have h1 : Rᵀ * (M * R) = 1 := by rw [← Matrix.mul_assoc]; exact hR
  have h2 : (M * R) * Rᵀ = 1 := mul_eq_one_comm.mp h1
  have h3 : M * (R * Rᵀ) = 1 := by rw [← Matrix.mul_assoc]; exact h2
  have h4 : M⁻¹ = R * Rᵀ := Matrix.inv_eq_right_inv h3
  rw [← h4, Matrix.inv_def, Ring.inverse_eq_inv']

/-- **THE PAIRING OF THE CHART DESIGN.** It is the product of a positive number
(`Gtz.kFourPairingFactor_pos`) and the adjugate reading. -/
theorem atomPairing_kFourChartDesign (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (first second : Fin 6) :
    atomPairing (kFourChartDesign point hR) first second
      = (Real.sqrt (point.mass first / point.weight first)
          * Real.sqrt (point.mass second / point.weight second)
          * (kFourMassMoment point.mass).det⁻¹) * kFourAdjReading point.mass first second := by
  have hdot : (Rᵀ *ᵥ kFourDirection first) ⬝ᵥ (Rᵀ *ᵥ kFourDirection second)
      = kFourDirection first ⬝ᵥ ((R * Rᵀ) *ᵥ kFourDirection second) := by
    rw [Matrix.dotProduct_mulVec (kFourDirection first), Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  rw [atomPairing, kFourChartDesign_atom, kFourChartDesign_atom, kFourChartAtom, kFourChartAtom,
    smul_dotProduct, dotProduct_smul, hdot, kFourWhitener_mul_transpose point hR,
    Matrix.smul_mulVec, dotProduct_smul, kFourAdjReading, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The number that multiplies the adjugate reading in `Gtz.atomPairing_kFourChartDesign` is
positive. -/
theorem kFourPairingFactor_pos (point : DirectionChartPoint 6) (first second : Fin 6) :
    0 < Real.sqrt (point.mass first / point.weight first)
        * Real.sqrt (point.mass second / point.weight second)
        * (kFourMassMoment point.mass).det⁻¹ := by
  have hdet : 0 < (kFourMassMoment point.mass).det := (posDef_kFourMassMoment point).det_pos
  have hfirst := Real.sqrt_pos.mpr (kFourConductance_pos point first)
  have hsecond := Real.sqrt_pos.mpr (kFourConductance_pos point second)
  positivity

/-- **THE EDGE SIGN OF THE CHART DESIGN IS THE SIGN OF THE READING.** -/
theorem edgeSign_kFourChartDesign (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (first second : Fin 6) :
    edgeSign (kFourChartDesign point hR) first second
      = if 0 ≤ kFourAdjReading point.mass first second then 1 else -1 := by
  have hfactor := kFourPairingFactor_pos point first second
  rw [edgeSign, atomPairing_kFourChartDesign point hR]
  by_cases hnonneg : 0 ≤ kFourAdjReading point.mass first second
  · simp only [hnonneg, mul_nonneg hfactor.le hnonneg, ↓reduceIte]
  · have hprod : ¬ 0 ≤ (Real.sqrt (point.mass first / point.weight first)
        * Real.sqrt (point.mass second / point.weight second)
        * (kFourMassMoment point.mass).det⁻¹) * kFourAdjReading point.mass first second :=
      fun hprod => hnonneg (nonneg_of_mul_nonneg_right (by linarith) hfactor)
    simp only [hnonneg, hprod, ↓reduceIte]

/-! ## 4. The sign table -/

/-- The negative pairings of a `K4` chart design, as a table of signs. Four pairs of adjacent
edges have a negative pairing at each chart point. The three pairs of opposite edges hold the
three bridge bits. -/
def kFourNegTable (bitZeroFive bitOneFour bitTwoThree : Bool) : Fin 6 → Fin 6 → Bool :=
  ![![false, false, true, false, true, bitZeroFive],
    ![false, false, false, false, bitOneFour, true],
    ![true, false, false, bitTwoThree, false, true],
    ![false, false, bitTwoThree, false, false, false],
    ![true, bitOneFour, false, false, false, false],
    ![bitZeroFive, true, true, false, false, false]]

set_option maxHeartbeats 400000 in
/-- **THE SIGN TABLE OF THE CHART DESIGN.** The edge signs are the table `Gtz.kFourNegTable` at
the signs of the three bridge readings. -/
theorem edgeSign_kFourChartDesign_table (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (first second : Fin 6) :
    edgeSign (kFourChartDesign point hR) first second
      = if kFourNegTable (decide (kFourAdjReading point.mass 0 5 < 0))
          (decide (kFourAdjReading point.mass 1 4 < 0))
          (decide (kFourAdjReading point.mass 2 3 < 0)) first second then -1 else 1 := by
  have hm : ∀ label, 0 < point.mass label := point.mass_pos
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  have h4 := hm 4
  have h5 := hm 5
  rw [edgeSign_kFourChartDesign point hR]
  fin_cases first <;> fin_cases second <;>
    simp only [kFourAdjReading_eq_table] <;>
    simp [kFourNegTable, kFourAdjTable] <;>
    first
      | rfl
      | (intro hbad
         exfalso
         nlinarith [mul_pos h0 h1, mul_pos h0 h2, mul_pos h0 h3, mul_pos h0 h4,
          mul_pos h0 h5, mul_pos h1 h2, mul_pos h1 h3, mul_pos h1 h4, mul_pos h1 h5,
          mul_pos h2 h3, mul_pos h2 h4, mul_pos h2 h5, mul_pos h3 h4, mul_pos h3 h5,
          mul_pos h4 h5])
      | (split_ifs <;> first | rfl | (exfalso; linarith))

/-! ## 5. The three bridge readings -/

/-- The reading of the pair `{0,5}` of opposite edges is `Y - Z`, with `Y = m_1 m_4` and
`Z = m_2 m_3`. -/
theorem kFourAdjReading_zero_five (mass : Fin 6 → ℝ) :
    kFourAdjReading mass 0 5 = mass 1 * mass 4 - mass 2 * mass 3 := by
  rw [kFourAdjReading_eq_table]
  simp [kFourAdjTable]

/-- The reading of the pair `{1,4}` of opposite edges is `X - Z`, with `X = m_0 m_5` and
`Z = m_2 m_3`. -/
theorem kFourAdjReading_one_four (mass : Fin 6 → ℝ) :
    kFourAdjReading mass 1 4 = mass 0 * mass 5 - mass 2 * mass 3 := by
  rw [kFourAdjReading_eq_table]
  simp [kFourAdjTable]

/-- The reading of the pair `{2,3}` of opposite edges is `X - Y`, with `X = m_0 m_5` and
`Y = m_1 m_4`. -/
theorem kFourAdjReading_two_three (mass : Fin 6 → ℝ) :
    kFourAdjReading mass 2 3 = mass 0 * mass 5 - mass 1 * mass 4 := by
  rw [kFourAdjReading_eq_table]
  simp [kFourAdjTable]

/-! ## 6. The six words, and the class -/

/-- The relabelling for the bridge bits `(false, false, false)`. It sends the word `669` of the
chart design to `58`. -/
def kFourRelabelFFF : Equiv.Perm (Fin 6) :=
  ⟨![2, 0, 5, 3, 4, 1], ![1, 5, 0, 3, 4, 2], by decide, by decide⟩

/-- The relabelling for the bridge bits `(false, false, true)`. It sends the word `653` of the
chart design to `58`. -/
def kFourRelabelFFT : Equiv.Perm (Fin 6) :=
  ⟨![2, 1, 4, 3, 5, 0], ![5, 1, 0, 3, 2, 4], by decide, by decide⟩

/-- The relabelling for the bridge bits `(false, true, true)`. It sends the word `649` of the
chart design to `58`. -/
def kFourRelabelFTT : Equiv.Perm (Fin 6) :=
  ⟨![0, 1, 4, 5, 3, 2], ![0, 1, 5, 4, 2, 3], by decide, by decide⟩

/-- The relabelling for the bridge bits `(true, false, false)`. It sends the word `469` of the
chart design to `58`. -/
def kFourRelabelTFF : Equiv.Perm (Fin 6) :=
  ⟨![1, 0, 5, 4, 3, 2], ![1, 0, 5, 4, 3, 2], by decide, by decide⟩

/-- The relabelling for the bridge bits `(true, true, false)`. It sends the word `465` of the
chart design to `58`. -/
def kFourRelabelTTF : Equiv.Perm (Fin 6) :=
  ⟨![1, 2, 3, 4, 5, 0], ![5, 0, 1, 2, 3, 4], by decide, by decide⟩

/-- The relabelling for the bridge bits `(true, true, true)`. It sends the word `449` of the
chart design to `58`. -/
def kFourRelabelTTT : Equiv.Perm (Fin 6) :=
  ⟨![0, 2, 3, 5, 4, 1], ![0, 5, 1, 2, 4, 3], by decide, by decide⟩

/-- **EACH `K4` CHART DESIGN IS IN THE CLASS OF `58`.** Only the signs of the three bridge
readings `Y - Z`, `X - Z` and `X - Y` change the word. The two cyclic sign patterns are not
possible. Each of the six other patterns has a relabelling to `58`. A zero reading gives the sign
`+1`. The statement has no hypothesis on the pairings. -/
theorem kFourChartDesign_classFiftyEight (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1) :
    InLinkClass 58 (kFourChartDesign point hR) := by
  have hword := linkWordOf_eq_packTenBits_of_negTable (kFourChartDesign point hR) _
    (edgeSign_kFourChartDesign_table point hR)
  have hq05 := kFourAdjReading_zero_five point.mass
  have hq14 := kFourAdjReading_one_four point.mass
  have hq23 := kFourAdjReading_two_three point.mass
  cases hb05 : decide (kFourAdjReading point.mass 0 5 < 0) <;>
    cases hb14 : decide (kFourAdjReading point.mass 1 4 < 0) <;>
    cases hb23 : decide (kFourAdjReading point.mass 2 3 < 0) <;>
    rw [hb05, hb14, hb23] at hword
  · exact ⟨kFourRelabelFFF, by rw [linkWordOf_relabelDesign, hword]; decide⟩
  · exact ⟨kFourRelabelFFT, by rw [linkWordOf_relabelDesign, hword]; decide⟩
  · exfalso
    have h05 : ¬ kFourAdjReading point.mass 0 5 < 0 := of_decide_eq_false hb05
    have h14 : kFourAdjReading point.mass 1 4 < 0 := of_decide_eq_true hb14
    have h23 : ¬ kFourAdjReading point.mass 2 3 < 0 := of_decide_eq_false hb23
    rw [hq05] at h05
    rw [hq14] at h14
    rw [hq23] at h23
    linarith
  · exact ⟨kFourRelabelFTT, by rw [linkWordOf_relabelDesign, hword]; decide⟩
  · exact ⟨kFourRelabelTFF, by rw [linkWordOf_relabelDesign, hword]; decide⟩
  · exfalso
    have h05 : kFourAdjReading point.mass 0 5 < 0 := of_decide_eq_true hb05
    have h14 : ¬ kFourAdjReading point.mass 1 4 < 0 := of_decide_eq_false hb14
    have h23 : kFourAdjReading point.mass 2 3 < 0 := of_decide_eq_true hb23
    rw [hq05] at h05
    rw [hq14] at h14
    rw [hq23] at h23
    linarith
  · exact ⟨kFourRelabelTTF, by rw [linkWordOf_relabelDesign, hword]; decide⟩
  · exact ⟨kFourRelabelTTT, by rw [linkWordOf_relabelDesign, hword]; decide⟩

/-! ## 7. The nonzero pairings at a chart point -/

/-- **THE NONZERO PAIRINGS OF A `K4` CHART DESIGN.** A chart design has fifteen nonzero pairings
if and only if no two of the three bridge products `X = m_0 m_5`, `Y = m_1 m_4` and
`Z = m_2 m_3` are equal. At each chart point, the twelve pairings of adjacent edges are not
zero. -/
theorem kFourChartDesign_nonvanishing_iff (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1) :
    (∀ c d : Fin 6, c ≠ d → atomPairing (kFourChartDesign point hR) c d ≠ 0)
      ↔ (point.mass 1 * point.mass 4 ≠ point.mass 2 * point.mass 3
          ∧ point.mass 0 * point.mass 5 ≠ point.mass 2 * point.mass 3
          ∧ point.mass 0 * point.mass 5 ≠ point.mass 1 * point.mass 4) := by
  have hpair : ∀ c d : Fin 6,
      atomPairing (kFourChartDesign point hR) c d ≠ 0 ↔ kFourAdjReading point.mass c d ≠ 0 := by
    intro c d
    rw [atomPairing_kFourChartDesign point hR c d, mul_ne_zero_iff,
      and_iff_right (kFourPairingFactor_pos point c d).ne']
  have hm : ∀ label, 0 < point.mass label := point.mass_pos
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  have h4 := hm 4
  have h5 := hm 5
  constructor
  · intro hnonzero
    refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
    · have := (hpair 0 5).mp (hnonzero 0 5 (by decide))
      rw [kFourAdjReading_zero_five, heq, sub_self] at this
      exact this rfl
    · have := (hpair 1 4).mp (hnonzero 1 4 (by decide))
      rw [kFourAdjReading_one_four, heq, sub_self] at this
      exact this rfl
    · have := (hpair 2 3).mp (hnonzero 2 3 (by decide))
      rw [kFourAdjReading_two_three, heq, sub_self] at this
      exact this rfl
  · rintro ⟨hYZ, hXZ, hXY⟩ c d hcd
    rw [hpair]
    have hYZ' : point.mass 1 * point.mass 4 - point.mass 2 * point.mass 3 ≠ 0 :=
      sub_ne_zero.mpr hYZ
    have hXZ' : point.mass 0 * point.mass 5 - point.mass 2 * point.mass 3 ≠ 0 :=
      sub_ne_zero.mpr hXZ
    have hXY' : point.mass 0 * point.mass 5 - point.mass 1 * point.mass 4 ≠ 0 :=
      sub_ne_zero.mpr hXY
    rw [kFourAdjReading_eq_table]
    fin_cases c <;> fin_cases d <;> simp [kFourAdjTable] at hcd ⊢ <;>
      first
        | exact hYZ'
        | exact hXZ'
        | exact hXY'
        | (intro hzero
           nlinarith [mul_pos h0 h1, mul_pos h0 h2, mul_pos h0 h3, mul_pos h0 h4,
            mul_pos h0 h5, mul_pos h1 h2, mul_pos h1 h3, mul_pos h1 h4, mul_pos h1 h5,
            mul_pos h2 h3, mul_pos h2 h4, mul_pos h2 h5, mul_pos h3 h4, mul_pos h3 h5,
            mul_pos h4 h5])

/-! ## 8. The class statement at `58` contains the fixed-graph statement on `K4` -/

/-- **THE CLASS STATEMENT AT `58` GIVES A DOMINATING TRIPLE AT EACH `K4` CHART DESIGN WITH
NONZERO PAIRINGS.** The chart design is in the class of `58`
(`Gtz.kFourChartDesign_classFiftyEight`). Its pairings are not zero when no two bridge products
are equal (`Gtz.kFourChartDesign_nonvanishing_iff`). -/
theorem dominates_kFourChartDesign_of_classDominatorStatement
    (hclass : ClassDominatorStatement 58) (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (hbridge : point.mass 1 * point.mass 4 ≠ point.mass 2 * point.mass 3
      ∧ point.mass 0 * point.mass 5 ≠ point.mass 2 * point.mass 3
      ∧ point.mass 0 * point.mass 5 ≠ point.mass 1 * point.mass 4) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates (kFourChartDesign point hR) C :=
  hclass _ ((kFourChartDesign_nonvanishing_iff point hR).mpr hbridge)
    (kFourChartDesign_classFiftyEight point hR)

/-- **THE SAME CONCLUSION FROM THE PINNED TIES OF THE CLASS.** The per-class reduction
`Gtz.classDominatorStatement_of_noPrimitivePinnedTieOnClass` gives the class statement at
`58`. -/
theorem dominates_kFourChartDesign_of_noPrimitivePinnedTieOnClass
    (hpin : NoPrimitivePinnedTieOnClass 58) (point : DirectionChartPoint 6)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * kFourMassMoment point.mass * R = 1)
    (hbridge : point.mass 1 * point.mass 4 ≠ point.mass 2 * point.mass 3
      ∧ point.mass 0 * point.mass 5 ≠ point.mass 2 * point.mass 3
      ∧ point.mass 0 * point.mass 5 ≠ point.mass 1 * point.mass 4) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates (kFourChartDesign point hR) C :=
  dominates_kFourChartDesign_of_classDominatorStatement
    (classDominatorStatement_of_noPrimitivePinnedTieOnClass 58 hpin) point hR hbridge

end Gtz
