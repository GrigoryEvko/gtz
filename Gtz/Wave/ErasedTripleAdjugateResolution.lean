/-
# The erased-triple adjugate resolution

The full triple-adjugate resolution sums over every atom.  This module keeps
one atom `e` out of every triple.  The remaining five weighted atoms have
moment

```
  I - t_e g_e g_e^T.
```

At rank three the adjugate of this rank-one downdate is exactly

```
  (1 - t_e |g_e|^2) I + t_e g_e g_e^T.
```

Consequently the ten weighted triples avoiding `e` resolve three copies of
that anisotropic form.  In every direction, one erased triple therefore
captures at least three tenths of the form.  Every statement is valid for an
arbitrary weighted `(6,3)` design: no tie, primitivity, heaviness, or minor
hypothesis is used.
-/
import Gtz.Wave.PairMinorTarget
import Gtz.Wave.SpikeFaceLimitTie

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## 1. The atom-family resolution before Parseval -/

/-- **THE TRIPLE-ADJUGATE RESOLUTION FOR AN ARBITRARY ATOM FAMILY.**

For `m` vectors with arbitrary real coefficients, the adjugates of all
three-subset sums total `m - 2` copies of the adjugate of the full sum.  This
is the second-compound counting identity before Parseval is imposed. -/
theorem sum_adjugate_powersetCard_three_atomFamily {m : ℕ}
    (measure : Fin m → ℝ) (vec : Fin m → Fin 3 → ℝ) :
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
        (∑ c ∈ T, measure c • atomMatrix (vec c)).adjugate
      = (m - 2) •
          (∑ c : Fin m, measure c • atomMatrix (vec c)).adjugate := by
  classical
  let pairTerm : Fin m → Fin m → Matrix (Fin 3) (Fin 3) ℝ :=
    fun c d => (measure c * measure d) • atomMatrix (atomWedge (vec c) (vec d))
  have hdiag : ∀ c : Fin m, pairTerm c c = 0 := by
    intro c
    dsimp only [pairTerm]
    rw [atomWedge_self]
    simp [atomMatrix]
  have hper : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
      (∑ c ∈ T, measure c • atomMatrix (vec c)).adjugate
        = (2 : ℝ)⁻¹ • ∑ c ∈ T, ∑ d ∈ T, pairTerm c d := by
    intro T _
    exact adjugate_sum_smul_atomMatrix T measure vec
  calc
    ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
          (∑ c ∈ T, measure c • atomMatrix (vec c)).adjugate
        = (2 : ℝ)⁻¹ •
            ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard 3,
              ∑ c ∈ T, ∑ d ∈ T, pairTerm c d := by
            rw [Finset.sum_congr rfl hper, ← Finset.smul_sum]
    _ = (2 : ℝ)⁻¹ • ((m - 2) • ∑ c : Fin m, ∑ d : Fin m, pairTerm c d) := by
          rw [sum_powersetCard_three_pairSum pairTerm hdiag]
    _ = (m - 2) •
          ((2 : ℝ)⁻¹ • ∑ c : Fin m, ∑ d : Fin m, pairTerm c d) := by
          rw [← Nat.cast_smul_eq_nsmul (R := ℝ) (m - 2)
            (∑ c : Fin m, ∑ d : Fin m, pairTerm c d),
            ← Nat.cast_smul_eq_nsmul (R := ℝ) (m - 2)
              ((2 : ℝ)⁻¹ • ∑ c : Fin m, ∑ d : Fin m, pairTerm c d)]
          simp only [smul_smul]
          congr 1
          ring
    _ = (m - 2) •
          (∑ c : Fin m, measure c • atomMatrix (vec c)).adjugate := by
          rw [adjugate_sum_smul_atomMatrix]

/-! ## 2. The rank-one downdate -/

/-- **THE ADJUGATE OF A RANK-ONE PARSEVAL DEFECT.** -/
theorem adjugate_one_sub_smul_atomMatrix (scale : ℝ) (vec : Fin 3 → ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - scale • atomMatrix vec).adjugate
      = (1 - scale * (vec ⬝ᵥ vec)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          + scale • atomMatrix vec := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [Matrix.adjugate_fin_three, atomMatrix, Matrix.vecMulVec_apply,
      dotProduct, Fin.sum_univ_three] <;> ring

/-- The five atoms different from `e`, indexed by `Fin.succAbove`, have the
rank-one Parseval-defect moment. -/
theorem sum_weightedAtom_away_six_three (D : WeightedDesign 6 3) (e : Fin 6) :
    ∑ j : Fin 5,
        D.weight (e.succAbove j) • atomMatrix (D.atom (e.succAbove j))
      = 1 - D.weight e • atomMatrix (D.atom e) := by
  rw [← sum_erase_eq_sum_succAbove
    (fun i => D.weight i • atomMatrix (D.atom i)) e]
  have hparseval := D.isParseval
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)] at hparseval
  exact eq_sub_of_add_eq (by simpa [add_comm] using hparseval)

/-! ## 3. The erased `(6,3)` resolution and its covering consequence -/

/-- **THE ERASED-TRIPLE ADJUGATE RESOLUTION AT `(6,3)`.**

The ten weighted triples avoiding `e` total three copies of the anisotropic
rank-one-defect adjugate. -/
theorem sum_adjugate_weightedTriple_away_six_three
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
        (∑ j ∈ T, D.weight (e.succAbove j) •
          atomMatrix (D.atom (e.succAbove j))).adjugate
      = (3 : ℕ) •
          ((1 - D.weight e * leverageOf (D.atom e)) •
              (1 : Matrix (Fin 3) (Fin 3) ℝ)
            + D.weight e • atomMatrix (D.atom e)) := by
  rw [sum_adjugate_powersetCard_three_atomFamily,
    sum_weightedAtom_away_six_three,
    adjugate_one_sub_smul_atomMatrix, leverageOf_eq_dotProduct]

/-- The scalar reading of the erased resolution in an arbitrary direction. -/
theorem sum_dotProduct_adjugate_weightedTriple_away_six_three
    (D : WeightedDesign 6 3) (e : Fin 6) (probe : Fin 3 → ℝ) :
    ∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
        probe ⬝ᵥ ((∑ j ∈ T, D.weight (e.succAbove j) •
          atomMatrix (D.atom (e.succAbove j))).adjugate *ᵥ probe)
      = 3 * ((1 - D.weight e * leverageOf (D.atom e)) * (probe ⬝ᵥ probe)
          + D.weight e * (D.atom e ⬝ᵥ probe) ^ 2) := by
  classical
  have hread : probe ⬝ᵥ
      ((∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
          (∑ j ∈ T, D.weight (e.succAbove j) •
            atomMatrix (D.atom (e.succAbove j))).adjugate) *ᵥ probe)
      = ∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
          probe ⬝ᵥ ((∑ j ∈ T, D.weight (e.succAbove j) •
            atomMatrix (D.atom (e.succAbove j))).adjugate *ᵥ probe) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [← hread, sum_adjugate_weightedTriple_away_six_three,
    ← Nat.cast_smul_eq_nsmul (R := ℝ) 3]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_add, smul_eq_mul,
    dotProduct_atomMatrix_mulVec, leverageOf_eq_dotProduct,
    Nat.cast_ofNat]

/-- **THE ANISOTROPIC THREE-TENTHS COVERING.**

For every atom `e` and every direction, one weighted triple avoiding `e`
captures at least three tenths of the exact defect-adjugate quadratic form.
No sign assumption on `1 - t_e |g_e|²` is needed for the identity; for a
weighted design it is nonnegative by the ordinary share bound. -/
theorem exists_triple_away_adjugate_reading_ge_six_three
    (D : WeightedDesign 6 3) (e : Fin 6) (probe : Fin 3 → ℝ) :
    ∃ T : Finset (Fin 5), T.card = 3 ∧
      (3 / 10 : ℝ) *
          ((1 - D.weight e * leverageOf (D.atom e)) * (probe ⬝ᵥ probe)
            + D.weight e * (D.atom e ⬝ᵥ probe) ^ 2)
        ≤ probe ⬝ᵥ ((∑ j ∈ T, D.weight (e.succAbove j) •
          atomMatrix (D.atom (e.succAbove j))).adjugate *ᵥ probe) := by
  classical
  let family := (Finset.univ : Finset (Fin 5)).powersetCard 3
  have hfamilyNonempty : family.Nonempty :=
    Finset.powersetCard_nonempty.mpr (by norm_num)
  have hfamilyCard : family.card = 10 := by
    dsimp only [family]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    norm_num [Nat.choose]
  let floorValue : ℝ := (3 / 10 : ℝ) *
      ((1 - D.weight e * leverageOf (D.atom e)) * (probe ⬝ᵥ probe)
        + D.weight e * (D.atom e ⬝ᵥ probe) ^ 2)
  have hsumFloor : ∑ _T ∈ family, floorValue
      = 3 * ((1 - D.weight e * leverageOf (D.atom e)) * (probe ⬝ᵥ probe)
          + D.weight e * (D.atom e ⬝ᵥ probe) ^ 2) := by
    rw [Finset.sum_const, hfamilyCard, nsmul_eq_mul]
    dsimp only [floorValue]
    ring
  let reading : Finset (Fin 5) → ℝ := fun T =>
    probe ⬝ᵥ ((∑ j ∈ T, D.weight (e.succAbove j) •
      atomMatrix (D.atom (e.succAbove j))).adjugate *ᵥ probe)
  have hsumReading : ∑ T ∈ family, reading T
      = 3 * ((1 - D.weight e * leverageOf (D.atom e)) * (probe ⬝ᵥ probe)
          + D.weight e * (D.atom e ⬝ᵥ probe) ^ 2) := by
    dsimp only [family, reading]
    exact sum_dotProduct_adjugate_weightedTriple_away_six_three D e probe
  obtain ⟨T, hTmem, hTread⟩ := Finset.exists_le_of_sum_le
    (f := fun _T => floorValue) (g := reading) hfamilyNonempty (by
      rw [hsumFloor, hsumReading])
  refine ⟨T, (Finset.mem_powersetCard.mp hTmem).2, ?_⟩
  simpa only [floorValue, reading] using hTread

/-! ## 4. A direction-free second-invariant selection -/

/-- The traces of the ten erased triple adjugates have the exact total
`3 * (3 - 2 * share_e)`.  Equivalently, this is the sum of the second
elementary symmetric functions of the ten weighted triple moments. -/
theorem sum_trace_adjugate_weightedTriple_away_six_three
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
        Matrix.trace ((∑ j ∈ T, D.weight (e.succAbove j) •
          atomMatrix (D.atom (e.succAbove j))).adjugate)
      = 3 * (3 - 2 * (D.weight e * leverageOf (D.atom e))) := by
  have hmatrix := congrArg Matrix.trace
    (sum_adjugate_weightedTriple_away_six_three D e)
  rw [Matrix.trace_sum] at hmatrix
  rw [← Nat.cast_smul_eq_nsmul (R := ℝ) 3] at hmatrix
  simp only [Matrix.trace_smul, Matrix.trace_add, trace_atomMatrix,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at hmatrix
  nlinarith

/-- **EVERY ERASURE LEAVES A TRIPLE WITH LARGE SECOND INVARIANT.**

For each erased atom, some weighted triple among the other five has adjugate
trace at least `3/10 * (3 - 2 share_e)`, hence at least `3/10`.  The latter
uniform constant uses only the universal Parseval share bound. -/
theorem exists_triple_away_trace_adjugate_ge_six_three
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∃ T : Finset (Fin 5), T.card = 3
      ∧ (3 / 10 : ℝ) * (3 - 2 * (D.weight e * leverageOf (D.atom e)))
          ≤ Matrix.trace ((∑ j ∈ T, D.weight (e.succAbove j) •
            atomMatrix (D.atom (e.succAbove j))).adjugate)
      ∧ (3 / 10 : ℝ)
          ≤ Matrix.trace ((∑ j ∈ T, D.weight (e.succAbove j) •
            atomMatrix (D.atom (e.succAbove j))).adjugate) := by
  classical
  let family := (Finset.univ : Finset (Fin 5)).powersetCard 3
  have hfamilyNonempty : family.Nonempty :=
    Finset.powersetCard_nonempty.mpr (by norm_num)
  have hfamilyCard : family.card = 10 := by
    dsimp only [family]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    norm_num [Nat.choose]
  let floorValue : ℝ := (3 / 10 : ℝ) *
    (3 - 2 * (D.weight e * leverageOf (D.atom e)))
  let reading : Finset (Fin 5) → ℝ := fun T =>
    Matrix.trace ((∑ j ∈ T, D.weight (e.succAbove j) •
      atomMatrix (D.atom (e.succAbove j))).adjugate)
  have hsumFloor : ∑ _T ∈ family, floorValue
      = 3 * (3 - 2 * (D.weight e * leverageOf (D.atom e))) := by
    rw [Finset.sum_const, hfamilyCard, nsmul_eq_mul]
    dsimp only [floorValue]
    ring
  have hsumReading : ∑ T ∈ family, reading T
      = 3 * (3 - 2 * (D.weight e * leverageOf (D.atom e))) := by
    dsimp only [family, reading]
    exact sum_trace_adjugate_weightedTriple_away_six_three D e
  obtain ⟨T, hTmem, hTread⟩ := Finset.exists_le_of_sum_le
    (f := fun _T => floorValue) (g := reading) hfamilyNonempty (by
      rw [hsumFloor, hsumReading])
  have hshare := weighted_leverage_le_one D e
  have huniform : (3 / 10 : ℝ) ≤ floorValue := by
    dsimp only [floorValue]
    nlinarith
  refine ⟨T, (Finset.mem_powersetCard.mp hTmem).2, ?_, ?_⟩
  · simpa only [floorValue, reading] using hTread
  · exact huniform.trans (by simpa only [reading] using hTread)

/-! ## 5. The erased pair-area floor -/

/-- The weighted squared area of one ordered pair among the five atoms away
from `e`. -/
noncomputable def erasedPairWedgeEnergy (D : WeightedDesign 6 3) (e : Fin 6)
    (first second : Fin 5) : ℝ :=
  D.weight (e.succAbove first) * D.weight (e.succAbove second)
    * leverageOf (atomWedge (D.atom (e.succAbove first))
        (D.atom (e.succAbove second)))

/-- The twenty ordered pairs of distinct surviving labels. -/
def erasedOrderedOffDiagonalPairs : Finset (Fin 5 × Fin 5) :=
  (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun pair => pair.1 ≠ pair.2

theorem card_erasedOrderedOffDiagonalPairs :
    erasedOrderedOffDiagonalPairs.card = 20 := by
  decide

/-- **THE EXACT ERASED PAIR-AREA TOTAL.**

The twenty ordered weighted squared areas among the five surviving atoms
total twice `3 - 2 share_e`.  Thus the ten unordered pair areas total exactly
`3 - 2 share_e`. -/
theorem sum_erasedPairWedgeEnergy_six_three
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∑ pair ∈ erasedOrderedOffDiagonalPairs,
        erasedPairWedgeEnergy D e pair.1 pair.2
      = 2 * (3 - 2 * (D.weight e * leverageOf (D.atom e))) := by
  let measure : Fin 5 → ℝ := fun j => D.weight (e.succAbove j)
  let vec : Fin 5 → Fin 3 → ℝ := fun j => D.atom (e.succAbove j)
  have htraceAdj : Matrix.trace
      ((∑ j : Fin 5, measure j • atomMatrix (vec j)).adjugate)
        = 3 - 2 * (D.weight e * leverageOf (D.atom e)) := by
    rw [show (∑ j : Fin 5, measure j • atomMatrix (vec j))
        = 1 - D.weight e • atomMatrix (D.atom e) by
          simpa only [measure, vec] using sum_weightedAtom_away_six_three D e,
      adjugate_one_sub_smul_atomMatrix, Matrix.trace_add]
    simp only [Matrix.trace_smul, Matrix.trace_one, trace_atomMatrix,
      Fintype.card_fin, smul_eq_mul, leverageOf_eq_dotProduct]
    ring
  have hcompound := congrArg Matrix.trace
    (adjugate_sum_smul_atomMatrix (Finset.univ : Finset (Fin 5)) measure vec)
  simp only [Matrix.trace_smul, Matrix.trace_sum, trace_atomMatrix,
    smul_eq_mul] at hcompound
  have hordered : ∑ first : Fin 5, ∑ second : Fin 5,
      measure first * measure second
        * leverageOf (atomWedge (vec first) (vec second))
      = 2 * (3 - 2 * (D.weight e * leverageOf (D.atom e))) := by
    nlinarith [htraceAdj, hcompound]
  have hoffdiag :
      (∑ pair ∈ erasedOrderedOffDiagonalPairs,
          erasedPairWedgeEnergy D e pair.1 pair.2)
        = ∑ first : Fin 5, ∑ second : Fin 5,
            measure first * measure second
              * leverageOf (atomWedge (vec first) (vec second)) := by
    rw [erasedOrderedOffDiagonalPairs, Finset.sum_filter]
    rw [show (Finset.univ : Finset (Fin 5 × Fin 5))
        = (Finset.univ : Finset (Fin 5)) ×ˢ Finset.univ by ext pair; simp,
      Finset.sum_product]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    by_cases hne : first ≠ second
    · simp [hne, erasedPairWedgeEnergy, measure, vec]
    · have heq : first = second := not_ne_iff.mp hne
      subst second
      simp [measure, vec, atomWedge_self, leverageOf]
  rw [hoffdiag]
  exact hordered

/-- **EVERY ERASURE LEAVES A PAIR OF WEIGHTED AREA AT LEAST ONE TENTH.**

More precisely the pair has energy at least
`(3 - 2 share_e) / 10`; the universal share ceiling makes this at least
`1/10`.  This is a pair-level quantitative selection theorem at every
weighted `(6,3)` design. -/
theorem exists_pair_away_weighted_wedgeEnergy_ge_tenth
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∃ first second : Fin 5, first ≠ second
      ∧ (3 - 2 * (D.weight e * leverageOf (D.atom e))) / 10
          ≤ erasedPairWedgeEnergy D e first second
      ∧ (1 / 10 : ℝ) ≤ erasedPairWedgeEnergy D e first second := by
  let floorValue : ℝ :=
    (3 - 2 * (D.weight e * leverageOf (D.atom e))) / 10
  have hnonempty : erasedOrderedOffDiagonalPairs.Nonempty := by
    exact ⟨(0, 1), by simp [erasedOrderedOffDiagonalPairs]⟩
  have hsumFloor : ∑ _pair ∈ erasedOrderedOffDiagonalPairs, floorValue
      = 2 * (3 - 2 * (D.weight e * leverageOf (D.atom e))) := by
    rw [Finset.sum_const, card_erasedOrderedOffDiagonalPairs, nsmul_eq_mul]
    dsimp only [floorValue]
    ring
  let reading : Fin 5 × Fin 5 → ℝ := fun pair =>
    erasedPairWedgeEnergy D e pair.1 pair.2
  have hsumReading : ∑ pair ∈ erasedOrderedOffDiagonalPairs, reading pair
      = 2 * (3 - 2 * (D.weight e * leverageOf (D.atom e))) := by
    dsimp only [reading]
    exact sum_erasedPairWedgeEnergy_six_three D e
  obtain ⟨pair, hpairMem, hpairRead⟩ := Finset.exists_le_of_sum_le
    (f := fun _pair => floorValue) (g := reading) hnonempty (by
      rw [hsumFloor, hsumReading])
  have hne : pair.1 ≠ pair.2 := (Finset.mem_filter.mp hpairMem).2
  have hshare := weighted_leverage_le_one D e
  have htenth : (1 / 10 : ℝ) ≤ floorValue := by
    dsimp only [floorValue]
    nlinarith
  exact ⟨pair.1, pair.2, hne,
    by simpa only [floorValue, reading] using hpairRead,
    htenth.trans (by simpa only [reading] using hpairRead)⟩

/-! ## 6. Spending the area floor on the pair minor -/

/-- Lagrange's identity in the `atomWedge` vocabulary. -/
theorem leverageOf_atomWedge_eq (first second : Fin 3 → ℝ) :
    leverageOf (atomWedge first second)
      = leverageOf first * leverageOf second - (first ⬝ᵥ second) ^ 2 := by
  simp only [leverageOf, atomWedge, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- The squared wedge is the pair minor plus the two leverage excess terms. -/
theorem leverageOf_atomWedge_eq_pairGapMinor_add
    (first second : Fin 3 → ℝ) :
    leverageOf (atomWedge first second)
      = pairGapMinor first second + leverageOf first + leverageOf second - 1 := by
  rw [leverageOf_atomWedge_eq, pairGapMinor]
  ring

/-- **AN ERASED COMPLEMENT CONTAINS A QUANTITATIVELY ADMISSIBLE PAIR.**

For every erased atom `e`, some pair among the other five satisfies

```
  t_i t_j m_ij >= 1/10 - t_i - t_j + t_i t_j.
```

This is the one-tenth area floor with the two universal share ceilings spent
exactly.  It is an unconditional lower bound on a genuine pair gap minor. -/
theorem exists_pair_away_weighted_pairGapMinor_sharp_floor
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∃ first second : Fin 5, first ≠ second ∧
      (3 - 2 * (D.weight e * leverageOf (D.atom e))) / 10
          - D.weight (e.succAbove first)
          - D.weight (e.succAbove second)
          + D.weight (e.succAbove first) * D.weight (e.succAbove second)
        ≤ D.weight (e.succAbove first) * D.weight (e.succAbove second)
            * pairGapMinor (D.atom (e.succAbove first))
                (D.atom (e.succAbove second)) := by
  obtain ⟨first, second, hne, hsharp, _htenth⟩ :=
    exists_pair_away_weighted_wedgeEnergy_ge_tenth D e
  let firstLabel := e.succAbove first
  let secondLabel := e.succAbove second
  have hfirstWeight : 0 ≤ D.weight firstLabel := (D.weight_pos firstLabel).le
  have hsecondWeight : 0 ≤ D.weight secondLabel := (D.weight_pos secondLabel).le
  have hfirstShare := weighted_leverage_le_one D firstLabel
  have hsecondShare := weighted_leverage_le_one D secondLabel
  have hfirstSpent := mul_le_mul_of_nonneg_right hfirstShare hsecondWeight
  have hsecondSpent := mul_le_mul_of_nonneg_left hsecondShare hfirstWeight
  have henergy : erasedPairWedgeEnergy D e first second
      = D.weight firstLabel * D.weight secondLabel
          * (pairGapMinor (D.atom firstLabel) (D.atom secondLabel)
            + leverageOf (D.atom firstLabel) + leverageOf (D.atom secondLabel) - 1) := by
    rw [erasedPairWedgeEnergy, leverageOf_atomWedge_eq_pairGapMinor_add]
  refine ⟨first, second, hne, ?_⟩
  change (3 - 2 * (D.weight e * leverageOf (D.atom e))) / 10
      - D.weight firstLabel - D.weight secondLabel
      + D.weight firstLabel * D.weight secondLabel
    ≤ D.weight firstLabel * D.weight secondLabel
      * pairGapMinor (D.atom firstLabel) (D.atom secondLabel)
  change (3 - 2 * (D.weight e * leverageOf (D.atom e))) / 10
      ≤ erasedPairWedgeEnergy D e first second at hsharp
  rw [henergy] at hsharp
  nlinarith

/-- The share-free one-tenth corollary of the sharp pair-minor floor. -/
theorem exists_pair_away_weighted_pairGapMinor_floor
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∃ first second : Fin 5, first ≠ second ∧
      (1 / 10 : ℝ) - D.weight (e.succAbove first)
          - D.weight (e.succAbove second)
          + D.weight (e.succAbove first) * D.weight (e.succAbove second)
        ≤ D.weight (e.succAbove first) * D.weight (e.succAbove second)
            * pairGapMinor (D.atom (e.succAbove first))
                (D.atom (e.succAbove second)) := by
  obtain ⟨first, second, hne, _hsharp, htenth⟩ :=
    exists_pair_away_weighted_wedgeEnergy_ge_tenth D e
  let firstLabel := e.succAbove first
  let secondLabel := e.succAbove second
  have hfirstWeight : 0 ≤ D.weight firstLabel := (D.weight_pos firstLabel).le
  have hsecondWeight : 0 ≤ D.weight secondLabel := (D.weight_pos secondLabel).le
  have hfirstShare := weighted_leverage_le_one D firstLabel
  have hsecondShare := weighted_leverage_le_one D secondLabel
  have hfirstSpent := mul_le_mul_of_nonneg_right hfirstShare hsecondWeight
  have hsecondSpent := mul_le_mul_of_nonneg_left hsecondShare hfirstWeight
  have henergy : erasedPairWedgeEnergy D e first second
      = D.weight firstLabel * D.weight secondLabel
          * (pairGapMinor (D.atom firstLabel) (D.atom secondLabel)
            + leverageOf (D.atom firstLabel) + leverageOf (D.atom secondLabel) - 1) := by
    rw [erasedPairWedgeEnergy, leverageOf_atomWedge_eq_pairGapMinor_add]
  refine ⟨first, second, hne, ?_⟩
  change (1 / 10 : ℝ) - D.weight firstLabel - D.weight secondLabel
      + D.weight firstLabel * D.weight secondLabel
    ≤ D.weight firstLabel * D.weight secondLabel
      * pairGapMinor (D.atom firstLabel) (D.atom secondLabel)
  change (1 / 10 : ℝ) ≤ erasedPairWedgeEnergy D e first second at htenth
  rw [henergy] at htenth
  nlinarith

/-- If the selected complementary pair is not strictly admissible, its two
weights must already cover one tenth in the union-mass expression
`t_i + t_j - t_i t_j`. -/
theorem exists_pair_away_pairGapMinor_pos_or_weightUnion_ge_tenth
    (D : WeightedDesign 6 3) (e : Fin 6) :
    ∃ first second : Fin 5, first ≠ second ∧
      (0 < pairGapMinor (D.atom (e.succAbove first))
          (D.atom (e.succAbove second))
        ∨ (1 / 10 : ℝ) ≤ D.weight (e.succAbove first)
            + D.weight (e.succAbove second)
            - D.weight (e.succAbove first) * D.weight (e.succAbove second)) := by
  obtain ⟨first, second, hne, hfloor⟩ :=
    exists_pair_away_weighted_pairGapMinor_floor D e
  refine ⟨first, second, hne, ?_⟩
  by_cases hpos : 0 < pairGapMinor (D.atom (e.succAbove first))
      (D.atom (e.succAbove second))
  · exact Or.inl hpos
  · right
    have hminorNonpos : pairGapMinor (D.atom (e.succAbove first))
        (D.atom (e.succAbove second)) ≤ 0 := not_lt.mp hpos
    have hweights : 0 ≤ D.weight (e.succAbove first)
        * D.weight (e.succAbove second) :=
      mul_nonneg (D.weight_pos _).le (D.weight_pos _).le
    have hproductNonpos := mul_nonpos_of_nonneg_of_nonpos hweights hminorNonpos
    nlinarith

end Gtz
