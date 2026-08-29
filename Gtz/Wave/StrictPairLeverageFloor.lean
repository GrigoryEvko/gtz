/-
# The strict-pair leverage floor and its deflation transport

The landed row law reads `sum_c t_c m_ac = l_a - 2`, with the diagonal term
`m_aa = 1 - 2 l_a`.  When the pair minors at one atom are all positive the
off-diagonal part is positive, and the row law gives the weighted floor

```
  l_a (1 + 2 t_a) > 2 + t_a.
```

At uniform weight this is the landed `5/8` excess floor.  In the deflated
frame of the heavy-atom deflation the leverage of the erased atom is
`l_e = |v|^2 / ((1-t) + t |v|^2)`, and the floor transports to

```
  |v|^2 (1 + t) > 2 + t.
```

The module also lands the shared-pair identity of the deflated frame: the
image of the gap of a triple through a pair is the mixed gap of that pair,
plus the atom matrix of the third atom, minus the atom matrix of the erased
atom.
-/
import Gtz.Wave.FiniteDeflationPairMinor
import Gtz.Wave.InsertionDowndateLedger

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-! ## The row-law floor -/

/-- The diagonal pair minor of an atom, in leverage form. -/
theorem pairGapMinor_diag_eq_one_sub_two_leverage (a : Fin 3 → ℝ) :
    pairGapMinor a a = 1 - 2 * leverageOf a := by
  rw [pairGapMinor, ← leverageOf_eq_dotProduct]
  ring

/-- **THE WEIGHTED LEVERAGE FLOOR.**  Positive pair minors at one atom force
`l_a (1 + 2 t_a) > 2 + t_a`. -/
theorem two_add_weight_lt_leverage_mul_of_strictPairs {m : ℕ}
    (D : WeightedDesign m 3) (hm : 2 ≤ m) (a : Fin m)
    (hpairs : ∀ c, c ≠ a → 0 < pairGapMinor (D.atom a) (D.atom c)) :
    2 + D.weight a < leverageOf (D.atom a) * (1 + 2 * D.weight a) := by
  have hrow := sum_weight_mul_pairGapMinor D a
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
    (fun c => D.weight c * pairGapMinor (D.atom a) (D.atom c)) (Finset.mem_univ a)
  rw [hrow] at hsplit
  have hdiag : D.weight a * pairGapMinor (D.atom a) (D.atom a)
      = D.weight a * (1 - 2 * leverageOf (D.atom a)) := by
    rw [pairGapMinor_diag_eq_one_sub_two_leverage]
  rw [hdiag] at hsplit
  obtain ⟨other, hother⟩ := Fintype.exists_ne_of_one_lt_card
    (by simp only [Fintype.card_fin]; omega) a
  have hnonempty : ((Finset.univ : Finset (Fin m)).erase a).Nonempty :=
    ⟨other, Finset.mem_erase.mpr ⟨hother, Finset.mem_univ other⟩⟩
  have hoff : 0 < ∑ c ∈ (Finset.univ : Finset (Fin m)).erase a,
      D.weight c * pairGapMinor (D.atom a) (D.atom c) := by
    refine Finset.sum_pos (fun c hc => ?_) hnonempty
    exact mul_pos (D.weight_pos c) (hpairs c (Finset.ne_of_mem_erase hc))
  have hkey : leverageOf (D.atom a) * (1 + 2 * D.weight a) - (2 + D.weight a)
      = ∑ c ∈ (Finset.univ : Finset (Fin m)).erase a,
          D.weight c * pairGapMinor (D.atom a) (D.atom c) := by
    linear_combination -hsplit
  linarith

/-- The floor as a ratio: `l_a > (2 + t_a)/(1 + 2 t_a)`. -/
theorem leverage_floor_of_strictPairs {m : ℕ}
    (D : WeightedDesign m 3) (hm : 2 ≤ m) (a : Fin m)
    (hpairs : ∀ c, c ≠ a → 0 < pairGapMinor (D.atom a) (D.atom c)) :
    (2 + D.weight a) / (1 + 2 * D.weight a) < leverageOf (D.atom a) := by
  have hpos : 0 < 1 + 2 * D.weight a := by linarith [D.weight_pos a]
  rw [div_lt_iff₀ hpos]
  exact two_add_weight_lt_leverage_mul_of_strictPairs D hm a hpairs

/-! ## Transport to the deflated frame -/

/-- The leverage of the erased atom, read through the deflated radius. -/
theorem leverage_dropped_eq_deflated_ratio {atoms : ℕ}
    (design : WeightedDesign (atoms + 1) 3) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (hatoms : 1 ≤ atoms) :
    leverageOf (design.atom dropped)
      = leverageOf (deflatedDroppedAtom design dropped congruence)
          / ((1 - design.weight dropped)
              + design.weight dropped
                * leverageOf (deflatedDroppedAtom design dropped congruence)) := by
  have hpair := deflatedFrameVector_invMetric_pairing
    design dropped congruence hunit hslack hcongruence
    (design.atom dropped) (design.atom dropped)
  have hframe : deflatedFrameVector design dropped congruence (design.atom dropped)
      = deflatedDroppedAtom design dropped congruence := rfl
  rw [hframe] at hpair
  have hread := finiteDeflationMetric_reading_inserted
    (design.weight_pos dropped).le (weight_lt_one design (by omega) dropped)
    (deflatedDroppedAtom design dropped congruence)
  rw [hread, finiteDeflationMetricDenom] at hpair
  rw [leverageOf_eq_dotProduct, ← hpair]

/-- **THE DEFLATED RADIUS FLOOR.**  Positive pair minors at the erased atom
force `|v|^2 (1 + t) > 2 + t` in the deflated frame. -/
theorem two_add_weight_lt_deflatedLeverage_mul_of_strictPairs {atoms : ℕ}
    (design : WeightedDesign (atoms + 1) 3) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin 3) (Fin 3) ℝ) (hunit : IsUnit congruence.det)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1) (hatoms : 1 ≤ atoms)
    (hpairs : ∀ c, c ≠ dropped → 0 < pairGapMinor (design.atom dropped) (design.atom c)) :
    2 + design.weight dropped
      < leverageOf (deflatedDroppedAtom design dropped congruence)
          * (1 + design.weight dropped) := by
  set t := design.weight dropped with ht
  set radius := leverageOf (deflatedDroppedAtom design dropped congruence) with hradius
  have hfloor := two_add_weight_lt_leverage_mul_of_strictPairs design (by omega) dropped hpairs
  rw [leverage_dropped_eq_deflated_ratio design dropped congruence hunit hslack hcongruence hatoms]
    at hfloor
  have hradiusNonneg : 0 ≤ radius := by
    rw [hradius, leverageOf_eq_dotProduct]
    exact dotProduct_self_nonneg _
  have hdenom : 0 < (1 - t) + t * radius := by
    have hprod : 0 ≤ t * radius := mul_nonneg (design.weight_pos dropped).le hradiusNonneg
    linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hdenom] at hfloor
  have hproduct : 0 < (1 - t) * (radius * (1 + t) - (2 + t)) := by
    nlinarith [hfloor]
  have hfactor := (mul_pos_iff_of_pos_left hslack).mp hproduct
  linarith

/-! ## The shared-pair identity of the deflated frame -/

/-- **THE SHARED-PAIR IDENTITY.**  The image of the gap of a triple through a
pair is the mixed gap of that pair, plus the atom matrix of the third atom,
minus the atom matrix of the erased atom.  When the triple is a weak
dominator and the mixed triple is an enemy, this is `M = N + w w^T - v v^T`. -/
theorem smul_congr_tripleGap_eq_mixedGap_add_atom_sub_atom {atoms : ℕ}
    (design : WeightedDesign (atoms + 1) 3) (dropped : Fin (atoms + 1))
    (congruence : Matrix (Fin 3) (Fin 3) ℝ)
    (hslack : (0 : ℝ) < 1 - design.weight dropped)
    (hcongruence : congruenceᵀ
      * (1 - design.weight dropped • atomMatrix (design.atom dropped))
      * congruence = 1)
    (pairSet : Finset (Fin atoms)) (third : Fin atoms) (hthird : third ∉ pairSet) :
    (1 - design.weight dropped) •
        (congruenceᵀ
          * (subsetSum design ((insert third pairSet).image dropped.succAbove) - 1)
          * congruence)
      = finiteDeflationMixedGap
            (subsetSum (deflatedDesign design dropped congruence hslack hcongruence) pairSet)
            (design.weight dropped) (deflatedDroppedAtom design dropped congruence)
          + atomMatrix ((deflatedDesign design dropped congruence hslack hcongruence).atom third)
          - atomMatrix (deflatedDroppedAtom design dropped congruence) := by
  rw [smul_congr_originalGap_eq_deflatedGap_add_rankOneDefect
    design dropped congruence hslack hcongruence (insert third pairSet)]
  have hsum : subsetSum (deflatedDesign design dropped congruence hslack hcongruence)
        (insert third pairSet)
      = subsetSum (deflatedDesign design dropped congruence hslack hcongruence) pairSet
          + atomMatrix ((deflatedDesign design dropped congruence hslack hcongruence).atom third) := by
    rw [subsetSum, Finset.sum_insert hthird, ← subsetSum]
    abel
  rw [hsum, finiteDeflationMixedGap]
  module

end Gtz
