import Gtz.Wave.SymmetricCollapseFarRegion
import Gtz.Design.PrimitiveTightClassification

/-!
# The circuit slice of the Klein-symmetric family

The family has one circuit invariant, `wq bp an - wn bq ap`.  Where it vanishes,
four triples are dependent, and the dependent pattern is exactly the `K4`
circuit incidence of the three-branch atlas
(`primitiveTie_enemy_or_partialShell_or_kFourIncidence`): the independent
triple `{w, b, a}`, the three circuits `{w, b, e}`, `{w, a, f}`, `{b, a, g}`, and
the complement `{e, f, g}`.  Every other completion of the three pairs is
independent.

In the scaled chart the slice is the relation
`(1/2 - q)(1/2 - ta A) Z = (1/2 - ta Z) q A` with `q = tb bq^2`, `A = ap^2`,
`Z = an^2`.  The singular point `(A, Z, q) = (2, 1, 1/6)` at `ta -> 0` satisfies
it.  So the `K4` branch of the atlas meets the family along this slice, and the
local kill of the family says that the slice carries no tie at light weights.
-/

namespace Gtz

namespace SymmetricCollapseData

variable (d : SymmetricCollapseData)

/-- The circuit invariant of the family. -/
noncomputable def circuitInvariant : ℝ := d.wq * d.bp * d.an - d.wn * d.bq * d.ap

theorem atom_zero : d.atom 0 = ![0, d.wq, d.wn] := rfl
theorem atom_one : d.atom 1 = ![0, d.wq, -d.wn] := rfl
theorem atom_two : d.atom 2 = ![d.bp, d.bq, 0] := rfl
theorem atom_three : d.atom 3 = ![d.bp, -d.bq, 0] := rfl
theorem atom_four : d.atom 4 = ![d.ap, 0, d.an] := rfl
theorem atom_five : d.atom 5 = ![d.ap, 0, -d.an] := rfl

/-- The three circuits of the slice, and the brackets of the independent triple. -/
theorem bracket_w_b_e : tripleBracket (d.atom 0) (d.atom 2) (d.atom 5) = d.circuitInvariant := by
  rw [tripleBracket_eq, atom_zero, atom_two, atom_five]
  simp [circuitInvariant]
  ring

theorem bracket_w_a_f : tripleBracket (d.atom 0) (d.atom 4) (d.atom 3) = d.circuitInvariant := by
  rw [tripleBracket_eq, atom_zero, atom_four, atom_three]
  simp [circuitInvariant]
  ring

theorem bracket_b_a_g : tripleBracket (d.atom 2) (d.atom 4) (d.atom 1) = -d.circuitInvariant := by
  rw [tripleBracket_eq, atom_two, atom_four, atom_one]
  simp [circuitInvariant]
  ring

theorem bracket_w_b_a : tripleBracket (d.atom 0) (d.atom 2) (d.atom 4)
    = -(d.wq * d.bp * d.an + d.wn * d.bq * d.ap) := by
  rw [tripleBracket_eq, atom_zero, atom_two, atom_four]
  simp
  ring

theorem bracket_w_b_g : tripleBracket (d.atom 0) (d.atom 2) (d.atom 1) = 2 * d.wq * d.bp * d.wn := by
  rw [tripleBracket_eq, atom_zero, atom_two, atom_one]
  simp
  ring

theorem bracket_w_b_f : tripleBracket (d.atom 0) (d.atom 2) (d.atom 3) = -(2 * d.bp * d.bq * d.wn) := by
  rw [tripleBracket_eq, atom_zero, atom_two, atom_three]
  simp
  ring

theorem bracket_w_a_g : tripleBracket (d.atom 0) (d.atom 4) (d.atom 1) = 2 * d.wq * d.ap * d.wn := by
  rw [tripleBracket_eq, atom_zero, atom_four, atom_one]
  simp
  ring

theorem bracket_w_a_b : tripleBracket (d.atom 0) (d.atom 4) (d.atom 2)
    = d.wq * d.bp * d.an + d.wn * d.bq * d.ap := by
  rw [tripleBracket_eq, atom_zero, atom_four, atom_two]
  simp
  ring

theorem bracket_w_a_e : tripleBracket (d.atom 0) (d.atom 4) (d.atom 5) = 2 * d.wq * d.ap * d.an := by
  rw [tripleBracket_eq, atom_zero, atom_four, atom_five]
  simp
  ring

theorem bracket_b_a_w : tripleBracket (d.atom 2) (d.atom 4) (d.atom 0)
    = -(d.wq * d.bp * d.an + d.wn * d.bq * d.ap) := by
  rw [tripleBracket_eq, atom_two, atom_four, atom_zero]
  simp
  ring

theorem bracket_b_a_f : tripleBracket (d.atom 2) (d.atom 4) (d.atom 3) = 2 * d.bp * d.bq * d.an := by
  rw [tripleBracket_eq, atom_two, atom_four, atom_three]
  simp
  ring

theorem bracket_b_a_e : tripleBracket (d.atom 2) (d.atom 4) (d.atom 5) = 2 * d.bq * d.ap * d.an := by
  rw [tripleBracket_eq, atom_two, atom_four, atom_five]
  simp
  ring

theorem fin_six_cases (other : Fin 6) :
    other = 0 ∨ other = 1 ∨ other = 2 ∨ other = 3 ∨ other = 4 ∨ other = 5 := by
  revert other
  decide

/-- **THE CIRCUIT SLICE CARRIES THE `K4` INCIDENCE.**  With all six parameters
nonzero and the circuit invariant zero, the triple `{w, b, a}` is independent,
its three pair completions `{w,b,e}`, `{w,a,f}`, `{b,a,g}` are circuits, and every
other completion of the three pairs is independent. -/
theorem kFourIncidence_of_circuitInvariant_eq_zero (h : d.circuitInvariant = 0)
    (hwq : d.wq ≠ 0) (hwn : d.wn ≠ 0) (hbp : d.bp ≠ 0) (hbq : d.bq ≠ 0)
    (hap : d.ap ≠ 0) (han : d.an ≠ 0) :
    tripleBracket (d.atom 0) (d.atom 2) (d.atom 5) = 0
      ∧ tripleBracket (d.atom 0) (d.atom 4) (d.atom 3) = 0
      ∧ tripleBracket (d.atom 2) (d.atom 4) (d.atom 1) = 0
      ∧ tripleBracket (d.atom 0) (d.atom 2) (d.atom 4) ≠ 0
      ∧ (∀ other : Fin 6, other ≠ 0 → other ≠ 2 → other ≠ 5 →
          tripleBracket (d.atom 0) (d.atom 2) (d.atom other) ≠ 0)
      ∧ (∀ other : Fin 6, other ≠ 0 → other ≠ 4 → other ≠ 3 →
          tripleBracket (d.atom 0) (d.atom 4) (d.atom other) ≠ 0)
      ∧ (∀ other : Fin 6, other ≠ 2 → other ≠ 4 → other ≠ 1 →
          tripleBracket (d.atom 2) (d.atom 4) (d.atom other) ≠ 0) := by
  have hκ : d.wq * d.bp * d.an = d.wn * d.bq * d.ap := by
    unfold circuitInvariant at h
    linarith
  have hprod : d.wq * d.bp * d.an ≠ 0 := mul_ne_zero (mul_ne_zero hwq hbp) han
  have hsum : d.wq * d.bp * d.an + d.wn * d.bq * d.ap ≠ 0 := by
    intro hc
    apply hprod
    linarith
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  refine ⟨by rw [bracket_w_b_e, h], by rw [bracket_w_a_f, h], by rw [bracket_b_a_g, h, neg_zero],
    by rw [bracket_w_b_a]; exact neg_ne_zero.mpr hsum, ?_, ?_, ?_⟩
  · intro other h0 h2' h5
    rcases fin_six_cases other with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · rw [bracket_w_b_g]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hwq) hbp) hwn
    · exact absurd rfl h2'
    · rw [bracket_w_b_f]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hbp) hbq) hwn)
    · rw [bracket_w_b_a]
      exact neg_ne_zero.mpr hsum
    · exact absurd rfl h5
  · intro other h0 h4 h3
    rcases fin_six_cases other with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · rw [bracket_w_a_g]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hwq) hap) hwn
    · rw [bracket_w_a_b]
      exact hsum
    · exact absurd rfl h3
    · exact absurd rfl h4
    · rw [bracket_w_a_e]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hwq) hap) han
  · intro other h2' h4 h1
    rcases fin_six_cases other with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [bracket_b_a_w]
      exact neg_ne_zero.mpr hsum
    · exact absurd rfl h1
    · exact absurd rfl h2'
    · rw [bracket_b_a_f]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hbp) hbq) han
    · exact absurd rfl h4
    · rw [bracket_b_a_e]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hbq) hap) han

/-- **THE SLICE IN THE SCALED CHART.**  With positive parameters, the circuit
invariant vanishes exactly when `(1/2 - q)(1/2 - ta A) Z = (1/2 - ta Z) q A`, with
`q = tb bq^2`, `A = ap^2`, `Z = an^2`. -/
theorem circuitInvariant_eq_zero_iff (hwq : 0 < d.wq) (hwn : 0 < d.wn) (hbp : 0 < d.bp)
    (hbq : 0 < d.bq) (hap : 0 < d.ap) (han : 0 < d.an) :
    d.circuitInvariant = 0
      ↔ (1/2 - d.tb * d.bq ^ 2) * (1/2 - d.ta * d.ap ^ 2) * d.an ^ 2
          = (1/2 - d.ta * d.an ^ 2) * (d.tb * d.bq ^ 2) * d.ap ^ 2 := by
  have hta := d.ta_pos
  have htb := d.tb_pos
  have htw : 0 < 1/2 - d.ta - d.tb := d.tw_pos
  have hX := d.parseval_p'
  have hY := d.parseval_q'
  have hZp := d.parseval_n'
  have hsum : 0 < d.wq * d.bp * d.an + d.wn * d.bq * d.ap := by positivity
  have hfac : d.wq ^ 2 * d.bp ^ 2 * d.an ^ 2 - d.wn ^ 2 * d.bq ^ 2 * d.ap ^ 2
      = d.circuitInvariant * (d.wq * d.bp * d.an + d.wn * d.bq * d.ap) := by
    unfold circuitInvariant
    ring
  constructor
  · intro h
    have hP : d.wq ^ 2 * d.bp ^ 2 * d.an ^ 2 = d.wn ^ 2 * d.bq ^ 2 * d.ap ^ 2 := by
      have := hfac
      rw [h, zero_mul] at this
      linarith
    linear_combination (-(1/2 - d.ta * d.ap ^ 2) * d.an ^ 2) * hY
      + (-((1/2 - d.ta - d.tb) * d.wq ^ 2) * d.an ^ 2) * hX
      + (d.tb * d.bq ^ 2 * d.ap ^ 2) * hZp + ((1/2 - d.ta - d.tb) * d.tb) * hP
  · intro hE
    have hP : (1/2 - d.ta - d.tb) * d.tb
        * (d.wq ^ 2 * d.bp ^ 2 * d.an ^ 2 - d.wn ^ 2 * d.bq ^ 2 * d.ap ^ 2) = 0 := by
      linear_combination hE + ((1/2 - d.ta * d.ap ^ 2) * d.an ^ 2) * hY
        + (((1/2 - d.ta - d.tb) * d.wq ^ 2) * d.an ^ 2) * hX
        - (d.tb * d.bq ^ 2 * d.ap ^ 2) * hZp
    have hP' : d.wq ^ 2 * d.bp ^ 2 * d.an ^ 2 - d.wn ^ 2 * d.bq ^ 2 * d.ap ^ 2 = 0 := by
      rcases mul_eq_zero.mp hP with h0 | h0
      · exact absurd h0 (mul_pos htw htb).ne'
      · exact h0
    rw [hfac] at hP'
    rcases mul_eq_zero.mp hP' with h0 | h0
    · exact h0
    · exact absurd h0 hsum.ne'

/-- The singular point `(A, Z, q) = (2, 1, 1/6)` at `ta -> 0` satisfies the slice
relation. -/
theorem singular_point_on_slice :
    ((1:ℝ)/2 - 1/6) * (1/2 - 0 * 2) * 1 = (1/2 - 0 * 1) * (1/6) * 2 := by
  norm_num

/-- **THE `K4` SLICE OF THE FAMILY IS TIE-FREE AT LIGHT WEIGHTS.** -/
theorem circuitSlice_not_isTie_of_light (h : d.circuitInvariant = 0)
    (hwq : d.wq ≠ 0) (hwn : d.wn ≠ 0) (hbp : d.bp ≠ 0) (hbq : d.bq ≠ 0)
    (hap : d.ap ≠ 0) (han : d.an ≠ 0) (hta' : d.ta ≤ 1/100) (htb' : d.tb ≤ 1/100) :
    (tripleBracket (d.atom 0) (d.atom 2) (d.atom 5) = 0
      ∧ tripleBracket (d.atom 0) (d.atom 4) (d.atom 3) = 0
      ∧ tripleBracket (d.atom 2) (d.atom 4) (d.atom 1) = 0
      ∧ tripleBracket (d.atom 0) (d.atom 2) (d.atom 4) ≠ 0)
    ∧ ¬ IsTie d.design := by
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ :=
    d.kFourIncidence_of_circuitInvariant_eq_zero h hwq hwn hbp hbq hap han
  exact ⟨⟨h1, h2, h3, h4⟩, d.not_isTie_of_light hta' htb'⟩

end SymmetricCollapseData

end Gtz
