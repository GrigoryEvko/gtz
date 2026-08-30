/-
# The Klein-symmetric family at the singular point, as designs

The singular point of the `(6,3)` problem (`CollapseSingularPoint`) has the
Klein four-group symmetry `n -> -n`, `q -> -q`.  The designs with that
symmetry form an exact family with polynomial coordinates and no square root:

* heavy atoms `w = (0, wq, wn)` and `g = (0, wq, -wn)` of weight `tw`;
* spikes `b = (bp, bq, 0)` and `f = (bp, -bq, 0)` of weight `tb`;
* ghosts `a = (ap, 0, an)` and `e = (ap, 0, -an)` of weight `ta`;

with `tw = 1/2 - ta - tb`.  The moment is diagonal, so Parseval is three scalar
equations, one for each axis.  The measured closest approach to a primitive
tie lies in this family (`-64 tau^4` at light weight `tau`, ledger entries
eighty-two and eighty-nine), and only four triple orbits are active there:
`{w,g,b}`, `{b,f,w}`, `{b,f,a}` and `{w,b,a}`.

The Klein group has eight orbits on the twenty triples.  A reflection of the
frame is an orthogonal map, so the strictness of a triple is constant on its
orbit.  This module lands the family as a genuine `WeightedDesign 6 3`, a
Sylvester criterion for symmetric `3 x 3` matrices in both directions, the
eight orbit gaps as explicit polynomial matrices, and the exact
positive-definiteness criterion of each orbit.  Six orbits are block diagonal
and reduce to one `2 x 2` determinant and one scalar.  The two corner orbits
`{w,b,a}` and `{w,b,e}` are the full Sylvester triple.  A strict orbit
excludes a tie (`not_isTie_of_orbitStrict`), so the local kill at the singular
point is the named Prop `SymmetricCollapseLocalKill`: every light member of the
family has a strict orbit.  These criteria are the exact real-algebraic content
of the fourth-order law, stated once and for all.
-/
import Gtz.Wave.CollapseSingularPoint
import Gtz.Certificates.ResidueDissolution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace Gtz

open Matrix

/-! ## A Sylvester criterion for symmetric `3 x 3` matrices -/

/-- The quadratic form of a `3 x 3` matrix, entry by entry. -/
theorem quadForm_fin_three_entries (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (M *ᵥ x)
      = M 0 0 * x 0 * x 0 + M 0 1 * x 0 * x 1 + M 0 2 * x 0 * x 2
        + M 1 0 * x 1 * x 0 + M 1 1 * x 1 * x 1 + M 1 2 * x 1 * x 2
        + M 2 0 * x 2 * x 0 + M 2 1 * x 2 * x 1 + M 2 2 * x 2 * x 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- The entries of a Hermitian real matrix are symmetric. -/
theorem entry_symm_of_isHermitian {M : Matrix (Fin 3) (Fin 3) ℝ} (hsym : M.IsHermitian)
    (i j : Fin 3) : M j i = M i j := by
  have := congrFun (congrFun hsym i) j
  simpa [Matrix.conjTranspose_apply] using this

/-- **SYLVESTER, BOTH DIRECTIONS.**  A symmetric `3 x 3` real matrix is positive
definite iff its three leading principal minors are positive. -/
theorem posDef_fin_three_iff {M : Matrix (Fin 3) (Fin 3) ℝ} (hsym : M.IsHermitian) :
    M.PosDef
      ↔ 0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 ∧ 0 < M.det := by
  have h10 := entry_symm_of_isHermitian hsym 0 1
  have h20 := entry_symm_of_isHermitian hsym 0 2
  have h21 := entry_symm_of_isHermitian hsym 1 2
  constructor
  · intro hpd
    have hform : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := fun x hx => by
      have := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hx
      rwa [star_trivial] at this
    have hfirst : 0 < M 0 0 := by
      have h := hform ![1, 0, 0] (by
        intro h0
        have := congrFun h0 0
        simp at this)
      rw [quadForm_fin_three_entries] at h
      simp at h
      linarith
    have hminor : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
      have h := hform ![M 0 1, -M 0 0, 0] (by
        intro h0
        have := congrFun h0 1
        simp at this
        linarith)
      rw [quadForm_fin_three_entries] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] at h
      rw [h10] at h
      have hkey : 0 < M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by nlinarith
      exact pos_of_mul_pos_right hkey hfirst.le
    exact ⟨hfirst, hminor, hpd.det_pos⟩
  · rintro ⟨hfirst, hminor, hdet⟩
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx => ?_⟩
    rw [star_trivial, quadForm_fin_three_entries, h10, h20, h21]
    have hdet3 : M.det = M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 1 2)
        - M 0 1 * (M 0 1 * M 2 2 - M 1 2 * M 0 2)
        + M 0 2 * (M 0 1 * M 1 2 - M 1 1 * M 0 2) := by
      rw [Matrix.det_fin_three, h10, h20, h21]
      ring
    -- the LDL identity: a * m2 * Q = m2 (a x + b y + c z)^2 + (m2 y + (a e - b c) z)^2 + a det z^2
    set a := M 0 0
    set b := M 0 1
    set c := M 0 2
    set d := M 1 1
    set e := M 1 2
    set f := M 2 2
    set m2 := a * d - b ^ 2 with hm2
    have hidentity : a * m2 * (a * x 0 * x 0 + b * x 0 * x 1 + c * x 0 * x 2
        + b * x 1 * x 0 + d * x 1 * x 1 + e * x 1 * x 2
        + c * x 2 * x 0 + e * x 2 * x 1 + f * x 2 * x 2)
        = m2 * (a * x 0 + b * x 1 + c * x 2) ^ 2
          + (m2 * x 1 + (a * e - b * c) * x 2) ^ 2
          + a * M.det * (x 2) ^ 2 := by
      rw [hdet3, hm2]
      ring
    have hpos_am2 : 0 < a * m2 := mul_pos hfirst hminor
    by_contra hcon
    push Not at hcon
    have hscaled : a * m2 * (a * x 0 * x 0 + b * x 0 * x 1 + c * x 0 * x 2
        + b * x 1 * x 0 + d * x 1 * x 1 + e * x 1 * x 2
        + c * x 2 * x 0 + e * x 2 * x 1 + f * x 2 * x 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos_am2.le hcon
    rw [hidentity] at hscaled
    have hadet : 0 < a * M.det := mul_pos hfirst hdet
    have hz : x 2 = 0 := by
      have hsq : (x 2) ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg hminor.le (sq_nonneg (a * x 0 + b * x 1 + c * x 2)),
          sq_nonneg (m2 * x 1 + (a * e - b * c) * x 2), hadet]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hsq (sq_nonneg _))
    rw [hz] at hscaled
    have hy : x 1 = 0 := by
      have hsq : (m2 * x 1) ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg hminor.le (sq_nonneg (a * x 0 + b * x 1 + c * 0))]
      have hm2y : m2 * x 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hsq (sq_nonneg _))
      rcases mul_eq_zero.mp hm2y with h | h
      · exact absurd h (ne_of_gt hminor)
      · exact h
    rw [hy] at hscaled
    have hx0 : x 0 = 0 := by
      have hsq : (a * x 0) ^ 2 ≤ 0 := by
        nlinarith [hminor]
      have hax : a * x 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hsq (sq_nonneg _))
      rcases mul_eq_zero.mp hax with h | h
      · exact absurd h (ne_of_gt hfirst)
      · exact h
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hy
    · exact hz

/-! ## The family -/

/-- The data of a Klein-symmetric design near the singular point. -/
structure SymmetricCollapseData where
  /-- The common `p`-coordinate of the spikes. -/
  bp : ℝ
  /-- The `q`-coordinate of the spike `b`; the spike `f` has `-bq`. -/
  bq : ℝ
  /-- The common `q`-coordinate of the heavy atoms. -/
  wq : ℝ
  /-- The `n`-coordinate of the heavy atom `w`; the atom `g` has `-wn`. -/
  wn : ℝ
  /-- The common `p`-coordinate of the ghosts. -/
  ap : ℝ
  /-- The `n`-coordinate of the ghost `a`; the ghost `e` has `-an`. -/
  an : ℝ
  /-- The weight of each ghost. -/
  ta : ℝ
  /-- The weight of each spike. -/
  tb : ℝ
  ta_pos : 0 < ta
  tb_pos : 0 < tb
  tw_pos : 0 < 1 / 2 - ta - tb
  parseval_p : 2 * tb * bp ^ 2 + 2 * ta * ap ^ 2 = 1
  parseval_q : 2 * (1 / 2 - ta - tb) * wq ^ 2 + 2 * tb * bq ^ 2 = 1
  parseval_n : 2 * (1 / 2 - ta - tb) * wn ^ 2 + 2 * ta * an ^ 2 = 1

namespace SymmetricCollapseData

variable (d : SymmetricCollapseData)

/-- The weight of each heavy atom. -/
noncomputable def tw : ℝ := 1 / 2 - d.ta - d.tb

/-- The six atoms: `w, g, b, f, a, e`. -/
noncomputable def atom : Fin 6 → (Fin 3 → ℝ) :=
  ![![0, d.wq, d.wn], ![0, d.wq, -d.wn], ![d.bp, d.bq, 0], ![d.bp, -d.bq, 0],
    ![d.ap, 0, d.an], ![d.ap, 0, -d.an]]

/-- The six weights. -/
noncomputable def weight : Fin 6 → ℝ := ![d.tw, d.tw, d.tb, d.tb, d.ta, d.ta]

theorem weight_pos (c : Fin 6) : 0 < d.weight c := by
  have htw : 0 < d.tw := d.tw_pos
  fin_cases c <;> simp [weight] <;> first | exact htw | exact d.tb_pos | exact d.ta_pos

theorem weight_sum_one : ∑ c, d.weight c = 1 := by
  simp [weight, tw, Fin.sum_univ_six]
  ring

/-- **PARSEVAL.**  The moment of the family is the identity: the three axis
equations are exactly the diagonal entries and the mirrors cancel every
off-diagonal entry. -/
theorem isParseval : ∑ c, d.weight c • atomMatrix (d.atom c) = 1 := by
  have hp := d.parseval_p
  have hq := d.parseval_q
  have hn := d.parseval_n
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weight, atom, tw, atomMatrix, Fin.sum_univ_six] <;>
    first
      | linear_combination hp
      | linear_combination hq
      | linear_combination hn

/-- The family as a genuine weighted design. -/
noncomputable def design : WeightedDesign 6 3 where
  atom := d.atom
  weight := d.weight
  weight_pos := d.weight_pos
  weight_sum_one := d.weight_sum_one
  isParseval := d.isParseval

/-! ## The eight orbit gaps -/

/-- The gap `S_C - 1` of the orbit `{w, g, b}` (labels `0, 1, 2`). -/
noncomputable def gapWGB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![d.bp ^ 2 - 1, d.bp * d.bq, 0],
    ![d.bp * d.bq, 2 * d.wq ^ 2 + d.bq ^ 2 - 1, 0],
    ![0, 0, 2 * d.wn ^ 2 - 1]]

/-- The gap of the orbit `{w, g, a}` (labels `0, 1, 4`). -/
noncomputable def gapWGA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![d.ap ^ 2 - 1, 0, d.ap * d.an],
    ![0, 2 * d.wq ^ 2 - 1, 0],
    ![d.ap * d.an, 0, 2 * d.wn ^ 2 + d.an ^ 2 - 1]]

/-- The gap of the orbit `{b, f, w}` (labels `2, 3, 0`). -/
noncomputable def gapBFW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2 * d.bp ^ 2 - 1, 0, 0],
    ![0, 2 * d.bq ^ 2 + d.wq ^ 2 - 1, d.wq * d.wn],
    ![0, d.wq * d.wn, d.wn ^ 2 - 1]]

/-- The gap of the orbit `{b, f, a}` (labels `2, 3, 4`). -/
noncomputable def gapBFA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2 * d.bp ^ 2 + d.ap ^ 2 - 1, 0, d.ap * d.an],
    ![0, 2 * d.bq ^ 2 - 1, 0],
    ![d.ap * d.an, 0, d.an ^ 2 - 1]]

/-- The gap of the corner orbit `{w, b, a}` (labels `0, 2, 4`). -/
noncomputable def gapWBA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![d.bp ^ 2 + d.ap ^ 2 - 1, d.bp * d.bq, d.ap * d.an],
    ![d.bp * d.bq, d.bq ^ 2 + d.wq ^ 2 - 1, d.wq * d.wn],
    ![d.ap * d.an, d.wq * d.wn, d.wn ^ 2 + d.an ^ 2 - 1]]

/-- The gap of the corner orbit `{w, b, e}` (labels `0, 2, 5`). -/
noncomputable def gapWBE : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![d.bp ^ 2 + d.ap ^ 2 - 1, d.bp * d.bq, -(d.ap * d.an)],
    ![d.bp * d.bq, d.bq ^ 2 + d.wq ^ 2 - 1, d.wq * d.wn],
    ![-(d.ap * d.an), d.wq * d.wn, d.wn ^ 2 + d.an ^ 2 - 1]]

/-- The gap of the orbit `{w, a, e}` (labels `0, 4, 5`). -/
noncomputable def gapWAE : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2 * d.ap ^ 2 - 1, 0, 0],
    ![0, d.wq ^ 2 - 1, d.wq * d.wn],
    ![0, d.wq * d.wn, d.wn ^ 2 + 2 * d.an ^ 2 - 1]]

/-- The gap of the orbit `{b, a, e}` (labels `2, 4, 5`). -/
noncomputable def gapBAE : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![d.bp ^ 2 + 2 * d.ap ^ 2 - 1, d.bp * d.bq, 0],
    ![d.bp * d.bq, d.bq ^ 2 - 1, 0],
    ![0, 0, 2 * d.an ^ 2 - 1]]

theorem subsetSum_wgb : subsetSum d.design {0, 1, 2} - 1 = d.gapWGB := by
  rw [subsetSum, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [design, atom, atomMatrix, gapWGB, Matrix.one_fin_three] <;> ring
  all_goals decide

theorem subsetSum_wga : subsetSum d.design {0, 1, 4} - 1 = d.gapWGA := by
  rw [subsetSum, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [design, atom, atomMatrix, gapWGA, Matrix.one_fin_three] <;> ring
  all_goals decide

theorem subsetSum_bfw : subsetSum d.design {2, 3, 0} - 1 = d.gapBFW := by
  rw [subsetSum, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [design, atom, atomMatrix, gapBFW, Matrix.one_fin_three] <;> ring
  all_goals decide

theorem subsetSum_bfa : subsetSum d.design {2, 3, 4} - 1 = d.gapBFA := by
  rw [subsetSum, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [design, atom, atomMatrix, gapBFA, Matrix.one_fin_three] <;> ring
  all_goals decide

theorem subsetSum_wba : subsetSum d.design {0, 2, 4} - 1 = d.gapWBA := by
  rw [subsetSum, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [design, atom, atomMatrix, gapWBA, Matrix.one_fin_three] <;> ring
  all_goals decide

theorem subsetSum_wbe : subsetSum d.design {0, 2, 5} - 1 = d.gapWBE := by
  rw [subsetSum, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [design, atom, atomMatrix, gapWBE, Matrix.one_fin_three] <;> ring
  all_goals decide

theorem subsetSum_wae : subsetSum d.design {0, 4, 5} - 1 = d.gapWAE := by
  rw [subsetSum, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [design, atom, atomMatrix, gapWAE, Matrix.one_fin_three] <;> ring
  all_goals decide

theorem subsetSum_bae : subsetSum d.design {2, 4, 5} - 1 = d.gapBAE := by
  rw [subsetSum, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [design, atom, atomMatrix, gapBAE, Matrix.one_fin_three] <;> ring
  all_goals decide

theorem gapWGB_isHermitian : d.gapWGB.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [gapWGB]

theorem gapWGA_isHermitian : d.gapWGA.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [gapWGA]

theorem gapBFW_isHermitian : d.gapBFW.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [gapBFW]

theorem gapBFA_isHermitian : d.gapBFA.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [gapBFA]

theorem gapWBA_isHermitian : d.gapWBA.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [gapWBA]

theorem gapWBE_isHermitian : d.gapWBE.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [gapWBE]

theorem gapWAE_isHermitian : d.gapWAE.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [gapWAE]

theorem gapBAE_isHermitian : d.gapBAE.IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [gapBAE]

/-! ## The determinants -/

/-- The determinant of the corner orbit `{w, b, a}`. -/
noncomputable def detWBA : ℝ :=
  d.an ^ 2 * d.bp ^ 2 * d.wq ^ 2 - d.an ^ 2 * d.bp ^ 2 - d.an ^ 2 * d.bq ^ 2
    - d.an ^ 2 * d.wq ^ 2 + d.an ^ 2 + 2 * d.an * d.ap * d.bp * d.bq * d.wn * d.wq
    + d.ap ^ 2 * d.bq ^ 2 * d.wn ^ 2 - d.ap ^ 2 * d.bq ^ 2 - d.ap ^ 2 * d.wn ^ 2
    - d.ap ^ 2 * d.wq ^ 2 + d.ap ^ 2 - d.bp ^ 2 * d.wn ^ 2 - d.bp ^ 2 * d.wq ^ 2
    + d.bp ^ 2 - d.bq ^ 2 * d.wn ^ 2 + d.bq ^ 2 + d.wn ^ 2 + d.wq ^ 2 - 1

/-- The determinant of the corner orbit `{w, b, e}`: the mirror image flips the
sign of the one odd term. -/
noncomputable def detWBE : ℝ :=
  d.an ^ 2 * d.bp ^ 2 * d.wq ^ 2 - d.an ^ 2 * d.bp ^ 2 - d.an ^ 2 * d.bq ^ 2
    - d.an ^ 2 * d.wq ^ 2 + d.an ^ 2 - 2 * d.an * d.ap * d.bp * d.bq * d.wn * d.wq
    + d.ap ^ 2 * d.bq ^ 2 * d.wn ^ 2 - d.ap ^ 2 * d.bq ^ 2 - d.ap ^ 2 * d.wn ^ 2
    - d.ap ^ 2 * d.wq ^ 2 + d.ap ^ 2 - d.bp ^ 2 * d.wn ^ 2 - d.bp ^ 2 * d.wq ^ 2
    + d.bp ^ 2 - d.bq ^ 2 * d.wn ^ 2 + d.bq ^ 2 + d.wn ^ 2 + d.wq ^ 2 - 1

theorem det_gapWGB : d.gapWGB.det
    = (2 * d.wn ^ 2 - 1)
      * ((d.bp ^ 2 - 1) * (2 * d.wq ^ 2 + d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2) := by
  rw [Matrix.det_fin_three]
  simp [gapWGB]
  ring

theorem det_gapWGA : d.gapWGA.det
    = (2 * d.wq ^ 2 - 1)
      * ((d.ap ^ 2 - 1) * (2 * d.wn ^ 2 + d.an ^ 2 - 1) - d.ap ^ 2 * d.an ^ 2) := by
  rw [Matrix.det_fin_three]
  simp [gapWGA]
  ring

theorem det_gapBFW : d.gapBFW.det
    = (2 * d.bp ^ 2 - 1)
      * ((2 * d.bq ^ 2 + d.wq ^ 2 - 1) * (d.wn ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2) := by
  rw [Matrix.det_fin_three]
  simp [gapBFW]
  ring

theorem det_gapBFA : d.gapBFA.det
    = (2 * d.bq ^ 2 - 1)
      * ((2 * d.bp ^ 2 + d.ap ^ 2 - 1) * (d.an ^ 2 - 1) - d.ap ^ 2 * d.an ^ 2) := by
  rw [Matrix.det_fin_three]
  simp [gapBFA]
  ring

theorem det_gapWBA : d.gapWBA.det = d.detWBA := by
  rw [Matrix.det_fin_three]
  simp [gapWBA, detWBA]
  ring

theorem det_gapWBE : d.gapWBE.det = d.detWBE := by
  rw [Matrix.det_fin_three]
  simp [gapWBE, detWBE]
  ring

theorem det_gapWAE : d.gapWAE.det
    = (2 * d.ap ^ 2 - 1)
      * ((d.wq ^ 2 - 1) * (d.wn ^ 2 + 2 * d.an ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2) := by
  rw [Matrix.det_fin_three]
  simp [gapWAE]
  ring

theorem det_gapBAE : d.gapBAE.det
    = (2 * d.an ^ 2 - 1)
      * ((d.bp ^ 2 + 2 * d.ap ^ 2 - 1) * (d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2) := by
  rw [Matrix.det_fin_three]
  simp [gapBAE]
  ring

/-! ## The eight criteria -/

/-- **CRITERION `{w,g,b}`.**  Strict iff the spike passes one along `p`, the
`(p,q)` block has positive determinant, and the heavy pair passes one along `n`. -/
theorem gapWGB_posDef_iff :
    d.gapWGB.PosDef
      ↔ 1 < d.bp ^ 2
        ∧ 0 < (d.bp ^ 2 - 1) * (2 * d.wq ^ 2 + d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2
        ∧ 1 < 2 * d.wn ^ 2 := by
  have h00 : d.gapWGB 0 0 = d.bp ^ 2 - 1 := by simp [gapWGB]
  have h01 : d.gapWGB 0 1 = d.bp * d.bq := by simp [gapWGB]
  have h11 : d.gapWGB 1 1 = 2 * d.wq ^ 2 + d.bq ^ 2 - 1 := by simp [gapWGB]
  rw [posDef_fin_three_iff d.gapWGB_isHermitian, det_gapWGB, h00, h01, h11]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hminor : 0 < (d.bp ^ 2 - 1) * (2 * d.wq ^ 2 + d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2 := by
      nlinarith [h2]
    have hn := pos_of_mul_pos_left h3 hminor.le
    exact ⟨by linarith, hminor, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], mul_pos (by linarith) h2⟩

/-- **CRITERION `{w,g,a}`.** -/
theorem gapWGA_posDef_iff :
    d.gapWGA.PosDef
      ↔ 1 < d.ap ^ 2 ∧ 1 < 2 * d.wq ^ 2
        ∧ 0 < (d.ap ^ 2 - 1) * (2 * d.wn ^ 2 + d.an ^ 2 - 1) - d.ap ^ 2 * d.an ^ 2 := by
  have h00 : d.gapWGA 0 0 = d.ap ^ 2 - 1 := by simp [gapWGA]
  have h01 : d.gapWGA 0 1 = 0 := by simp [gapWGA]
  have h11 : d.gapWGA 1 1 = 2 * d.wq ^ 2 - 1 := by simp [gapWGA]
  rw [posDef_fin_three_iff d.gapWGA_isHermitian, det_gapWGA, h00, h01, h11]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hprod : 0 < (d.ap ^ 2 - 1) * (2 * d.wq ^ 2 - 1) := by nlinarith [h2]
    have hq := pos_of_mul_pos_right hprod h1.le
    exact ⟨by linarith, by linarith, pos_of_mul_pos_right h3 hq.le⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : 0 < d.ap ^ 2 - 1 := by linarith
    have h2' : 0 < 2 * d.wq ^ 2 - 1 := by linarith
    exact ⟨h1', by nlinarith [mul_pos h1' h2'], mul_pos h2' h3⟩

/-- **CRITERION `{b,f,w}`.**  Strict iff the spike pair passes one along `p`,
the `q` entry passes one, and the `(q,n)` block has positive determinant. -/
theorem gapBFW_posDef_iff :
    d.gapBFW.PosDef
      ↔ 1 < 2 * d.bp ^ 2 ∧ 1 < 2 * d.bq ^ 2 + d.wq ^ 2
        ∧ 0 < (2 * d.bq ^ 2 + d.wq ^ 2 - 1) * (d.wn ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2 := by
  have h00 : d.gapBFW 0 0 = 2 * d.bp ^ 2 - 1 := by simp [gapBFW]
  have h01 : d.gapBFW 0 1 = 0 := by simp [gapBFW]
  have h11 : d.gapBFW 1 1 = 2 * d.bq ^ 2 + d.wq ^ 2 - 1 := by simp [gapBFW]
  rw [posDef_fin_three_iff d.gapBFW_isHermitian, det_gapBFW, h00, h01, h11]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hprod : 0 < (2 * d.bp ^ 2 - 1) * (2 * d.bq ^ 2 + d.wq ^ 2 - 1) := by nlinarith [h2]
    have hq := pos_of_mul_pos_right hprod h1.le
    exact ⟨by linarith, by linarith, pos_of_mul_pos_right h3 h1.le⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : 0 < 2 * d.bp ^ 2 - 1 := by linarith
    have h2' : 0 < 2 * d.bq ^ 2 + d.wq ^ 2 - 1 := by linarith
    exact ⟨h1', by nlinarith [mul_pos h1' h2'], mul_pos h1' h3⟩

/-- **CRITERION `{b,f,a}`.** -/
theorem gapBFA_posDef_iff :
    d.gapBFA.PosDef
      ↔ 1 < 2 * d.bp ^ 2 + d.ap ^ 2 ∧ 1 < 2 * d.bq ^ 2
        ∧ 0 < (2 * d.bp ^ 2 + d.ap ^ 2 - 1) * (d.an ^ 2 - 1) - d.ap ^ 2 * d.an ^ 2 := by
  have h00 : d.gapBFA 0 0 = 2 * d.bp ^ 2 + d.ap ^ 2 - 1 := by simp [gapBFA]
  have h01 : d.gapBFA 0 1 = 0 := by simp [gapBFA]
  have h11 : d.gapBFA 1 1 = 2 * d.bq ^ 2 - 1 := by simp [gapBFA]
  rw [posDef_fin_three_iff d.gapBFA_isHermitian, det_gapBFA, h00, h01, h11]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hprod : 0 < (2 * d.bp ^ 2 + d.ap ^ 2 - 1) * (2 * d.bq ^ 2 - 1) := by nlinarith [h2]
    have hq := pos_of_mul_pos_right hprod h1.le
    exact ⟨by linarith, by linarith, pos_of_mul_pos_right h3 hq.le⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : 0 < 2 * d.bp ^ 2 + d.ap ^ 2 - 1 := by linarith
    have h2' : 0 < 2 * d.bq ^ 2 - 1 := by linarith
    exact ⟨h1', by nlinarith [mul_pos h1' h2'], mul_pos h2' h3⟩

/-- **CRITERION `{w,b,a}`**, the corner orbit: the full Sylvester triple. -/
theorem gapWBA_posDef_iff :
    d.gapWBA.PosDef
      ↔ 1 < d.bp ^ 2 + d.ap ^ 2
        ∧ 0 < (d.bp ^ 2 + d.ap ^ 2 - 1) * (d.bq ^ 2 + d.wq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2
        ∧ 0 < d.detWBA := by
  have h00 : d.gapWBA 0 0 = d.bp ^ 2 + d.ap ^ 2 - 1 := by simp [gapWBA]
  have h01 : d.gapWBA 0 1 = d.bp * d.bq := by simp [gapWBA]
  have h11 : d.gapWBA 1 1 = d.bq ^ 2 + d.wq ^ 2 - 1 := by simp [gapWBA]
  rw [posDef_fin_three_iff d.gapWBA_isHermitian, det_gapWBA, h00, h01, h11]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], h3⟩

/-- **CRITERION `{w,b,e}`**, the mirror corner orbit. -/
theorem gapWBE_posDef_iff :
    d.gapWBE.PosDef
      ↔ 1 < d.bp ^ 2 + d.ap ^ 2
        ∧ 0 < (d.bp ^ 2 + d.ap ^ 2 - 1) * (d.bq ^ 2 + d.wq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2
        ∧ 0 < d.detWBE := by
  have h00 : d.gapWBE 0 0 = d.bp ^ 2 + d.ap ^ 2 - 1 := by simp [gapWBE]
  have h01 : d.gapWBE 0 1 = d.bp * d.bq := by simp [gapWBE]
  have h11 : d.gapWBE 1 1 = d.bq ^ 2 + d.wq ^ 2 - 1 := by simp [gapWBE]
  rw [posDef_fin_three_iff d.gapWBE_isHermitian, det_gapWBE, h00, h01, h11]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], h3⟩

/-- **CRITERION `{w,a,e}`.** -/
theorem gapWAE_posDef_iff :
    d.gapWAE.PosDef
      ↔ 1 < 2 * d.ap ^ 2 ∧ 1 < d.wq ^ 2
        ∧ 0 < (d.wq ^ 2 - 1) * (d.wn ^ 2 + 2 * d.an ^ 2 - 1) - d.wq ^ 2 * d.wn ^ 2 := by
  have h00 : d.gapWAE 0 0 = 2 * d.ap ^ 2 - 1 := by simp [gapWAE]
  have h01 : d.gapWAE 0 1 = 0 := by simp [gapWAE]
  have h11 : d.gapWAE 1 1 = d.wq ^ 2 - 1 := by simp [gapWAE]
  rw [posDef_fin_three_iff d.gapWAE_isHermitian, det_gapWAE, h00, h01, h11]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hprod : 0 < (2 * d.ap ^ 2 - 1) * (d.wq ^ 2 - 1) := by nlinarith [h2]
    have hq := pos_of_mul_pos_right hprod h1.le
    exact ⟨by linarith, by linarith, pos_of_mul_pos_right h3 h1.le⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : 0 < 2 * d.ap ^ 2 - 1 := by linarith
    have h2' : 0 < d.wq ^ 2 - 1 := by linarith
    exact ⟨h1', by nlinarith [mul_pos h1' h2'], mul_pos h1' h3⟩

/-- **CRITERION `{b,a,e}`.** -/
theorem gapBAE_posDef_iff :
    d.gapBAE.PosDef
      ↔ 1 < d.bp ^ 2 + 2 * d.ap ^ 2
        ∧ 0 < (d.bp ^ 2 + 2 * d.ap ^ 2 - 1) * (d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2
        ∧ 1 < 2 * d.an ^ 2 := by
  have h00 : d.gapBAE 0 0 = d.bp ^ 2 + 2 * d.ap ^ 2 - 1 := by simp [gapBAE]
  have h01 : d.gapBAE 0 1 = d.bp * d.bq := by simp [gapBAE]
  have h11 : d.gapBAE 1 1 = d.bq ^ 2 - 1 := by simp [gapBAE]
  rw [posDef_fin_three_iff d.gapBAE_isHermitian, det_gapBAE, h00, h01, h11]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hminor : 0 < (d.bp ^ 2 + 2 * d.ap ^ 2 - 1) * (d.bq ^ 2 - 1) - d.bp ^ 2 * d.bq ^ 2 := by
      nlinarith [h2]
    have hn := pos_of_mul_pos_left h3 hminor.le
    exact ⟨by linarith, hminor, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [h2], mul_pos (by linarith) h2⟩

/-! ## The local target -/

/-- One of the eight orbits is strict. -/
def OrbitStrict : Prop :=
  d.gapWGB.PosDef ∨ d.gapWGA.PosDef ∨ d.gapBFW.PosDef ∨ d.gapBFA.PosDef
    ∨ d.gapWBA.PosDef ∨ d.gapWBE.PosDef ∨ d.gapWAE.PosDef ∨ d.gapBAE.PosDef

/-- **A STRICT ORBIT EXCLUDES A TIE.** -/
theorem not_isTie_of_orbitStrict (h : d.OrbitStrict) : ¬ IsTie d.design := by
  rintro ⟨-, hnone⟩
  rcases h with h | h | h | h | h | h | h | h
  · exact hnone {0, 1, 2} (by decide) (by rw [d.subsetSum_wgb]; exact h)
  · exact hnone {0, 1, 4} (by decide) (by rw [d.subsetSum_wga]; exact h)
  · exact hnone {2, 3, 0} (by decide) (by rw [d.subsetSum_bfw]; exact h)
  · exact hnone {2, 3, 4} (by decide) (by rw [d.subsetSum_bfa]; exact h)
  · exact hnone {0, 2, 4} (by decide) (by rw [d.subsetSum_wba]; exact h)
  · exact hnone {0, 2, 5} (by decide) (by rw [d.subsetSum_wbe]; exact h)
  · exact hnone {0, 4, 5} (by decide) (by rw [d.subsetSum_wae]; exact h)
  · exact hnone {2, 4, 5} (by decide) (by rw [d.subsetSum_bae]; exact h)

end SymmetricCollapseData

/-- **THE LOCAL KILL AT THE SINGULAR POINT**, as a named Prop: every member of
the Klein-symmetric family with ghost weight and spike weight at most `bound`
has a strict orbit.  The fourth-order law measures this with margin `64 tau^4`. -/
def SymmetricCollapseLocalKill (bound : ℝ) : Prop :=
  ∀ d : SymmetricCollapseData, d.ta ≤ bound → d.tb ≤ bound → d.OrbitStrict

/-- The local kill excludes every light symmetric tie. -/
theorem not_isTie_of_symmetricCollapseLocalKill {bound : ℝ}
    (h : SymmetricCollapseLocalKill bound) (d : SymmetricCollapseData)
    (hta : d.ta ≤ bound) (htb : d.tb ≤ bound) : ¬ IsTie d.design :=
  d.not_isTie_of_orbitStrict (h d hta htb)

end Gtz
