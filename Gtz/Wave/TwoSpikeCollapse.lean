/-
# The two-spike collapse: the constants `2/3` and `1/2`

The active-set solve of the shared-pair cell (ledger entry eighty-two) reaches
the cell only through one collapse.  Four weights vanish.  Two of the vanishing
atoms are spikes of equal share `sigma` in unit directions `u` and `v`.  The
two remaining atoms `w` and `g` carry weight one half each.  The Parseval
identity of that limit reads

    (1/2) (A_w + A_g) = 1 - sigma (A_u + A_v) .

This module proves the exact laws of that identity, with `c = u . v`:

* the left side has rank at most two, so `sigma (1 + |c|) = 1`;
* the gap of the two heavy atoms with one spike of leverage `L` is refused for
  every `L` when `1 <= 2 sigma (1 - c^2)`, and it is positive definite for
  every large `L` when `2 sigma (1 - c^2) < 1`;
* under the collapse relation with `0 <= c`, the positive case is exactly
  `sigma < 2/3`, that is `1/2 < c`.

So the triple that kills the collapse loses its limit margin exactly at share
`2/3` and spike angle sixty degrees.  The last theorem records the other
refusal of the collapse: a moderate atom with the two spikes is refused when it
reads the spike normal at most at unit level.
-/
import Gtz.Design.TwoPoleStratum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## Quadratic forms -/

/-- The quadratic form of an atom matrix is the squared reading. -/
theorem atomMatrix_form_eq_sq_reading (g x : Fin 3 → ℝ) :
    x ⬝ᵥ (atomMatrix g *ᵥ x) = (g ⬝ᵥ x) ^ 2 := by
  simp only [atomMatrix, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
    Fin.sum_univ_three]
  ring

/-- A matrix with a nonzero probe of nonpositive form is not positive definite. -/
theorem not_posDef_of_probe_nonpos {M : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hx : x ≠ 0) (hle : x ⬝ᵥ (M *ᵥ x) ≤ 0) : ¬ M.PosDef := by
  intro hpd
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hx
  rw [star_trivial] at hpos
  exact absurd hle (not_le.mpr hpos)

/-- **THE GRAM BOUND OF TWO UNIT VECTORS.**  The readings of a probe on two
unit vectors are bounded by its energy through the inverse Gram form. -/
theorem gram_bound_two_unit (u v x : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hind : (u ⬝ᵥ v) ^ 2 < 1) :
    (u ⬝ᵥ x) ^ 2 - 2 * (u ⬝ᵥ v) * (u ⬝ᵥ x) * (v ⬝ᵥ x) + (v ⬝ᵥ x) ^ 2
      ≤ (1 - (u ⬝ᵥ v) ^ 2) * (x ⬝ᵥ x) := by
  have hres := dotProduct_self_nonneg
    ((1 - (u ⬝ᵥ v) ^ 2) • x - ((u ⬝ᵥ x) - (u ⬝ᵥ v) * (v ⬝ᵥ x)) • u
      - ((v ⬝ᵥ x) - (u ⬝ᵥ v) * (u ⬝ᵥ x)) • v)
  have hexp : ((1 - (u ⬝ᵥ v) ^ 2) • x - ((u ⬝ᵥ x) - (u ⬝ᵥ v) * (v ⬝ᵥ x)) • u
      - ((v ⬝ᵥ x) - (u ⬝ᵥ v) * (u ⬝ᵥ x)) • v)
      ⬝ᵥ ((1 - (u ⬝ᵥ v) ^ 2) • x - ((u ⬝ᵥ x) - (u ⬝ᵥ v) * (v ⬝ᵥ x)) • u
      - ((v ⬝ᵥ x) - (u ⬝ᵥ v) * (u ⬝ᵥ x)) • v)
      = (1 - (u ⬝ᵥ v) ^ 2)
        * ((1 - (u ⬝ᵥ v) ^ 2) * (x ⬝ᵥ x)
          - ((u ⬝ᵥ x) ^ 2 - 2 * (u ⬝ᵥ v) * (u ⬝ᵥ x) * (v ⬝ᵥ x) + (v ⬝ᵥ x) ^ 2)) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x u, dotProduct_comm x v, dotProduct_comm v u, hu, hv]
    ring
  rw [hexp] at hres
  have hpos : 0 < 1 - (u ⬝ᵥ v) ^ 2 := by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hres hpos)

/-- The spectral bound: the reading energy on two unit vectors with pairing
`c` is at most `(1 + |c|)` times the probe energy. -/
theorem sq_reading_add_sq_reading_le (u v x : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (hind : (u ⬝ᵥ v) ^ 2 < 1) :
    (u ⬝ᵥ x) ^ 2 + (v ⬝ᵥ x) ^ 2 ≤ (1 + |u ⬝ᵥ v|) * (x ⬝ᵥ x) := by
  have hgram := gram_bound_two_unit u v x hu hv hind
  rcases lt_or_ge (u ⬝ᵥ v) 0 with hc | hc
  · rw [abs_of_neg hc]
    have hlow : (1 + (u ⬝ᵥ v)) * ((u ⬝ᵥ x) ^ 2 + (v ⬝ᵥ x) ^ 2)
        ≤ (u ⬝ᵥ x) ^ 2 - 2 * (u ⬝ᵥ v) * (u ⬝ᵥ x) * (v ⬝ᵥ x) + (v ⬝ᵥ x) ^ 2 := by
      nlinarith [mul_nonneg (neg_nonneg.mpr hc.le) (sq_nonneg ((u ⬝ᵥ x) + (v ⬝ᵥ x)))]
    have hone : 0 < 1 + (u ⬝ᵥ v) := by nlinarith
    have hfactor : (1 - (u ⬝ᵥ v) ^ 2) * (x ⬝ᵥ x)
        = (1 + (u ⬝ᵥ v)) * ((1 - (u ⬝ᵥ v)) * (x ⬝ᵥ x)) := by ring
    rw [hfactor] at hgram
    exact le_of_mul_le_mul_left (hlow.trans hgram) hone
  · rw [abs_of_nonneg hc]
    have hlow : (1 - (u ⬝ᵥ v)) * ((u ⬝ᵥ x) ^ 2 + (v ⬝ᵥ x) ^ 2)
        ≤ (u ⬝ᵥ x) ^ 2 - 2 * (u ⬝ᵥ v) * (u ⬝ᵥ x) * (v ⬝ᵥ x) + (v ⬝ᵥ x) ^ 2 := by
      nlinarith [mul_nonneg hc (sq_nonneg ((u ⬝ᵥ x) - (v ⬝ᵥ x)))]
    have hone : 0 < 1 - (u ⬝ᵥ v) := by nlinarith
    have hfactor : (1 - (u ⬝ᵥ v) ^ 2) * (x ⬝ᵥ x)
        = (1 - (u ⬝ᵥ v)) * ((1 + (u ⬝ᵥ v)) * (x ⬝ᵥ x)) := by ring
    rw [hfactor] at hgram
    exact le_of_mul_le_mul_left (hlow.trans hgram) hone

/-! ## The two-atom defect moment -/

/-- The defect moment of two spikes of equal share `sigma` in unit directions
`u` and `v`. -/
noncomputable def twoSpikeDefect (sigma : ℝ) (u v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  1 - sigma • (atomMatrix u + atomMatrix v)

theorem dotProduct_twoSpikeDefect_mulVec (sigma : ℝ) (u v x : Fin 3 → ℝ) :
    x ⬝ᵥ (twoSpikeDefect sigma u v *ᵥ x)
      = x ⬝ᵥ x - sigma * ((u ⬝ᵥ x) ^ 2 + (v ⬝ᵥ x) ^ 2) := by
  simp only [twoSpikeDefect, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
    atomMatrix_form_eq_sq_reading]

/-- The sum of two atom matrices has rank at most two: its determinant vanishes. -/
theorem det_twoAtom_sum_eq_zero (w g : Fin 3 → ℝ) :
    (atomMatrix w + atomMatrix g).det = 0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, atomMatrix, Matrix.vecMulVec_apply]
  ring

/-- Two atom matrices have a common nonzero null vector. -/
theorem exists_common_null_of_twoAtom (w g : Fin 3 → ℝ) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ (atomMatrix w + atomMatrix g) *ᵥ x = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mpr (det_twoAtom_sum_eq_zero w g)

/-- **THE COLLAPSE RELATION.**  If two atoms of weight one half carry the defect
moment of two equal spikes, the share and the pairing satisfy
`sigma (1 + |c|) = 1`. -/
theorem share_mul_one_add_abs_eq_one_of_twoAtom_defect {sigma : ℝ} {u v w g : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hind : (u ⬝ᵥ v) ^ 2 < 1) (hsigma : 0 ≤ sigma)
    (hmoment : (1 / 2 : ℝ) • (atomMatrix w + atomMatrix g) = twoSpikeDefect sigma u v) :
    sigma * (1 + |u ⬝ᵥ v|) = 1 := by
  have hform : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (twoSpikeDefect sigma u v *ᵥ x)
      = (1 / 2) * ((w ⬝ᵥ x) ^ 2 + (g ⬝ᵥ x) ^ 2) := by
    intro x
    rw [← hmoment, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add,
      atomMatrix_form_eq_sq_reading, atomMatrix_form_eq_sq_reading, smul_eq_mul]
  have hnonneg : ∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (twoSpikeDefect sigma u v *ᵥ x) := fun x => by
    rw [hform]
    positivity
  -- the upper bound from the two probes `u + v` and `u - v`
  have hplus := hnonneg (u + v)
  have hminus := hnonneg (u - v)
  rw [dotProduct_twoSpikeDefect_mulVec] at hplus hminus
  have hplusEnergy : (u + v) ⬝ᵥ (u + v) = 2 * (1 + (u ⬝ᵥ v)) := by
    simp only [dotProduct_add, add_dotProduct, hu, hv, dotProduct_comm v u]
    ring
  have hminusEnergy : (u - v) ⬝ᵥ (u - v) = 2 * (1 - (u ⬝ᵥ v)) := by
    simp only [dotProduct_sub, sub_dotProduct, hu, hv, dotProduct_comm v u]
    ring
  have huPlus : u ⬝ᵥ (u + v) = 1 + (u ⬝ᵥ v) := by
    rw [dotProduct_add, hu]
  have hvPlus : v ⬝ᵥ (u + v) = 1 + (u ⬝ᵥ v) := by
    rw [dotProduct_add, hv, dotProduct_comm v u]
    ring
  have huMinus : u ⬝ᵥ (u - v) = 1 - (u ⬝ᵥ v) := by
    rw [dotProduct_sub, hu]
  have hvMinus : v ⬝ᵥ (u - v) = (u ⬝ᵥ v) - 1 := by
    rw [dotProduct_sub, hv, dotProduct_comm v u]
  rw [hplusEnergy, huPlus, hvPlus] at hplus
  rw [hminusEnergy, huMinus, hvMinus] at hminus
  have honePlus : 0 < 1 + (u ⬝ᵥ v) := by nlinarith
  have honeMinus : 0 < 1 - (u ⬝ᵥ v) := by nlinarith
  have hupPlus : sigma * (1 + (u ⬝ᵥ v)) ≤ 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos honePlus honePlus]
  have hupMinus : sigma * (1 - (u ⬝ᵥ v)) ≤ 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos honeMinus honeMinus]
  -- the lower bound from the common null vector
  obtain ⟨x, hx, hker⟩ := exists_common_null_of_twoAtom w g
  have hzero : x ⬝ᵥ (twoSpikeDefect sigma u v *ᵥ x) = 0 := by
    rw [← hmoment, Matrix.smul_mulVec, hker, smul_zero, dotProduct_zero]
  rw [dotProduct_twoSpikeDefect_mulVec] at hzero
  have hspec := sq_reading_add_sq_reading_le u v x hu hv hind
  have hxpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
  have hlow : 1 ≤ sigma * (1 + |u ⬝ᵥ v|) := by
    have hchain : x ⬝ᵥ x ≤ sigma * (1 + |u ⬝ᵥ v|) * (x ⬝ᵥ x) := by
      have := mul_le_mul_of_nonneg_left hspec hsigma
      linarith
    by_contra hcon
    push Not at hcon
    nlinarith
  rcases lt_or_ge (u ⬝ᵥ v) 0 with hc | hc
  · rw [abs_of_neg hc] at hlow ⊢
    linarith
  · rw [abs_of_nonneg hc] at hlow ⊢
    linarith

/-! ## The heavy pair with one spike -/

/-- The limit gap of the two heavy atoms with one spike of leverage `L`. -/
noncomputable def heavyPairSpikeGap (sigma L : ℝ) (u v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 * sigma) • (atomMatrix u + atomMatrix v) + L • atomMatrix u

/-- At the collapse moment, the triple gap of the heavy pair with the spike
`sqrt L • u` is the limit gap. -/
theorem tripleGap_heavyPair_spike_eq {sigma L : ℝ} {u v w g : Fin 3 → ℝ}
    (hmoment : (1 / 2 : ℝ) • (atomMatrix w + atomMatrix g) = twoSpikeDefect sigma u v) :
    atomMatrix w + atomMatrix g + L • atomMatrix u - 1 = heavyPairSpikeGap sigma L u v := by
  have hsum : atomMatrix w + atomMatrix g = (2 : ℝ) • twoSpikeDefect sigma u v := by
    rw [← hmoment, smul_smul]
    norm_num
  rw [hsum, heavyPairSpikeGap, twoSpikeDefect, smul_sub, smul_smul]
  all_goals
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    split_ifs <;> ring

theorem dotProduct_heavyPairSpikeGap_mulVec (sigma L : ℝ) (u v x : Fin 3 → ℝ) :
    x ⬝ᵥ (heavyPairSpikeGap sigma L u v *ᵥ x)
      = x ⬝ᵥ x - 2 * sigma * ((u ⬝ᵥ x) ^ 2 + (v ⬝ᵥ x) ^ 2) + L * (u ⬝ᵥ x) ^ 2 := by
  simp only [heavyPairSpikeGap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
    atomMatrix_form_eq_sq_reading]

/-- **THE REFUSAL AT LARGE SHARE.**  When `1 <= 2 sigma (1 - c^2)`, the heavy pair
with one spike is refused for every spike leverage.  The probe is the component
of `v` orthogonal to `u`. -/
theorem not_posDef_heavyPairSpikeGap_of_one_le {sigma L : ℝ} {u v : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hind : (u ⬝ᵥ v) ^ 2 < 1)
    (hshare : 1 ≤ 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2)) :
    ¬ (heavyPairSpikeGap sigma L u v).PosDef := by
  have hprobeEnergy : (v - (u ⬝ᵥ v) • u) ⬝ᵥ (v - (u ⬝ᵥ v) • u) = 1 - (u ⬝ᵥ v) ^ 2 := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hu, hv, dotProduct_comm v u]
    ring
  have huProbe : u ⬝ᵥ (v - (u ⬝ᵥ v) • u) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one, sub_self]
  have hvProbe : v ⬝ᵥ (v - (u ⬝ᵥ v) • u) = 1 - (u ⬝ᵥ v) ^ 2 := by
    rw [dotProduct_sub, dotProduct_smul, hv, smul_eq_mul, dotProduct_comm v u]
    ring
  have hne : v - (u ⬝ᵥ v) • u ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hprobeEnergy
    linarith
  refine not_posDef_of_probe_nonpos hne ?_
  rw [dotProduct_heavyPairSpikeGap_mulVec, hprobeEnergy, huProbe, hvProbe]
  have hpos : 0 < 1 - (u ⬝ᵥ v) ^ 2 := by linarith
  nlinarith

/-- **THE STRICT DOMINATION AT SMALL SHARE.**  When `2 sigma (1 - c^2) < 1`, the
heavy pair with one spike is positive definite for every spike leverage above
the explicit threshold `c^2 < (s + L (1 - c^2)) s`, where `s = 1 - 2 sigma (1 - c^2)`. -/
theorem posDef_heavyPairSpikeGap_of_lt {sigma L : ℝ} {u v : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hind : (u ⬝ᵥ v) ^ 2 < 1)
    (hshare : 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2) < 1)
    (hL : (u ⬝ᵥ v) ^ 2
      < (1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2) + L * (1 - (u ⬝ᵥ v) ^ 2))
        * (1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2))) :
    (heavyPairSpikeGap sigma L u v).PosDef := by
  have hsym : (heavyPairSpikeGap sigma L u v).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, heavyPairSpikeGap, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, atomMatrix, Matrix.vecMulVec_apply]
    by_cases hij : i = j
    · subst hij
      ring
    · simp only [hij, Ne.symm hij, ite_false]
      ring
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx => ?_⟩
  rw [star_trivial, dotProduct_heavyPairSpikeGap_mulVec]
  have hxpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
  have hgram := gram_bound_two_unit u v x hu hv hind
  have hD : 0 < 1 - (u ⬝ᵥ v) ^ 2 := by linarith
  have hs : 0 < 1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2) := by linarith
  have hcoef : 0 < 1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2) + L * (1 - (u ⬝ᵥ v) ^ 2) := by
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg (u ⬝ᵥ v), mul_nonpos_of_nonpos_of_nonneg hcon hs.le]
  by_cases hab : u ⬝ᵥ x = 0 ∧ v ⬝ᵥ x = 0
  · rw [hab.1, hab.2]
    nlinarith
  · -- the reduced two-by-two form is positive definite
    have hquad : 0 < (1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2) + L * (1 - (u ⬝ᵥ v) ^ 2)) * (u ⬝ᵥ x) ^ 2
        - 2 * (u ⬝ᵥ v) * (u ⬝ᵥ x) * (v ⬝ᵥ x)
        + (1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2)) * (v ⬝ᵥ x) ^ 2 := by
      by_cases hb : v ⬝ᵥ x = 0
      · have ha : u ⬝ᵥ x ≠ 0 := fun ha => hab ⟨ha, hb⟩
        rw [hb]
        have hasq : 0 < (u ⬝ᵥ x) ^ 2 := by positivity
        nlinarith [mul_pos hcoef hasq]
      · have hbsq : 0 < (v ⬝ᵥ x) ^ 2 := by positivity
        nlinarith [sq_nonneg ((1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2) + L * (1 - (u ⬝ᵥ v) ^ 2))
          * (u ⬝ᵥ x) - (u ⬝ᵥ v) * (v ⬝ᵥ x)),
          mul_pos (sub_pos.mpr hL) hbsq, hcoef]
    have key : 0 < (1 - (u ⬝ᵥ v) ^ 2)
        * (x ⬝ᵥ x - 2 * sigma * ((u ⬝ᵥ x) ^ 2 + (v ⬝ᵥ x) ^ 2) + L * (u ⬝ᵥ x) ^ 2) := by
      nlinarith [hgram, hquad]
    nlinarith [key, hD]

/-- **THE THRESHOLD.**  Under the collapse relation with nonnegative pairing, the
strict case `2 sigma (1 - c^2) < 1` is exactly `sigma < 2/3`, and exactly
`1/2 < c`. -/
theorem collapse_threshold {sigma c : ℝ} (hc0 : 0 ≤ c) (hrel : sigma * (1 + c) = 1) :
    (2 * sigma * (1 - c ^ 2) < 1 ↔ sigma < 2 / 3)
      ∧ (2 * sigma * (1 - c ^ 2) < 1 ↔ 1 / 2 < c) := by
  have hexpand : 2 * sigma * (1 - c ^ 2) = 2 * (1 - c) := by
    have : 2 * sigma * (1 - c ^ 2) = 2 * (sigma * (1 + c)) * (1 - c) := by ring
    rw [this, hrel]
    ring
  rw [hexpand]
  constructor
  · constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · constructor
    · intro h
      linarith
    · intro h
      linarith

/-- **THE COLLAPSE DICHOTOMY.**  At a two-atom two-spike defect moment with
nonnegative pairing, either the share is below `2/3` and the heavy pair with one
spike is positive definite at every large spike leverage, or the share is at
least `2/3` and that triple gap is refused at every spike leverage. -/
theorem twoSpikeCollapse_dichotomy {sigma : ℝ} {u v w g : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hind : (u ⬝ᵥ v) ^ 2 < 1) (hsigma : 0 ≤ sigma)
    (hc0 : 0 ≤ u ⬝ᵥ v)
    (hmoment : (1 / 2 : ℝ) • (atomMatrix w + atomMatrix g) = twoSpikeDefect sigma u v) :
    (sigma < 2 / 3 ∧ ∃ L₀ : ℝ, ∀ L, L₀ < L →
        (atomMatrix w + atomMatrix g + L • atomMatrix u - 1).PosDef)
      ∨ (2 / 3 ≤ sigma ∧ ∀ L : ℝ,
        ¬ (atomMatrix w + atomMatrix g + L • atomMatrix u - 1).PosDef) := by
  have hrel := share_mul_one_add_abs_eq_one_of_twoAtom_defect hu hv hind hsigma hmoment
  rw [abs_of_nonneg hc0] at hrel
  obtain ⟨hiffShare, -⟩ := collapse_threshold hc0 hrel
  rcases lt_or_ge sigma (2 / 3) with hlt | hge
  · left
    refine ⟨hlt, ?_⟩
    have hshare : 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2) < 1 := hiffShare.mpr hlt
    have hD : 0 < 1 - (u ⬝ᵥ v) ^ 2 := by linarith
    have hs : 0 < 1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2) := by linarith
    refine ⟨((u ⬝ᵥ v) ^ 2 / (1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2))
      - (1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2))) / (1 - (u ⬝ᵥ v) ^ 2), fun L hL => ?_⟩
    rw [tripleGap_heavyPair_spike_eq hmoment]
    refine posDef_heavyPairSpikeGap_of_lt hu hv hind hshare ?_
    rw [div_lt_iff₀ hD] at hL
    have hL' : (u ⬝ᵥ v) ^ 2 / (1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2))
        < 1 - 2 * sigma * (1 - (u ⬝ᵥ v) ^ 2) + L * (1 - (u ⬝ᵥ v) ^ 2) := by linarith
    rw [div_lt_iff₀ hs] at hL'
    exact hL'
  · right
    refine ⟨hge, fun L => ?_⟩
    rw [tripleGap_heavyPair_spike_eq hmoment]
    refine not_posDef_heavyPairSpikeGap_of_one_le hu hv hind ?_
    by_contra hcon
    push Not at hcon
    exact absurd (hiffShare.mp hcon) (not_lt.mpr hge)

/-! ## The moderate atom with the two spikes -/

/-- **THE NORMAL REFUSAL.**  A moderate atom with two spikes in independent
directions is refused by the spike normal when its normal reading is at most
unit, for every pair of spike leverages. -/
theorem not_posDef_moderate_twoSpikes_of_normal_reading_le {Lb Lf : ℝ} {x u v : Fin 3 → ℝ}
    (hind : (u ⬝ᵥ v) ^ 2 < (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (hread : (x ⬝ᵥ crossProduct u v) ^ 2 ≤ crossProduct u v ⬝ᵥ crossProduct u v) :
    ¬ (atomMatrix x + Lb • atomMatrix u + Lf • atomMatrix v - 1).PosDef := by
  have hnormEnergy : crossProduct u v ⬝ᵥ crossProduct u v
      = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := planarCross_self_dot u v
  have hne : crossProduct u v ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hnormEnergy
    linarith
  refine not_posDef_of_probe_nonpos hne ?_
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
    atomMatrix_form_eq_sq_reading, dot_self_cross, dot_cross_self]
  nlinarith [hread]

end Gtz
