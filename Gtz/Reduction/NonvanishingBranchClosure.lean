import Mathlib
import Gtz.Core.Basic
import Gtz.Design.LeverageBound
import Gtz.Design.DirectionBudget
import Gtz.LinAlg.ProjectionForm
import Gtz.Reduction.ConnectednessRoute

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The closure reduction: the nonvanishing branch decides the weighted conjecture

The weighted conjecture `Gtz.GtzWeighted m k` is the statement that every weighted design
has a dominating `k`-subset.  This module is the reduction of that statement to the designs
with all pairings nonzero, the NONVANISHING BRANCH.  The reduction has two halves.

## The dense half

The zero-pair set of a design is the set of ordered pairs of distinct atoms with a
vanishing pairing.  A design with a nonempty zero-pair set has a design near it with the
same weights and with a strictly smaller zero-pair set.  That design turns two atoms `c`
and `x` in their weighted plane.  With `lam = sqrt(t_x / t_c)` and `mu = sqrt(t_c / t_x)`
the new atoms are

  `a'_c = cos(angle) a_c + sin(angle) lam a_x`,
  `a'_x = -sin(angle) mu a_c + cos(angle) a_x`,

and every other atom stays.  The weighted Parseval identity holds for the new atoms,
because the cross terms have the factor `t_c lam - t_x mu = 0`.  For a third atom `f` the
new pairing of `c` with `f` is `cos(angle) <a_c, a_f> + sin(angle) lam <a_x, a_f>`.  The
new pairing of `c` with `x` at a zero pair is `sin(angle) cos(angle) (s_x - s_c) / (t_c lam)`.
Here `s_e = t_e |a_e|^2` is the share.  The case analysis of `Gtz.exists_rotation_data`
selects a zero pair and a plane.  The new pairing of that pair is nonzero on `(0, pi/2)`.
The case analysis uses two share laws.  An atom with no nonzero pairing has share zero or
one, because Parseval at the probe `a_d` reads `|a_d|^2 = t_d |a_d|^4`.  The sum of the
shares is the rank.  The pairs that are nonzero at angle zero stay nonzero near zero by
continuity.

## The closed half

Domination reads the atoms alone, and the set of atom families with a dominating
`k`-subset is closed (`Gtz.isClosed_atomsWeak`).  The turned atoms converge to the initial
atoms as the angle goes to zero.  A strong induction on the size of the zero-pair set
then moves the conjecture from the nonvanishing branch to every design.

## What is landed

* `Gtz.pairingZeroSet` and `Gtz.pairingZeroSet_eq_empty_iff` — the zero-pair set.
* `Gtz.rotatedAtom`, `Gtz.rotatedDesign` — the weighted rotation and its Parseval law.
* `Gtz.exists_rotation_data` — the zero pair that a rotation opens.
* `Gtz.exists_angle_pairingZeroSet_ssubset` — the zero-pair set shrinks strictly.
* `Gtz.hasDominatingSubset_of_nonvanishing_branch` — the induction.
* `Gtz.gtzWeighted_of_nonvanishing_branch`, `Gtz.gtzWeighted_iff_nonvanishing_branch`,
  `Gtz.gtzWeighted_six_three_of_nonvanishing_branch` — the reduction at every size
  `k < m` and at `(6, 3)`.

## What is NOT claimed

The hypothesis `k < m` is necessary for the dense half.  At `k = m` every design is an
orthogonal basis and the nonvanishing branch is empty.  No statement here is about the
conjecture on the branch itself.
-/

namespace Gtz

open Matrix

variable {m k : ℕ}

/-! ## Layer 0 — the zero-pair set -/

/-- The ZERO-PAIR SET of a design: the ordered pairs of distinct atoms with a vanishing
pairing. -/
noncomputable def pairingZeroSet (D : WeightedDesign m k) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun pair => pair.1 ≠ pair.2 ∧ D.atom pair.1 ⬝ᵥ D.atom pair.2 = 0

theorem mem_pairingZeroSet (D : WeightedDesign m k) (pair : Fin m × Fin m) :
    pair ∈ pairingZeroSet D ↔ pair.1 ≠ pair.2 ∧ D.atom pair.1 ⬝ᵥ D.atom pair.2 = 0 := by
  simp [pairingZeroSet]

/-- The zero-pair set is empty on the nonvanishing branch and only there. -/
theorem pairingZeroSet_eq_empty_iff (D : WeightedDesign m k) :
    pairingZeroSet D = ∅ ↔ ∀ c d : Fin m, c ≠ d → D.atom c ⬝ᵥ D.atom d ≠ 0 := by
  constructor
  · intro hempty c d hne hzero
    have hmem : (c, d) ∈ pairingZeroSet D := (mem_pairingZeroSet D (c, d)).mpr ⟨hne, hzero⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  · intro hbranch
    refine Finset.eq_empty_of_forall_notMem fun pair hmem => ?_
    obtain ⟨hne, hzero⟩ := (mem_pairingZeroSet D pair).mp hmem
    exact hbranch pair.1 pair.2 hne hzero

/-! ## Layer 1 — the two share laws -/

/-- **THE ISOLATED-ATOM LAW.**  An atom with no nonzero pairing has share zero or one:
Parseval at the probe `a_d` reads `|a_d|^2 = t_d |a_d|^4`. -/
theorem share_eq_zero_or_one_of_isolated (D : WeightedDesign m k) (d : Fin m)
    (hiso : ∀ x, x ≠ d → D.atom x ⬝ᵥ D.atom d = 0) :
    D.atom d ⬝ᵥ D.atom d = 0 ∨ D.weight d * (D.atom d ⬝ᵥ D.atom d) = 1 := by
  have hprobe := sum_weight_mul_sq_reading D (D.atom d)
  rw [Finset.sum_eq_single d (fun x _ hx => by rw [hiso x hx]; ring)
    (fun hnot => absurd (Finset.mem_univ d) hnot)] at hprobe
  have hfactor : (D.atom d ⬝ᵥ D.atom d) * (D.weight d * (D.atom d ⬝ᵥ D.atom d) - 1) = 0 := by
    linear_combination hprobe
  rcases mul_eq_zero.mp hfactor with hzero | hone
  · exact Or.inl hzero
  · exact Or.inr (by linarith)

/-- The sum of the shares is the rank, in the dot-product form. -/
theorem sum_weight_mul_dot_self (D : WeightedDesign m k) :
    ∑ x, D.weight x * (D.atom x ⬝ᵥ D.atom x) = (k : ℝ) := by
  simpa [leverageOf_eq_dotProduct] using sum_weight_mul_leverage D

/-- At positive rank some atom has a nonzero share. -/
theorem exists_share_ne_zero (D : WeightedDesign m k) (hk : 0 < k) :
    ∃ x, D.weight x * (D.atom x ⬝ᵥ D.atom x) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsum := sum_weight_mul_dot_self D
  rw [Finset.sum_eq_zero fun x _ => hall x] at hsum
  have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  linarith

/-- If `k < m` and two atoms have share one, then some third atom has a share that is not
one. -/
theorem exists_share_ne_one (D : WeightedDesign m k) (hk : k < m) {c d : Fin m}
    (hc : D.weight c * (D.atom c ⬝ᵥ D.atom c) = 1)
    (hd : D.weight d * (D.atom d ⬝ᵥ D.atom d) = 1) :
    ∃ x, x ≠ c ∧ x ≠ d ∧ D.weight x * (D.atom x ⬝ᵥ D.atom x) ≠ 1 := by
  by_contra hall
  push Not at hall
  have hone : ∀ x, D.weight x * (D.atom x ⬝ᵥ D.atom x) = 1 := by
    intro x
    by_cases hxc : x = c
    · rw [hxc]; exact hc
    · by_cases hxd : x = d
      · rw [hxd]; exact hd
      · exact hall x hxc hxd
  have hsum := sum_weight_mul_dot_self D
  rw [Finset.sum_congr rfl fun x _ => hone x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hcast : m = k := by exact_mod_cast hsum
  omega

/-! ## Layer 2 — the weighted rotation of two atoms -/

/-- The ROTATION SCALE of an ordered pair of atoms: the square root of the weight ratio. -/
noncomputable def rotationScale (D : WeightedDesign m k) (c x : Fin m) : ℝ :=
  Real.sqrt (D.weight x / D.weight c)

theorem rotationScale_pos (D : WeightedDesign m k) (c x : Fin m) : 0 < rotationScale D c x :=
  Real.sqrt_pos.mpr (div_pos (D.weight_pos x) (D.weight_pos c))

theorem weight_mul_rotationScale_sq (D : WeightedDesign m k) (c x : Fin m) :
    D.weight c * rotationScale D c x ^ 2 = D.weight x := by
  have hc : D.weight c ≠ 0 := (D.weight_pos c).ne'
  rw [rotationScale, Real.sq_sqrt (div_pos (D.weight_pos x) (D.weight_pos c)).le]
  field_simp

theorem rotationScale_mul_rotationScale (D : WeightedDesign m k) (c x : Fin m) :
    rotationScale D c x * rotationScale D x c = 1 := by
  have hc : D.weight c ≠ 0 := (D.weight_pos c).ne'
  have hx : D.weight x ≠ 0 := (D.weight_pos x).ne'
  rw [rotationScale, rotationScale,
    ← Real.sqrt_mul (div_pos (D.weight_pos x) (D.weight_pos c)).le]
  have hone : D.weight x / D.weight c * (D.weight c / D.weight x) = 1 := by
    field_simp
  rw [hone, Real.sqrt_one]

/-- The cross terms of the rotation cancel: `t_c lam = t_x mu`. -/
theorem weight_mul_rotationScale (D : WeightedDesign m k) (c x : Fin m) :
    D.weight c * rotationScale D c x = D.weight x * rotationScale D x c := by
  linear_combination (rotationScale D x c) * weight_mul_rotationScale_sq D c x
    - (D.weight c * rotationScale D c x) * rotationScale_mul_rotationScale D c x

/-- The ROTATED ATOMS: the atoms `c` and `x` turn in their weighted plane by the angle,
and every other atom stays. -/
noncomputable def rotatedAtom (D : WeightedDesign m k) (c x : Fin m) (angle : ℝ)
    (slot : Fin m) : Fin k → ℝ :=
  if slot = c then
    Real.cos angle • D.atom c + (Real.sin angle * rotationScale D c x) • D.atom x
  else if slot = x then
    (-(Real.sin angle) * rotationScale D x c) • D.atom c + Real.cos angle • D.atom x
  else D.atom slot

theorem rotatedAtom_left (D : WeightedDesign m k) (c x : Fin m) (angle : ℝ) :
    rotatedAtom D c x angle c
      = Real.cos angle • D.atom c + (Real.sin angle * rotationScale D c x) • D.atom x := by
  simp [rotatedAtom]

theorem rotatedAtom_right (D : WeightedDesign m k) {c x : Fin m} (hcx : c ≠ x) (angle : ℝ) :
    rotatedAtom D c x angle x
      = (-(Real.sin angle) * rotationScale D x c) • D.atom c + Real.cos angle • D.atom x := by
  simp [rotatedAtom, hcx.symm]

theorem rotatedAtom_of_ne (D : WeightedDesign m k) (c x : Fin m) (angle : ℝ) {slot : Fin m}
    (hc : slot ≠ c) (hx : slot ≠ x) : rotatedAtom D c x angle slot = D.atom slot := by
  simp [rotatedAtom, hc, hx]

/-- At angle zero the rotation is the identity. -/
theorem rotatedAtom_zero (D : WeightedDesign m k) (c x : Fin m) :
    rotatedAtom D c x 0 = D.atom := by
  funext slot
  by_cases hc : slot = c
  · subst hc
    simp [rotatedAtom]
  · by_cases hx : slot = x
    · subst hx
      simp [rotatedAtom, hc]
    · simp [rotatedAtom, hc, hx]

/-- The rotated atoms are continuous in the angle. -/
theorem continuous_rotatedAtom (D : WeightedDesign m k) (c x : Fin m) :
    Continuous fun angle : ℝ => rotatedAtom D c x angle := by
  refine continuous_pi fun slot => ?_
  by_cases hc : slot = c
  · subst hc
    simp only [rotatedAtom_left]
    fun_prop
  · by_cases hx : slot = x
    · subst hx
      simp only [rotatedAtom_right D (fun h => hc h.symm)]
      fun_prop
    · simp only [rotatedAtom_of_ne D c x _ hc hx]
      exact continuous_const

/-- **THE PARSEVAL LAW OF THE ROTATION.** -/
theorem rotatedAtom_parseval (D : WeightedDesign m k) {c x : Fin m} (hcx : c ≠ x)
    (angle : ℝ) :
    ∑ slot, D.weight slot • atomMatrix (rotatedAtom D c x angle slot) = 1 := by
  have hsplit : ∀ g : Fin m → Matrix (Fin k) (Fin k) ℝ,
      ∑ slot, g slot = g c + g x + ∑ slot ∈ (Finset.univ.erase c).erase x, g slot := by
    intro g
    have hxmem : x ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hcx.symm, Finset.mem_univ x⟩
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ c),
      ← Finset.add_sum_erase (Finset.univ.erase c) g hxmem, add_assoc]
  rw [← D.isParseval, hsplit, hsplit fun slot => D.weight slot • atomMatrix (D.atom slot)]
  congr 1
  · have h1 := weight_mul_rotationScale_sq D c x
    have h2 := weight_mul_rotationScale_sq D x c
    have h3 := weight_mul_rotationScale D c x
    have hcs := Real.cos_sq_add_sin_sq angle
    rw [rotatedAtom_left, rotatedAtom_right D hcx]
    ext i j
    simp only [atomMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (D.atom c i * D.atom c j * D.weight c
        + D.atom x i * D.atom x j * D.weight x) * hcs
      + (D.atom c i * D.atom c j * Real.sin angle ^ 2) * h2
      + (D.atom x i * D.atom x j * Real.sin angle ^ 2) * h1
      + ((D.atom c i * D.atom x j + D.atom x i * D.atom c j) * Real.sin angle
          * Real.cos angle) * h3
  · refine Finset.sum_congr rfl fun slot hslot => ?_
    have hx : slot ≠ x := (Finset.mem_erase.mp hslot).1
    have hc : slot ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hslot).2).1
    rw [rotatedAtom_of_ne D c x angle hc hx]

/-- The ROTATED DESIGN: the rotated atoms with the weights of the initial design. -/
noncomputable def rotatedDesign (D : WeightedDesign m k) (c x : Fin m) (hcx : c ≠ x)
    (angle : ℝ) : WeightedDesign m k where
  atom := rotatedAtom D c x angle
  weight := D.weight
  weight_pos := D.weight_pos
  weight_sum_one := D.weight_sum_one
  isParseval := rotatedAtom_parseval D hcx angle

theorem rotatedDesign_atom (D : WeightedDesign m k) (c x : Fin m) (hcx : c ≠ x) (angle : ℝ) :
    (rotatedDesign D c x hcx angle).atom = rotatedAtom D c x angle := rfl

/-! ## Layer 3 — the pairings that a rotation opens -/

/-- The pairing of the turned atom `c` with a third atom. -/
theorem rotatedAtom_left_dot_of_ne (D : WeightedDesign m k) (c x : Fin m) (angle : ℝ)
    {f : Fin m} (hfc : f ≠ c) (hfx : f ≠ x) :
    rotatedAtom D c x angle c ⬝ᵥ rotatedAtom D c x angle f
      = Real.cos angle * (D.atom c ⬝ᵥ D.atom f)
        + Real.sin angle * rotationScale D c x * (D.atom x ⬝ᵥ D.atom f) := by
  rw [rotatedAtom_left, rotatedAtom_of_ne D c x angle hfc hfx]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- The pairing of the two turned atoms at a zero pair. -/
theorem rotatedAtom_pair_dot (D : WeightedDesign m k) {c x : Fin m} (hcx : c ≠ x) (angle : ℝ)
    (hzero : D.atom c ⬝ᵥ D.atom x = 0) :
    rotatedAtom D c x angle c ⬝ᵥ rotatedAtom D c x angle x
      = Real.sin angle * Real.cos angle
        * (rotationScale D c x * (D.atom x ⬝ᵥ D.atom x)
          - rotationScale D x c * (D.atom c ⬝ᵥ D.atom c)) := by
  have hzero' : D.atom x ⬝ᵥ D.atom c = 0 := by rw [dotProduct_comm]; exact hzero
  rw [rotatedAtom_left, rotatedAtom_right D hcx]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hzero, hzero']
  ring

/-- The bracket of the pair pairing is the share difference divided by `t_c lam`. -/
theorem weight_mul_rotationScale_mul_bracket (D : WeightedDesign m k) (c x : Fin m) :
    D.weight c * rotationScale D c x
        * (rotationScale D c x * (D.atom x ⬝ᵥ D.atom x)
          - rotationScale D x c * (D.atom c ⬝ᵥ D.atom c))
      = D.weight x * (D.atom x ⬝ᵥ D.atom x) - D.weight c * (D.atom c ⬝ᵥ D.atom c) := by
  linear_combination (D.atom x ⬝ᵥ D.atom x) * weight_mul_rotationScale_sq D c x
    - (D.weight c * (D.atom c ⬝ᵥ D.atom c)) * rotationScale_mul_rotationScale D c x

theorem sin_pos_of_mem_Ioo_half_pi {angle : ℝ} (hangle : angle ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin angle :=
  Real.sin_pos_of_pos_of_lt_pi hangle.1 (by linarith [hangle.2, Real.pi_pos])

/-- A third atom with a nonzero pairing with the second atom of a zero pair opens that
zero pair.  The rotation turns the first atom and the third atom. -/
theorem rotatedAtom_left_dot_ne_zero (D : WeightedDesign m k) (c x : Fin m) {angle : ℝ}
    (hangle : angle ∈ Set.Ioo 0 (Real.pi / 2)) {f : Fin m} (hfc : f ≠ c) (hfx : f ≠ x)
    (hzero : D.atom c ⬝ᵥ D.atom f = 0) (hxf : D.atom x ⬝ᵥ D.atom f ≠ 0) :
    rotatedAtom D c x angle c ⬝ᵥ rotatedAtom D c x angle f ≠ 0 := by
  rw [rotatedAtom_left_dot_of_ne D c x angle hfc hfx, hzero, mul_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero (sin_pos_of_mem_Ioo_half_pi hangle).ne'
    (rotationScale_pos D c x).ne') hxf

/-- The rotation of the two atoms of a zero pair opens the pair, if the two shares are
different. -/
theorem rotatedAtom_pair_dot_ne_zero (D : WeightedDesign m k) {c x : Fin m} (hcx : c ≠ x)
    {angle : ℝ} (hangle : angle ∈ Set.Ioo 0 (Real.pi / 2))
    (hzero : D.atom c ⬝ᵥ D.atom x = 0)
    (hshare : D.weight x * (D.atom x ⬝ᵥ D.atom x) ≠ D.weight c * (D.atom c ⬝ᵥ D.atom c)) :
    rotatedAtom D c x angle c ⬝ᵥ rotatedAtom D c x angle x ≠ 0 := by
  rw [rotatedAtom_pair_dot D hcx angle hzero]
  have hcos : 0 < Real.cos angle :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hangle.1, Real.pi_pos], hangle.2⟩
  have hbracket : rotationScale D c x * (D.atom x ⬝ᵥ D.atom x)
      - rotationScale D x c * (D.atom c ⬝ᵥ D.atom c) ≠ 0 := by
    intro hzb
    apply hshare
    have hkey := weight_mul_rotationScale_mul_bracket D c x
    rw [hzb, mul_zero] at hkey
    linarith
  exact mul_ne_zero (mul_ne_zero (sin_pos_of_mem_Ioo_half_pi hangle).ne' hcos.ne') hbracket

/-- **THE ROTATION DATA OF A ZERO PAIR.**  If `k < m` and `0 < k`, every zero pair gives a
zero pair `(u, y)` and a plane `(u, x)`.  The rotation of that plane opens `(u, y)` at every
angle in `(0, pi/2)`. -/
theorem exists_rotation_data (D : WeightedDesign m k) (hk : k < m) (hk0 : 0 < k)
    {c d : Fin m} (hcd : c ≠ d) (hzero : D.atom c ⬝ᵥ D.atom d = 0) :
    ∃ u x y : Fin m, u ≠ x ∧ u ≠ y ∧ D.atom u ⬝ᵥ D.atom y = 0 ∧
      ∀ angle ∈ Set.Ioo 0 (Real.pi / 2),
        rotatedAtom D u x angle u ⬝ᵥ rotatedAtom D u x angle y ≠ 0 := by
  by_cases hA : ∃ x, x ≠ c ∧ x ≠ d ∧ D.atom x ⬝ᵥ D.atom d ≠ 0
  · obtain ⟨x, hxc, hxd, hx⟩ := hA
    exact ⟨c, x, d, fun h => hxc h.symm, hcd, hzero, fun angle hangle =>
      rotatedAtom_left_dot_ne_zero D c x hangle hcd.symm (fun h => hxd h.symm) hzero hx⟩
  by_cases hB : ∃ x, x ≠ c ∧ x ≠ d ∧ D.atom x ⬝ᵥ D.atom c ≠ 0
  · obtain ⟨x, hxc, hxd, hx⟩ := hB
    have hzero' : D.atom d ⬝ᵥ D.atom c = 0 := by rw [dotProduct_comm]; exact hzero
    exact ⟨d, x, c, fun h => hxd h.symm, hcd.symm, hzero', fun angle hangle =>
      rotatedAtom_left_dot_ne_zero D d x hangle hcd (fun h => hxc h.symm) hzero' hx⟩
  push Not at hA hB
  have hisoC : ∀ x, x ≠ c → D.atom x ⬝ᵥ D.atom c = 0 := by
    intro x hxc
    by_cases hxd : x = d
    · rw [hxd, dotProduct_comm]; exact hzero
    · exact hB x hxc hxd
  by_cases hne : D.weight d * (D.atom d ⬝ᵥ D.atom d) ≠ D.weight c * (D.atom c ⬝ᵥ D.atom c)
  · exact ⟨c, d, d, hcd, hcd, hzero, fun angle hangle =>
      rotatedAtom_pair_dot_ne_zero D hcd hangle hzero hne⟩
  push Not at hne
  rcases share_eq_zero_or_one_of_isolated D c hisoC with hc0 | hc1
  · obtain ⟨x, hx⟩ := exists_share_ne_zero D hk0
    have hxc : x ≠ c := fun hxc => hx (by rw [hxc, hc0, mul_zero])
    have hzcx : D.atom c ⬝ᵥ D.atom x = 0 := by rw [dotProduct_comm]; exact hisoC x hxc
    refine ⟨c, x, x, hxc.symm, hxc.symm, hzcx, fun angle hangle =>
      rotatedAtom_pair_dot_ne_zero D hxc.symm hangle hzcx ?_⟩
    rw [hc0, mul_zero]
    exact hx
  · have hd1 : D.weight d * (D.atom d ⬝ᵥ D.atom d) = 1 := hne.trans hc1
    obtain ⟨x, hxc, _, hx⟩ := exists_share_ne_one D hk hc1 hd1
    have hzcx : D.atom c ⬝ᵥ D.atom x = 0 := by rw [dotProduct_comm]; exact hisoC x hxc
    refine ⟨c, x, x, hxc.symm, hxc.symm, hzcx, fun angle hangle =>
      rotatedAtom_pair_dot_ne_zero D hxc.symm hangle hzcx ?_⟩
    rw [hc1]
    exact hx

/-! ## Layer 4 — the zero-pair set shrinks -/

/-- **THE SHRINK LEMMA.**  A design with a zero pair has a rotation with this property: at
every small angle, the rotated design has a strictly smaller zero-pair set. -/
theorem exists_angle_pairingZeroSet_ssubset (D : WeightedDesign m k) (hk : k < m)
    (hk0 : 0 < k) (hne : (pairingZeroSet D).Nonempty) :
    ∃ u x : Fin m, ∃ hux : u ≠ x, ∃ bound : ℝ, 0 < bound ∧
      ∀ angle ∈ Set.Ioo 0 bound,
        pairingZeroSet (rotatedDesign D u x hux angle) ⊂ pairingZeroSet D := by
  obtain ⟨⟨c, d⟩, hmem⟩ := hne
  obtain ⟨hcd, hzero⟩ := (mem_pairingZeroSet D (c, d)).mp hmem
  obtain ⟨u, x, y, hux, huy, hzuy, hgood⟩ := exists_rotation_data D hk hk0 hcd hzero
  have hcont := continuous_rotatedAtom D u x
  have hstay : ∀ᶠ angle in nhds (0 : ℝ),
      ∀ pair ∈ Finset.univ.filter (fun pair : Fin m × Fin m =>
        D.atom pair.1 ⬝ᵥ D.atom pair.2 ≠ 0),
        rotatedAtom D u x angle pair.1 ⬝ᵥ rotatedAtom D u x angle pair.2 ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro pair hpair
    have hpair' : D.atom pair.1 ⬝ᵥ D.atom pair.2 ≠ 0 := (Finset.mem_filter.mp hpair).2
    have hc : Continuous fun angle : ℝ =>
        rotatedAtom D u x angle pair.1 ⬝ᵥ rotatedAtom D u x angle pair.2 :=
      ((continuous_apply pair.1).comp hcont).dotProduct ((continuous_apply pair.2).comp hcont)
    refine hc.continuousAt.eventually_ne ?_
    rw [rotatedAtom_zero]
    exact hpair'
  obtain ⟨radius, hradius, hball⟩ := Metric.eventually_nhds_iff.mp hstay
  refine ⟨u, x, hux, min radius (Real.pi / 2), lt_min hradius (by positivity),
    fun angle hangle => ?_⟩
  have hsmall : angle ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨hangle.1, lt_of_lt_of_le hangle.2 (min_le_right _ _)⟩
  have hdist : dist angle 0 < radius := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hangle.1]
    exact lt_of_lt_of_le hangle.2 (min_le_left _ _)
  have hkeep := hball hdist
  have hsub : pairingZeroSet (rotatedDesign D u x hux angle) ⊆ pairingZeroSet D := by
    intro pair hpair
    obtain ⟨hne', hzero'⟩ := (mem_pairingZeroSet _ pair).mp hpair
    refine (mem_pairingZeroSet D pair).mpr ⟨hne', ?_⟩
    by_contra hnz
    exact hkeep pair (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩) hzero'
  refine (Finset.ssubset_iff_of_subset hsub).mpr
    ⟨(u, y), (mem_pairingZeroSet D (u, y)).mpr ⟨huy, hzuy⟩, fun hmem' => ?_⟩
  exact hgood angle hsmall ((mem_pairingZeroSet _ (u, y)).mp hmem').2

/-! ## Layer 5 — the closure reduction -/

/-- At rank zero the empty subset dominates. -/
theorem hasDominatingSubset_of_rank_zero (D : WeightedDesign m 0) : HasDominatingSubset D :=
  ⟨∅, Finset.card_empty, by
    show (subsetSum D ∅ - 1).PosSemidef
    rw [Subsingleton.elim (subsetSum D ∅ - 1) 0]
    exact Matrix.PosSemidef.zero⟩

/-- **THE INDUCTION.**  If every design of the nonvanishing branch has a dominating
subset, then every design has one.  The proof is a strong induction on the size of the
zero-pair set.  The rotated designs at small angles have smaller zero-pair sets, and the
induction hypothesis gives their dominators.  The dominated atom families are a closed
set, and the rotated atoms converge to the initial atoms. -/
theorem hasDominatingSubset_of_nonvanishing_branch (hk : k < m)
    (hbranch : ∀ D : WeightedDesign m k, pairingZeroSet D = ∅ → HasDominatingSubset D)
    (D : WeightedDesign m k) : HasDominatingSubset D := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    exact hasDominatingSubset_of_rank_zero D
  suffices hall : ∀ count : ℕ, ∀ E : WeightedDesign m k,
      (pairingZeroSet E).card = count → HasDominatingSubset E from hall _ D rfl
  intro count
  refine Nat.strong_induction_on count ?_
  intro count ih E hcard
  by_cases hempty : pairingZeroSet E = ∅
  · exact hbranch E hempty
  obtain ⟨u, x, hux, bound, hbound, hshrink⟩ :=
    exists_angle_pairingZeroSet_ssubset E hk hk0 (Finset.nonempty_iff_ne_empty.mpr hempty)
  have hpath : Continuous fun angle : ℝ => rotatedAtom E u x angle := continuous_rotatedAtom E u x
  have hfreq : ∃ᶠ angle in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      rotatedAtom E u x angle ∈ {atoms : Fin m → Fin k → ℝ | AtomsWeak k atoms} := by
    refine Filter.Eventually.frequently ?_
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨bound, hbound, fun angle hdist hpos => ?_⟩
    have hpos' : 0 < angle := hpos
    have hmem : angle ∈ Set.Ioo 0 bound :=
      ⟨hpos', by rwa [Real.dist_eq, sub_zero, abs_of_pos hpos'] at hdist⟩
    have hlt : (pairingZeroSet (rotatedDesign E u x hux angle)).card < count := by
      rw [← hcard]
      exact Finset.card_lt_card (hshrink angle hmem)
    show AtomsWeak k (rotatedAtom E u x angle)
    exact (atomsWeak_iff (rotatedDesign E u x hux angle)).mpr
      (ih _ hlt (rotatedDesign E u x hux angle) rfl)
  have htend : Filter.Tendsto (fun angle : ℝ => rotatedAtom E u x angle)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds E.atom) := by
    rw [← rotatedAtom_zero E u x]
    exact tendsto_nhdsWithin_of_tendsto_nhds hpath.continuousAt.tendsto
  exact (atomsWeak_iff E).mp ((isClosed_atomsWeak m k).mem_of_frequently_of_tendsto hfreq htend)

/-- **THE CLOSURE REDUCTION.**  If `k < m`, the weighted conjecture on the nonvanishing
branch gives the weighted conjecture. -/
theorem gtzWeighted_of_nonvanishing_branch (hk : k < m)
    (hbranch : ∀ D : WeightedDesign m k,
      (∀ c d : Fin m, c ≠ d → D.atom c ⬝ᵥ D.atom d ≠ 0) →
      ∃ C : Finset (Fin m), C.card = k ∧ Dominates D C) :
    GtzWeighted m k :=
  fun D => hasDominatingSubset_of_nonvanishing_branch hk
    (fun E hempty => hbranch E ((pairingZeroSet_eq_empty_iff E).mp hempty)) D

/-- The weighted conjecture is equivalent to its restriction to the nonvanishing branch. -/
theorem gtzWeighted_iff_nonvanishing_branch (hk : k < m) :
    GtzWeighted m k ↔ ∀ D : WeightedDesign m k,
      (∀ c d : Fin m, c ≠ d → D.atom c ⬝ᵥ D.atom d ≠ 0) →
      ∃ C : Finset (Fin m), C.card = k ∧ Dominates D C :=
  ⟨fun hall D _ => hall D, gtzWeighted_of_nonvanishing_branch hk⟩

/-- **THE CLOSURE REDUCTION AT `(6, 3)`.**  A proof of the weighted conjecture at `(6, 3)`
can start from the hypothesis that all fifteen pairings are nonzero. -/
theorem gtzWeighted_six_three_of_nonvanishing_branch
    (hbranch : ∀ D : WeightedDesign 6 3,
      (∀ c d : Fin 6, c ≠ d → D.atom c ⬝ᵥ D.atom d ≠ 0) →
      ∃ C : Finset (Fin 6), C.card = 3 ∧ Dominates D C) :
    GtzWeighted 6 3 :=
  gtzWeighted_of_nonvanishing_branch (by norm_num) hbranch

end Gtz
