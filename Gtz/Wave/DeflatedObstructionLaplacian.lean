import Gtz.Wave.SpikedRankTwoPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The obstruction Laplacian: the exact reading of the AM-GM core, and where it is blind

`Gtz.sum_mul_sum_le_of_nonneg_offDiag` (`Gtz/Wave/SpikedRankTwoPair.lean`) is the first step of
Case B of `Gtz.exists_dominating_pair_of_heavy`, with the design and the balance removed.  It
says that a symmetric obstruction with nonnegative off-diagonal entries has a quadratic form
below its row sums against the squares of the probe.  This module gives that step its exact
reading and then shows where the whole family of certificates that rest on it goes blind.

## The reading

Put `Lap = diag(row sums of O) - O`.  The slack of the core at a probe is the quadratic form
of `Lap`, and `Gtz.obstructionLaplacianForm` names it.  The core is the statement that `Lap` is
positive semidefinite, and `lambda_min(Lap) < 0` is the sharpest member of the family, because
every probe form of Case B reads a single value of that one form.

`Gtz.obstructionLaplacianForm_eq_half_sum_sq` upgrades the inequality to an IDENTITY:

    Lap-form(probe) = (1/2) * sum over pairs of O(r,c) * (probe r - probe c)^2.

Three consequences follow at once.  The diagonal of the obstruction never enters, so the
diagonal extension that `Gtz.deflatedObstruction` chooses is free
(`Gtz.obstructionLaplacianForm_congr_offDiag`).  A constant probe gives zero, so the form is
never definite (`Gtz.obstructionLaplacianForm_const`).  And the core itself is one line of the
identity (`Gtz.obstructionLaplacianForm_nonneg_of_nonneg_offDiag`).

## Where the family is blind

A proof through the core must exhibit a probe with a NEGATIVE Lap-form, without use of the
failure assumption.  At the icosahedron no such probe exists over a whole interval of the scale
total, and five of the ten deflated pairs are positive definite there.  So the certificate family
cannot see a chart that the residue settles.

The blindness is exact.  At uniform scale `w` write `u = 1/2 - w` for the shifted diagonal.  The
deflated plane of the icosahedron at any pivot is a regular pentagon.  Its ten off-diagonal
obstructions take exactly two values, one on the five COHERENT pairs and one on the five
INCOHERENT pairs, and the five coherent pairs form a five-cycle:

    O(coherent)   = -(100 u^3 - 15 u + sqrt 5) / (50 u),
    O(incoherent) = -(100 u^3 - 15 u - sqrt 5) / (50 u).

The Laplacian of a pentagon with those two weights has spectrum `{0, l1, l1, l2, l2}` with

    l1 = 3/2 + 1/(10 u) - 10 u^2,   l2 = 3/2 - 1/(10 u) - 10 u^2,

so it is positive semidefinite exactly when `100 u^3 - 15 u + 1 <= 0`.  The root of that cubic
is `u* = 0.34826129193225875` and the matching scale total is `W* = 3 - 6 u* = 0.91043224840644750`,
so the core is blind for every scale total `W` in the open interval from `W*` to one.  The
blind set is open and generic: a perturbation of size `1e-2` keeps every argmax pivot blind at
`W = 0.99`, and a hill climb reached a chart with no symmetry whose second eigenvalue is
`0.105308088`.

`Gtz.icosaPentagonLaplacian_nonneg` is the kernel witness of that blindness, at the rational
point `u = 17/50`, that is uniform scale `4/25` and scale total `24/25`.  There the cubic is
`-106/625`, both eigenvalues are positive (`l1 = 0.63811764705882357`,
`l2 = 0.04988235294117647`), and the COHERENT weight is STRICTLY NEGATIVE
(`Gtz.icosaCoherentWeight_witness_neg`).  A strictly negative obstruction is a positive definite
deflated pair.  So the hypothesis of the core fails at five of the ten pairs, the conclusion of
the core holds all the same, and no probe of the family separates the two facts.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.obstructionLaplacianForm` and the identity `Gtz.obstructionLaplacianForm_eq_half_sum_sq`.
* `Gtz.sum_mul_sum_le_iff_obstructionLaplacianForm_nonneg` — the landed core IS this form.
* `Gtz.obstructionLaplacianForm_congr_offDiag`, `Gtz.obstructionLaplacianForm_const`,
  `Gtz.obstructionLaplacianForm_nonneg_of_nonneg_offDiag`.
* `Gtz.pentagonCycleSum`, `Gtz.pentagramCycleSum`, and the two SOS laws
  `Gtz.pentagonLowerForm_nonneg`, `Gtz.pentagonUpperForm_nonneg`, each an explicit two-square
  certificate over `Q(sqrt 5)`.
* `Gtz.pentagon_combination_nonneg` — the sharp criterion: a pentagon with weights `a` on the
  five-cycle and `b` on the pentagram has a positive semidefinite Laplacian as soon as
  `a (5 + sqrt 5) + b (5 - sqrt 5)` and `a (5 - sqrt 5) + b (5 + sqrt 5)` are nonnegative.
  Those two quantities are twice the two eigenvalues.
* `Gtz.pentagonObstruction` and `Gtz.obstructionLaplacianForm_pentagon` — the bridge from the
  abstract form to the two-value pentagon.
* `Gtz.icosaBlindCubic`, `Gtz.icosaCoherentWeight`, `Gtz.icosaIncoherentWeight`, and the two
  eigenvalue identities `Gtz.icosaWeight_lower`, `Gtz.icosaWeight_upper`.
* `Gtz.icosaPentagonLaplacian_nonneg_of_cubic_nonpos` and the kernel witness
  `Gtz.icosaPentagonLaplacian_nonneg` with `Gtz.icosaCoherentWeight_witness_neg`.

## What this module does NOT prove

The identification of the two weights with the deflation of `Gtz.icosaDesign` at uniform scale
is recorded, not proved here.  It was checked exactly in `Q(sqrt 5)` on 2026-09-13: the atom
Gram of the normalised icosahedron frame has diagonal `1/2` and off-diagonal `± sqrt 5 / 10`,
the ten obstructions at any pivot take exactly the two values above, the five coherent pairs
form a five-cycle, and five of the ten deflated pairs are positive definite at `u = 17/50`.
A later module can land that bridge from `Gtz.icosaAtom` in about two hundred lines.
-/

namespace Gtz

/-! ## Layer 1 — the obstruction Laplacian of any symmetric obstruction -/

/-- The **OBSTRUCTION LAPLACIAN FORM** at a probe: the slack of the AM-GM core.  It is the
quadratic form of `diag(row sums of the obstruction) - obstruction` on the region. -/
def obstructionLaplacianForm {slotCount : ℕ} (region : Finset (Fin slotCount))
    (obstruction : Fin slotCount → Fin slotCount → ℝ) (probe : Fin slotCount → ℝ) : ℝ :=
  (∑ rowSlot ∈ region, probe rowSlot ^ 2 * ∑ colSlot ∈ region, obstruction rowSlot colSlot)
    - ∑ rowSlot ∈ region, ∑ colSlot ∈ region,
        probe rowSlot * probe colSlot * obstruction rowSlot colSlot

/-- **THE LANDED AM-GM CORE IS EXACTLY THE POSITIVE SEMIDEFINITENESS OF THE LAPLACIAN.**  The
conclusion of `Gtz.sum_mul_sum_le_of_nonneg_offDiag` and the nonnegativity of this form are the
same statement, term for term. -/
theorem sum_mul_sum_le_iff_obstructionLaplacianForm_nonneg {slotCount : ℕ}
    (region : Finset (Fin slotCount)) (obstruction : Fin slotCount → Fin slotCount → ℝ)
    (probe : Fin slotCount → ℝ) :
    (∑ rowSlot ∈ region, ∑ colSlot ∈ region,
        probe rowSlot * probe colSlot * obstruction rowSlot colSlot)
        ≤ (∑ rowSlot ∈ region, probe rowSlot ^ 2 * ∑ colSlot ∈ region, obstruction rowSlot colSlot)
      ↔ 0 ≤ obstructionLaplacianForm region obstruction probe := by
  rw [obstructionLaplacianForm, sub_nonneg]

/-- **THE LAPLACIAN IDENTITY.**  For a symmetric obstruction the form is half the weighted sum
of the squared probe differences.  This upgrades the core from an inequality to an identity, and
it is the whole content of the Case B probe family. -/
theorem obstructionLaplacianForm_eq_half_sum_sq {slotCount : ℕ} (region : Finset (Fin slotCount))
    {obstruction : Fin slotCount → Fin slotCount → ℝ}
    (hsymm : ∀ rowSlot colSlot, obstruction rowSlot colSlot = obstruction colSlot rowSlot)
    (probe : Fin slotCount → ℝ) :
    obstructionLaplacianForm region obstruction probe
      = (1 / 2) * ∑ rowSlot ∈ region, ∑ colSlot ∈ region,
          obstruction rowSlot colSlot * (probe rowSlot - probe colSlot) ^ 2 := by
  have hswap : (∑ rowSlot ∈ region, ∑ colSlot ∈ region,
        probe colSlot ^ 2 * obstruction rowSlot colSlot)
      = ∑ rowSlot ∈ region, ∑ colSlot ∈ region,
          probe rowSlot ^ 2 * obstruction rowSlot colSlot := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun outer _ => Finset.sum_congr rfl fun inner _ => ?_
    rw [hsymm inner outer]
  have hrow : (∑ rowSlot ∈ region, probe rowSlot ^ 2 * ∑ colSlot ∈ region,
        obstruction rowSlot colSlot)
      = ∑ rowSlot ∈ region, ∑ colSlot ∈ region,
          probe rowSlot ^ 2 * obstruction rowSlot colSlot :=
    Finset.sum_congr rfl fun rowSlot _ => Finset.mul_sum _ _ _
  have hsplit : (∑ rowSlot ∈ region, ∑ colSlot ∈ region,
        obstruction rowSlot colSlot * (probe rowSlot - probe colSlot) ^ 2)
      = (∑ rowSlot ∈ region, ∑ colSlot ∈ region,
          probe rowSlot ^ 2 * obstruction rowSlot colSlot)
        + (∑ rowSlot ∈ region, ∑ colSlot ∈ region,
            probe colSlot ^ 2 * obstruction rowSlot colSlot)
        - 2 * ∑ rowSlot ∈ region, ∑ colSlot ∈ region,
            probe rowSlot * probe colSlot * obstruction rowSlot colSlot := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun rowSlot _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun colSlot _ => by ring
  rw [obstructionLaplacianForm, hsplit, hswap, hrow]
  ring

/-- **THE DIAGONAL NEVER ENTERS.**  Two obstructions that agree off the diagonal have the same
Laplacian form.  So the diagonal extension of `Gtz.deflatedObstruction` is free, and no
certificate of the family can read it. -/
theorem obstructionLaplacianForm_congr_offDiag {slotCount : ℕ} (region : Finset (Fin slotCount))
    {first second : Fin slotCount → Fin slotCount → ℝ}
    (hfirst : ∀ rowSlot colSlot, first rowSlot colSlot = first colSlot rowSlot)
    (hsecond : ∀ rowSlot colSlot, second rowSlot colSlot = second colSlot rowSlot)
    (hoff : ∀ rowSlot ∈ region, ∀ colSlot ∈ region, rowSlot ≠ colSlot →
      first rowSlot colSlot = second rowSlot colSlot)
    (probe : Fin slotCount → ℝ) :
    obstructionLaplacianForm region first probe = obstructionLaplacianForm region second probe := by
  rw [obstructionLaplacianForm_eq_half_sum_sq region hfirst probe,
    obstructionLaplacianForm_eq_half_sum_sq region hsecond probe]
  refine congrArg _ (Finset.sum_congr rfl fun rowSlot hrow => Finset.sum_congr rfl
    fun colSlot hcol => ?_)
  rcases eq_or_ne rowSlot colSlot with rfl | hne
  · simp
  · rw [hoff rowSlot hrow colSlot hcol hne]

/-- A constant probe gives a zero Laplacian form, so the form is never definite.  This is the
zero eigenvalue that every pentagon spectrum in the record carries. -/
theorem obstructionLaplacianForm_const {slotCount : ℕ} (region : Finset (Fin slotCount))
    {obstruction : Fin slotCount → Fin slotCount → ℝ}
    (hsymm : ∀ rowSlot colSlot, obstruction rowSlot colSlot = obstruction colSlot rowSlot)
    (value : ℝ) :
    obstructionLaplacianForm region obstruction (fun _ => value) = 0 := by
  rw [obstructionLaplacianForm_eq_half_sum_sq region hsymm]
  simp

/-- **THE CORE, RE-DERIVED FROM THE IDENTITY.**  Nonnegative off-diagonal entries give a
positive semidefinite Laplacian, because every term of the half sum is nonnegative and the
diagonal terms vanish. -/
theorem obstructionLaplacianForm_nonneg_of_nonneg_offDiag {slotCount : ℕ}
    (region : Finset (Fin slotCount)) {obstruction : Fin slotCount → Fin slotCount → ℝ}
    (hsymm : ∀ rowSlot colSlot, obstruction rowSlot colSlot = obstruction colSlot rowSlot)
    (hnonneg : ∀ rowSlot ∈ region, ∀ colSlot ∈ region, rowSlot ≠ colSlot →
      0 ≤ obstruction rowSlot colSlot)
    (probe : Fin slotCount → ℝ) :
    0 ≤ obstructionLaplacianForm region obstruction probe := by
  rw [obstructionLaplacianForm_eq_half_sum_sq region hsymm]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun rowSlot hrow =>
    Finset.sum_nonneg fun colSlot hcol => ?_)
  rcases eq_or_ne rowSlot colSlot with rfl | hne
  · simp
  · exact mul_nonneg (hnonneg rowSlot hrow colSlot hcol hne) (sq_nonneg _)

/-! ## Layer 2 — the pentagon, where the deflation of a regular design lives -/

/-- The sum of the five squared differences along the FIVE-CYCLE of a pentagon. -/
def pentagonCycleSum (first second third fourth fifth : ℝ) : ℝ :=
  (first - second) ^ 2 + (second - third) ^ 2 + (third - fourth) ^ 2
    + (fourth - fifth) ^ 2 + (fifth - first) ^ 2

/-- The sum of the five squared differences along the PENTAGRAM of a pentagon. -/
def pentagramCycleSum (first second third fourth fifth : ℝ) : ℝ :=
  (first - third) ^ 2 + (second - fourth) ^ 2 + (third - fifth) ^ 2
    + (fourth - first) ^ 2 + (fifth - second) ^ 2

/-- **THE LOWER PENTAGON FORM IS A SUM OF TWO SQUARES.**  The combination with weights
`1 - sqrt 5` on the five-cycle and `1 + sqrt 5` on the pentagram is nonnegative.  It is the
extremal member of the family at one end, with a rank-two Laplacian of spectrum `{0,0,0,10,10}`. -/
theorem pentagonLowerForm_eq_sq (first second third fourth fifth : ℝ) :
    (1 - Real.sqrt 5) * pentagonCycleSum first second third fourth fifth
        + (1 + Real.sqrt 5) * pentagramCycleSum first second third fourth fifth
      = (1 / 4) * (4 * first + (Real.sqrt 5 - 1) * second - (Real.sqrt 5 + 1) * third
            - (Real.sqrt 5 + 1) * fourth + (Real.sqrt 5 - 1) * fifth) ^ 2
        + ((5 + Real.sqrt 5) / 8) * (2 * second + (Real.sqrt 5 - 1) * third
            - (Real.sqrt 5 - 1) * fourth - 2 * fifth) ^ 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [pentagonCycleSum, pentagramCycleSum]
  linear_combination (-((second - third - fourth + fifth) ^ 2 / 4
      + 5 * (third - fourth) ^ 2 / 8
      + (2 * second - third + fourth - 2 * fifth) * (third - fourth) / 4)
    - ((third - fourth) ^ 2 / 8) * Real.sqrt 5) * hsq

/-- The lower pentagon form is nonnegative. -/
theorem pentagonLowerForm_nonneg (first second third fourth fifth : ℝ) :
    0 ≤ (1 - Real.sqrt 5) * pentagonCycleSum first second third fourth fifth
      + (1 + Real.sqrt 5) * pentagramCycleSum first second third fourth fifth := by
  rw [pentagonLowerForm_eq_sq]
  have hroot : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hone : (0 : ℝ) ≤ (1 / 4) * (4 * first + (Real.sqrt 5 - 1) * second
      - (Real.sqrt 5 + 1) * third - (Real.sqrt 5 + 1) * fourth
      + (Real.sqrt 5 - 1) * fifth) ^ 2 := by positivity
  have htwo : (0 : ℝ) ≤ ((5 + Real.sqrt 5) / 8) * (2 * second + (Real.sqrt 5 - 1) * third
      - (Real.sqrt 5 - 1) * fourth - 2 * fifth) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **THE UPPER PENTAGON FORM IS A SUM OF TWO SQUARES.**  The mirror of the lower form under the
relabelling that exchanges the five-cycle with the pentagram.  Its Laplacian has spectrum
`{0,10,10,0,0}`. -/
theorem pentagonUpperForm_eq_sq (first second third fourth fifth : ℝ) :
    (1 + Real.sqrt 5) * pentagonCycleSum first second third fourth fifth
        + (1 - Real.sqrt 5) * pentagramCycleSum first second third fourth fifth
      = (1 / 4) * (4 * first + (Real.sqrt 5 - 1) * third - (Real.sqrt 5 + 1) * fifth
            - (Real.sqrt 5 + 1) * second + (Real.sqrt 5 - 1) * fourth) ^ 2
        + ((5 + Real.sqrt 5) / 8) * (2 * third + (Real.sqrt 5 - 1) * fifth
            - (Real.sqrt 5 - 1) * second - 2 * fourth) ^ 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [pentagonCycleSum, pentagramCycleSum]
  linear_combination (-((third - fifth - second + fourth) ^ 2 / 4
      + 5 * (fifth - second) ^ 2 / 8
      + (2 * third - fifth + second - 2 * fourth) * (fifth - second) / 4)
    - ((fifth - second) ^ 2 / 8) * Real.sqrt 5) * hsq

/-- The upper pentagon form is nonnegative. -/
theorem pentagonUpperForm_nonneg (first second third fourth fifth : ℝ) :
    0 ≤ (1 + Real.sqrt 5) * pentagonCycleSum first second third fourth fifth
      + (1 - Real.sqrt 5) * pentagramCycleSum first second third fourth fifth := by
  rw [pentagonUpperForm_eq_sq]
  have hroot : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hone : (0 : ℝ) ≤ (1 / 4) * (4 * first + (Real.sqrt 5 - 1) * third
      - (Real.sqrt 5 + 1) * fifth - (Real.sqrt 5 + 1) * second
      + (Real.sqrt 5 - 1) * fourth) ^ 2 := by positivity
  have htwo : (0 : ℝ) ≤ ((5 + Real.sqrt 5) / 8) * (2 * third + (Real.sqrt 5 - 1) * fifth
      - (Real.sqrt 5 - 1) * second - 2 * fourth) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **THE SHARP PENTAGON CRITERION, IN ABSTRACT FORM.**  Two nonnegative combinations of the
two pentagon weights force every combination of the two cycle sums to be nonnegative.  The two
hypotheses are twice the two eigenvalues of the pentagon Laplacian. -/
theorem combination_nonneg_of_pentagon_forms {coherent incoherent cycleSum gramSum : ℝ}
    (hlower : 0 ≤ (1 - Real.sqrt 5) * cycleSum + (1 + Real.sqrt 5) * gramSum)
    (hupper : 0 ≤ (1 + Real.sqrt 5) * cycleSum + (1 - Real.sqrt 5) * gramSum)
    (hone : 0 ≤ coherent * (5 + Real.sqrt 5) + incoherent * (5 - Real.sqrt 5))
    (htwo : 0 ≤ coherent * (5 - Real.sqrt 5) + incoherent * (5 + Real.sqrt 5)) :
    0 ≤ coherent * cycleSum + incoherent * gramSum := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hid : coherent * cycleSum + incoherent * gramSum
      = (coherent * (5 + Real.sqrt 5) + incoherent * (5 - Real.sqrt 5)) / 20
          * ((1 + Real.sqrt 5) * cycleSum + (1 - Real.sqrt 5) * gramSum)
        + (coherent * (5 - Real.sqrt 5) + incoherent * (5 + Real.sqrt 5)) / 20
          * ((1 - Real.sqrt 5) * cycleSum + (1 + Real.sqrt 5) * gramSum) := by
    linear_combination (-(coherent - incoherent) * (cycleSum - gramSum) / 10) * hsq
  rw [hid]
  exact add_nonneg (mul_nonneg (by linarith) hupper) (mul_nonneg (by linarith) hlower)

/-- **THE PENTAGON CRITERION.**  A pentagon Laplacian with weight `coherent` on the five-cycle
and weight `incoherent` on the pentagram is positive semidefinite as soon as the two eigenvalue
quantities are nonnegative.  Neither weight has to be nonnegative, which is exactly how the
family goes blind. -/
theorem pentagon_combination_nonneg {coherent incoherent : ℝ}
    (hone : 0 ≤ coherent * (5 + Real.sqrt 5) + incoherent * (5 - Real.sqrt 5))
    (htwo : 0 ≤ coherent * (5 - Real.sqrt 5) + incoherent * (5 + Real.sqrt 5))
    (first second third fourth fifth : ℝ) :
    0 ≤ coherent * pentagonCycleSum first second third fourth fifth
      + incoherent * pentagramCycleSum first second third fourth fifth :=
  combination_nonneg_of_pentagon_forms
    (pentagonLowerForm_nonneg first second third fourth fifth)
    (pentagonUpperForm_nonneg first second third fourth fifth) hone htwo

/-! ## Layer 3 — the pentagon obstruction and the icosahedron blind witness -/

/-- The **PENTAGON OBSTRUCTION** on five slots: zero on the diagonal, `coherent` on the five
pairs at cyclic distance one, `incoherent` on the five pairs at cyclic distance two. -/
def pentagonObstruction (coherent incoherent : ℝ) (rowSlot colSlot : Fin 5) : ℝ :=
  if rowSlot = colSlot then 0
  else if (rowSlot.val + 5 - colSlot.val) % 5 = 1 ∨ (rowSlot.val + 5 - colSlot.val) % 5 = 4
    then coherent else incoherent

/-- The pentagon obstruction is symmetric. -/
theorem pentagonObstruction_comm (coherent incoherent : ℝ) (rowSlot colSlot : Fin 5) :
    pentagonObstruction coherent incoherent rowSlot colSlot
      = pentagonObstruction coherent incoherent colSlot rowSlot := by
  fin_cases rowSlot <;> fin_cases colSlot <;> norm_num [pentagonObstruction]

/-- **THE BRIDGE.**  The Laplacian form of the pentagon obstruction is the weighted sum of the
five-cycle and the pentagram squared differences. -/
theorem obstructionLaplacianForm_pentagon (coherent incoherent : ℝ) (probe : Fin 5 → ℝ) :
    obstructionLaplacianForm Finset.univ (pentagonObstruction coherent incoherent) probe
      = coherent * pentagonCycleSum (probe 0) (probe 1) (probe 2) (probe 3) (probe 4)
        + incoherent * pentagramCycleSum (probe 0) (probe 1) (probe 2) (probe 3) (probe 4) := by
  rw [obstructionLaplacianForm_eq_half_sum_sq _ (pentagonObstruction_comm coherent incoherent)]
  simp only [Fin.sum_univ_five, pentagonObstruction, pentagonCycleSum, pentagramCycleSum]
  norm_num [Fin.ext_iff]
  ring

/-- The **BLIND CUBIC** of the icosahedron: the Laplacian of the deflated pentagon is positive
semidefinite exactly when this cubic in the shifted diagonal is nonpositive. -/
def icosaBlindCubic (headroom : ℝ) : ℝ := 100 * headroom ^ 3 - 15 * headroom + 1

/-- The obstruction weight of a COHERENT pair of the icosahedron deflation, scaled by the
positive factor `50 * headroom`.  A negative value is a positive definite deflated pair. -/
noncomputable def icosaCoherentWeight (headroom : ℝ) : ℝ :=
  -(100 * headroom ^ 3 - 15 * headroom) - Real.sqrt 5

/-- The obstruction weight of an INCOHERENT pair of the icosahedron deflation, scaled by the
same positive factor. -/
noncomputable def icosaIncoherentWeight (headroom : ℝ) : ℝ :=
  -(100 * headroom ^ 3 - 15 * headroom) + Real.sqrt 5

/-- **THE LOWER EIGENVALUE.**  Twice the smaller eigenvalue of the scaled pentagon Laplacian is
minus ten times the blind cubic. -/
theorem icosaWeight_lower (headroom : ℝ) :
    icosaCoherentWeight headroom * (5 + Real.sqrt 5)
        + icosaIncoherentWeight headroom * (5 - Real.sqrt 5)
      = -10 * icosaBlindCubic headroom := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [icosaCoherentWeight, icosaIncoherentWeight, icosaBlindCubic]
  linear_combination (-2 : ℝ) * hsq

/-- **THE UPPER EIGENVALUE.**  Twice the larger eigenvalue of the scaled pentagon Laplacian is
ten times two minus the blind cubic, which is positive whenever the cubic is nonpositive. -/
theorem icosaWeight_upper (headroom : ℝ) :
    icosaCoherentWeight headroom * (5 - Real.sqrt 5)
        + icosaIncoherentWeight headroom * (5 + Real.sqrt 5)
      = 10 * (2 - icosaBlindCubic headroom) := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [icosaCoherentWeight, icosaIncoherentWeight, icosaBlindCubic]
  linear_combination (2 : ℝ) * hsq

/-- **THE BLINDNESS LAW.**  A nonpositive blind cubic makes the Laplacian of the icosahedron
deflated pentagon positive semidefinite, so no probe of the Case B family reaches a
contradiction at that scale. -/
theorem icosaPentagonLaplacian_nonneg_of_cubic_nonpos {headroom : ℝ}
    (hcubic : icosaBlindCubic headroom ≤ 0) (probe : Fin 5 → ℝ) :
    0 ≤ obstructionLaplacianForm Finset.univ
      (pentagonObstruction (icosaCoherentWeight headroom) (icosaIncoherentWeight headroom))
      probe := by
  rw [obstructionLaplacianForm_pentagon]
  refine pentagon_combination_nonneg ?_ ?_ _ _ _ _ _
  · rw [icosaWeight_lower]; linarith
  · rw [icosaWeight_upper]; linarith

/-- At the rational point `headroom = 17/50`, that is uniform scale `4/25` and scale total
`24/25`, the blind cubic is `-106/625`. -/
theorem icosaBlindCubic_witness : icosaBlindCubic (17 / 50) = -(106 / 625) := by
  norm_num [icosaBlindCubic]

/-- **FIVE PAIRS ARE POSITIVE DEFINITE AT THE WITNESS.**  The coherent weight is strictly
negative there, and a negative obstruction is a positive definite deflated pair.  So the
hypothesis of the landed AM-GM core FAILS at five of the ten pairs of the pentagon. -/
theorem icosaCoherentWeight_witness_neg : icosaCoherentWeight (17 / 50) < 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnonneg : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hroot : (731 / 625 : ℝ) < Real.sqrt 5 := by nlinarith [hsq, hnonneg]
  have hvalue : icosaCoherentWeight (17 / 50) = 731 / 625 - Real.sqrt 5 := by
    simp only [icosaCoherentWeight]; norm_num
  rw [hvalue]
  linarith

/-- The incoherent weight at the witness is strictly positive, so the pentagon carries both
signs and the obstruction is genuinely indefinite off the diagonal. -/
theorem icosaIncoherentWeight_witness_pos : 0 < icosaIncoherentWeight (17 / 50) := by
  have hnonneg : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hvalue : icosaIncoherentWeight (17 / 50) = 731 / 625 + Real.sqrt 5 := by
    simp only [icosaIncoherentWeight]; norm_num
  rw [hvalue]
  linarith

/-- **THE KERNEL WITNESS OF THE BLINDNESS.**  At uniform scale `4/25` the Laplacian of the
icosahedron deflated pentagon is positive semidefinite at every probe, while five of its ten
off-diagonal obstructions are strictly negative.  So the landed AM-GM core, whose hypothesis
asks every off-diagonal obstruction to be nonnegative, holds its conclusion at a point where
its hypothesis fails, and no probe of the family separates the two facts.  The whole Case B
certificate family is blind there. -/
theorem icosaPentagonLaplacian_nonneg (probe : Fin 5 → ℝ) :
    0 ≤ obstructionLaplacianForm Finset.univ
      (pentagonObstruction (icosaCoherentWeight (17 / 50)) (icosaIncoherentWeight (17 / 50)))
      probe :=
  icosaPentagonLaplacian_nonneg_of_cubic_nonpos
    (by rw [icosaBlindCubic_witness]; norm_num) probe

end Gtz
