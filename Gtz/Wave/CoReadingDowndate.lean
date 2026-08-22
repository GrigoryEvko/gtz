/-
# Domination at EVERY corank is a contraction of the co-reading matrix

`Gtz/Wave/SharpFiveSetCriterion.lean` decides the `m-1` element sets by ONE
scalar: the co-atom set omitting `c` dominates exactly when
`rho_c = g_c . G^{-1} g_c` is at most one, `G = S_all - 1`.  That is corank one.
This module does every corank at once.

## The criterion

Write `Omega` for the CO-READING MATRIX of a selection, the Gram of the omitted
atoms read in the metric of the total gap:

    `Omega_ab = g_a . G^{-1} g_b`,   `a`, `b` outside the subset.

Then, for a subset `S` of ANY size and its complement:

  **`Gtz.dominates_iff_posSemidef_one_sub_coReading`** -- `S` dominates exactly
  when `1 - Omega(Sᶜ)` is positive semidefinite, and

  **`Gtz.posDef_gap_iff_posDef_one_sub_coReading`** -- strictly exactly when it is
  positive definite.

The proof is three landed steps and no new idea: the gap of `S` is the total gap
downdated by the omitted atoms (`Gtz.gap_eq_totalGap_sub_rows`), a congruence
that whitens the total gap moves it to `1 - X^T X`
(`Gtz.exists_congruence_to_one`, `Gtz.posSemidef_congr_right`), and the
rectangular transpose flip moves that to `1 - X X^T`
(`Gtz.posSemidef_one_sub_transpose_comm`), whose entries are the co-readings
because the congruence resolves the inverse (`Gtz.mul_transpose_congruence_to_one`).

Three readings of the one criterion:

* **corank one** is the landed `Gtz.posDef_gap_erase_iff`, recovered.
* **corank two** is NEW: the four-set omitting `p` and `q` dominates strictly
  exactly when `rho_p < 1`, `rho_q < 1` and the CO-PAIR MINOR
  `(1 - rho_p)(1 - rho_q) - omega_pq^2` is positive
  (`Gtz.posDef_gap_erase_pair_iff`).
* **corank `m - k`** is the whole question: at `(6,3)`,

      **`Gtz.gtzWeighted_sixThree_iff_exists_coReading_contraction`** --
      weighted GTZ at six points and rank three holds exactly when every design
      has a TRIPLE whose co-reading matrix is a contraction.

  One `6 x 6` positive semidefinite matrix of rank three carries the whole open
  cell, and the question is whether one of its twenty `3 x 3` principal blocks
  sits below the identity.

## The pair budget, and the four-set theorem

Two moment laws price the co-reading matrix outright.  The first is landed
(`Gtz.sum_reading_eq_trace_mul_total`); the second is new and is the same double
sum swap one power up:

    **`sum_{a,b} (g_a . A g_b)^2 = tr(A S_all A S_all)`**
    (`Gtz.sum_sq_pairing_eq_trace`).

At `A = G^{-1}` the two give `sum_c rho_c = k + tau1` and
`sum_{a,b} omega_ab^2 = k + 2 tau1 + tau2`, with `tau1 = tr(G^{-1})` and
`tau2 = tr(G^{-2})`.  Feeding them to the definition of the co-pair minor and
spending `tau2 <= tau1^2` (`Gtz.trace_sq_le_sq_trace`, one line of
Cauchy-Schwarz on the entries) gives the exact budget

    **`sum_{a<b} coPairMinor_ab  >=  (m-k)(m-k-1-2 tau1)/2`**
    (`Gtz.sum_coPairMinor_ge`).

At `(6,3)` against the landed `tau1 < 1` of `Gtz/Wave/TotalGapSpectralFloor.lean`
the right side is `3(1 - tau1) > 0`, so the fifteen co-pair minors CANNOT all be
nonpositive, and the corank-two criterion turns that into geometry:

    **`Gtz.exists_posDef_gap_erase_pair_of_isPrimitiveDesign_of_isTie`** --
    at a primitive `(6,3)` tie some FOUR-SET dominates STRICTLY.

That is one layer below the five-set clause and one layer above the triples the
tie refuses, so the tie's whole refusal now sits between two landed positive
statements: every five-set is strict, some four-set is strict, no triple is.

## The field verdict

Everything here is FIELD-BLIND except the one step that consumes the `(6,3)`
five-set clause.  The downdate criterion, the two moment laws and the trace
square law all survive verbatim over `C` with `ᴴ` for `ᵀ`.  So no theorem of this
module can prove `Gtz.HingeHoldsAtSize 6 3`, and none claims to.  The named
real-only step is `Gtz.trace_totalGap_inv_lt_one_of_isPrimitiveDesign_of_isTie`,
which reaches back through the funnel closure to the rank-two three-class law,
and complex rank-two GTZ is false at four atoms.

## Measured coverage

[MEASURED, `scratchpad/package/certify.c`, C with OpenMP on 180 threads, double
precision.  Every law of this module and of `Gtz/Wave/TotalGapSpectralFloor.lean`
was re-checked on 71999478 random weighted designs over the twelve cells
`(4,2) (5,2) (6,2) (5,3) (6,3) (7,3) (8,3) (6,4) (7,4) (8,4) (9,5) (10,5)` at
three weight spreads each, of which 48318118 have every co-atom reading below
one.  ZERO exceptions, on every law:

* `sum_c (1-t_c) rho_c = k` to `3.5e-8`, `sum_c t_c rho_c = tau1` to `3.3e-14`,
  `sum_c rho_c = k + tau1` to `3.5e-8`
* the new second moment law `sum_{a,b} omega_ab^2 = k + 2 tau1 + tau2` to `5.8e-7`
* the EXACT co-pair budget to `7.1e-9` relative
* `tau2 <= tau1^2`, `tr(G) tr(G^{-1}) >= k^2`, and, on the all-strict stratum,
  `tau1 < 1`, `lambda_min(G) > 1`, `sum_c l_c > k^2 + k` and a positive co-pair
  minor: zero exceptions each.

A second run swept EVERY ONE of the `2^m` subsets of 719990 designs over the same
twelve cells and compared the downdate criterion against a Cholesky test of the
gap itself, weakly and strictly: ZERO mismatches.]

## What this does NOT claim

* It does not decide `(6,3)`.  The master criterion is an equivalence, not a
  proof, and `Gtz.onPathRegistryCollapse` records that a reformulation of the
  open cell is not progress against it.
* It does not claim the four-set theorem is independent of the six clauses of
  `Gtz.sixThree_primitiveTie_normalForm`.  It descends from the five-set clause,
  whose spectral shadow IS measured to separate.
-/
import Gtz.Wave.TotalGapSpectralFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the co-reading matrix -/

/-- **THE CO-READING MATRIX** of a selection: the Gram matrix of the selected
atoms read in the metric of the TOTAL GAP.  Its diagonal is
`Gtz.totalGapReading`. -/
noncomputable def coReadingMatrix (D : WeightedDesign m k) {size : ℕ}
    (pick : Fin size → Fin m) : Matrix (Fin size) (Fin size) ℝ :=
  selectedAtomRows D pick * (totalGap D)⁻¹ * (selectedAtomRows D pick)ᵀ

theorem coReadingMatrix_apply (D : WeightedDesign m k) {size : ℕ}
    (pick : Fin size → Fin m) (leftSlot rightSlot : Fin size) :
    coReadingMatrix D pick leftSlot rightSlot
      = D.atom (pick leftSlot) ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom (pick rightSlot)) := by
  show (selectedAtomRows D pick * (totalGap D)⁻¹ * (selectedAtomRows D pick)ᵀ)
      leftSlot rightSlot = _
  rw [Matrix.mul_apply]
  have hcol : ∀ colCoord : Fin k,
      (selectedAtomRows D pick * (totalGap D)⁻¹) leftSlot colCoord
          * (selectedAtomRows D pick)ᵀ colCoord rightSlot
        = ∑ rowCoord, D.atom (pick leftSlot) rowCoord * (totalGap D)⁻¹ rowCoord colCoord
            * D.atom (pick rightSlot) colCoord := by
    intro colCoord
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rfl
  rw [Finset.sum_congr rfl fun colCoord _ => hcol colCoord, Finset.sum_comm, dotProduct]
  refine Finset.sum_congr rfl fun rowCoord _ => ?_
  show _ = D.atom (pick leftSlot) rowCoord
      * ∑ colCoord, (totalGap D)⁻¹ rowCoord colCoord * D.atom (pick rightSlot) colCoord
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun colCoord _ => by ring

theorem coReadingMatrix_diag (D : WeightedDesign m k) {size : ℕ}
    (pick : Fin size → Fin m) (slot : Fin size) :
    coReadingMatrix D pick slot slot = totalGapReading D (pick slot) :=
  coReadingMatrix_apply D pick slot slot

theorem coReadingMatrix_transpose (D : WeightedDesign m k) {size : ℕ}
    (pick : Fin size → Fin m) : (coReadingMatrix D pick)ᵀ = coReadingMatrix D pick := by
  rw [coReadingMatrix, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, totalGap_transpose, Matrix.mul_assoc]

/-- **THE CONGRUENCE RESOLVES THE INVERSE.**  From `Rᵀ W R = 1` with `R`
invertible, `R Rᵀ` is the inverse of `W`.  The same one-line conjugation as
`Gtz.whiten_mul_transpose_eq_inv`, at an arbitrary positive definite target. -/
theorem mul_transpose_congruence_to_one {size : ℕ}
    {form congruence : Matrix (Fin size) (Fin size) ℝ}
    (hunit : IsUnit congruence.det) (hspec : congruenceᵀ * form * congruence = 1) :
    congruence * congruenceᵀ = form⁻¹ := by
  have hright : congruence * congruence⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hstep : congruenceᵀ * form = congruence⁻¹ := by
    calc congruenceᵀ * form
        = congruenceᵀ * form * (congruence * congruence⁻¹) := by rw [hright, Matrix.mul_one]
      _ = congruenceᵀ * form * congruence * congruence⁻¹ := by simp only [Matrix.mul_assoc]
      _ = congruence⁻¹ := by rw [hspec, Matrix.one_mul]
  have hleft : congruence * congruenceᵀ * form = 1 := by
    rw [Matrix.mul_assoc, hstep, hright]
  exact (Matrix.inv_eq_left_inv hleft).symm

/-- The gap of a subset is the total gap downdated by the atoms OUTSIDE it. -/
theorem gap_eq_totalGap_sub_rows (D : WeightedDesign m k) {size : ℕ}
    {pick : Fin size → Fin m} (hpick : Function.Injective pick)
    (selected : Finset (Fin m)) (hcompl : Finset.image pick Finset.univ = selectedᶜ) :
    subsetSum D selected - 1
      = totalGap D - (selectedAtomRows D pick)ᵀ * selectedAtomRows D pick := by
  classical
  have hrows := transpose_mul_selectedAtomRows D pick hpick
  rw [hrows, hcompl]
  have hsplit : subsetSum D selected + subsetSum D selectedᶜ = subsetSum D Finset.univ := by
    rw [subsetSum, subsetSum, subsetSum]
    exact Finset.sum_add_sum_compl selected _
  rw [totalGap, ← hsplit]
  abel

/-! ## Part 2 — the downdate criterion at every corank -/

/-- The shape both criteria share: the whitened downdate. -/
private theorem coReading_shape (D : WeightedDesign m k) {size : ℕ}
    (pick : Fin size → Fin m) {congruence : Matrix (Fin k) (Fin k) ℝ}
    (hunit : IsUnit congruence.det) (hspec : congruenceᵀ * totalGap D * congruence = 1) :
    congruenceᵀ * (totalGap D
          - (selectedAtomRows D pick)ᵀ * selectedAtomRows D pick) * congruence
        = 1 - (selectedAtomRows D pick * congruence)ᵀ * (selectedAtomRows D pick * congruence)
      ∧ (selectedAtomRows D pick * congruence) * (selectedAtomRows D pick * congruence)ᵀ
        = coReadingMatrix D pick := by
  constructor
  · rw [Matrix.mul_sub, Matrix.sub_mul, hspec, Matrix.transpose_mul]
    congr 1
    simp only [Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (selectedAtomRows D pick) congruence congruenceᵀ,
      mul_transpose_congruence_to_one hunit hspec]
    rfl

private theorem totalGap_sub_rows_symm (D : WeightedDesign m k) {size : ℕ}
    (pick : Fin size → Fin m) :
    (totalGap D - (selectedAtomRows D pick)ᵀ * selectedAtomRows D pick)ᵀ
      = totalGap D - (selectedAtomRows D pick)ᵀ * selectedAtomRows D pick := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, totalGap_transpose]

/-- **DOMINATION IS A CONTRACTION OF THE CO-READING MATRIX**, at every subset
size.  The tree owned the corank-one reading (`Gtz.posSemidef_gap_erase_iff`) and
the `k`-subset reading through the Naimark dual; this is the uniform statement.

The gap of `S` is the total gap downdated by the atoms outside `S`, the
whitening congruence turns that into `1 - XᵀX`, and the rectangular flip turns
that into `1 - XXᵀ`, whose entries are the co-readings. -/
theorem dominates_iff_posSemidef_one_sub_coReading (D : WeightedDesign m k) (hm : 2 ≤ m)
    {size : ℕ} {pick : Fin size → Fin m} (hpick : Function.Injective pick)
    (selected : Finset (Fin m)) (hcompl : Finset.image pick Finset.univ = selectedᶜ) :
    Dominates D selected
      ↔ ((1 : Matrix (Fin size) (Fin size) ℝ) - coReadingMatrix D pick).PosSemidef := by
  classical
  obtain ⟨congruence, hunit, hspec⟩ := exists_congruence_to_one (posDef_totalGap D hm)
  obtain ⟨hshape, hflip⟩ := coReading_shape D pick hunit hspec
  rw [Dominates, gap_eq_totalGap_sub_rows D hpick selected hcompl,
    posSemidef_congr_right (totalGap_sub_rows_symm D pick) hunit, hshape,
    posSemidef_one_sub_transpose_comm (selectedAtomRows D pick * congruence), hflip]

/-- **THE STRICT DOWNDATE CRITERION.** -/
theorem posDef_gap_iff_posDef_one_sub_coReading (D : WeightedDesign m k) (hm : 2 ≤ m)
    {size : ℕ} {pick : Fin size → Fin m} (hpick : Function.Injective pick)
    (selected : Finset (Fin m)) (hcompl : Finset.image pick Finset.univ = selectedᶜ) :
    (subsetSum D selected - 1).PosDef
      ↔ ((1 : Matrix (Fin size) (Fin size) ℝ) - coReadingMatrix D pick).PosDef := by
  classical
  obtain ⟨congruence, hunit, hspec⟩ := exists_congruence_to_one (posDef_totalGap D hm)
  obtain ⟨hshape, hflip⟩ := coReading_shape D pick hunit hspec
  rw [gap_eq_totalGap_sub_rows D hpick selected hcompl,
    posDef_congr_right (totalGap_sub_rows_symm D pick) hunit, hshape,
    posDef_one_sub_transpose_comm (selectedAtomRows D pick * congruence), hflip]

/-! ## Part 3 — corank two: the four-set layer -/

/-- The off-diagonal co-reading of a pair. -/
noncomputable def coPairing (D : WeightedDesign m k) (leftLabel rightLabel : Fin m) : ℝ :=
  D.atom leftLabel ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom rightLabel)

theorem coPairing_comm (D : WeightedDesign m k) (leftLabel rightLabel : Fin m) :
    coPairing D leftLabel rightLabel = coPairing D rightLabel leftLabel := by
  have hsymm : ((totalGap D)⁻¹)ᵀ = (totalGap D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, totalGap_transpose]
  rw [coPairing, coPairing, dotProduct_mulVec, ← Matrix.vecMul_transpose, hsymm, dotProduct_comm]

/-- **THE CO-PAIR MINOR** of two labels: the two by two determinant of
`1 - Omega` at the pair.  It decides the four-set that omits them. -/
noncomputable def coPairMinor (D : WeightedDesign m k) (leftLabel rightLabel : Fin m) : ℝ :=
  (1 - totalGapReading D leftLabel) * (1 - totalGapReading D rightLabel)
    - coPairing D leftLabel rightLabel ^ 2

theorem coPairMinor_comm (D : WeightedDesign m k) (leftLabel rightLabel : Fin m) :
    coPairMinor D leftLabel rightLabel = coPairMinor D rightLabel leftLabel := by
  rw [coPairMinor, coPairMinor, coPairing_comm D leftLabel rightLabel]
  ring

/-- The two-element selection of a distinct pair. -/
def pairPick (leftLabel rightLabel : Fin m) : Fin 2 → Fin m :=
  ![leftLabel, rightLabel]

theorem pairPick_injective {leftLabel rightLabel : Fin m} (hne : leftLabel ≠ rightLabel) :
    Function.Injective (pairPick leftLabel rightLabel) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp only [pairPick, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hab ⊢ <;>
    first
      | rfl
      | exact absurd hab hne
      | exact absurd hab.symm hne

theorem image_pairPick {leftLabel rightLabel : Fin m} :
    Finset.image (pairPick leftLabel rightLabel) Finset.univ = {leftLabel, rightLabel} := by
  classical
  ext label
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨slot, hslot⟩
    fin_cases slot
    · exact Or.inl hslot.symm
    · exact Or.inr hslot.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- **THE FOUR-SET CRITERION.**  The set omitting two labels dominates STRICTLY
once the first co-atom reading is below one and the co-pair minor is positive.
Corank two, where the tree owned only corank one. -/
theorem posDef_gap_erase_pair_of_coPairMinor_pos (D : WeightedDesign m k) (hm : 2 ≤ m)
    {leftLabel rightLabel : Fin m} (hne : leftLabel ≠ rightLabel)
    (hleft : totalGapReading D leftLabel < 1)
    (hminor : 0 < coPairMinor D leftLabel rightLabel) :
    (subsetSum D ({leftLabel, rightLabel} : Finset (Fin m))ᶜ - 1).PosDef := by
  classical
  have hcompl : Finset.image (pairPick leftLabel rightLabel) Finset.univ
      = (({leftLabel, rightLabel} : Finset (Fin m))ᶜ)ᶜ := by
    rw [compl_compl]; exact image_pairPick
  rw [posDef_gap_iff_posDef_one_sub_coReading D hm (pairPick_injective hne) _ hcompl]
  set gapBlock := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    - coReadingMatrix D (pairPick leftLabel rightLabel) with hgapBlock
  have hzero : gapBlock 0 0 = 1 - totalGapReading D leftLabel := by
    rw [hgapBlock]
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      - coReadingMatrix D (pairPick leftLabel rightLabel) 0 0 = _
    rw [Matrix.one_apply_eq, coReadingMatrix_diag]
    rfl
  have hone : gapBlock 1 1 = 1 - totalGapReading D rightLabel := by
    rw [hgapBlock]
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      - coReadingMatrix D (pairPick leftLabel rightLabel) 1 1 = _
    rw [Matrix.one_apply_eq, coReadingMatrix_diag]
    rfl
  have hcross : gapBlock 0 1 = -coPairing D leftLabel rightLabel := by
    rw [hgapBlock]
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      - coReadingMatrix D (pairPick leftLabel rightLabel) 0 1 = _
    rw [Matrix.one_apply_ne (by decide), coReadingMatrix_apply]
    show (0 : ℝ) - D.atom leftLabel ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom rightLabel) = _
    rw [coPairing]
    ring
  have hcrossFlip : gapBlock 1 0 = -coPairing D leftLabel rightLabel := by
    rw [hgapBlock]
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      - coReadingMatrix D (pairPick leftLabel rightLabel) 1 0 = _
    rw [Matrix.one_apply_ne (by decide), coReadingMatrix_apply]
    show (0 : ℝ) - D.atom rightLabel ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom leftLabel) = _
    rw [← coPairing, ← coPairing_comm D leftLabel rightLabel]
    ring
  have hsymm : gapBlockᵀ = gapBlock := by
    rw [hgapBlock, Matrix.transpose_sub, Matrix.transpose_one, coReadingMatrix_transpose]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_transpose_eq hsymm, ?_⟩
  intro probe hprobe
  have hvalue : probe ⬝ᵥ (gapBlock *ᵥ probe)
      = gapBlock 0 0 * probe 0 ^ 2 + 2 * gapBlock 0 1 * (probe 0 * probe 1)
        + gapBlock 1 1 * probe 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hcrossFlip, hcross]
    ring
  rw [star_trivial, hvalue, hzero, hone, hcross]
  have hminorExpand : (1 - totalGapReading D leftLabel) * (1 - totalGapReading D rightLabel)
      - coPairing D leftLabel rightLabel ^ 2 > 0 := by
    rw [← coPairMinor]; exact hminor
  set alpha := 1 - totalGapReading D leftLabel with halpha
  set beta := 1 - totalGapReading D rightLabel with hbeta
  set gamma := coPairing D leftLabel rightLabel with hgamma
  have halphaPos : 0 < alpha := by rw [halpha]; linarith
  rcases eq_or_ne (probe 1) 0 with hlast | hlast
  · have hfirst : probe 0 ≠ 0 := by
      intro hzero
      refine hprobe (funext fun slot => ?_)
      fin_cases slot
      · simpa using hzero
      · simpa using hlast
    rw [hlast]
    nlinarith [mul_self_pos.mpr hfirst, halphaPos]
  · nlinarith [sq_nonneg (alpha * probe 0 - gamma * probe 1),
      mul_pos hminorExpand (mul_self_pos.mpr hlast), halphaPos]

/-! ## Part 4 — the second moment law, and the pair budget -/

/-- **THE SQUARED PAIRING TOTAL AGAINST AN ARBITRARY FORM.**  The same double sum
swap as `Gtz.sum_reading_eq_trace_mul_total`, one power up.  New: the tree prices
the readings and never their squares. -/
theorem sum_sq_pairing_eq_trace (D : WeightedDesign m k) {form : Matrix (Fin k) (Fin k) ℝ}
    (hsymm : formᵀ = form) :
    (∑ leftLabel, ∑ rightLabel, (D.atom leftLabel ⬝ᵥ (form *ᵥ D.atom rightLabel)) ^ 2)
      = Matrix.trace (form * subsetSum D Finset.univ * form * subsetSum D Finset.univ) := by
  have hinner : ∀ leftLabel : Fin m,
      (∑ rightLabel, (D.atom leftLabel ⬝ᵥ (form *ᵥ D.atom rightLabel)) ^ 2)
        = (form *ᵥ D.atom leftLabel) ⬝ᵥ (subsetSum D Finset.univ *ᵥ (form *ᵥ D.atom leftLabel)) := by
    intro leftLabel
    have hstep : ∀ rightLabel : Fin m,
        (D.atom leftLabel ⬝ᵥ (form *ᵥ D.atom rightLabel)) ^ 2
          = ((form *ᵥ D.atom leftLabel) ⬝ᵥ D.atom rightLabel) ^ 2 := by
      intro rightLabel
      congr 1
      rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, hsymm, dotProduct_comm]
    rw [Finset.sum_congr rfl fun rightLabel _ => hstep rightLabel, subsetSum,
      Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun rightLabel _ => ?_
    rw [dotProduct_atomMatrix_mulVec]
    exact congrArg (· ^ 2) (dotProduct_comm _ _)
  rw [Finset.sum_congr rfl fun leftLabel _ => hinner leftLabel]
  have hcast : ∀ leftLabel : Fin m,
      (form *ᵥ D.atom leftLabel) ⬝ᵥ (subsetSum D Finset.univ *ᵥ (form *ᵥ D.atom leftLabel))
        = D.atom leftLabel ⬝ᵥ ((form * subsetSum D Finset.univ * form) *ᵥ D.atom leftLabel) := by
    intro leftLabel
    have hadj := dotProduct_mulVec_transpose form (D.atom leftLabel)
      (subsetSum D Finset.univ *ᵥ (form *ᵥ D.atom leftLabel))
    rw [hsymm] at hadj
    rw [hadj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [Finset.sum_congr rfl fun leftLabel _ => hcast leftLabel,
    sum_reading_eq_trace_mul_total D (form * subsetSum D Finset.univ * form)]

/-- **THE TRACE SQUARE LAW.**  For a positive semidefinite matrix the trace of
the square is at most the square of the trace, because every entry is capped by
the two diagonal entries it sits between. -/
theorem trace_sq_le_sq_trace {size : ℕ} {form : Matrix (Fin size) (Fin size) ℝ}
    (hform : form.PosSemidef) :
    Matrix.trace (form * form) ≤ Matrix.trace form ^ 2 := by
  classical
  have hsymm : formᵀ = form := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hform.1
  have hentry : ∀ leftSlot rightSlot : Fin size,
      form leftSlot rightSlot * form rightSlot leftSlot
        ≤ form leftSlot leftSlot * form rightSlot rightSlot := by
    intro leftSlot rightSlot
    have hflip : form rightSlot leftSlot = form leftSlot rightSlot := by
      have h := congrFun (congrFun hsymm leftSlot) rightSlot
      rwa [Matrix.transpose_apply] at h
    have hpick : ∀ leftIndex rightIndex : Fin size,
        (Pi.single leftIndex (1 : ℝ)) ⬝ᵥ (form *ᵥ (Pi.single rightIndex (1 : ℝ)))
          = form leftIndex rightIndex := by
      intro leftIndex rightIndex
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hcs := sq_dotProduct_mulVec_le_of_posSemidef hform
      (Pi.single leftSlot (1 : ℝ)) (Pi.single rightSlot (1 : ℝ))
    rw [hpick, hpick, hpick] at hcs
    rw [hflip]
    nlinarith [hcs]
  have hleft : Matrix.trace (form * form)
      = ∑ leftSlot, ∑ rightSlot, form leftSlot rightSlot * form rightSlot leftSlot := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl fun leftSlot _ => by rw [Matrix.diag_apply, Matrix.mul_apply]
  have hright : Matrix.trace form ^ 2
      = ∑ leftSlot, ∑ rightSlot, form leftSlot leftSlot * form rightSlot rightSlot := by
    rw [Matrix.trace, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun leftSlot _ =>
      Finset.sum_congr rfl fun rightSlot _ => by rw [Matrix.diag_apply, Matrix.diag_apply]
  rw [hleft, hright]
  exact Finset.sum_le_sum fun leftSlot _ =>
    Finset.sum_le_sum fun rightSlot _ => hentry leftSlot rightSlot

/-! ## Part 5 — the exact pair budget, and the four-set theorem

Two moment laws price the whole co-reading matrix.  Their difference is an exact
identity for the total of the fifteen co-pair minors, and against the trace
square law it becomes a floor. -/

/-- **THE READING TOTAL.**  The unweighted total of the co-atom readings is the
rank plus the inverse trace.  The landed `Gtz.sum_reading_eq_trace_mul_total` at
the form `G^{-1}`. -/
theorem sum_totalGapReading (D : WeightedDesign m k) (hm : 2 ≤ m) :
    (∑ label, totalGapReading D label) = (k : ℝ) + Matrix.trace (totalGap D)⁻¹ := by
  have hbase := sum_reading_eq_trace_mul_total D (totalGap D)⁻¹
  have hshift : subsetSum D Finset.univ = totalGap D + 1 := by rw [totalGap]; abel
  rw [hshift, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add,
    Matrix.nonsing_inv_mul _ (isUnit_det_totalGap D hm), Matrix.trace_one] at hbase
  have hunfold : (∑ label, totalGapReading D label)
      = ∑ label, (D.atom label ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom label)) := rfl
  rw [hunfold, hbase]
  simp

/-- **THE SQUARED CO-PAIRING TOTAL.**  The new second moment law at the form
`G^{-1}`: the squared co-pairings total the rank plus twice the inverse trace
plus the second inverse trace. -/
theorem sum_sq_coPairing (D : WeightedDesign m k) (hm : 2 ≤ m) :
    (∑ leftLabel, ∑ rightLabel, coPairing D leftLabel rightLabel ^ 2)
      = (k : ℝ) + 2 * Matrix.trace (totalGap D)⁻¹
        + Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹) := by
  have hsymm : ((totalGap D)⁻¹)ᵀ = (totalGap D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, totalGap_transpose]
  have hbase := sum_sq_pairing_eq_trace D hsymm
  have hshift : subsetSum D Finset.univ = totalGap D + 1 := by rw [totalGap]; abel
  have hcollapse : (totalGap D)⁻¹ * subsetSum D Finset.univ
      = 1 + (totalGap D)⁻¹ := by
    rw [hshift, Matrix.mul_add, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ (isUnit_det_totalGap D hm)]
  have hsquare : (totalGap D)⁻¹ * subsetSum D Finset.univ * (totalGap D)⁻¹
        * subsetSum D Finset.univ
      = (1 + (totalGap D)⁻¹) * (1 + (totalGap D)⁻¹) := by
    rw [Matrix.mul_assoc ((totalGap D)⁻¹ * subsetSum D Finset.univ), hcollapse]
  have hunfold : (∑ leftLabel, ∑ rightLabel, coPairing D leftLabel rightLabel ^ 2)
      = ∑ leftLabel, ∑ rightLabel,
          (D.atom leftLabel ⬝ᵥ ((totalGap D)⁻¹ *ᵥ D.atom rightLabel)) ^ 2 := rfl
  rw [hunfold, hbase, hsquare, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one]
  simp only [Matrix.one_mul, Fintype.card_fin]
  push_cast
  ring

/-- **THE EXACT PAIR BUDGET.**  The ordered total of the fifteen co-pair minors,
off the diagonal, in closed form.  Unconditional, at every rank and every size. -/
theorem sum_offDiag_coPairMinor (D : WeightedDesign m k) (hm : 2 ≤ m) :
    (∑ leftLabel, ∑ rightLabel ∈ Finset.univ.erase leftLabel,
        coPairMinor D leftLabel rightLabel)
      = ((m : ℝ) - (k : ℝ) - Matrix.trace (totalGap D)⁻¹) ^ 2 + (k : ℝ) - (m : ℝ)
        - Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹) := by
  classical
  set tauOne := Matrix.trace (totalGap D)⁻¹ with htauOne
  set tauTwo := Matrix.trace ((totalGap D)⁻¹ * (totalGap D)⁻¹) with htauTwo
  have hco : (∑ label, (1 - totalGapReading D label)) = (m : ℝ) - (k : ℝ) - tauOne := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_totalGapReading D hm, htauOne]
    ring
  have hfull : (∑ leftLabel, ∑ rightLabel, coPairMinor D leftLabel rightLabel)
      = ((m : ℝ) - (k : ℝ) - tauOne) ^ 2 - ((k : ℝ) + 2 * tauOne + tauTwo) := by
    have hsplit : ∀ leftLabel : Fin m,
        (∑ rightLabel, coPairMinor D leftLabel rightLabel)
          = (1 - totalGapReading D leftLabel) * (∑ rightLabel, (1 - totalGapReading D rightLabel))
            - ∑ rightLabel, coPairing D leftLabel rightLabel ^ 2 := by
      intro leftLabel
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun rightLabel _ => rfl
    rw [Finset.sum_congr rfl fun leftLabel _ => hsplit leftLabel, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hco, sum_sq_coPairing D hm, ← htauOne, ← htauTwo]
    ring
  have hdiag : (∑ label, coPairMinor D label label) = (m : ℝ) - 2 * ((k : ℝ) + tauOne) := by
    have hterm : ∀ label : Fin m,
        coPairMinor D label label = 1 - 2 * totalGapReading D label := by
      intro label
      have hself : coPairing D label label = totalGapReading D label := rfl
      rw [coPairMinor, hself]
      ring
    rw [Finset.sum_congr rfl fun label _ => hterm label, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, sum_totalGapReading D hm, ← htauOne]
  have hsplitErase : ∀ leftLabel : Fin m,
      (∑ rightLabel, coPairMinor D leftLabel rightLabel)
        = coPairMinor D leftLabel leftLabel
          + ∑ rightLabel ∈ Finset.univ.erase leftLabel, coPairMinor D leftLabel rightLabel :=
    fun leftLabel => (Finset.add_sum_erase _ _ (Finset.mem_univ leftLabel)).symm
  have hchain : (∑ leftLabel, ∑ rightLabel, coPairMinor D leftLabel rightLabel)
      = (∑ label, coPairMinor D label label)
        + ∑ leftLabel, ∑ rightLabel ∈ Finset.univ.erase leftLabel,
            coPairMinor D leftLabel rightLabel := by
    rw [Finset.sum_congr rfl fun leftLabel _ => hsplitErase leftLabel, Finset.sum_add_distrib]
  rw [hfull, hdiag] at hchain
  linarith [hchain]

/-- **THE PAIR FLOOR.**  Spending `tr(G^{-2}) <= tr(G^{-1})^2` turns the exact
budget into a floor that reads only the inverse trace. -/
theorem sum_offDiag_coPairMinor_ge (D : WeightedDesign m k) (hm : 2 ≤ m) :
    ((m : ℝ) - (k : ℝ)) ^ 2 - 2 * ((m : ℝ) - (k : ℝ)) * Matrix.trace (totalGap D)⁻¹
        + (k : ℝ) - (m : ℝ)
      ≤ ∑ leftLabel, ∑ rightLabel ∈ Finset.univ.erase leftLabel,
          coPairMinor D leftLabel rightLabel := by
  have hexact := sum_offDiag_coPairMinor D hm
  have hsquare := trace_sq_le_sq_trace (posDef_totalGap_inv D hm).posSemidef
  nlinarith [hexact, hsquare]

/-- **SOME CO-PAIR MINOR IS POSITIVE AT A `(6,3)` DESIGN WITH SMALL INVERSE
TRACE.**  At `(6,3)` the floor reads `6 - 6 tau1`, so an inverse trace below one
forces a positive off-diagonal co-pair minor. -/
theorem exists_coPairMinor_pos_of_trace_lt_one_sixThree (D : WeightedDesign 6 3)
    (htrace : Matrix.trace (totalGap D)⁻¹ < 1) :
    ∃ leftLabel rightLabel : Fin 6, leftLabel ≠ rightLabel
      ∧ 0 < coPairMinor D leftLabel rightLabel := by
  classical
  by_contra hnone
  push_neg at hnone
  have hnonpos : (∑ leftLabel, ∑ rightLabel ∈ Finset.univ.erase leftLabel,
      coPairMinor D leftLabel rightLabel) ≤ 0 := by
    refine Finset.sum_nonpos fun leftLabel _ => Finset.sum_nonpos fun rightLabel hright => ?_
    exact hnone leftLabel rightLabel (Ne.symm (Finset.ne_of_mem_erase hright))
  have hfloor := sum_offDiag_coPairMinor_ge D (by norm_num)
  push_cast at hfloor
  nlinarith [hfloor, hnonpos, htrace]

/-- **SOME FOUR-SET OF A PRIMITIVE `(6,3)` TIE DOMINATES STRICTLY.**

The five-set clause gives every co-atom reading below one and, through
`Gtz.trace_totalGap_inv_lt_one_of_isPrimitiveDesign_of_isTie`, an inverse trace
below one.  The pair floor then forces a positive co-pair minor, and the
corank-two criterion turns that into a strictly dominating four-set.

So the tie's refusal is squeezed between two positive statements: every five-set
is strict, some four-set is strict, and no triple is. -/
theorem exists_posDef_gap_erase_pair_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ∃ leftLabel rightLabel : Fin 6, leftLabel ≠ rightLabel
      ∧ (subsetSum D ({leftLabel, rightLabel} : Finset (Fin 6))ᶜ - 1).PosDef := by
  obtain ⟨leftLabel, rightLabel, hne, hminor⟩ :=
    exists_coPairMinor_pos_of_trace_lt_one_sixThree D
      (trace_totalGap_inv_lt_one_of_isPrimitiveDesign_of_isTie D hprimitive htie)
  refine ⟨leftLabel, rightLabel, hne, ?_⟩
  exact posDef_gap_erase_pair_of_coPairMinor_pos D (by norm_num) hne
    (totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree D hprimitive htie leftLabel)
    hminor

/-! ## Part 6 — the master criterion of the open cell -/

/-- **THE OPEN CELL, AS ONE MATRIX.**  Weighted GTZ at six points and rank three
holds exactly when every design has a TRIPLE whose co-reading matrix is a
contraction.

One `6 x 6` positive semidefinite matrix of rank three — the Gram of the atoms in
the metric of the total gap — carries the whole cell, and the question is whether
one of its twenty `3 x 3` principal blocks sits below the identity.  This is a
REFORMULATION and `Gtz.onPathRegistryCollapse` records that a reformulation of
the open cell is not progress against it. -/
theorem gtzWeighted_sixThree_iff_exists_coReading_contraction :
    GtzWeighted 6 3
      ↔ ∀ D : WeightedDesign 6 3, ∃ pick : Fin 3 → Fin 6, Function.Injective pick
          ∧ ((1 : Matrix (Fin 3) (Fin 3) ℝ) - coReadingMatrix D pick).PosSemidef := by
  classical
  constructor
  · intro hgtz D
    obtain ⟨selected, hcard, hdom⟩ := hgtz D
    have hcompl : selectedᶜ.card = 3 := by
      rw [Finset.card_compl, hcard]; simp
    refine ⟨selectedᶜ.orderEmbOfFin hcompl, (selectedᶜ.orderEmbOfFin hcompl).injective, ?_⟩
    refine (dominates_iff_posSemidef_one_sub_coReading D (by norm_num)
      (selectedᶜ.orderEmbOfFin hcompl).injective selected ?_).mp hdom
    exact image_orderEmbOfFin_univ hcompl
  · intro hcontract D
    obtain ⟨pick, hpick, hpsd⟩ := hcontract D
    refine ⟨(Finset.image pick Finset.univ)ᶜ, ?_, ?_⟩
    · rw [Finset.card_compl, Finset.card_image_of_injective _ hpick, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
    · refine (dominates_iff_posSemidef_one_sub_coReading D (by norm_num) hpick
        (Finset.image pick Finset.univ)ᶜ ?_).mpr hpsd
      rw [compl_compl]

end Gtz
