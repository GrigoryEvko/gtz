/-
# The signed wedge law: the second exterior power of ANY coefficient family is
# the adjugate of its own form

`Gtz.wedgeParseval` says that the fifteen cross products of a rank-three design,
weighted by the products of the two labels' weights, resolve TWICE the identity:

  `∑_c ∑_d t_c t_d [g_c, g_d, y]²  =  2 (y · y)` .

Its proof is four contractions of Parseval.  Those four contractions never use
that the coefficients are the weights, and never use that the form they build is
the identity.  This module states and proves what they actually give.

## The law

For ANY coefficient family `s : Fin m → ℝ` on the atoms of a rank-three design,
write `M := ∑_c s_c · g_c g_cᵀ` for the form it builds.  Then at EVERY probe `y`

  **`∑_c ∑_d s_c s_d [g_c, g_d, y]²  =  2 · y · (adj M) y`**

(`Gtz.signedWedgeLaw`).  Hypothesis-free: no design condition, no positivity, no
distinctness, no tie.  The diagonal terms vanish on their own, so the content is
the unordered pairs.

Three readings.

* **Parseval.**  At `s = t` the form is the identity, its adjugate is the
  identity, and the law is `Gtz.wedgeParseval`
  (`Gtz.signedWedgeLaw_weights`).
* **A rank-one form kills the whole wedge.**  The adjugate of a three by three
  matrix of rank at most one is ZERO, so any coefficient family whose form is
  `lam · u uᵀ` has vanishing signed wedge total at every probe
  (`Gtz.signedWedgeLaw_rankOne`).
* **The corner.**  At a corank-two corner `S_C - 1 = lam · u uᵀ` the family

    `s_c := 1 - t_c` on the corner,   `s_d := -t_d` off it

  builds exactly `lam · u uᵀ`, because Parseval subtracts from the corner sum.
  So the corner's signed wedge total vanishes identically
  (`Gtz.corner_signedWedge_eq_zero`), and splitting by sign gives the
  **corner wedge balance**

    `∑_{a<b ∈ C} (1-t_a)(1-t_b) [g_a,g_b,y]²  +  ∑_{d<e ∉ C} t_d t_e [g_d,g_e,y]²`
    `   =  ∑_{a ∈ C} ∑_{d ∉ C} (1-t_a) t_d [g_a,g_d,y]²`

  (`Gtz.corner_wedgeBalance`) at EVERY probe `y`.  The like pairs and the mixed
  pairs of a corner carry the same wedge mass, direction by direction.

## The mechanism

Two ingredients, both hypothesis-free.

1. `Gtz.adjugate_eq_cayleyHamilton_fin_three` — at size three the adjugate is
   `M² - (tr M)·M + ((tr M)² - tr(M²))/2 · 1`.  This is Cayley-Hamilton read as
   a definition of the adjugate, and it is one `ring` per entry.
2. The four contractions of `Gtz.tripleBracket_sq_eq_gram` against the family,
   which turn the double sum into `(tr M)²(y·y) + 2 y·M²y - 2(tr M)(y·My)
   - tr(M²)(y·y)`.

Putting the two together is one `linarith`.

## Scope

Nothing here is equivalent to the hinge, and nothing here is a selection rule.
It is an IDENTITY, so it transports verbatim to `ℂ` with the squared modulus and
is therefore field-blind; by `Gtz/Complex/ComplexTransportLedger.lean` no
field-blind instrument can prove the hinge on its own.  What it supplies is an
exact conservation law on the twenty triples' pair data at a corner, which no
inequality in the corner lane had.

## What the gap family does NOT buy, and this must be said

The three signed totals of the GAP FAMILY `1_{c ∈ C} - t_c` collapse, BY
PARSEVAL, to the campaign's LOCAL triple invariants.  Contract the expansion
`sigma = chi - t` term by term:

* `sum_c t_c l_c = 3`, so layer one is `tripleLeverageSum - 3`;
* `sum_d t_d (l_c l_d - p_cd^2) = 2 l_c` and
  `sum_{c,d} t_c t_d (l_c l_d - p_cd^2) = 6`, so layer two is
  `2 (triplePairAreaSum - 2 tripleLeverageSum + 3)`, twice the landed
  `Gtz.gapSecondInvariant_eq_pairGapExcessSum`;
* `sum_c t_c [g_a,g_b,g_c]^2 = crossNormSq(g_a,g_b)`,
  `sum_{b,c} t_b t_c [g_a,g_b,g_c]^2 = 2 l_a` and
  `sum_{a,b,c} t_a t_b t_c [g_a,g_b,g_c]^2 = 6`, so layer three is
  `6 discriminantTie`, six times the landed
  `Gtz.gapDetInvariant_eq_discriminantTie`.

So `Gtz.gtzWeighted_sixThree_iff_signedTotals` is a REPACKAGING of the landed
invariant criterion, not new leverage on the cell.  It is kept because it is an
iff at the SEMIdefinite level, where the tree's
`Gtz.subsetSum_posDef_iff_tripleInvariants` is definite only, and because it
names the cell as three polynomials with no matrix in sight.

What is NOT a repackaging is the general law.  `Gtz.signedWedgeLaw` and
`Gtz.signedVolumeLaw` hold at coefficient families that are NOT gap families,
and there Parseval says nothing.  At a PRIMITIVE tie the six atom matrices are a
basis of the symmetric three by three matrices
(`Gtz.isStressFreeDesign_of_isPrimitiveDesign_of_isTie`), so the families whose
form has rank at most one are a THREE-PARAMETER cone, and every one of them
carries a vanishing wedge total at every probe and a vanishing volume total.
That is a two-parameter family of exact conservation laws on the bracket data of
a counterexample, and no Parseval contraction produces it.

[MEASURED, double precision, `scratchpad/signedwedge/check.c`, 200000 random
`(6,3)` weighted designs built as `g_c = V_c / sqrt(t_c)` from a `6 x 3` matrix
`V` with orthonormal columns and a Dirichlet weight vector, Parseval residual at
most `5.274e-15`.  At each point a random coefficient family, a random probe and
a random triple were drawn, and an EXACT corank-two corner was built alongside.

* `Gtz.signedWedgeLaw`: maximum relative error `4.780e-12`.
* `Gtz.signedVolumeLaw`: maximum relative error `1.221e-08`.
* `Gtz.dominates_iff_signedTotals_nonneg`: the three-total test and a
  closed-form symmetric eigensolver agree at `200000 / 200000` points.
* `Gtz.corner_signedWedge_eq_zero`, `Gtz.corner_signedVolume_eq_zero` and
  `Gtz.corner_signedPairTotal_eq_zero` at the exact corners: maximum relative
  totals `5.216e-16`, `2.229e-16` and `4.821e-16`.]
-/
import Gtz.Wave.SubsetDeflationBound
import Gtz.Quantitative.WindowPolarity
import Gtz.Wave.FunnelSecondInvariantFloor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the adjugate at size three

Cayley-Hamilton, read as a formula for the adjugate.  One `ring` per entry. -/

/-- **THE ADJUGATE IS A QUADRATIC IN THE MATRIX.**  At size three,
`adj M = M² - (tr M)·M + e₂(M)·1` with `e₂(M) = ((tr M)² - tr(M²))/2`.
Hypothesis-free, and true for every matrix, symmetric or not. -/
theorem adjugate_eq_cayleyHamilton_fin_three (form : Matrix (Fin 3) (Fin 3) ℝ) :
    form.adjugate = form * form - (Matrix.trace form) • form
      + (((Matrix.trace form) ^ 2 - Matrix.trace (form * form)) / 2)
        • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [Matrix.adjugate_fin_three, Matrix.mul_apply, Matrix.trace_fin_three,
      Matrix.one_apply, Fin.sum_univ_three] <;>
    ring

/-- **THE ADJUGATE FORM AT SIZE THREE.**  The quadratic form of the adjugate, in
the three scalars the contractions produce. -/
theorem dotProduct_adjugate_mulVec_fin_three (form : Matrix (Fin 3) (Fin 3) ℝ)
    (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ (form.adjugate *ᵥ probe)
      = probe ⬝ᵥ ((form * form) *ᵥ probe) - Matrix.trace form * (probe ⬝ᵥ (form *ᵥ probe))
        + ((Matrix.trace form) ^ 2 - Matrix.trace (form * form)) / 2 * (probe ⬝ᵥ probe) := by
  rw [adjugate_eq_cayleyHamilton_fin_three form, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-! ## Part 2 — the form of a coefficient family, and its contractions -/

/-- The **form of a coefficient family**: the atom matrices of a design, combined
with arbitrary real coefficients.  At the weights this is the identity, by
Parseval. -/
noncomputable def signedAtomForm (D : WeightedDesign m 3) (coef : Fin m → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ c, coef c • atomMatrix (D.atom c)

/-- **THE POLARISED CONTRACTION.**  The form reads a pair of probes as the
coefficient total of the two atom readings. -/
theorem signedAtomForm_polarised (D : WeightedDesign m 3) (coef : Fin m → ℝ)
    (probeLeft probeRight : Fin 3 → ℝ) :
    probeLeft ⬝ᵥ (signedAtomForm D coef *ᵥ probeRight)
      = ∑ c, coef c * ((D.atom c ⬝ᵥ probeLeft) * (D.atom c ⬝ᵥ probeRight)) := by
  rw [signedAtomForm, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, atomMatrix, vecMulVec_mulVec_eq,
    dotProduct_smul, smul_eq_mul, dotProduct_comm probeLeft (D.atom c)]
  ring

/-- **THE TRACE CONTRACTION.**  The trace of the form is the coefficient total
of the leverages. -/
theorem signedAtomForm_trace (D : WeightedDesign m 3) (coef : Fin m → ℝ) :
    Matrix.trace (signedAtomForm D coef) = ∑ c, coef c * leverageOf (D.atom c) := by
  rw [signedAtomForm, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.trace_smul, atomMatrix, Matrix.trace_vecMulVec, smul_eq_mul,
    ← leverageOf_eq_dotProduct]

/-- A form read at a vector is the trace of the form against the vector's atom
matrix. -/
theorem atomReading_eq_trace_mul (block : Matrix (Fin 3) (Fin 3) ℝ) (vec : Fin 3 → ℝ) :
    vec ⬝ᵥ (block *ᵥ vec) = Matrix.trace (block * atomMatrix vec) := by
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, atomMatrix,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **THE FORM CONTRACTION.**  Any form, read at the atoms and totalled against
the coefficients, is the trace of the product. -/
theorem sum_coef_mul_atom_reading (D : WeightedDesign m 3) (coef : Fin m → ℝ)
    (block : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ c, coef c * (D.atom c ⬝ᵥ (block *ᵥ D.atom c)))
      = Matrix.trace (block * signedAtomForm D coef) := by
  rw [signedAtomForm, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← atomReading_eq_trace_mul]

/-! ## Part 3 — the signed wedge law -/

/-- **THE SIGNED WEDGE LAW.**  For every coefficient family on the atoms of a
rank-three design and every probe, the doubly-indexed total of the squared
brackets is twice the adjugate form of the family's own form.

Hypothesis-free.  `Gtz.wedgeParseval` is the case of the weights, where the form
is the identity and its adjugate is the identity. -/
theorem signedWedgeLaw (D : WeightedDesign m 3) (coef : Fin m → ℝ) (probe : Fin 3 → ℝ) :
    (∑ leftLabel, ∑ rightLabel, coef leftLabel * coef rightLabel
        * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
      = 2 * (probe ⬝ᵥ ((signedAtomForm D coef).adjugate *ᵥ probe)) := by
  set form := signedAtomForm D coef with hform
  set traceForm := Matrix.trace form with htraceForm
  -- the inner sum, contracted at a fixed left label
  have hinner : ∀ leftLabel : Fin m,
      (∑ rightLabel, coef leftLabel * coef rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
        = coef leftLabel * (leverageOf (D.atom leftLabel) * traceForm * (probe ⬝ᵥ probe)
            + 2 * (D.atom leftLabel ⬝ᵥ probe) * (D.atom leftLabel ⬝ᵥ (form *ᵥ probe))
            - leverageOf (D.atom leftLabel) * (probe ⬝ᵥ (form *ᵥ probe))
            - (D.atom leftLabel ⬝ᵥ probe) ^ 2 * traceForm
            - (probe ⬝ᵥ probe) * (D.atom leftLabel ⬝ᵥ (form *ᵥ D.atom leftLabel))) := by
    intro leftLabel
    have hexpand : ∀ rightLabel : Fin m,
        coef leftLabel * coef rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2
          = coef leftLabel
            * ((leverageOf (D.atom leftLabel) * (probe ⬝ᵥ probe))
                  * (coef rightLabel * leverageOf (D.atom rightLabel))
              + (2 * (D.atom leftLabel ⬝ᵥ probe))
                  * (coef rightLabel * ((D.atom rightLabel ⬝ᵥ D.atom leftLabel)
                      * (D.atom rightLabel ⬝ᵥ probe)))
              - leverageOf (D.atom leftLabel)
                  * (coef rightLabel * ((D.atom rightLabel ⬝ᵥ probe)
                      * (D.atom rightLabel ⬝ᵥ probe)))
              - (D.atom leftLabel ⬝ᵥ probe) ^ 2
                  * (coef rightLabel * leverageOf (D.atom rightLabel))
              - (probe ⬝ᵥ probe)
                  * (coef rightLabel * ((D.atom rightLabel ⬝ᵥ D.atom leftLabel)
                      * (D.atom rightLabel ⬝ᵥ D.atom leftLabel)))) := by
      intro rightLabel
      rw [tripleBracket_sq_eq_gram, ← leverageOf_eq_dotProduct, ← leverageOf_eq_dotProduct,
        dotProduct_comm (D.atom leftLabel) (D.atom rightLabel)]
      ring
    rw [Finset.sum_congr rfl fun rightLabel _ => hexpand rightLabel, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← signedAtomForm_trace D coef, ← htraceForm,
      ← signedAtomForm_polarised D coef (D.atom leftLabel) probe,
      ← signedAtomForm_polarised D coef probe probe,
      ← signedAtomForm_polarised D coef (D.atom leftLabel) (D.atom leftLabel), ← hform]
    ring
  rw [Finset.sum_congr rfl fun leftLabel _ => hinner leftLabel]
  -- the outer sum, contracted again
  have houter : (∑ leftLabel, coef leftLabel
        * (leverageOf (D.atom leftLabel) * traceForm * (probe ⬝ᵥ probe)
          + 2 * (D.atom leftLabel ⬝ᵥ probe) * (D.atom leftLabel ⬝ᵥ (form *ᵥ probe))
          - leverageOf (D.atom leftLabel) * (probe ⬝ᵥ (form *ᵥ probe))
          - (D.atom leftLabel ⬝ᵥ probe) ^ 2 * traceForm
          - (probe ⬝ᵥ probe) * (D.atom leftLabel ⬝ᵥ (form *ᵥ D.atom leftLabel))))
      = traceForm ^ 2 * (probe ⬝ᵥ probe)
        + 2 * (probe ⬝ᵥ ((form * form) *ᵥ probe))
        - 2 * traceForm * (probe ⬝ᵥ (form *ᵥ probe))
        - Matrix.trace (form * form) * (probe ⬝ᵥ probe) := by
    have hsplit : ∀ leftLabel : Fin m, coef leftLabel
          * (leverageOf (D.atom leftLabel) * traceForm * (probe ⬝ᵥ probe)
            + 2 * (D.atom leftLabel ⬝ᵥ probe) * (D.atom leftLabel ⬝ᵥ (form *ᵥ probe))
            - leverageOf (D.atom leftLabel) * (probe ⬝ᵥ (form *ᵥ probe))
            - (D.atom leftLabel ⬝ᵥ probe) ^ 2 * traceForm
            - (probe ⬝ᵥ probe) * (D.atom leftLabel ⬝ᵥ (form *ᵥ D.atom leftLabel)))
        = (traceForm * (probe ⬝ᵥ probe)) * (coef leftLabel * leverageOf (D.atom leftLabel))
          + 2 * (coef leftLabel
              * ((D.atom leftLabel ⬝ᵥ probe) * (D.atom leftLabel ⬝ᵥ (form *ᵥ probe))))
          - (probe ⬝ᵥ (form *ᵥ probe)) * (coef leftLabel * leverageOf (D.atom leftLabel))
          - traceForm * (coef leftLabel
              * ((D.atom leftLabel ⬝ᵥ probe) * (D.atom leftLabel ⬝ᵥ probe)))
          - (probe ⬝ᵥ probe) * (coef leftLabel
              * (D.atom leftLabel ⬝ᵥ (form *ᵥ D.atom leftLabel))) := by
      intro leftLabel; ring
    rw [Finset.sum_congr rfl fun leftLabel _ => hsplit leftLabel]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← signedAtomForm_trace D coef, ← htraceForm,
      ← signedAtomForm_polarised D coef probe (form *ᵥ probe),
      ← signedAtomForm_polarised D coef probe probe,
      sum_coef_mul_atom_reading D coef form, ← hform]
    have hsquare : probe ⬝ᵥ (form *ᵥ (form *ᵥ probe)) = probe ⬝ᵥ ((form * form) *ᵥ probe) := by
      rw [← Matrix.mulVec_mulVec]
    have htrsym : Matrix.trace (form * form) = Matrix.trace (form * form) := rfl
    rw [hsquare]
    ring
  rw [houter, dotProduct_adjugate_mulVec_fin_three form probe, ← htraceForm]
  ring

/-- **THE WEIGHTS RECOVER `Gtz.wedgeParseval`.**  At the design's own weights the
form is the identity by Parseval, and the adjugate of the identity is the
identity. -/
theorem signedWedgeLaw_weights (D : WeightedDesign m 3) (probe : Fin 3 → ℝ) :
    (∑ leftLabel, ∑ rightLabel, D.weight leftLabel * D.weight rightLabel
        * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
      = 2 * (probe ⬝ᵥ probe) := by
  have hform : signedAtomForm D D.weight = 1 := D.isParseval
  rw [signedWedgeLaw D D.weight probe, hform, Matrix.adjugate_one, Matrix.one_mulVec]

/-- **A RANK-ONE FORM KILLS THE WHOLE WEDGE.**  The adjugate of an outer square
vanishes at size three, so a coefficient family whose form is a multiple of one
outer square has vanishing signed wedge total at EVERY probe. -/
theorem signedWedgeLaw_rankOne (D : WeightedDesign m 3) (coef : Fin m → ℝ)
    {scale : ℝ} {axis : Fin 3 → ℝ} (hform : signedAtomForm D coef = scale • atomMatrix axis)
    (probe : Fin 3 → ℝ) :
    (∑ leftLabel, ∑ rightLabel, coef leftLabel * coef rightLabel
        * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2) = 0 := by
  have hadj : (signedAtomForm D coef).adjugate = 0 := by
    rw [hform, adjugate_eq_cayleyHamilton_fin_three]
    ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;>
      simp [Matrix.mul_apply, Matrix.trace_fin_three, Matrix.one_apply,
        Fin.sum_univ_three, atomMatrix, Matrix.vecMulVec_apply, dotProduct] <;>
      ring
  rw [signedWedgeLaw D coef probe, hadj, Matrix.zero_mulVec, dotProduct_zero, mul_zero]

/-! ## Part 4 — the corner

The corner family `1 - t_c` inside and `-t_d` outside builds exactly the corner's
own rank-one gap, because Parseval subtracts from the corner sum. -/

/-- The **corner coefficient family**: the co-weight inside the corner, the
negative weight outside it. -/
noncomputable def cornerCoef (D : WeightedDesign m 3) (C : Finset (Fin m)) (label : Fin m) : ℝ :=
  if label ∈ C then 1 - D.weight label else -D.weight label

/-- **THE CORNER FAMILY BUILDS THE CORNER GAP.**  Parseval subtracts from the
corner's own unweighted sum, and what is left is the rank-one gap. -/
theorem signedAtomForm_cornerCoef (D : WeightedDesign m 3) (C : Finset (Fin m)) :
    signedAtomForm D (cornerCoef D C) = subsetSum D C - 1 := by
  classical
  have hsplit : signedAtomForm D (cornerCoef D C)
      = (∑ c ∈ C, cornerCoef D C c • atomMatrix (D.atom c))
        + ∑ c ∈ Cᶜ, cornerCoef D C c • atomMatrix (D.atom c) := by
    rw [signedAtomForm, ← Finset.sum_add_sum_compl C]
  have hinside : (∑ c ∈ C, cornerCoef D C c • atomMatrix (D.atom c))
      = subsetSum D C - ∑ c ∈ C, D.weight c • atomMatrix (D.atom c) := by
    rw [subsetSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [cornerCoef, if_pos hc, sub_smul, one_smul]
  have houtside : (∑ c ∈ Cᶜ, cornerCoef D C c • atomMatrix (D.atom c))
      = -∑ c ∈ Cᶜ, D.weight c • atomMatrix (D.atom c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [cornerCoef, if_neg (Finset.mem_compl.mp hc), neg_smul]
  have hparseval : (∑ c ∈ C, D.weight c • atomMatrix (D.atom c))
      + ∑ c ∈ Cᶜ, D.weight c • atomMatrix (D.atom c) = 1 := by
    rw [Finset.sum_add_sum_compl]; exact D.isParseval
  rw [hsplit, hinside, houtside]
  rw [show subsetSum D C - (∑ c ∈ C, D.weight c • atomMatrix (D.atom c))
      + -∑ c ∈ Cᶜ, D.weight c • atomMatrix (D.atom c)
    = subsetSum D C - ((∑ c ∈ C, D.weight c • atomMatrix (D.atom c))
      + ∑ c ∈ Cᶜ, D.weight c • atomMatrix (D.atom c)) from by abel, hparseval]

/-- **THE CORNER'S SIGNED WEDGE TOTAL VANISHES.**  Unconditional at every
corank-two corner and every probe: the second exterior power of the corner
family is identically zero, because a rank-one form has no adjugate. -/
theorem corner_signedWedge_eq_zero (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (probe : Fin 3 → ℝ) :
    (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
        * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2) = 0 :=
  signedWedgeLaw_rankOne D (cornerCoef D C)
    (by rw [signedAtomForm_cornerCoef D C]; exact hgap) probe

/-- **THE CORNER WEDGE BALANCE.**  Splitting the vanishing total by the sign of
the coefficient product: the LIKE pairs of a corner — both inside or both
outside — carry exactly the wedge mass of the MIXED pairs, at every probe.

The double sums here are over ordered pairs, so each unordered pair is counted
twice on each side and the statement is the same. -/
theorem corner_wedgeBalance (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (probe : Fin 3 → ℝ) :
    (∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
      + (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
          * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
      = 2 * ∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
          * tripleBracket (D.atom a) (D.atom d) probe ^ 2 := by
  classical
  have htotal := corner_signedWedge_eq_zero D C hgap probe
  have hrow : ∀ leftLabel : Fin m,
      (∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
        = (∑ b ∈ C, cornerCoef D C leftLabel * cornerCoef D C b
              * tripleBracket (D.atom leftLabel) (D.atom b) probe ^ 2)
          + ∑ e ∈ Cᶜ, cornerCoef D C leftLabel * cornerCoef D C e
              * tripleBracket (D.atom leftLabel) (D.atom e) probe ^ 2 := by
    intro leftLabel
    rw [← Finset.sum_add_sum_compl C]
  rw [Finset.sum_congr rfl fun leftLabel _ => hrow leftLabel, Finset.sum_add_distrib,
    ← Finset.sum_add_sum_compl C (fun leftLabel =>
      ∑ b ∈ C, cornerCoef D C leftLabel * cornerCoef D C b
        * tripleBracket (D.atom leftLabel) (D.atom b) probe ^ 2),
    ← Finset.sum_add_sum_compl C (fun leftLabel =>
      ∑ e ∈ Cᶜ, cornerCoef D C leftLabel * cornerCoef D C e
        * tripleBracket (D.atom leftLabel) (D.atom e) probe ^ 2)] at htotal
  have hinIn : (∑ a ∈ C, ∑ b ∈ C, cornerCoef D C a * cornerCoef D C b
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2)
      = ∑ a ∈ C, ∑ b ∈ C, (1 - D.weight a) * (1 - D.weight b)
        * tripleBracket (D.atom a) (D.atom b) probe ^ 2 :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
      rw [cornerCoef, cornerCoef, if_pos ha, if_pos hb]
  have hinOut : (∑ a ∈ C, ∑ e ∈ Cᶜ, cornerCoef D C a * cornerCoef D C e
        * tripleBracket (D.atom a) (D.atom e) probe ^ 2)
      = -∑ a ∈ C, ∑ e ∈ Cᶜ, (1 - D.weight a) * D.weight e
        * tripleBracket (D.atom a) (D.atom e) probe ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [cornerCoef, cornerCoef, if_pos ha, if_neg (Finset.mem_compl.mp he)]
    ring
  have houtIn : (∑ d ∈ Cᶜ, ∑ b ∈ C, cornerCoef D C d * cornerCoef D C b
        * tripleBracket (D.atom d) (D.atom b) probe ^ 2)
      = -∑ a ∈ C, ∑ d ∈ Cᶜ, (1 - D.weight a) * D.weight d
        * tripleBracket (D.atom a) (D.atom d) probe ^ 2 := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [cornerCoef, cornerCoef, if_pos ha, if_neg (Finset.mem_compl.mp hd),
      tripleBracket_sq_swap]
    ring
  have houtOut : (∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, cornerCoef D C d * cornerCoef D C e
        * tripleBracket (D.atom d) (D.atom e) probe ^ 2)
      = ∑ d ∈ Cᶜ, ∑ e ∈ Cᶜ, D.weight d * D.weight e
        * tripleBracket (D.atom d) (D.atom e) probe ^ 2 :=
    Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => by
      rw [cornerCoef, cornerCoef, if_neg (Finset.mem_compl.mp hd),
        if_neg (Finset.mem_compl.mp he)]
      ring
  rw [hinIn, hinOut, houtIn, houtOut] at htotal
  linarith

/-! ## Part 5 — the third layer: the signed volume law

Reading the signed wedge law at each atom in turn and totalling against the
family closes the ladder, exactly as `Gtz.volumeParseval` closes the weighted
one.  The right side is the DETERMINANT of the family's form, because the
adjugate times the matrix is the determinant times the identity. -/

/-- **THE SIGNED VOLUME LAW.**  For every coefficient family on the atoms of a
rank-three design, the triply-indexed total of the squared brackets is six times
the determinant of the family's own form.

Hypothesis-free.  `Gtz.volumeParseval` is the case of the weights, where the
form is the identity and the determinant is one. -/
theorem signedVolumeLaw (D : WeightedDesign m 3) (coef : Fin m → ℝ) :
    (∑ probeLabel, coef probeLabel
        * ∑ leftLabel, ∑ rightLabel, coef leftLabel * coef rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel) (D.atom probeLabel) ^ 2)
      = 6 * (signedAtomForm D coef).det := by
  have hstep : ∀ probeLabel : Fin m,
      coef probeLabel
          * (∑ leftLabel, ∑ rightLabel, coef leftLabel * coef rightLabel
              * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                  (D.atom probeLabel) ^ 2)
        = 2 * (coef probeLabel
            * (D.atom probeLabel ⬝ᵥ ((signedAtomForm D coef).adjugate
                *ᵥ D.atom probeLabel))) := by
    intro probeLabel
    rw [signedWedgeLaw D coef (D.atom probeLabel)]
    ring
  rw [Finset.sum_congr rfl fun probeLabel _ => hstep probeLabel, ← Finset.mul_sum,
    sum_coef_mul_atom_reading D coef (signedAtomForm D coef).adjugate,
    Matrix.adjugate_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  norm_num
  ring

/-- **THE WEIGHTS RECOVER `Gtz.volumeParseval`.** -/
theorem signedVolumeLaw_weights (D : WeightedDesign m 3) :
    (∑ probeLabel, D.weight probeLabel
        * ∑ leftLabel, ∑ rightLabel, D.weight leftLabel * D.weight rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                (D.atom probeLabel) ^ 2) = 6 := by
  have hform : signedAtomForm D D.weight = 1 := D.isParseval
  rw [signedVolumeLaw D D.weight, hform, Matrix.det_one]
  norm_num

/-- **THE CORNER'S SIGNED VOLUME TOTAL VANISHES.**  A rank-one form is singular
at size three, so the corner family's triply-indexed bracket total is exactly
zero.  Every one of the twenty triples of the design appears, signed by the
parity of how many of its atoms lie OUTSIDE the corner.

This is a conservation law on the triples, which is the object domination is
about, and it is exact and unconditional. -/
theorem corner_signedVolume_eq_zero (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (∑ probeLabel, cornerCoef D C probeLabel
        * ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                (D.atom probeLabel) ^ 2) = 0 := by
  have hform : signedAtomForm D (cornerCoef D C) = lam • atomMatrix u := by
    rw [signedAtomForm_cornerCoef D C]; exact hgap
  have hdet : (signedAtomForm D (cornerCoef D C)).det = 0 := by
    rw [hform, Matrix.det_smul, atomMatrix, Matrix.det_fin_three]
    simp only [Matrix.vecMulVec_apply]
    ring
  rw [signedVolumeLaw D (cornerCoef D C), hdet, mul_zero]

/-- **THE CORNER KILLS EVERY LAYER OF THE LADDER.**  The three layers of the
signed ladder at a corank-two corner: the trace layer returns the corner scale,
the wedge layer returns zero at every probe, and the volume layer returns zero.

The first is the landed corner trace law read through the signed family, the
other two are this module.  Their right sides are the three invariants of a
rank-one form: `lam`, `0`, `0`. -/
theorem corner_signedLadder (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (probe : Fin 3 → ℝ) :
    (∑ c, cornerCoef D C c * leverageOf (D.atom c)) = lam
      ∧ (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2) = 0
      ∧ (∑ probeLabel, cornerCoef D C probeLabel
          * ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
              * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                  (D.atom probeLabel) ^ 2) = 0 := by
  refine ⟨?_, corner_signedWedge_eq_zero D C hgap probe,
    corner_signedVolume_eq_zero D C hgap⟩
  rw [← signedAtomForm_trace D (cornerCoef D C), signedAtomForm_cornerCoef D C, hgap,
    Matrix.trace_smul, atomMatrix, Matrix.trace_vecMulVec, hunit, smul_eq_mul, mul_one]

/-! ## Part 6 — the gap dictionary

`Gtz.signedAtomForm_cornerCoef` needs NO corner: for every subset `C` of every
rank-three design the family `1_{c ∈ C} - t_c` builds exactly the GAP
`subsetSum D C - 1`.  So the three layers of the signed ladder compute the three
invariants of that gap, and each one is a global total over the whole design.

Read against `Gtz.subsetSum_posDef_iff_tripleInvariants`, which decides strict
domination by the sign of those three invariants, this is a complete change of
coordinates for the covering question: a triple dominates strictly exactly when
its three SIGNED GLOBAL TOTALS are all positive. -/

/-- **LAYER ONE.**  The gap trace of any subset is the signed leverage total. -/
theorem signedTrace_gapFamily (D : WeightedDesign m 3) (C : Finset (Fin m)) :
    (∑ c, cornerCoef D C c * leverageOf (D.atom c))
      = Matrix.trace (subsetSum D C - 1) := by
  rw [← signedAtomForm_trace D (cornerCoef D C), signedAtomForm_cornerCoef]

/-- **LAYER TWO.**  The adjugate form of the gap of any subset is half the signed
wedge total, at every probe. -/
theorem signedWedge_gapFamily_eq_adjugate (D : WeightedDesign m 3) (C : Finset (Fin m))
    (probe : Fin 3 → ℝ) :
    (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
        * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
      = 2 * (probe ⬝ᵥ ((subsetSum D C - 1).adjugate *ᵥ probe)) := by
  rw [signedWedgeLaw D (cornerCoef D C) probe, signedAtomForm_cornerCoef]

/-- **LAYER THREE.**  The gap DETERMINANT of any subset — the campaign's tie
discriminant at a triple — is a sixth of the signed volume total.  So the tie
leg of a triple is a global signed total of the twenty squared volumes of the
whole design, with no reference to the triple except through the signs. -/
theorem signedVolume_gapFamily_eq_det (D : WeightedDesign m 3) (C : Finset (Fin m)) :
    (∑ probeLabel, cornerCoef D C probeLabel
        * ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                (D.atom probeLabel) ^ 2)
      = 6 * (subsetSum D C - 1).det := by
  rw [signedVolumeLaw D (cornerCoef D C), signedAtomForm_cornerCoef]

/-- **THE GAP DICTIONARY, AS ONE THEOREM.**  The trace, the adjugate form and the
determinant of the gap of ANY subset of ANY rank-three design, each as a signed
global total over the design.  Hypothesis-free. -/
theorem gapInvariants_eq_signedTotals (D : WeightedDesign m 3) (C : Finset (Fin m))
    (probe : Fin 3 → ℝ) :
    (∑ c, cornerCoef D C c * leverageOf (D.atom c)) = Matrix.trace (subsetSum D C - 1)
      ∧ (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2)
        = 2 * (probe ⬝ᵥ ((subsetSum D C - 1).adjugate *ᵥ probe))
      ∧ (∑ probeLabel, cornerCoef D C probeLabel
          * ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
              * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                  (D.atom probeLabel) ^ 2)
        = 6 * (subsetSum D C - 1).det :=
  ⟨signedTrace_gapFamily D C, signedWedge_gapFamily_eq_adjugate D C probe,
    signedVolume_gapFamily_eq_det D C⟩

/-- **A BRACKET DETECTOR FOR THE CORNER.**  If some probe gives a NONZERO signed
wedge total, the subset's gap is not a scalar multiple of an outer square, so
the subset is not a corank-two corner.

This is the corner test carried entirely by squared brackets and weights: no
eigenvalue, no rank, no matrix inverse. -/
theorem not_rankOneGap_of_signedWedge_ne_zero (D : WeightedDesign m 3) (C : Finset (Fin m))
    {probe : Fin 3 → ℝ}
    (hne : (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
        * tripleBracket (D.atom leftLabel) (D.atom rightLabel) probe ^ 2) ≠ 0)
    (lam : ℝ) (axis : Fin 3 → ℝ) :
    subsetSum D C - 1 ≠ lam • atomMatrix axis := fun hgap =>
  hne (signedWedgeLaw_rankOne D (cornerCoef D C)
    (by rw [signedAtomForm_cornerCoef D C]; exact hgap) probe)

/-! ## Part 7 — the traced wedge layer

Reading layer two at the three coordinate probes and adding gives the SECOND
invariant of the gap, which is the campaign's pair minor total.  No probe is
left in the statement. -/

/-- The squared bracket of a pair against the three coordinate probes totals the
pair's own cross norm. -/
theorem tripleBracket_sq_basis_total (leftVec rightVec : Fin 3 → ℝ) :
    tripleBracket leftVec rightVec ![1, 0, 0] ^ 2
        + tripleBracket leftVec rightVec ![0, 1, 0] ^ 2
        + tripleBracket leftVec rightVec ![0, 0, 1] ^ 2
      = leverageOf leftVec * leverageOf rightVec - (leftVec ⬝ᵥ rightVec) ^ 2 := by
  simp only [tripleBracket_eq, leverageOf, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  ring

/-- A quadratic form read at the three coordinate probes totals its trace. -/
theorem quadForm_basis_total (block : Matrix (Fin 3) (Fin 3) ℝ) :
    (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (block *ᵥ ![1, 0, 0])
        + (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ (block *ᵥ ![0, 1, 0])
        + (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (block *ᵥ ![0, 0, 1])
      = Matrix.trace block := by
  simp only [Matrix.trace_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  ring

/-- **THE TRACED WEDGE LAYER.**  The signed total of the PAIR CROSS NORMS is
twice the adjugate trace of the gap, which is the gap's second invariant — the
campaign's pair minor total at a triple.

So all three invariants of the gap of any subset are signed global totals with
NO probe: the leverages at layer one, the pair cross norms at layer two, the
squared volumes at layer three. -/
theorem signedPairTotal_eq_trace_adjugate (D : WeightedDesign m 3) (C : Finset (Fin m)) :
    (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
        * (leverageOf (D.atom leftLabel) * leverageOf (D.atom rightLabel)
          - (D.atom leftLabel ⬝ᵥ D.atom rightLabel) ^ 2))
      = 2 * Matrix.trace ((subsetSum D C - 1).adjugate) := by
  have hfirst := signedWedge_gapFamily_eq_adjugate D C ![1, 0, 0]
  have hsecond := signedWedge_gapFamily_eq_adjugate D C ![0, 1, 0]
  have hthird := signedWedge_gapFamily_eq_adjugate D C ![0, 0, 1]
  have hmerge : (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
        * (leverageOf (D.atom leftLabel) * leverageOf (D.atom rightLabel)
          - (D.atom leftLabel ⬝ᵥ D.atom rightLabel) ^ 2))
      = (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel) ![1, 0, 0] ^ 2)
        + (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel) ![0, 1, 0] ^ 2)
        + ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel) ![0, 0, 1] ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun leftLabel _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun rightLabel _ => ?_
    rw [← tripleBracket_sq_basis_total (D.atom leftLabel) (D.atom rightLabel)]
    ring
  rw [hmerge, hfirst, hsecond, hthird, ← mul_add, ← mul_add,
    quadForm_basis_total ((subsetSum D C - 1).adjugate)]

/-- **THE CORNER'S TRACED WEDGE TOTAL VANISHES.**  Probe-free form of the corner
wedge law: the signed total of the fifteen pair cross norms is exactly zero at
every corank-two corner. -/
theorem corner_signedPairTotal_eq_zero (D : WeightedDesign m 3) (C : Finset (Fin m))
    {lam : ℝ} {u : Fin 3 → ℝ} (hgap : subsetSum D C - 1 = lam • atomMatrix u) :
    (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
        * (leverageOf (D.atom leftLabel) * leverageOf (D.atom rightLabel)
          - (D.atom leftLabel ⬝ᵥ D.atom rightLabel) ^ 2)) = 0 := by
  have hzero := corner_signedWedge_eq_zero D C hgap
  have hfirst := hzero ![1, 0, 0]
  have hsecond := hzero ![0, 1, 0]
  have hthird := hzero ![0, 0, 1]
  have hmerge : (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
        * (leverageOf (D.atom leftLabel) * leverageOf (D.atom rightLabel)
          - (D.atom leftLabel ⬝ᵥ D.atom rightLabel) ^ 2))
      = (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel) ![1, 0, 0] ^ 2)
        + (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel) ![0, 1, 0] ^ 2)
        + ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * tripleBracket (D.atom leftLabel) (D.atom rightLabel) ![0, 0, 1] ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun leftLabel _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun rightLabel _ => ?_
    rw [← tripleBracket_sq_basis_total (D.atom leftLabel) (D.atom rightLabel)]
    ring
  rw [hmerge, hfirst, hsecond, hthird]
  norm_num

/-! ## Part 8 — strict domination in signed bracket coordinates

`Gtz.posDef_of_trace_pos_of_secondInvariant_pos_of_det_pos` decides positive
definiteness of a symmetric three by three form by the sign of its three
invariants.  Parts 6 and 7 compute those three invariants of ANY subset's gap as
signed global totals over the whole design.  Composing eliminates the matrix. -/

-- `Gtz.trace_adjugate_eq_secondInvariantOfThree` is landed in
-- `Gtz/Design/ConservationCalculus.lean` and is cited below.

/-- The quadratic form of an explicit three-vector, expanded. -/
private theorem quadForm_explicit (form : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) ⬝ᵥ (form *ᵥ ![a, b, c])
      = a * (form 0 0 * a + form 0 1 * b + form 0 2 * c)
        + b * (form 1 0 * a + form 1 1 * b + form 1 2 * c)
        + c * (form 2 0 * a + form 2 1 * b + form 2 2 * c) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]

/-- A positive definite three by three form has strictly positive diagonal. -/
private theorem diag_pos_of_posDef {form : Matrix (Fin 3) (Fin 3) ℝ} (hpd : form.PosDef)
    (a b c : ℝ) (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    0 < a * (form 0 0 * a + form 0 1 * b + form 0 2 * c)
      + b * (form 1 0 * a + form 1 1 * b + form 1 2 * c)
      + c * (form 2 0 * a + form 2 1 * b + form 2 2 * c) := by
  have hprobe : (![a, b, c] : Fin 3 → ℝ) ≠ 0 := by
    intro hzero
    exact hne ⟨by simpa using congrFun hzero 0, by simpa using congrFun hzero 1,
      by simpa using congrFun hzero 2⟩
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hprobe
  rw [star_trivial, quadForm_explicit] at h
  exact h

/-- **THE SECOND INVARIANT OF A POSITIVE DEFINITE FORM IS POSITIVE.**  Each of the
three principal two by two minors is positive, read at one explicit vector of the
corresponding coordinate plane. -/
theorem secondInvariantOfThree_pos_of_posDef {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) (hpd : form.PosDef) : 0 < secondInvariantOfThree form := by
  have hentry : ∀ rowIndex colIndex : Fin 3, form colIndex rowIndex = form rowIndex colIndex :=
    fun rowIndex colIndex => congrFun (congrFun hsymm rowIndex) colIndex
  have h00 : 0 < form 0 0 := by
    have := diag_pos_of_posDef hpd 1 0 0 (by norm_num); linarith [this]
  have h11 : 0 < form 1 1 := by
    have := diag_pos_of_posDef hpd 0 1 0 (by norm_num); linarith [this]
  have hminor01 : 0 < form 0 0 * form 1 1 - form 0 1 * form 1 0 := by
    have hne : ¬ (form 0 1 = 0 ∧ -(form 0 0) = 0 ∧ (0 : ℝ) = 0) := by
      rintro ⟨-, hzero, -⟩; exact absurd (neg_eq_zero.mp hzero) (ne_of_gt h00)
    have h := diag_pos_of_posDef hpd (form 0 1) (-(form 0 0)) 0 hne
    nlinarith [h, h00, hentry 0 1]
  have hminor02 : 0 < form 0 0 * form 2 2 - form 0 2 * form 2 0 := by
    have hne : ¬ (form 0 2 = 0 ∧ (0 : ℝ) = 0 ∧ -(form 0 0) = 0) := by
      rintro ⟨-, -, hzero⟩; exact absurd (neg_eq_zero.mp hzero) (ne_of_gt h00)
    have h := diag_pos_of_posDef hpd (form 0 2) 0 (-(form 0 0)) hne
    nlinarith [h, h00, hentry 0 2]
  have hminor12 : 0 < form 1 1 * form 2 2 - form 1 2 * form 2 1 := by
    have hne : ¬ ((0 : ℝ) = 0 ∧ form 1 2 = 0 ∧ -(form 1 1) = 0) := by
      rintro ⟨-, -, hzero⟩; exact absurd (neg_eq_zero.mp hzero) (ne_of_gt h11)
    have h := diag_pos_of_posDef hpd 0 (form 1 2) (-(form 1 1)) hne
    nlinarith [h, h11, hentry 1 2]
  rw [secondInvariantOfThree]
  linarith

/-- **THE COVERING CRITERION IN SIGNED BRACKET COORDINATES.**  A subset of a
rank-three design dominates STRICTLY exactly when its three signed global totals
are positive:

* the signed LEVERAGE total,
* the signed PAIR CROSS NORM total,
* the signed SQUARED VOLUME total,

each taken over the whole design with the coefficients `1_{c ∈ C} - t_c`.  No
matrix, no eigenvalue, no probe: three polynomials in the atoms' Gram data and
the weights.

`Gtz.GtzWeighted 6 3` is exactly the statement that every `(6,3)` design has a
three-subset whose three signed totals are all NONNEGATIVE; this is the strict
half of that dictionary. -/
theorem posDef_gap_iff_signedTotals_pos (D : WeightedDesign m 3) (C : Finset (Fin m)) :
    (subsetSum D C - 1).PosDef
      ↔ 0 < (∑ c, cornerCoef D C c * leverageOf (D.atom c))
        ∧ 0 < (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * (leverageOf (D.atom leftLabel) * leverageOf (D.atom rightLabel)
              - (D.atom leftLabel ⬝ᵥ D.atom rightLabel) ^ 2))
        ∧ 0 < (∑ probeLabel, cornerCoef D C probeLabel
            * ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
                * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                    (D.atom probeLabel) ^ 2) := by
  have hsymm : (subsetSum D C - 1)ᵀ = subsetSum D C - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, subsetSum_transpose]
  rw [signedTrace_gapFamily D C, signedPairTotal_eq_trace_adjugate D C,
    signedVolume_gapFamily_eq_det D C, trace_adjugate_eq_secondInvariantOfThree]
  constructor
  · intro hpd
    have hdiagZero := diag_pos_of_posDef hpd 1 0 0 (by norm_num)
    have hdiagOne := diag_pos_of_posDef hpd 0 1 0 (by norm_num)
    have hdiagTwo := diag_pos_of_posDef hpd 0 0 1 (by norm_num)
    have hsecond := secondInvariantOfThree_pos_of_posDef hsymm hpd
    have hdet := hpd.det_pos
    refine ⟨?_, by linarith, by linarith⟩
    rw [Matrix.trace_fin_three]
    linarith
  · rintro ⟨htrace, hsecond, hdet⟩
    exact posDef_of_trace_pos_of_secondInvariant_pos_of_det_pos
      (isHermitian_of_transpose_eq hsymm) htrace (by linarith) (by linarith)

/-- **DOMINATION FROM THREE POSITIVE TOTALS.**  A subset whose three signed
global totals are positive dominates. -/
theorem dominates_of_signedTotals_pos (D : WeightedDesign m 3) (C : Finset (Fin m))
    (htrace : 0 < ∑ c, cornerCoef D C c * leverageOf (D.atom c))
    (hpair : 0 < ∑ leftLabel, ∑ rightLabel,
      cornerCoef D C leftLabel * cornerCoef D C rightLabel
        * (leverageOf (D.atom leftLabel) * leverageOf (D.atom rightLabel)
          - (D.atom leftLabel ⬝ᵥ D.atom rightLabel) ^ 2))
    (hvolume : 0 < ∑ probeLabel, cornerCoef D C probeLabel
      * ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
          * tripleBracket (D.atom leftLabel) (D.atom rightLabel) (D.atom probeLabel) ^ 2) :
    Dominates D C :=
  ((posDef_gap_iff_signedTotals_pos D C).mpr ⟨htrace, hpair, hvolume⟩).posSemidef

/-- **THE GRAND PRIZE, REDUCED TO THREE POLYNOMIAL INEQUALITIES.**  If every
`(6,3)` design carries a three-subset whose three SIGNED GLOBAL TOTALS are
strictly positive, then `Gtz.GtzWeighted 6 3` holds — and with it all of rank
three, by `Gtz.gtzWeighted_of_le_five` and the campaign's reductions.

The three totals mention no matrix, no eigenvalue and no probe.  They are
polynomials of degree one, two and three in the coefficients `1_{c ∈ C} - t_c`,
contracted against the design's leverages, pair cross norms and squared volumes
respectively.  This is the covering question with the linear algebra removed. -/
theorem gtzWeighted_sixThree_of_signedTotals
    (hcover : ∀ D : WeightedDesign 6 3, ∃ C : Finset (Fin 6), C.card = 3
      ∧ 0 < (∑ c, cornerCoef D C c * leverageOf (D.atom c))
      ∧ 0 < (∑ leftLabel, ∑ rightLabel,
          cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * (leverageOf (D.atom leftLabel) * leverageOf (D.atom rightLabel)
              - (D.atom leftLabel ⬝ᵥ D.atom rightLabel) ^ 2))
      ∧ 0 < (∑ probeLabel, cornerCoef D C probeLabel
          * ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
              * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                  (D.atom probeLabel) ^ 2)) :
    GtzWeighted 6 3 := by
  intro D
  obtain ⟨C, hcard, htrace, hpair, hvolume⟩ := hcover D
  exact ⟨C, hcard, dominates_of_signedTotals_pos D C htrace hpair hvolume⟩

/-! ## Part 9 — the SEMIdefinite criterion, and the cell as three inequalities

`Gtz.gtzWeighted_sixThree_of_signedTotals` has a hypothesis that is FALSE at the
known `(6,3)` ties: a tie has no strictly dominating triple, so no triple of it
has three strictly positive totals.  The route needs the SEMIdefinite criterion.

Forward is landed twice already — `Gtz.trace_nonneg_of_posSemidef` and
`Gtz.secondInvariantOfThree_nonneg_of_posSemidef` — and backward is one shift:
for every `eps > 0` the invariants of `M + eps·1` are strictly positive whenever
those of `M` are nonnegative, and a form that beats `-eps·|x|²` at every `eps` is
positive semidefinite. -/

/-- The second invariant of a shifted form. -/
theorem secondInvariantOfThree_add_smul_one (form : Matrix (Fin 3) (Fin 3) ℝ) (shift : ℝ) :
    secondInvariantOfThree (form + shift • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      = secondInvariantOfThree form + 2 * shift * Matrix.trace form + 3 * shift ^ 2 := by
  simp only [secondInvariantOfThree, Matrix.trace_fin_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_fin_three, smul_eq_mul, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const, Matrix.of_apply]
  ring

/-- The trace of a shifted form. -/
theorem trace_add_smul_one_fin_three (form : Matrix (Fin 3) (Fin 3) ℝ) (shift : ℝ) :
    Matrix.trace (form + shift • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      = Matrix.trace form + 3 * shift := by
  simp only [Matrix.trace_fin_three, Matrix.add_apply, Matrix.smul_apply, Matrix.one_fin_three,
    smul_eq_mul, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_fin_const, Matrix.of_apply]
  ring

/-- The determinant of a shifted form is the characteristic cubic. -/
theorem det_add_smul_one_fin_three (form : Matrix (Fin 3) (Fin 3) ℝ) (shift : ℝ) :
    (form + shift • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = form.det + shift * secondInvariantOfThree form
        + shift ^ 2 * Matrix.trace form + shift ^ 3 := by
  simp only [Matrix.det_fin_three, secondInvariantOfThree, Matrix.trace_fin_three,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_fin_three, smul_eq_mul, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const,
    Matrix.of_apply]
  ring

-- #DUPLICATION (2026-08-22, verified by read): the same criterion is landed as
-- `Gtz.posSemidef_of_invariants_nonneg` (Gtz/Wave/PencilTraceLaw.lean:187) in the
-- `pairMinorSum` vocabulary, proved through the eigenvalues.  That module is not
-- on this file's import path.  This copy is stated in `secondInvariantOfThree`,
-- which is the vocabulary `Gtz.posDef_of_trace_pos_of_secondInvariant_pos_of_det_pos`
-- speaks, and it is proved by a SHIFT rather than by the spectral theorem.
/-- **THE SEMIDEFINITE INVARIANT CRITERION.**  A symmetric three by three form
whose trace, second invariant and determinant are all NONNEGATIVE is positive
semidefinite. -/
theorem posSemidef_of_secondInvariant_nonneg {form : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : formᵀ = form) (htrace : 0 ≤ Matrix.trace form)
    (hsecond : 0 ≤ secondInvariantOfThree form) (hdet : 0 ≤ form.det) :
    form.PosSemidef := by
  have hshiftPD : ∀ shift : ℝ, 0 < shift →
      (form + shift • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    intro shift hshift
    refine posDef_of_trace_pos_of_secondInvariant_pos_of_det_pos
      (isHermitian_of_transpose_eq ?_) ?_ ?_ ?_
    · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hsymm]
    · rw [trace_add_smul_one_fin_three]; linarith
    · rw [secondInvariantOfThree_add_smul_one]
      nlinarith [mul_nonneg hshift.le htrace, sq_nonneg shift, hshift]
    · rw [det_add_smul_one_fin_three]
      nlinarith [mul_nonneg hshift.le hsecond, mul_nonneg (sq_nonneg shift) htrace,
        pow_pos hshift 3]
  refine (posSemidef_iff_quadForm_nonneg form hsymm).mpr fun probe => ?_
  by_contra hneg
  push Not at hneg
  have hprobeNe : probe ≠ 0 := by
    intro hzero
    rw [hzero] at hneg
    simp only [Matrix.mulVec_zero, dotProduct_zero] at hneg
    exact absurd hneg (by norm_num)
  have hnormPos : 0 < probe ⬝ᵥ probe := dotProduct_self_pos hprobeNe
  set shift : ℝ := -(probe ⬝ᵥ (form *ᵥ probe)) / (2 * (probe ⬝ᵥ probe)) with hshiftDef
  have hshiftPos : 0 < shift := by
    rw [hshiftDef]; exact div_pos (by linarith) (by linarith)
  have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp (hshiftPD shift hshiftPos)).2 hprobeNe
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hquad
  have hvalue : shift * (probe ⬝ᵥ probe) = -(probe ⬝ᵥ (form *ᵥ probe)) / 2 := by
    rw [hshiftDef]; field_simp
  rw [hvalue] at hquad
  linarith

/-- **DOMINATION IN SIGNED BRACKET COORDINATES.**  A subset of a rank-three
design dominates exactly when its three signed global totals are all
NONNEGATIVE.

This is the covering question with the linear algebra removed: `Gtz.Dominates`,
the campaign's whole subject, is three polynomial inequalities in the atoms'
leverages, pair cross norms and squared volumes, against the coefficients
`1_{c ∈ C} - t_c`. -/
theorem dominates_iff_signedTotals_nonneg (D : WeightedDesign m 3) (C : Finset (Fin m)) :
    Dominates D C
      ↔ 0 ≤ (∑ c, cornerCoef D C c * leverageOf (D.atom c))
        ∧ 0 ≤ (∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
            * (leverageOf (D.atom leftLabel) * leverageOf (D.atom rightLabel)
              - (D.atom leftLabel ⬝ᵥ D.atom rightLabel) ^ 2))
        ∧ 0 ≤ (∑ probeLabel, cornerCoef D C probeLabel
            * ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
                * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                    (D.atom probeLabel) ^ 2) := by
  have hsymm : (subsetSum D C - 1)ᵀ = subsetSum D C - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, subsetSum_transpose]
  rw [Dominates, signedTrace_gapFamily D C, signedPairTotal_eq_trace_adjugate D C,
    signedVolume_gapFamily_eq_det D C, trace_adjugate_eq_secondInvariantOfThree]
  constructor
  · intro hpsd
    exact ⟨trace_nonneg_of_posSemidef hpsd,
      by linarith [secondInvariantOfThree_nonneg_of_posSemidef hpsd],
      by linarith [hpsd.det_nonneg]⟩
  · rintro ⟨htrace, hsecond, hdet⟩
    exact posSemidef_of_secondInvariant_nonneg hsymm htrace (by linarith) (by linarith)

/-- **THE CELL, AS THREE POLYNOMIAL INEQUALITIES.**  `Gtz.GtzWeighted 6 3` holds
exactly when every `(6,3)` design carries a three-subset whose signed leverage
total, signed pair cross norm total and signed squared volume total are all
nonnegative.

No matrix, no eigenvalue, no probe, and no hidden quantifier: the coefficients
are `1_{c ∈ C} - t_c` and the data are the design's own Gram scalars. -/
theorem gtzWeighted_sixThree_iff_signedTotals :
    GtzWeighted 6 3
      ↔ ∀ D : WeightedDesign 6 3, ∃ C : Finset (Fin 6), C.card = 3
        ∧ 0 ≤ (∑ c, cornerCoef D C c * leverageOf (D.atom c))
        ∧ 0 ≤ (∑ leftLabel, ∑ rightLabel,
            cornerCoef D C leftLabel * cornerCoef D C rightLabel
              * (leverageOf (D.atom leftLabel) * leverageOf (D.atom rightLabel)
                - (D.atom leftLabel ⬝ᵥ D.atom rightLabel) ^ 2))
        ∧ 0 ≤ (∑ probeLabel, cornerCoef D C probeLabel
            * ∑ leftLabel, ∑ rightLabel, cornerCoef D C leftLabel * cornerCoef D C rightLabel
                * tripleBracket (D.atom leftLabel) (D.atom rightLabel)
                    (D.atom probeLabel) ^ 2) := by
  constructor
  · intro hgtz D
    obtain ⟨C, hcard, hdom⟩ := hgtz D
    obtain ⟨htrace, hpair, hvolume⟩ := (dominates_iff_signedTotals_nonneg D C).mp hdom
    exact ⟨C, hcard, htrace, hpair, hvolume⟩
  · intro hcover D
    obtain ⟨C, hcard, htrace, hpair, hvolume⟩ := hcover D
    exact ⟨C, hcard, (dominates_iff_signedTotals_nonneg D C).mpr ⟨htrace, hpair, hvolume⟩⟩

end Gtz
