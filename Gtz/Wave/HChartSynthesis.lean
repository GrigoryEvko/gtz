/-
# The realisability map: which co-reading data comes from a weighted design

`Gtz/Wave/CoReadingDowndate.lean` prices domination by the CO-READING MATRIX
`Omega_ab = g_a . G^{-1} g_b`, `G = S_all - 1`, and `Gtz/Wave/TotalGapSpectralFloor.lean`
prices its weighted diagonal.  Both moment laws are landed:

    `sum_c rho_c = k + tr(G^{-1})`            (`Gtz.sum_totalGapReading`)
    `sum_c t_c rho_c = tr(G^{-1})`            (`Gtz.sum_weight_mul_totalGapReading`)

This module spends them on the SYNTHESIS side: not "what does a design satisfy"
but "what does the co-reading data force back on the design".  Three
unconditional laws come out.

## The trace floor at a subset that is not strict

A positive semidefinite block whose complement in the identity fails positive
definiteness has trace at least one:

  **`Gtz.one_le_trace_of_not_posDef_one_sub`** -- `B` positive semidefinite and
  `1 - B` NOT positive definite force `1 <= tr B`.

No eigenvalue and no square root of a matrix appear.  The proof is the positive
semidefinite entry bound `B_ij^2 <= B_ii B_jj` against the discrete
Cauchy-Schwarz, applied to the vector that witnesses the failure.

Fed through the landed downdate criterion this reads, at every size and rank:

  **`Gtz.one_le_sum_totalGapReading_of_not_posDef`** -- if a subset does NOT
  dominate strictly, the co-atom readings of the labels OUTSIDE it total at
  least one.

and at `(6,3)`, where the complement of a triple is a triple:

  **`Gtz.one_le_sum_totalGapReading_triple_of_isTie`** -- at a tie EVERY triple
  of labels has co-atom readings totalling at least one.  In particular the
  three SMALLEST readings do.

## The equal-reading pinning

The two moment laws over-determine a design whose co-atom readings are all
equal.  The weighted law collapses to `value = tr(G^{-1})`, the unweighted law
to `m * value = k + tr(G^{-1})`, and the two together leave no freedom:

  **`Gtz.sub_one_mul_totalGapReading_eq_rank_of_forall_eq`** --
  `(m - 1) * value = k`, hence `value = k / (m - 1)`.

At `(6,3)` that is `3/5` and at `(10,4)` it is `4/9`.  There is no
one-parameter family of equal-reading designs: the common value is a function of
the CELL alone.  This is the load-bearing lemma for any argument on the
equal-reading stratum, and it needs neither stress-freeness nor a common quadric
-- only the two landed moment laws.

## The field verdict

Everything here is FIELD-BLIND.  The entry bound, the discrete Cauchy-Schwarz,
the downdate criterion and both moment laws survive verbatim over `C` with `ᴴ`
in place of `ᵀ`.  So no theorem of this module can prove `Gtz.HingeHoldsAtSize
6 3`, and none claims to: the `(6,3)` statement below has `IsTie` as a
hypothesis, not a conclusion.

## What this does NOT claim

* It does not decide `(6,3)`.
* It does not claim the reading floor is independent of the six clauses of
  `Gtz.sixThree_primitiveTie_normalForm`.  No separating design is exhibited.
* The equal-reading pinning is a statement ABOUT designs whose readings happen
  to be equal.  It does not assert that any such design is a tie, nor that any
  exists beyond the ones the cell already carries.
-/
import Gtz.Wave.CoReadingDowndate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the trace floor of a positive semidefinite block

A positive semidefinite `B` with `1 - B` not positive definite has trace at
least one.  Over the reals, and with no eigenvalue anywhere: the failure vector
`x` satisfies `x . x <= x . B x`, the entry bound caps `x . B x` by
`(sum_i |x_i| sqrt(B_ii))^2`, and Cauchy-Schwarz caps that by
`(x . x) * tr B`. -/

/-- The positive semidefinite entry bound, in the form the trace floor needs:
`|B_ij| <= sqrt(B_ii) * sqrt(B_jj)`. -/
theorem abs_apply_le_sqrt_mul_sqrt_of_posSemidef {size : ℕ}
    {form : Matrix (Fin size) (Fin size) ℝ} (hform : form.PosSemidef)
    (leftSlot rightSlot : Fin size) :
    |form leftSlot rightSlot|
      ≤ Real.sqrt (form leftSlot leftSlot) * Real.sqrt (form rightSlot rightSlot) := by
  classical
  have hpick : ∀ leftIndex rightIndex : Fin size,
      (Pi.single leftIndex (1 : ℝ)) ⬝ᵥ (form *ᵥ (Pi.single rightIndex (1 : ℝ)))
        = form leftIndex rightIndex := by
    intro leftIndex rightIndex
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hcs := sq_dotProduct_mulVec_le_of_posSemidef hform
    (Pi.single leftSlot (1 : ℝ)) (Pi.single rightSlot (1 : ℝ))
  rw [hpick, hpick, hpick] at hcs
  have hleft : 0 ≤ form leftSlot leftSlot := hform.diag_nonneg (i := leftSlot)
  have hright : 0 ≤ form rightSlot rightSlot := hform.diag_nonneg (i := rightSlot)
  have hsqrt : Real.sqrt (form leftSlot leftSlot) * Real.sqrt (form rightSlot rightSlot)
      = Real.sqrt (form leftSlot leftSlot * form rightSlot rightSlot) :=
    (Real.sqrt_mul hleft _).symm
  rw [hsqrt]
  have habs : |form leftSlot rightSlot| = Real.sqrt (form leftSlot rightSlot ^ 2) :=
    (Real.sqrt_sq_eq_abs _).symm
  rw [habs]
  exact Real.sqrt_le_sqrt hcs

/-- The failure of positive definiteness produces a nonzero probe the form reads
at least as hard as the identity does. -/
theorem exists_probe_le_of_not_posDef_one_sub {size : ℕ}
    {form : Matrix (Fin size) (Fin size) ℝ} (hform : form.PosSemidef)
    (hfail : ¬ ((1 : Matrix (Fin size) (Fin size) ℝ) - form).PosDef) :
    ∃ probe : Fin size → ℝ, probe ≠ 0 ∧ probe ⬝ᵥ probe ≤ probe ⬝ᵥ (form *ᵥ probe) := by
  classical
  have hsymm : ((1 : Matrix (Fin size) (Fin size) ℝ) - form)ᵀ
      = (1 : Matrix (Fin size) (Fin size) ℝ) - form := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
    congr 1
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hform.1
  have hherm : ((1 : Matrix (Fin size) (Fin size) ℝ) - form).IsHermitian :=
    isHermitian_of_transpose_eq hsymm
  by_contra hnone
  push_neg at hnone
  refine hfail (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun probe hprobe => ?_⟩)
  have hgt := hnone probe hprobe
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
  linarith [hgt]

/-- **THE TRACE FLOOR.**  A positive semidefinite matrix whose complement in the
identity is NOT positive definite has trace at least one.

Sharp: at `B = 1` the trace is the size and `1 - B = 0` is not positive
definite; at a rank-one `B = x xᵀ` with `|x| = 1` the trace is exactly one. -/
theorem one_le_trace_of_not_posDef_one_sub {size : ℕ}
    {form : Matrix (Fin size) (Fin size) ℝ} (hform : form.PosSemidef)
    (hfail : ¬ ((1 : Matrix (Fin size) (Fin size) ℝ) - form).PosDef) :
    1 ≤ Matrix.trace form := by
  classical
  obtain ⟨probe, hne, hbig⟩ := exists_probe_le_of_not_posDef_one_sub hform hfail
  have hposSelf : 0 < probe ⬝ᵥ probe := by
    rcases (dotProduct_self_nonneg probe).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (dotProduct_self_eq_zero.mp heq.symm) hne
  -- entry bound: `x . B x <= (sum_i |x_i| sqrt(B_ii))^2`
  have hchain : probe ⬝ᵥ (form *ᵥ probe)
      ≤ (∑ slot, |probe slot| * Real.sqrt (form slot slot)) ^ 2 := by
    have hexpand : probe ⬝ᵥ (form *ᵥ probe)
        = ∑ leftSlot, ∑ rightSlot,
            probe leftSlot * form leftSlot rightSlot * probe rightSlot := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun leftSlot _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun rightSlot _ => by ring
    have hsq : (∑ slot, |probe slot| * Real.sqrt (form slot slot)) ^ 2
        = ∑ leftSlot, ∑ rightSlot,
            (|probe leftSlot| * Real.sqrt (form leftSlot leftSlot))
              * (|probe rightSlot| * Real.sqrt (form rightSlot rightSlot)) := by
      rw [sq, Finset.sum_mul_sum]
    rw [hexpand, hsq]
    refine Finset.sum_le_sum fun leftSlot _ => Finset.sum_le_sum fun rightSlot _ => ?_
    have hbound := abs_apply_le_sqrt_mul_sqrt_of_posSemidef hform leftSlot rightSlot
    have habs : probe leftSlot * form leftSlot rightSlot * probe rightSlot
        ≤ |probe leftSlot| * |probe rightSlot| * |form leftSlot rightSlot| := by
      calc probe leftSlot * form leftSlot rightSlot * probe rightSlot
          ≤ |probe leftSlot * form leftSlot rightSlot * probe rightSlot| := le_abs_self _
        _ = |probe leftSlot| * |probe rightSlot| * |form leftSlot rightSlot| := by
            rw [abs_mul, abs_mul]; ring
    have hnonneg : 0 ≤ |probe leftSlot| * |probe rightSlot| := by positivity
    nlinarith [habs, hbound, hnonneg, abs_nonneg (form leftSlot rightSlot)]
  -- Cauchy-Schwarz: `(sum_i |x_i| sqrt(B_ii))^2 <= (x . x) * tr B`
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin size))
    (fun slot => |probe slot|) (fun slot => Real.sqrt (form slot slot))
  have hleftSq : (∑ slot, |probe slot| ^ 2) = probe ⬝ᵥ probe := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun slot _ => by rw [sq_abs]; ring
  have hrightSq : (∑ slot, Real.sqrt (form slot slot) ^ 2) = Matrix.trace form := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl fun slot _ => by
      rw [Real.sq_sqrt (hform.diag_nonneg (i := slot)), Matrix.diag_apply]
  rw [hleftSq, hrightSq] at hcs
  nlinarith [hbig, hchain, hcs, hposSelf]

/-- **THE FROBENIUS FLOOR.**  A positive semidefinite matrix whose complement in
the identity is NOT positive definite has squared entry total at least one.

Two Cauchy-Schwarz steps and no eigenvalue: the failure probe gives
`x . x <= x . B x`, the first step caps `(x . B x)^2` by `(x . x) * |B x|^2`, and
the second caps `|B x|^2` by the squared entry total times `x . x`.

This is the per-block input to a second moment clause over the twenty triples of
`(6,3)`; the summation itself is not carried out here. -/
theorem one_le_sum_sq_of_not_posDef_one_sub {size : ℕ}
    {form : Matrix (Fin size) (Fin size) ℝ} (hform : form.PosSemidef)
    (hfail : ¬ ((1 : Matrix (Fin size) (Fin size) ℝ) - form).PosDef) :
    1 ≤ ∑ leftSlot, ∑ rightSlot, form leftSlot rightSlot ^ 2 := by
  classical
  obtain ⟨probe, hne, hbig⟩ := exists_probe_le_of_not_posDef_one_sub hform hfail
  have hposSelf : 0 < probe ⬝ᵥ probe := by
    rcases (dotProduct_self_nonneg probe).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (dotProduct_self_eq_zero.mp heq.symm) hne
  set image := form *ᵥ probe with himage
  -- first Cauchy-Schwarz: `(x . B x)^2 <= (x . x) * (Bx . Bx)`
  have hcsOne := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin size))
    (fun slot => probe slot) (fun slot => image slot)
  have hlhs : (∑ slot, probe slot * image slot) = probe ⬝ᵥ image := rfl
  have hself : (∑ slot, probe slot ^ 2) = probe ⬝ᵥ probe := by
    rw [dotProduct]; exact Finset.sum_congr rfl fun slot _ => by ring
  have himageSelf : (∑ slot, image slot ^ 2) = image ⬝ᵥ image := by
    rw [dotProduct]; exact Finset.sum_congr rfl fun slot _ => by ring
  rw [hlhs, hself, himageSelf] at hcsOne
  -- second Cauchy-Schwarz, row by row: `(Bx)_i^2 <= (sum_j B_ij^2) * (x . x)`
  have hrow : ∀ leftSlot : Fin size,
      image leftSlot ^ 2
        ≤ (∑ rightSlot, form leftSlot rightSlot ^ 2) * (probe ⬝ᵥ probe) := by
    intro leftSlot
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin size))
      (fun rightSlot => form leftSlot rightSlot) (fun rightSlot => probe rightSlot)
    have hval : (∑ rightSlot, form leftSlot rightSlot * probe rightSlot) = image leftSlot := by
      rw [himage, Matrix.mulVec, dotProduct]
    rw [hval, hself] at hcs
    exact hcs
  have himageBound : image ⬝ᵥ image
      ≤ (∑ leftSlot, ∑ rightSlot, form leftSlot rightSlot ^ 2) * (probe ⬝ᵥ probe) := by
    rw [← himageSelf, Finset.sum_mul]
    exact Finset.sum_le_sum fun leftSlot _ => hrow leftSlot
  have hchain : (probe ⬝ᵥ probe) ^ 2 ≤ (probe ⬝ᵥ image) ^ 2 := by nlinarith [hbig, hposSelf]
  -- scale the row bound by the (positive) squared length of the probe
  have hstep : (probe ⬝ᵥ probe) * (image ⬝ᵥ image)
      ≤ (probe ⬝ᵥ probe)
        * ((∑ leftSlot, ∑ rightSlot, form leftSlot rightSlot ^ 2) * (probe ⬝ᵥ probe)) :=
    mul_le_mul_of_nonneg_left himageBound hposSelf.le
  have hsq : (0 : ℝ) < (probe ⬝ᵥ probe) * (probe ⬝ᵥ probe) := mul_pos hposSelf hposSelf
  nlinarith [hchain, hcsOne, hstep, hsq]

/-! ## Part 2 — the co-reading matrix is positive semidefinite

`Omega = A G^{-1} Aᵀ` with `G^{-1}` positive definite, so every principal block
of the co-reading matrix is a Gram matrix. -/

/-- **THE CO-READING MATRIX IS POSITIVE SEMIDEFINITE**, at every selection.  It
is the Gram matrix of the selected atoms in the metric of the total gap. -/
theorem posSemidef_coReadingMatrix (D : WeightedDesign m k) (hm : 2 ≤ m) {size : ℕ}
    (pick : Fin size → Fin m) : (coReadingMatrix D pick).PosSemidef := by
  classical
  obtain ⟨congruence, hunit, hspec⟩ := exists_congruence_to_one (posDef_totalGap D hm)
  have hflip : (selectedAtomRows D pick * congruence)
      * (selectedAtomRows D pick * congruence)ᵀ = coReadingMatrix D pick := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (selectedAtomRows D pick) congruence congruenceᵀ,
      mul_transpose_congruence_to_one hunit hspec]
    rfl
  rw [← hflip]
  have hpsd := Matrix.posSemidef_self_mul_conjTranspose
    (selectedAtomRows D pick * congruence)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd

/-! ## Part 3 — the reading floor at a subset that is not strict -/

/-- **THE READING FLOOR.**  If a subset does NOT dominate strictly, the co-atom
readings of the labels OUTSIDE it total at least one.

The landed downdate criterion turns strictness of the subset into positive
definiteness of `1 - Omega` on the complement; its failure plus the trace floor
give the bound, and the diagonal of the co-reading matrix is the reading
vector. -/
theorem one_le_sum_totalGapReading_of_not_posDef (D : WeightedDesign m k) (hm : 2 ≤ m)
    {size : ℕ} {pick : Fin size → Fin m} (hpick : Function.Injective pick)
    (selected : Finset (Fin m)) (hcompl : Finset.image pick Finset.univ = selectedᶜ)
    (hfail : ¬ (subsetSum D selected - 1).PosDef) :
    1 ≤ ∑ slot, totalGapReading D (pick slot) := by
  classical
  have hblock : ¬ ((1 : Matrix (Fin size) (Fin size) ℝ) - coReadingMatrix D pick).PosDef := by
    intro hpos
    exact hfail ((posDef_gap_iff_posDef_one_sub_coReading D hm hpick selected hcompl).mpr hpos)
  have hfloor := one_le_trace_of_not_posDef_one_sub (posSemidef_coReadingMatrix D hm pick) hblock
  have htrace : Matrix.trace (coReadingMatrix D pick)
      = ∑ slot, totalGapReading D (pick slot) := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl fun slot _ => by
      rw [Matrix.diag_apply, coReadingMatrix_diag]
  rwa [htrace] at hfloor

/-- **AT A `(6,3)` TIE EVERY TRIPLE'S READINGS TOTAL AT LEAST ONE.**

At six labels and rank three the complement of a triple is a triple, so the tie's
refusal of the complement is the floor on the triple itself.  In particular the
three SMALLEST co-atom readings of a tie total at least one. -/
theorem one_le_sum_totalGapReading_triple_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) (triple : Finset (Fin 6)) (hcard : triple.card = 3) :
    1 ≤ ∑ label ∈ triple, totalGapReading D label := by
  classical
  have hcomplCard : tripleᶜ.card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  set pick := triple.orderEmbOfFin hcard with hpickDef
  have hpick : Function.Injective pick := (triple.orderEmbOfFin hcard).injective
  have himage : Finset.image pick Finset.univ = triple := image_orderEmbOfFin_univ hcard
  have hcompl : Finset.image pick Finset.univ = (tripleᶜ)ᶜ := by
    rw [himage, compl_compl]
  have hfail : ¬ (subsetSum D tripleᶜ - 1).PosDef := htie.2 tripleᶜ hcomplCard
  have hbound := one_le_sum_totalGapReading_of_not_posDef D (by norm_num) hpick tripleᶜ
    hcompl hfail
  have hsum : (∑ slot, totalGapReading D (pick slot))
      = ∑ label ∈ triple, totalGapReading D label := by
    rw [← himage, Finset.sum_image fun a _ b _ hab => hpick hab]
  rwa [hsum] at hbound

/-- **AT A `(6,3)` TIE EVERY TRIPLE'S SQUARED CO-PAIRINGS TOTAL AT LEAST ONE.**

The Frobenius companion of `Gtz.one_le_sum_totalGapReading_triple_of_isTie`, and
the per-block input a second moment clause over the twenty triples would sum. -/
theorem one_le_sum_sq_coPairing_triple_of_isTie (D : WeightedDesign 6 3)
    (htie : IsTie D) (triple : Finset (Fin 6)) (hcard : triple.card = 3) :
    1 ≤ ∑ leftLabel ∈ triple, ∑ rightLabel ∈ triple,
        coPairing D leftLabel rightLabel ^ 2 := by
  classical
  have hcomplCard : tripleᶜ.card = 3 := by
    rw [Finset.card_compl, hcard]; simp
  set pick := triple.orderEmbOfFin hcard with hpickDef
  have hpick : Function.Injective pick := (triple.orderEmbOfFin hcard).injective
  have himage : Finset.image pick Finset.univ = triple := image_orderEmbOfFin_univ hcard
  have hcompl : Finset.image pick Finset.univ = (tripleᶜ)ᶜ := by
    rw [himage, compl_compl]
  have hfail : ¬ (subsetSum D tripleᶜ - 1).PosDef := htie.2 tripleᶜ hcomplCard
  have hblock : ¬ ((1 : Matrix (Fin 3) (Fin 3) ℝ) - coReadingMatrix D pick).PosDef := by
    intro hpos
    exact hfail ((posDef_gap_iff_posDef_one_sub_coReading D (by norm_num) hpick tripleᶜ
      hcompl).mpr hpos)
  have hfloor := one_le_sum_sq_of_not_posDef_one_sub
    (posSemidef_coReadingMatrix D (by norm_num) pick) hblock
  have hentries : (∑ leftSlot, ∑ rightSlot, coReadingMatrix D pick leftSlot rightSlot ^ 2)
      = ∑ leftLabel ∈ triple, ∑ rightLabel ∈ triple,
          coPairing D leftLabel rightLabel ^ 2 := by
    rw [← himage, Finset.sum_image fun a _ b _ hab => hpick hab]
    refine Finset.sum_congr rfl fun leftSlot _ => ?_
    rw [Finset.sum_image fun a _ b _ hab => hpick hab]
    exact Finset.sum_congr rfl fun rightSlot _ => by rw [coReadingMatrix_apply]; rfl
  rwa [hentries] at hfloor

/-! ## Part 4 — the equal-reading pinning

Two landed moment laws over-determine a design whose co-atom readings are all
equal, and pin the common value to a function of the CELL. -/

/-- **THE EQUAL-READING PINNING.**  If every co-atom reading equals one value,
then `(m - 1) * value = k`.

The weighted moment law collapses to `value = tr(G^{-1})` because the weights
total one; the unweighted law then reads `m * value = k + value`.  Neither
stress-freeness nor a common quadric is used -- only the two landed moment laws,
so the statement holds at every rank and every size. -/
theorem sub_one_mul_totalGapReading_eq_rank_of_forall_eq (D : WeightedDesign m k) (hm : 2 ≤ m)
    {value : ℝ} (hconst : ∀ label : Fin m, totalGapReading D label = value) :
    ((m : ℝ) - 1) * value = (k : ℝ) := by
  classical
  have hweighted : value = Matrix.trace (totalGap D)⁻¹ := by
    have hbase := sum_weight_mul_totalGapReading D
    have hrw : (∑ label, D.weight label * totalGapReading D label)
        = ∑ label, D.weight label * value :=
      Finset.sum_congr rfl fun label _ => by rw [hconst label]
    rw [hrw, ← Finset.sum_mul, D.weight_sum_one, one_mul] at hbase
    exact hbase
  have hplain : (m : ℝ) * value = (k : ℝ) + Matrix.trace (totalGap D)⁻¹ := by
    have hbase := sum_totalGapReading D hm
    have hrw : (∑ label, totalGapReading D label) = ∑ _label : Fin m, value :=
      Finset.sum_congr rfl fun label _ => hconst label
    rw [hrw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbase
    exact hbase
  rw [← hweighted] at hplain
  linarith [hplain]

/-- **THE COMMON VALUE IS `k / (m - 1)`.**  The pinning solved. -/
theorem totalGapReading_eq_rank_div_of_forall_eq (D : WeightedDesign m k) (hm : 2 ≤ m)
    {value : ℝ} (hconst : ∀ label : Fin m, totalGapReading D label = value) :
    value = (k : ℝ) / ((m : ℝ) - 1) := by
  have hpin := sub_one_mul_totalGapReading_eq_rank_of_forall_eq D hm hconst
  have hne : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  field_simp at hpin ⊢
  linarith [hpin]

/-- **AT `(6,3)` THE COMMON VALUE IS `3/5`.**  There is no equal-reading design
of the open cell at any other level. -/
theorem totalGapReading_eq_three_div_five_of_forall_eq (D : WeightedDesign 6 3)
    {value : ℝ} (hconst : ∀ label : Fin 6, totalGapReading D label = value) :
    value = 3 / 5 := by
  have h := totalGapReading_eq_rank_div_of_forall_eq D (by norm_num) hconst
  norm_num at h
  exact h

/-- **AT `(10,4)` THE COMMON VALUE IS `4/9`.**  The same pinning at the other
cell where the atom count matches the dimension of the symmetric square. -/
theorem totalGapReading_eq_four_div_nine_of_forall_eq (D : WeightedDesign 10 4)
    {value : ℝ} (hconst : ∀ label : Fin 10, totalGapReading D label = value) :
    value = 4 / 9 := by
  have h := totalGapReading_eq_rank_div_of_forall_eq D (by norm_num) hconst
  norm_num at h
  exact h

end Gtz
