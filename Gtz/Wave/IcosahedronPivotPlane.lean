import Gtz.Wave.ChargeDeflationBridge
import Gtz.Wave.HeavyPivotCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

/-!
# The icosahedron at a pivot: the deflated plane in closed form, and the obtuse hypothesis is false

The icosahedral tight frame `Gtz.icosaFrameAtom` is the real datum that sits on the trine
threshold.  At uniform scale `mass / 6` it is blocked exactly when the trine cut is nonpositive
(`Gtz.icosaFrameAtom_blocked_iff_trineCut`), and the tree proves that SOME pivot of it carries a
deflated pair (`Gtz.icosaFrameAtom_deflates`).  This module reads the whole deflated plane of
every pivot in closed form, over the field `Q(sqrt 5)`, and it decides every pair.

## The plane at a pivot

The frame has diagonal `1/2` and every distinct Gram entry is `± sqrt 5 / 10`.  The sign of an
entry comes from a fixed table, `Gtz.icosaGramSign`, and the sign of a triple is the product of
its three entries, `Gtz.icosaTriangleSign`.  At uniform scale the headroom of every pivot is
`h = 1/2 - mass / 6`.  Every pair minor is `h ^ 2 - 1/20`, and the square of every deflated cross
entry is `h ^ 2 / 20 - 2 h c + 1/400`, where `c = ± sqrt 5 / 200` is the oriented cycle of the
triple.  So the plane of a pivot is a regular pentagon: the five pairs of positive cycle are the
edges, the five pairs of negative cycle are the diagonals.

## The three decisions

* An ACUTE pair, one of positive cycle, extends at every mass below `3 - 3 sqrt 5 / 5`, which is
  about `1.658`.  The edge test is `h > sqrt 5 / 10`.
* An OBTUSE pair, one of nonpositive cycle, FAILS at every mass above `3 - 6 sqrt 5 / 5`, which
  is about `0.317`.  The diagonal test is `h < sqrt 5 / 5`.  The whole blocked range sits above
  that mass.
* On the blocked range the extending pairs at every pivot are therefore EXACTLY the five acute
  pairs.  Every one of the six pivots extends, and the obtuse hypothesis of the record, that some
  blocked datum carries an obtuse extending pair at some heavy pivot, is FALSE:
  `Gtz.not_atomObtusePairClosed`.

## The sign-blind cell at the pentagon end

The tree's sign-blind deflated cell is `Gtz.atomTripleDet_pos_of_deflatedModulus` in
`Gtz/Wave/SpikedPlaneCertificate.lean`.  Its bound is the modulus of the projected Gram entry
plus the spike weight against the two charge moduli, which is `|P'_cd| + theta v_c v_d` in the
deflated coordinates of the record.  At the icosahedron the bound of an acute pair, against the
headroom, is `(sqrt 5 - 1) h / 10 + mass / 60`, and the cell fires at every acute pair of every
pivot at every mass at most one, with slack `(7 - 3 sqrt 5) / 30` at mass one.  So the pentagon
end of the sign-blind hypothesis of the record holds with room.

## Exact values at mass one

At mass one the headroom is `1/3`, the deflated diagonal is `11/60`, the square of the deflated
cross entry of an edge is `((2 sqrt 5 - 3) / 20) ^ 2`, and the exact margin of an edge pair is
`(27 sqrt 5 - 35) / 8100` in the pair minors, which is `(27 sqrt 5 - 35) / 900` in the deflated
coordinates.  Every number of the record's pentagon reading is here as a theorem.

## PROVED here (no `sorry`, no `axiom`, no `native_decide`)

* `Gtz.icosaOverlap`, `Gtz.icosaGramSign`, `Gtz.icosaFrameAtom_gram_eq_sign` — **THE SIGN
  TABLE** of the icosahedral frame.
* `Gtz.icosaTriangleSign`, `Gtz.icosaFrameAtom_cycle_eq`,
  `Gtz.icosaTriangleSign_pivot_count_acute`, `Gtz.icosaTriangleSign_pivot_count_obtuse` —
  **THE PENTAGON**: five acute and five obtuse pairs at every pivot.
* `Gtz.icosaFrameAtom_pairMinor`, `Gtz.icosaFrameAtom_pivotCross_sq`,
  `Gtz.icosaFrameAtom_chargeSign_eq`, `Gtz.icosaFrameAtom_tripleDet_uniform` — **THE
  DEFLATED PLANE IN CLOSED FORM** at every uniform scale.
* `Gtz.icosaFrameAtom_acute_pair_extends`, `Gtz.icosaFrameAtom_obtuse_pair_fails`,
  `Gtz.icosaFrameAtom_extends_iff_cycle_pos`, `Gtz.icosaFrameAtom_pivot_extends` — **THE
  THREE DECISIONS**.
* `Gtz.AtomObtusePairClosed`, `Gtz.not_atomObtusePairClosed` — **THE OBTUSE HYPOTHESIS IS
  FALSE.**
* `Gtz.icosaFrameAtom_deflatedModulus_acute`, `Gtz.AtomBlindPairClosed`,
  `Gtz.atomBlockedPairClosed_of_blindPair`, `Gtz.icosaFrameAtom_blindPair_of_blocked` — **THE
  SIGN-BLIND CELL AT THE PENTAGON END.**
* `Gtz.icosaFrameAtom_deflatedDiag_at_one`, `Gtz.icosaFrameAtom_deflatedGram_sq_at_one`,
  `Gtz.icosaFrameAtom_acute_margin_at_one`, `Gtz.icosaFrameAtom_blind_slack_at_one` — **THE
  EXACT VALUES AT MASS ONE.**

## Vacuity

Every statement is about the named frame `Gtz.icosaFrameAtom`, or it is a Prop of the atom lane
with one bridge to the blocked residue.  The refutation `Gtz.not_atomObtusePairClosed` exhibits
the frame at mass `9/10` with every hypothesis of the blocked residue discharged, so it is a
genuine witness.
-/

namespace Gtz

/-! ## Layer 0 — the sign table of the icosahedral frame -/

/-- The OVERLAP MODULUS of the icosahedral tight frame: `sqrt 5 / 10`. -/
noncomputable def icosaOverlap : ℝ := Real.sqrt 5 / 10

theorem icosaOverlap_pos : 0 < icosaOverlap := by
  rw [icosaOverlap]
  exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)

theorem icosaOverlap_sq : icosaOverlap ^ 2 = 1 / 20 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [icosaOverlap, div_pow, hsq]
  norm_num

/-- The cube of the overlap modulus is `sqrt 5 / 200`. -/
theorem icosaOverlap_cube : icosaOverlap ^ 3 = Real.sqrt 5 / 200 := by
  rw [pow_succ, icosaOverlap_sq, icosaOverlap]
  ring

/-- The overlap modulus is the tree's `icosaRadius` over six. -/
theorem icosaRadius_div_six : icosaRadius / 6 = icosaOverlap := by
  rw [icosaRadius, icosaOverlap]
  ring

/-- **THE TWO RATIONAL FENCES OF THE OVERLAP.**  Every inequality of this module consumes
`2 < sqrt 5 < 9/4` in this form. -/
theorem icosaOverlap_fences : 1 / 5 < icosaOverlap ∧ icosaOverlap < 9 / 40 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  rw [icosaOverlap]
  constructor <;> nlinarith [hsq, hnn]

/-- **THE SIGN TABLE** of the icosahedral frame.  The entry at a distinct pair is the sign of the
Gram entry of `Gtz.icosaFrameAtom` at that pair, read from the six leverage-three diagonals of
the realness engine.  The diagonal of the table is zero and is never read. -/
def icosaGramSign : Fin 6 → Fin 6 → ℤ :=
  ![![0, 1, 1, -1, 1, 1],
    ![1, 0, 1, -1, -1, -1],
    ![1, 1, 0, 1, 1, -1],
    ![-1, -1, 1, 0, 1, -1],
    ![1, -1, 1, 1, 0, 1],
    ![1, -1, -1, -1, 1, 0]]

/-- The sign table is symmetric. -/
theorem icosaGramSign_comm : ∀ rowSlot colSlot : Fin 6,
    icosaGramSign rowSlot colSlot = icosaGramSign colSlot rowSlot := by decide

/-- Every distinct entry of the sign table squares to one. -/
theorem icosaGramSign_sq : ∀ rowSlot colSlot : Fin 6, rowSlot ≠ colSlot →
    icosaGramSign rowSlot colSlot ^ 2 = 1 := by decide

/-- **EVERY DISTINCT GRAM ENTRY OF THE FRAME IS ITS SIGN AGAINST THE OVERLAP MODULUS.**  Thirty
ordered pairs, each closed by one of three certificates: the overlap is `long ^ 2 - short ^ 2`,
or it is `± short * long`. -/
theorem icosaFrameAtom_gram_eq_sign {rowSlot colSlot : Fin 6} (hne : rowSlot ≠ colSlot) :
    atomGram icosaFrameAtom rowSlot colSlot
      = (icosaGramSign rowSlot colSlot : ℝ) * icosaOverlap := by
  have hs := icosaShort_sq
  have hl := icosaLong_sq
  have hsl := icosaShort_mul_icosaLong
  have hrad : icosaRadius = 6 * icosaOverlap := by
    rw [← icosaRadius_div_six]
    ring
  rw [icosaFrameAtom_gram]
  fin_cases rowSlot <;> fin_cases colSlot <;> (try exact absurd rfl hne) <;>
    simp [icosaAtom, icosaGramSign, dotProduct, Fin.sum_univ_three] <;>
    first
      | linear_combination (1 / 6 : ℝ) * hl - (1 / 6 : ℝ) * hs + (1 / 6 : ℝ) * hrad
      | linear_combination (1 / 6 : ℝ) * hsl + (1 / 6 : ℝ) * hrad
      | linear_combination (-(1 / 6) : ℝ) * hsl - (1 / 6 : ℝ) * hrad

/-- The TRIANGLE SIGN of the icosahedral frame at three slots: the product of the three entries
of the sign table, in the order of `Gtz.atomTriangleCycle`. -/
def icosaTriangleSign (slotOne slotTwo slotThree : Fin 6) : ℤ :=
  icosaGramSign slotOne slotTwo * icosaGramSign slotOne slotThree
    * icosaGramSign slotTwo slotThree

/-- The triangle sign of a distinct triple is one or minus one. -/
theorem icosaTriangleSign_eq_one_or_neg_one : ∀ slotOne slotTwo slotThree : Fin 6,
    slotOne ≠ slotTwo → slotOne ≠ slotThree → slotTwo ≠ slotThree →
    icosaTriangleSign slotOne slotTwo slotThree = 1
      ∨ icosaTriangleSign slotOne slotTwo slotThree = -1 := by decide

/-- **THE PENTAGON, ACUTE SIDE.**  At every pivot exactly five of the ten pairs of the other
slots have a positive triangle sign. -/
theorem icosaTriangleSign_pivot_count_acute : ∀ pivot : Fin 6,
    (Finset.univ.filter (fun pair : Fin 6 × Fin 6 =>
      pair.1 ≠ pivot ∧ pair.2 ≠ pivot ∧ pair.1 < pair.2
        ∧ icosaTriangleSign pivot pair.1 pair.2 = 1)).card = 5 := by decide

/-- **THE PENTAGON, OBTUSE SIDE.**  At every pivot exactly five of the ten pairs of the other
slots have a negative triangle sign. -/
theorem icosaTriangleSign_pivot_count_obtuse : ∀ pivot : Fin 6,
    (Finset.univ.filter (fun pair : Fin 6 × Fin 6 =>
      pair.1 ≠ pivot ∧ pair.2 ≠ pivot ∧ pair.1 < pair.2
        ∧ icosaTriangleSign pivot pair.1 pair.2 = -1)).card = 5 := by decide

/-- **THE ORIENTED CYCLE OF THE FRAME IS ITS TRIANGLE SIGN AGAINST THE CUBE OF THE OVERLAP.** -/
theorem icosaFrameAtom_cycle_eq {slotOne slotTwo slotThree : Fin 6} (honeTwo : slotOne ≠ slotTwo)
    (honeThree : slotOne ≠ slotThree) (htwoThree : slotTwo ≠ slotThree) :
    atomTriangleCycle icosaFrameAtom slotOne slotTwo slotThree
      = (icosaTriangleSign slotOne slotTwo slotThree : ℝ) * icosaOverlap ^ 3 := by
  simp only [atomTriangleCycle, icosaTriangleSign, icosaFrameAtom_gram_eq_sign honeTwo,
    icosaFrameAtom_gram_eq_sign honeThree, icosaFrameAtom_gram_eq_sign htwoThree]
  push_cast
  ring

/-- A positive cycle of the frame is the cube of the overlap. -/
theorem icosaFrameAtom_cycle_of_pos {slotOne slotTwo slotThree : Fin 6}
    (honeTwo : slotOne ≠ slotTwo) (honeThree : slotOne ≠ slotThree)
    (htwoThree : slotTwo ≠ slotThree)
    (hcycle : 0 < atomTriangleCycle icosaFrameAtom slotOne slotTwo slotThree) :
    atomTriangleCycle icosaFrameAtom slotOne slotTwo slotThree = icosaOverlap ^ 3 := by
  rw [icosaFrameAtom_cycle_eq honeTwo honeThree htwoThree] at hcycle ⊢
  rcases icosaTriangleSign_eq_one_or_neg_one _ _ _ honeTwo honeThree htwoThree with hsign | hsign
  · rw [hsign]
    push_cast
    ring
  · rw [hsign] at hcycle
    push_cast at hcycle
    linarith [pow_pos icosaOverlap_pos 3]

/-- A nonpositive cycle of the frame is minus the cube of the overlap. -/
theorem icosaFrameAtom_cycle_of_nonpos {slotOne slotTwo slotThree : Fin 6}
    (honeTwo : slotOne ≠ slotTwo) (honeThree : slotOne ≠ slotThree)
    (htwoThree : slotTwo ≠ slotThree)
    (hcycle : atomTriangleCycle icosaFrameAtom slotOne slotTwo slotThree ≤ 0) :
    atomTriangleCycle icosaFrameAtom slotOne slotTwo slotThree = -(icosaOverlap ^ 3) := by
  rw [icosaFrameAtom_cycle_eq honeTwo honeThree htwoThree] at hcycle ⊢
  rcases icosaTriangleSign_eq_one_or_neg_one _ _ _ honeTwo honeThree htwoThree with hsign | hsign
  · rw [hsign] at hcycle
    push_cast at hcycle
    linarith [pow_pos icosaOverlap_pos 3]
  · rw [hsign]
    push_cast
    ring

/-! ## Layer 1 — the deflated plane at a uniform scale, in closed form -/

/-- **EVERY PAIR MINOR OF A PIVOT IS THE SQUARE OF THE HEADROOM MINUS ONE TWENTIETH.** -/
theorem icosaFrameAtom_pairMinor (mass : ℝ) {pivot slot : Fin 6} (hne : pivot ≠ slot) :
    atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slot
      = (1 / 2 - mass / 6) ^ 2 - 1 / 20 := by
  simp only [atomPairMinor, icosaFrameAtom_shiftedDiag, icosaFrameAtom_gram_sq_of_ne hne]
  ring

/-- **THE SQUARE OF THE DEFLATED CROSS ENTRY READS THE CYCLE.**  Only the oriented cycle of the
triple survives, against twice the headroom. -/
theorem icosaFrameAtom_pivotCross_sq (mass : ℝ) {pivot slotOne slotTwo : Fin 6}
    (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo) :
    atomPivotCross icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotTwo ^ 2
      = (1 / 2 - mass / 6) ^ 2 / 20
        - 2 * (1 / 2 - mass / 6) * atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo
        + 1 / 400 := by
  have hone' := icosaFrameAtom_gram_sq_of_ne hone
  have htwo' := icosaFrameAtom_gram_sq_of_ne htwo
  have hpair' := icosaFrameAtom_gram_sq_of_ne hpair
  simp only [atomPivotCross, atomTriangleCycle, icosaFrameAtom_shiftedDiag]
  linear_combination (1 / 2 - mass / 6) ^ 2 * hpair'
    + atomGram icosaFrameAtom pivot slotOne ^ 2 * htwo' + (1 / 20 : ℝ) * hone'

/-- The charge sign of a pair at a pivot of the frame is half the cycle minus `1/400`. -/
theorem icosaFrameAtom_chargeSign_eq {pivot slotOne slotTwo : Fin 6}
    (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo) :
    atomChargeSign icosaFrameAtom pivot slotOne slotTwo
      = atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo / 2 - 1 / 400 := by
  have hone' := icosaFrameAtom_gram_sq_of_ne hone
  have htwo' := icosaFrameAtom_gram_sq_of_ne htwo
  simp only [atomChargeSign, icosaFrameAtom_gram_diag]
  linear_combination (-(atomGram icosaFrameAtom pivot slotOne ^ 2)) * htwo'
    - (1 / 20 : ℝ) * hone'

/-- **THE CHARGE SIGN AND THE CYCLE AGREE IN SIGN.**  A nonpositive charge sign is a nonpositive
cycle, because a positive cycle is `sqrt 5 / 200`, which beats `1/200`. -/
theorem icosaFrameAtom_chargeSign_nonpos_iff {pivot slotOne slotTwo : Fin 6}
    (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo) :
    atomChargeSign icosaFrameAtom pivot slotOne slotTwo ≤ 0
      ↔ atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo ≤ 0 := by
  rw [icosaFrameAtom_chargeSign_eq hone htwo]
  obtain ⟨hlow, _⟩ := icosaOverlap_fences
  constructor
  · intro hcharge
    by_contra hpos
    push Not at hpos
    rw [icosaFrameAtom_cycle_of_pos hone htwo hpair hpos, icosaOverlap_cube] at hcharge
    rw [icosaOverlap] at hlow
    linarith
  · intro hcycle
    linarith

/-- **THE SHIFTED TRIPLE DETERMINANT AT A UNIFORM SCALE.**  The modulus part is the cube of the
headroom minus three twentieths of the headroom, and the sign part is twice the cycle.  At mass
one this is the tree's `Gtz.icosaFrameAtom_tripleDet_eq`. -/
theorem icosaFrameAtom_tripleDet_uniform (mass : ℝ) {slotOne slotTwo slotThree : Fin 6}
    (honeTwo : slotOne ≠ slotTwo) (honeThree : slotOne ≠ slotThree)
    (htwoThree : slotTwo ≠ slotThree) :
    atomTripleDet icosaFrameAtom (icosaFrameScaleAt mass) slotOne slotTwo slotThree
      = (1 / 2 - mass / 6) ^ 3 - 3 * (1 / 2 - mass / 6) / 20
        + 2 * atomTriangleCycle icosaFrameAtom slotOne slotTwo slotThree := by
  rw [atomTripleDet_eq_modulus_add_cycle, atomTripleModulus_eq, icosaFrameAtom_shiftedDiag,
    icosaFrameAtom_shiftedDiag, icosaFrameAtom_shiftedDiag,
    icosaFrameAtom_gram_sq_of_ne honeTwo, icosaFrameAtom_gram_sq_of_ne honeThree,
    icosaFrameAtom_gram_sq_of_ne htwoThree]
  ring

/-! ## Layer 2 — the three inequalities over `Q(sqrt 5)`

The headroom is `h = 1/2 - mass / 6`, the overlap is `o = sqrt 5 / 10`, every pair minor is
`h ^ 2 - 1/20`, and the square of the cross entry is `(h o - 1/20) ^ 2` at an acute pair and
`(h o + 1/20) ^ 2` at an obtuse pair.  Each inequality below is one difference of squares. -/

/-- **THE EDGE TEST.**  Above the overlap the pair minor is positive and beats the acute cross
entry: `(h o - 1/20) ^ 2 < (h ^ 2 - 1/20) ^ 2` exactly when `h > o`. -/
theorem acute_cross_sq_lt_minor_sq {mass : ℝ} (hmass : mass < 3 - 6 * icosaOverlap) :
    0 < (1 / 2 - mass / 6) ^ 2 - 1 / 20
      ∧ ((1 / 2 - mass / 6) * icosaOverlap - 1 / 20) ^ 2
        < ((1 / 2 - mass / 6) ^ 2 - 1 / 20) * ((1 / 2 - mass / 6) ^ 2 - 1 / 20) := by
  have hsq := icosaOverlap_sq
  have hopos := icosaOverlap_pos
  have hhead : icosaOverlap < 1 / 2 - mass / 6 := by linarith
  have hpos : 0 < 1 / 2 - mass / 6 := lt_trans hopos hhead
  have hminor : 0 < (1 / 2 - mass / 6) ^ 2 - 1 / 20 := by
    nlinarith [mul_pos (sub_pos.mpr hhead) (add_pos hpos hopos)]
  refine ⟨hminor, ?_⟩
  have hdiff : 0 < ((1 / 2 - mass / 6) ^ 2 - 1 / 20)
      - ((1 / 2 - mass / 6) * icosaOverlap - 1 / 20) := by
    nlinarith [mul_pos hpos (sub_pos.mpr hhead)]
  have hsum : 0 < ((1 / 2 - mass / 6) ^ 2 - 1 / 20)
      + ((1 / 2 - mass / 6) * icosaOverlap - 1 / 20) := by
    nlinarith [mul_pos (sub_pos.mpr hhead) (add_pos hpos hopos),
      mul_pos hopos (sub_pos.mpr hhead)]
  nlinarith [mul_pos hdiff hsum]

/-- **THE DIAGONAL TEST.**  Below twice the overlap the obtuse cross entry beats the pair minor:
`(h ^ 2 - 1/20) ^ 2 < (h o + 1/20) ^ 2` exactly when `0 < h < 2 o`. -/
theorem obtuse_minor_sq_lt_cross_sq {mass : ℝ} (hlow : 3 - 12 * icosaOverlap < mass)
    (hup : mass < 3) :
    ((1 / 2 - mass / 6) ^ 2 - 1 / 20) * ((1 / 2 - mass / 6) ^ 2 - 1 / 20)
      < ((1 / 2 - mass / 6) * icosaOverlap + 1 / 20) ^ 2 := by
  have hsq := icosaOverlap_sq
  have hopos := icosaOverlap_pos
  have hhead : 1 / 2 - mass / 6 < 2 * icosaOverlap := by linarith
  have hpos : 0 < 1 / 2 - mass / 6 := by linarith
  have hbma : 0 < ((1 / 2 - mass / 6) * icosaOverlap + 1 / 20)
      - ((1 / 2 - mass / 6) ^ 2 - 1 / 20) := by
    nlinarith [mul_pos (sub_pos.mpr hhead) (add_pos hpos hopos)]
  have hbpa : 0 < ((1 / 2 - mass / 6) * icosaOverlap + 1 / 20)
      + ((1 / 2 - mass / 6) ^ 2 - 1 / 20) := by
    nlinarith [mul_pos hpos hopos, pow_pos hpos 2]
  nlinarith [mul_pos hbma hbpa]

/-- **THE SIGN-BLIND EDGE TEST.**  At every mass at most one the pair minor beats the sign-blind
bound of an acute pair, `(sqrt 5 - 1) h / 10 + mass / 60`.  The root of the test sits at mass
`1.0305`, so mass one leaves the slack `(7 - 3 sqrt 5) / 90` in the linear form. -/
theorem blind_sq_lt_minor_sq {mass : ℝ} (hmass : mass ≤ 1) :
    ((Real.sqrt 5 - 1) * (1 / 2 - mass / 6) / 10 + mass / 60) ^ 2
      < ((1 / 2 - mass / 6) ^ 2 - 1 / 20) * ((1 / 2 - mass / 6) ^ 2 - 1 / 20) := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlow : 2 < Real.sqrt 5 := by nlinarith [hsq, hnn]
  have hup : Real.sqrt 5 < 9 / 4 := by nlinarith [hsq, hnn]
  have hseven : 3 * Real.sqrt 5 < 7 := by nlinarith [hsq, hnn]
  have hhead : 1 / 3 ≤ 1 / 2 - mass / 6 := by linarith
  have hlinear : 0 < ((1 / 2 - mass / 6) ^ 2 - 1 / 20)
      - ((Real.sqrt 5 - 1) * (1 / 2 - mass / 6) / 10 + mass / 60) := by
    have hprod : 0 ≤ ((1 / 2 - mass / 6) - 1 / 3)
        * (10 * (1 / 2 - mass / 6) + 16 / 3 - Real.sqrt 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod, hseven]
  have hsum : 0 < ((1 / 2 - mass / 6) ^ 2 - 1 / 20)
      + ((Real.sqrt 5 - 1) * (1 / 2 - mass / 6) / 10 + mass / 60) := by
    have hbound : 0 ≤ (Real.sqrt 5 - 1) * (1 / 2 - mass / 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hbound, hhead]
  nlinarith [mul_pos hlinear hsum]

/-! ## Layer 3 — the three decisions on the frame -/

/-- **THE ACUTE PAIRS EXTEND.**  At every mass below `3 - 6 o`, about `1.658`, every pair of
positive cycle at every pivot of the icosahedral frame passes the deflated pair test. -/
theorem icosaFrameAtom_acute_pair_extends {mass : ℝ} (hmass : mass < 3 - 6 * icosaOverlap)
    {pivot slotOne slotTwo : Fin 6} (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo)
    (hpair : slotOne ≠ slotTwo)
    (hcycle : 0 < atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo) :
    0 < atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne
      ∧ atomPivotCross icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotTwo ^ 2
        < atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne
          * atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotTwo := by
  have hsq := icosaOverlap_sq
  obtain ⟨hminor, hkey⟩ := acute_cross_sq_lt_minor_sq hmass
  rw [icosaFrameAtom_pairMinor mass hone, icosaFrameAtom_pairMinor mass htwo,
    icosaFrameAtom_pivotCross_sq mass hone htwo hpair,
    icosaFrameAtom_cycle_of_pos hone htwo hpair hcycle]
  refine ⟨hminor, ?_⟩
  have hrewrite : (1 / 2 - mass / 6) ^ 2 / 20 - 2 * (1 / 2 - mass / 6) * icosaOverlap ^ 3
        + 1 / 400
      = ((1 / 2 - mass / 6) * icosaOverlap - 1 / 20) ^ 2 := by
    linear_combination (-((1 / 2 - mass / 6) ^ 2 + 2 * (1 / 2 - mass / 6) * icosaOverlap)) * hsq
  rw [hrewrite]
  exact hkey

/-- **THE OBTUSE PAIRS FAIL.**  At every mass above `3 - 12 o`, about `0.317`, and below three,
every pair of nonpositive cycle at every pivot of the icosahedral frame fails the deflated pair
test, because the square of its cross entry beats the product of its two minors. -/
theorem icosaFrameAtom_obtuse_pair_fails {mass : ℝ} (hlow : 3 - 12 * icosaOverlap < mass)
    (hup : mass < 3) {pivot slotOne slotTwo : Fin 6} (hone : pivot ≠ slotOne)
    (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo)
    (hcycle : atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo ≤ 0) :
    atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne
        * atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotTwo
      < atomPivotCross icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotTwo ^ 2 := by
  have hsq := icosaOverlap_sq
  rw [icosaFrameAtom_pairMinor mass hone, icosaFrameAtom_pairMinor mass htwo,
    icosaFrameAtom_pivotCross_sq mass hone htwo hpair,
    icosaFrameAtom_cycle_of_nonpos hone htwo hpair hcycle]
  have hrewrite : (1 / 2 - mass / 6) ^ 2 / 20 - 2 * (1 / 2 - mass / 6) * -(icosaOverlap ^ 3)
        + 1 / 400
      = ((1 / 2 - mass / 6) * icosaOverlap + 1 / 20) ^ 2 := by
    linear_combination (2 * (1 / 2 - mass / 6) * icosaOverlap - (1 / 2 - mass / 6) ^ 2) * hsq
  rw [hrewrite]
  exact obtuse_minor_sq_lt_cross_sq hlow hup

/-- A blocked mass of the frame sits above the obtuse threshold `3 - 12 o`. -/
theorem icosa_obtuse_threshold_lt_of_blocked {mass : ℝ} (hblocked : trineCut mass ≤ 0) :
    3 - 12 * icosaOverlap < mass := by
  obtain ⟨hlow, _⟩ := icosaOverlap_fences
  by_contra hno
  push Not at hno
  have hsplit : mass ≤ 779 / 1000 := by linarith
  have hpos := trineCut_pos_of_le_split hsplit
  linarith

/-- Every mass below one sits below the acute threshold `3 - 6 o`. -/
theorem lt_acute_threshold_of_lt_one {mass : ℝ} (hless : mass < 1) :
    mass < 3 - 6 * icosaOverlap := by
  obtain ⟨_, hup⟩ := icosaOverlap_fences
  linarith

/-- **ON THE BLOCKED RANGE THE EXTENDING PAIRS ARE EXACTLY THE ACUTE PAIRS.**  At every blocked
mass below one, a pair at a pivot of the icosahedral frame passes the deflated pair test if and
only if its cycle is positive.  So the five edges of the pentagon extend and the five diagonals
fail, at every one of the six pivots. -/
theorem icosaFrameAtom_extends_iff_cycle_pos {mass : ℝ} (hblocked : trineCut mass ≤ 0)
    (hless : mass < 1) {pivot slotOne slotTwo : Fin 6} (hone : pivot ≠ slotOne)
    (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo) :
    (0 < atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne
        ∧ atomPivotCross icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotTwo ^ 2
          < atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne
            * atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotTwo)
      ↔ 0 < atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo := by
  constructor
  · rintro ⟨_, hcross⟩
    by_contra hnonpos
    push Not at hnonpos
    have hfail := icosaFrameAtom_obtuse_pair_fails
      (icosa_obtuse_threshold_lt_of_blocked hblocked) (by linarith) hone htwo hpair hnonpos
    linarith
  · intro hcycle
    exact icosaFrameAtom_acute_pair_extends (lt_acute_threshold_of_lt_one hless)
      hone htwo hpair hcycle

/-- **THE SHIFTED DETERMINANT READS THE CYCLE ON THE BLOCKED RANGE.**  At every blocked mass
below one a triple of the icosahedral frame has a positive shifted determinant if and only if
its cycle is positive: the ten dominators are the ten coherent triples. -/
theorem icosaFrameAtom_tripleDet_pos_iff_cycle_pos {mass : ℝ} (hblocked : trineCut mass ≤ 0)
    (hless : mass < 1) {pivot slotOne slotTwo : Fin 6} (hone : pivot ≠ slotOne)
    (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo) :
    0 < atomTripleDet icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotTwo
      ↔ 0 < atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo := by
  have hdeflate := atomTripleDet_deflate icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne
    slotTwo
  have hhead : 0 < atomShiftedDiag icosaFrameAtom (icosaFrameScaleAt mass) pivot := by
    rw [icosaFrameAtom_shiftedDiag]
    linarith
  rw [← icosaFrameAtom_extends_iff_cycle_pos hblocked hless hone htwo hpair]
  constructor
  · intro hdet
    have hprod : 0 < atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne
        * atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotTwo
        - atomPivotCross icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotTwo ^ 2 := by
      rw [← hdeflate]
      exact mul_pos hhead hdet
    refine ⟨?_, by linarith⟩
    rw [icosaFrameAtom_pairMinor mass hone]
    have hminor := (acute_cross_sq_lt_minor_sq (lt_acute_threshold_of_lt_one hless)).1
    exact hminor
  · rintro ⟨_, hcross⟩
    have hprod : 0 < atomShiftedDiag icosaFrameAtom (icosaFrameScaleAt mass) pivot
        * atomTripleDet icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotTwo := by
      rw [hdeflate]
      linarith
    exact pos_of_mul_pos_right hprod hhead.le

/-- The coherent pair this module names at each pivot: a pair of the other five slots whose
triangle sign with the pivot is one. -/
def icosaCoherentPair : Fin 6 → Fin 6 × Fin 6 :=
  ![(1, 2), (0, 2), (0, 1), (0, 1), (0, 2), (0, 3)]

/-- The named pair is distinct from the pivot, distinct in itself, and coherent. -/
theorem icosaCoherentPair_spec : ∀ pivot : Fin 6,
    pivot ≠ (icosaCoherentPair pivot).1 ∧ pivot ≠ (icosaCoherentPair pivot).2
      ∧ (icosaCoherentPair pivot).1 ≠ (icosaCoherentPair pivot).2
      ∧ icosaTriangleSign pivot (icosaCoherentPair pivot).1 (icosaCoherentPair pivot).2 = 1 := by
  decide

/-- The cycle of the named coherent pair is positive. -/
theorem icosaCoherentPair_cycle_pos (pivot : Fin 6) :
    0 < atomTriangleCycle icosaFrameAtom pivot (icosaCoherentPair pivot).1
      (icosaCoherentPair pivot).2 := by
  obtain ⟨hone, htwo, hpair, hsign⟩ := icosaCoherentPair_spec pivot
  rw [icosaFrameAtom_cycle_eq hone htwo hpair, hsign]
  push_cast
  linarith [pow_pos icosaOverlap_pos 3]

/-- **EVERY PIVOT OF THE FRAME EXTENDS.**  At every mass below `3 - 6 o` each of the six slots
carries a deflated pair, in the sense of `Gtz.AtomPivotExtends`.  The tree proves the existence
of one such pivot in `Gtz.icosaFrameAtom_deflates`, and this law names a pair at each pivot. -/
theorem icosaFrameAtom_pivot_extends {mass : ℝ} (hmass : mass < 3 - 6 * icosaOverlap)
    (pivot : Fin 6) : AtomPivotExtends icosaFrameAtom (icosaFrameScaleAt mass) pivot := by
  obtain ⟨hone, htwo, hpair, -⟩ := icosaCoherentPair_spec pivot
  obtain ⟨hminor, hcross⟩ := icosaFrameAtom_acute_pair_extends hmass hone htwo hpair
    (icosaCoherentPair_cycle_pos pivot)
  exact ⟨_, _, hone, htwo, hpair, hminor, hcross⟩

/-! ## Layer 4 — the obtuse hypothesis is false -/

/-- **THE OBTUSE HYPOTHESIS OF THE RECORD.**  Every blocked datum carries a heavy pivot and a
pair of nonpositive charge sign that passes the deflated pair test.  The charge sign is the
charge product against the pivot diagonal and the projected Gram entry
(`Gtz.atomChargeSign_eq_kernelSpike_mul_projectedGram`), so a nonpositive charge sign at a heavy
pivot is an obtuse pair of the deflated plane in the pivot gauge.  The three exact refuters of
the record satisfy this.  The icosahedral frame does not. -/
def AtomObtusePairClosed : Prop :=
  ∀ (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ),
    (∀ slot, 0 < scale slot) →
    (∑ slot, scale slot) < 1 →
    (∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction) →
    (∀ pivot : Fin 6, 0 < atomShiftedDiag atom scale pivot →
      atomShiftedDiag atom scale pivot
        ≤ ((∑ slot, scale slot) - scale pivot) * atomShiftedDiag atom scale pivot
          + 2 * scale pivot * (1 - atomGram atom pivot pivot)) →
    ∃ pivot slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < atomShiftedDiag atom scale pivot
        ∧ atomChargeSign atom pivot slotOne slotTwo ≤ 0
        ∧ 0 < atomPairMinor atom scale pivot slotOne
        ∧ atomPivotCross atom scale pivot slotOne slotTwo ^ 2
            < atomPairMinor atom scale pivot slotOne
              * atomPairMinor atom scale pivot slotTwo

/-- **NO OBTUSE PAIR OF THE FRAME EXTENDS ON THE BLOCKED RANGE.**  At every blocked mass below
one, every pair of nonpositive charge sign at every pivot of the icosahedral frame fails the
deflated pair test. -/
theorem icosaFrameAtom_no_obtuse_extension {mass : ℝ} (hblocked : trineCut mass ≤ 0)
    (hless : mass < 1) {pivot slotOne slotTwo : Fin 6} (hone : pivot ≠ slotOne)
    (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo)
    (hobtuse : atomChargeSign icosaFrameAtom pivot slotOne slotTwo ≤ 0) :
    ¬ (0 < atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne
        ∧ atomPivotCross icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotTwo ^ 2
          < atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne
            * atomPairMinor icosaFrameAtom (icosaFrameScaleAt mass) pivot slotTwo) := by
  intro hextends
  have hcycle := (icosaFrameAtom_extends_iff_cycle_pos hblocked hless hone htwo hpair).mp hextends
  have hnonpos := (icosaFrameAtom_chargeSign_nonpos_iff hone htwo hpair).mp hobtuse
  linarith

/-- **THE OBTUSE HYPOTHESIS IS FALSE.**  The icosahedral frame at mass `9/10` is a blocked datum
with positive scales, mass below one and the tight frame law, and no pair of nonpositive charge
sign at any of its pivots passes the deflated pair test.  The record measured this at the three
exact refuters and at the icosahedron on the whole blocked range; this is the kernel witness. -/
theorem not_atomObtusePairClosed : ¬ AtomObtusePairClosed := by
  intro hclosed
  have hblocked : trineCut (9 / 10) ≤ 0 := by
    rw [trineCut]
    norm_num
  obtain ⟨pivot, slotOne, slotTwo, hone, htwo, hpair, -, hobtuse, hminor, hcross⟩ :=
    hclosed icosaFrameAtom (icosaFrameScaleAt (9 / 10)) (icosaFrameScaleAt_pos (by norm_num))
      (by rw [icosaFrameScaleAt_sum]; norm_num) icosaFrameAtom_isTightFrame
      ((icosaFrameAtom_blocked_iff_trineCut (by norm_num)).mpr hblocked)
  exact icosaFrameAtom_no_obtuse_extension hblocked (by norm_num) hone htwo hpair hobtuse
    ⟨hminor, hcross⟩

/-! ## Layer 5 — the sign-blind cell of the tree at the pentagon end

The tree's sign-blind deflated cell is `Gtz.atomTripleDet_pos_of_deflatedModulus`, with the
residue form `Gtz.exists_deflated_pair_of_deflatedModulus`.  Its bound is the modulus of the
projected Gram entry plus the spike weight against the two charge moduli.  This layer evaluates
every term of that bound at the icosahedral frame, against the headroom, and shows that the
cell fires at every acute pair at every mass at most one. -/

/-- The spike weight of the frame at a uniform scale, against the headroom: `theta h = mass / 3`.
-/
theorem icosaFrameAtom_spikeWeight_mul_headroom (mass : ℝ) (hmass : mass ≠ 3) (pivot : Fin 6) :
    pivotSpikeWeight icosaFrameAtom (icosaFrameScaleAt mass) pivot * (1 / 2 - mass / 6)
      = mass / 3 := by
  have hhead : (1 / 2 - mass / 6 : ℝ) ≠ 0 := by
    intro hzero
    apply hmass
    linarith
  have hne : (1 / 2 : ℝ) * (1 / 2 - mass / 6) ≠ 0 := mul_ne_zero (by norm_num) hhead
  simp only [pivotSpikeWeight, icosaFrameAtom_gram_diag, icosaFrameAtom_shiftedDiag,
    icosaFrameScaleAt]
  rw [div_mul_eq_mul_div, div_eq_iff hne]
  ring

/-- The modulus of every kernel spike of the frame is the overlap. -/
theorem icosaFrameAtom_abs_kernelSpike {pivot slot : Fin 6} (hne : pivot ≠ slot) :
    |kernelSpike icosaFrameAtom pivot slot| = icosaOverlap := by
  have hval : kernelSpike icosaFrameAtom pivot slot ^ 2 = icosaOverlap ^ 2 := by
    rw [kernelSpike, icosaFrameAtom_gram_sq_of_ne hne, icosaOverlap_sq]
  exact (abs_eq icosaOverlap_pos.le).mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hval)

/-- The deflated diagonal of the frame at a uniform scale, against the headroom:
`A_c h = h ^ 2 - 1/20`. -/
theorem icosaFrameAtom_deflatedDiag_mul_headroom (mass : ℝ) (hmass : mass ≠ 3)
    {pivot slot : Fin 6} (hne : pivot ≠ slot) :
    (deflatedGram icosaFrameAtom (icosaFrameScaleAt mass) pivot slot slot
        - icosaFrameScaleAt mass slot) * (1 / 2 - mass / 6)
      = (1 / 2 - mass / 6) ^ 2 - 1 / 20 := by
  have hshift : atomShiftedDiag icosaFrameAtom (icosaFrameScaleAt mass) pivot ≠ 0 := by
    rw [icosaFrameAtom_shiftedDiag]
    intro hzero
    apply hmass
    linarith
  have hbridge := atomPairMinor_eq_shiftedDiag_mul_deflatedDiag icosaFrameAtom
    (icosaFrameScaleAt mass) hshift slot
  rw [icosaFrameAtom_pairMinor mass hne, icosaFrameAtom_shiftedDiag] at hbridge
  linear_combination (-1 : ℝ) * hbridge

/-- The square of the projected Gram entry of the frame reads the cycle: `3/50 - 4 c`. -/
theorem icosaFrameAtom_projectedGram_sq {pivot slotOne slotTwo : Fin 6}
    (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo) :
    projectedGram icosaFrameAtom pivot slotOne slotTwo ^ 2
      = 3 / 50 - 4 * atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo := by
  have hone' := icosaFrameAtom_gram_sq_of_ne hone
  have htwo' := icosaFrameAtom_gram_sq_of_ne htwo
  have hpair' := icosaFrameAtom_gram_sq_of_ne hpair
  have hproj : projectedGram icosaFrameAtom pivot slotOne slotTwo
      = atomGram icosaFrameAtom slotOne slotTwo
        - 2 * atomGram icosaFrameAtom pivot slotOne * atomGram icosaFrameAtom pivot slotTwo := by
    simp only [projectedGram, icosaFrameAtom_gram_diag]
    ring
  rw [hproj]
  simp only [atomTriangleCycle]
  linear_combination hpair' + 4 * atomGram icosaFrameAtom pivot slotOne ^ 2 * htwo'
    + (1 / 5 : ℝ) * hone'

/-- **THE PROJECTED GRAM ENTRY OF AN ACUTE PAIR HAS MODULUS `(sqrt 5 - 1) / 10`**, the cosine of
seventy-two degrees against the radius `2/5` of the pentagon. -/
theorem icosaFrameAtom_abs_projectedGram_acute {pivot slotOne slotTwo : Fin 6}
    (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo)
    (hcycle : 0 < atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo) :
    |projectedGram icosaFrameAtom pivot slotOne slotTwo| = (Real.sqrt 5 - 1) / 10 := by
  have hfive : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlow : 2 < Real.sqrt 5 := by nlinarith [hfive, hnn]
  have hsq := icosaFrameAtom_projectedGram_sq hone htwo hpair
  rw [icosaFrameAtom_cycle_of_pos hone htwo hpair hcycle, icosaOverlap_cube] at hsq
  have hval : projectedGram icosaFrameAtom pivot slotOne slotTwo ^ 2
      = ((Real.sqrt 5 - 1) / 10) ^ 2 := by
    rw [hsq]
    linear_combination (-(1 / 100) : ℝ) * hfive
  have hnonneg : (0 : ℝ) ≤ (Real.sqrt 5 - 1) / 10 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hval with heq | heq
  · rw [heq, abs_of_nonneg hnonneg]
  · rw [heq, abs_neg, abs_of_nonneg hnonneg]

/-- **THE SIGN-BLIND BOUND OF AN ACUTE PAIR OF THE FRAME**, against the headroom:
`(|P'_cd| + theta v_c v_d) h = (sqrt 5 - 1) h / 10 + mass / 60`. -/
theorem icosaFrameAtom_deflatedModulus_bound_acute (mass : ℝ) (hmass : mass ≠ 3)
    {pivot slotOne slotTwo : Fin 6} (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo)
    (hpair : slotOne ≠ slotTwo)
    (hcycle : 0 < atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo) :
    (|projectedGram icosaFrameAtom pivot slotOne slotTwo|
        + pivotSpikeWeight icosaFrameAtom (icosaFrameScaleAt mass) pivot
          * (|kernelSpike icosaFrameAtom pivot slotOne|
            * |kernelSpike icosaFrameAtom pivot slotTwo|))
      * (1 / 2 - mass / 6)
      = (Real.sqrt 5 - 1) * (1 / 2 - mass / 6) / 10 + mass / 60 := by
  rw [icosaFrameAtom_abs_projectedGram_acute hone htwo hpair hcycle,
    icosaFrameAtom_abs_kernelSpike hone, icosaFrameAtom_abs_kernelSpike htwo]
  have hspike := icosaFrameAtom_spikeWeight_mul_headroom mass hmass pivot
  have hsq := icosaOverlap_sq
  linear_combination icosaOverlap ^ 2 * hspike + (mass / 3) * hsq

/-- **THE SIGN-BLIND CELL FIRES AT EVERY ACUTE PAIR OF THE FRAME**, at every mass at most one:
the bound of `Gtz.atomTripleDet_pos_of_deflatedModulus` holds there.  This is the pentagon end
of the sign-blind hypothesis of the record, with room. -/
theorem icosaFrameAtom_deflatedModulus_acute {mass : ℝ} (hmass : mass ≤ 1)
    {pivot slotOne slotTwo : Fin 6} (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo)
    (hpair : slotOne ≠ slotTwo)
    (hcycle : 0 < atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo) :
    (|projectedGram icosaFrameAtom pivot slotOne slotTwo|
        + pivotSpikeWeight icosaFrameAtom (icosaFrameScaleAt mass) pivot
          * (|kernelSpike icosaFrameAtom pivot slotOne|
            * |kernelSpike icosaFrameAtom pivot slotTwo|)) ^ 2
      < (deflatedGram icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotOne
          - icosaFrameScaleAt mass slotOne)
        * (deflatedGram icosaFrameAtom (icosaFrameScaleAt mass) pivot slotTwo slotTwo
          - icosaFrameScaleAt mass slotTwo) := by
  have hthree : mass ≠ 3 := by
    intro heq
    linarith
  have hhead : 0 < 1 / 2 - mass / 6 := by linarith
  have hbound := icosaFrameAtom_deflatedModulus_bound_acute mass hthree hone htwo hpair hcycle
  have hdiagOne := icosaFrameAtom_deflatedDiag_mul_headroom mass hthree hone
  have hdiagTwo := icosaFrameAtom_deflatedDiag_mul_headroom mass hthree htwo
  have hkey := blind_sq_lt_minor_sq hmass
  set head : ℝ := 1 / 2 - mass / 6 with hhead_def
  set bound : ℝ := |projectedGram icosaFrameAtom pivot slotOne slotTwo|
      + pivotSpikeWeight icosaFrameAtom (icosaFrameScaleAt mass) pivot
        * (|kernelSpike icosaFrameAtom pivot slotOne|
          * |kernelSpike icosaFrameAtom pivot slotTwo|) with hbound_def
  set diagOne : ℝ := deflatedGram icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotOne
      - icosaFrameScaleAt mass slotOne with hdiagOne_def
  set diagTwo : ℝ := deflatedGram icosaFrameAtom (icosaFrameScaleAt mass) pivot slotTwo slotTwo
      - icosaFrameScaleAt mass slotTwo with hdiagTwo_def
  have hprod : (bound * head) ^ 2 < (diagOne * head) * (diagTwo * head) := by
    rw [hbound, hdiagOne, hdiagTwo]
    exact hkey
  have hleft : (bound * head) ^ 2 = bound ^ 2 * head ^ 2 := by ring
  have hright : (diagOne * head) * (diagTwo * head) = (diagOne * diagTwo) * head ^ 2 := by ring
  rw [hleft, hright] at hprod
  exact lt_of_mul_lt_mul_right hprod (pow_pos hhead 2).le

/-- **THE SIGN-BLIND HYPOTHESIS OF THE RECORD**, in the coordinates of the tree's cell.  Every
blocked datum carries a heavy pivot and a pair whose first deflated diagonal is positive and
whose two deflated diagonals beat the square of the modulus bound.  It implies
`Gtz.AtomBlockedPairClosed` through `Gtz.exists_deflated_pair_of_deflatedModulus`.  The Prop is
FALSE.  An exact rational chart of class 58 at mass `999999/1000000` has no pair that passes
the modulus bound at its six heavy pivots, and its acute pairs pass the exact test (ledger IV.3).
`Gtz.not_atomBlindPairClosed` in `Gtz.BlindPairRefuter` refutes the Prop in the kernel at an
integer witness of the same shape. -/
def AtomBlindPairClosed : Prop :=
  ∀ (atom : Fin 6 → (Fin 3 → ℝ)) (scale : Fin 6 → ℝ),
    (∀ slot, 0 < scale slot) →
    (∑ slot, scale slot) < 1 →
    (∀ probe direction : Fin 3 → ℝ,
      (∑ slot, (atom slot ⬝ᵥ probe) * (atom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction) →
    (∀ pivot : Fin 6, 0 < atomShiftedDiag atom scale pivot →
      atomShiftedDiag atom scale pivot
        ≤ ((∑ slot, scale slot) - scale pivot) * atomShiftedDiag atom scale pivot
          + 2 * scale pivot * (1 - atomGram atom pivot pivot)) →
    ∃ pivot slotOne slotTwo : Fin 6,
      pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
        ∧ 0 < atomShiftedDiag atom scale pivot
        ∧ 0 < deflatedGram atom scale pivot slotOne slotOne - scale slotOne
        ∧ (|projectedGram atom pivot slotOne slotTwo|
            + pivotSpikeWeight atom scale pivot
              * (|kernelSpike atom pivot slotOne| * |kernelSpike atom pivot slotTwo|)) ^ 2
          < (deflatedGram atom scale pivot slotOne slotOne - scale slotOne)
            * (deflatedGram atom scale pivot slotTwo slotTwo - scale slotTwo)

/-- **THE SIGN-BLIND HYPOTHESIS CLOSES THE BLOCKED RESIDUE.** -/
theorem atomBlockedPairClosed_of_blindPair (hblind : AtomBlindPairClosed) :
    AtomBlockedPairClosed := by
  intro atom scale hpos hsmall hframe hblocked
  obtain ⟨pivot, slotOne, slotTwo, hone, htwo, hpair, hheavy, hdiagOne, hbound⟩ :=
    hblind atom scale hpos hsmall hframe hblocked
  have hdiag : 0 < atomGram atom pivot pivot := by
    have hshift := hheavy
    simp only [atomShiftedDiag] at hshift
    linarith [hpos pivot]
  exact exists_deflated_pair_of_deflatedModulus hone htwo hpair (ne_of_gt hdiag) hheavy
    (pivotSpikeWeight_nonneg (hpos pivot).le hdiag.le hheavy.le) hdiagOne hbound

/-- **THE FRAME SATISFIES THE SIGN-BLIND HYPOTHESIS AT EVERY BLOCKED MASS.**  Every hypothesis
of `Gtz.AtomBlindPairClosed` holds at the icosahedral frame at a blocked mass below one, and so
does its conclusion, at every one of the six pivots. -/
theorem icosaFrameAtom_blindPair_of_blocked {mass : ℝ} (hpos : 0 < mass) (hless : mass < 1)
    (hblocked : trineCut mass ≤ 0) (pivot : Fin 6) :
    (∀ slot : Fin 6, 0 < icosaFrameScaleAt mass slot)
      ∧ (∑ slot, icosaFrameScaleAt mass slot) < 1
      ∧ (∀ probe direction : Fin 3 → ℝ,
          (∑ slot, (icosaFrameAtom slot ⬝ᵥ probe)
            * (icosaFrameAtom slot ⬝ᵥ direction)) = probe ⬝ᵥ direction)
      ∧ (∀ pivot : Fin 6,
          0 < atomShiftedDiag icosaFrameAtom (icosaFrameScaleAt mass) pivot →
          atomShiftedDiag icosaFrameAtom (icosaFrameScaleAt mass) pivot
            ≤ ((∑ slot, icosaFrameScaleAt mass slot)
                - icosaFrameScaleAt mass pivot)
              * atomShiftedDiag icosaFrameAtom (icosaFrameScaleAt mass) pivot
              + 2 * icosaFrameScaleAt mass pivot
                * (1 - atomGram icosaFrameAtom pivot pivot))
      ∧ (∃ slotOne slotTwo : Fin 6,
          pivot ≠ slotOne ∧ pivot ≠ slotTwo ∧ slotOne ≠ slotTwo
            ∧ 0 < atomShiftedDiag icosaFrameAtom (icosaFrameScaleAt mass) pivot
            ∧ 0 < deflatedGram icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotOne
                - icosaFrameScaleAt mass slotOne
            ∧ (|projectedGram icosaFrameAtom pivot slotOne slotTwo|
                + pivotSpikeWeight icosaFrameAtom (icosaFrameScaleAt mass) pivot
                  * (|kernelSpike icosaFrameAtom pivot slotOne|
                    * |kernelSpike icosaFrameAtom pivot slotTwo|)) ^ 2
              < (deflatedGram icosaFrameAtom (icosaFrameScaleAt mass) pivot slotOne slotOne
                  - icosaFrameScaleAt mass slotOne)
                * (deflatedGram icosaFrameAtom (icosaFrameScaleAt mass) pivot slotTwo slotTwo
                  - icosaFrameScaleAt mass slotTwo)) := by
  refine ⟨icosaFrameScaleAt_pos hpos, ?_, icosaFrameAtom_isTightFrame,
    (icosaFrameAtom_blocked_iff_trineCut (by linarith)).mpr hblocked, ?_⟩
  · rw [icosaFrameScaleAt_sum]
    exact hless
  · obtain ⟨hone, htwo, hpair, -⟩ := icosaCoherentPair_spec pivot
    have hcycle := icosaCoherentPair_cycle_pos pivot
    have hthree : mass ≠ 3 := by
      intro heq
      linarith
    have hhead : 0 < 1 / 2 - mass / 6 := by linarith
    have hheavy : 0 < atomShiftedDiag icosaFrameAtom (icosaFrameScaleAt mass) pivot := by
      rw [icosaFrameAtom_shiftedDiag]
      exact hhead
    have hdiagOne : 0 < deflatedGram icosaFrameAtom (icosaFrameScaleAt mass) pivot
        (icosaCoherentPair pivot).1 (icosaCoherentPair pivot).1
        - icosaFrameScaleAt mass (icosaCoherentPair pivot).1 := by
      have hminor := (acute_cross_sq_lt_minor_sq (lt_acute_threshold_of_lt_one hless)).1
      have hmul := icosaFrameAtom_deflatedDiag_mul_headroom mass hthree hone
      refine pos_of_mul_pos_left ?_ hhead.le
      rw [hmul]
      exact hminor
    exact ⟨_, _, hone, htwo, hpair, hheavy, hdiagOne,
      icosaFrameAtom_deflatedModulus_acute hless.le hone htwo hpair hcycle⟩

/-! ## Layer 6 — the exact values at mass one -/

/-- **THE DEFLATED DIAGONAL AT MASS ONE IS `11/60`.**  The record's `A_c`. -/
theorem icosaFrameAtom_deflatedDiag_at_one {pivot slot : Fin 6} (hne : pivot ≠ slot) :
    deflatedGram icosaFrameAtom (icosaFrameScaleAt 1) pivot slot slot
      - icosaFrameScaleAt 1 slot = 11 / 60 := by
  have hmul := icosaFrameAtom_deflatedDiag_mul_headroom 1 (by norm_num) hne
  linarith

/-- **THE DEFLATED CROSS ENTRY OF AN EDGE AT MASS ONE HAS SQUARE `((2 sqrt 5 - 3) / 20) ^ 2`.**
The record's `M_cd` on a pentagon edge. -/
theorem icosaFrameAtom_deflatedGram_sq_at_one {pivot slotOne slotTwo : Fin 6}
    (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo)
    (hcycle : 0 < atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo) :
    deflatedGram icosaFrameAtom (icosaFrameScaleAt 1) pivot slotOne slotTwo ^ 2
      = ((2 * Real.sqrt 5 - 3) / 20) ^ 2 := by
  have hshift : atomShiftedDiag icosaFrameAtom (icosaFrameScaleAt 1) pivot ≠ 0 := by
    rw [icosaFrameAtom_shiftedDiag]
    norm_num
  have hbridge := atomPivotCross_eq_shiftedDiag_mul_deflatedGram icosaFrameAtom
    (icosaFrameScaleAt 1) hshift slotOne slotTwo
  have hsq := icosaFrameAtom_pivotCross_sq 1 hone htwo hpair
  rw [hbridge, icosaFrameAtom_shiftedDiag, icosaFrameAtom_cycle_of_pos hone htwo hpair hcycle,
    icosaOverlap_cube] at hsq
  have hfive : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination 9 * hsq - (1 / 100 : ℝ) * hfive

/-- **THE EXACT MARGIN OF AN EDGE PAIR AT MASS ONE IS `(27 sqrt 5 - 35) / 8100`** in the pair
minors, which is `(27 sqrt 5 - 35) / 900` in the deflated coordinates of the record. -/
theorem icosaFrameAtom_acute_margin_at_one {pivot slotOne slotTwo : Fin 6}
    (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo)
    (hcycle : 0 < atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo) :
    atomPairMinor icosaFrameAtom (icosaFrameScaleAt 1) pivot slotOne
        * atomPairMinor icosaFrameAtom (icosaFrameScaleAt 1) pivot slotTwo
      - atomPivotCross icosaFrameAtom (icosaFrameScaleAt 1) pivot slotOne slotTwo ^ 2
      = (27 * Real.sqrt 5 - 35) / 8100 := by
  rw [icosaFrameAtom_pairMinor 1 hone, icosaFrameAtom_pairMinor 1 htwo,
    icosaFrameAtom_pivotCross_sq 1 hone htwo hpair,
    icosaFrameAtom_cycle_of_pos hone htwo hpair hcycle, icosaOverlap_cube]
  ring

/-- **THE SIGN-BLIND SLACK AT MASS ONE IS `(7 - 3 sqrt 5) / 30`** in the deflated coordinates:
the deflated diagonal minus the modulus bound of an edge pair. -/
theorem icosaFrameAtom_blind_slack_at_one {pivot slotOne slotTwo : Fin 6}
    (hone : pivot ≠ slotOne) (htwo : pivot ≠ slotTwo) (hpair : slotOne ≠ slotTwo)
    (hcycle : 0 < atomTriangleCycle icosaFrameAtom pivot slotOne slotTwo) :
    (deflatedGram icosaFrameAtom (icosaFrameScaleAt 1) pivot slotOne slotOne
        - icosaFrameScaleAt 1 slotOne)
      - (|projectedGram icosaFrameAtom pivot slotOne slotTwo|
          + pivotSpikeWeight icosaFrameAtom (icosaFrameScaleAt 1) pivot
            * (|kernelSpike icosaFrameAtom pivot slotOne|
              * |kernelSpike icosaFrameAtom pivot slotTwo|))
      = (7 - 3 * Real.sqrt 5) / 30 := by
  have hdiag := icosaFrameAtom_deflatedDiag_mul_headroom 1 (by norm_num) hone
  have hbound := icosaFrameAtom_deflatedModulus_bound_acute 1 (by norm_num) hone htwo hpair hcycle
  linear_combination 3 * hdiag - 3 * hbound

/-- The obtuse threshold of the frame and the blocked onset, in one line: `3 - 12 o` is below
`779/1000`, so every blocked mass is above the obtuse threshold. -/
theorem icosa_obtuse_threshold_lt_split : 3 - 12 * icosaOverlap < 779 / 1000 := by
  obtain ⟨hlow, _⟩ := icosaOverlap_fences
  linarith

end Gtz
