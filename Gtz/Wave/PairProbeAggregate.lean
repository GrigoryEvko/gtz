/-
# The pair-probe aggregate: every probe is strictly covered, by four triples

The campaign's aggregates are all SCALAR: the third Sylvester moment
`Gtz.sum_weight_mul_tripleGapDet`, the wedge budget, the bracket budget, the pair
gap minor total.  Each fixes a pair or a triple and totals ONE number over the
design.  This module totals the whole QUADRATIC FORM.

## The identity

Fix two labels `y != z` and a probe `p`.  Let `Phi_e(p)` be the gap form of the
triple `{y, z, e}` at `p`.  Then, at EVERY rank, EVERY size, with no hypothesis
whatsoever,

  `Sum_{e not in {y,z}} t_e Phi_e(p)
      = (1 - 2 t_y - t_z) <g_y,p>^2 + (1 - t_y - 2 t_z) <g_z,p>^2 + (t_y + t_z) (p.p)`

(`Gtz.sum_offPair_weight_mul_gapForm`).  Two contractions of Parseval and nothing
else: the third atom is eliminated by Parseval at `p`, and the shared pair comes
out with the two weight coefficients.

**This is `Gtz.kOne_outside_null_mass` with the anchor removed and the probe made
arbitrary.**  Read at the null direction of an anchored pair, where
`<g_y,w>^2 + <g_z,w>^2 = 1`, the right side collapses to `1 - t_y <g_y,w>^2 -
t_z <g_z,w>^2`, which is exactly that landed ledger.

## The three consequences

* **`Gtz.exists_tripleGapForm_ge`** — THE PROBE FLOOR.  The largest of the
  `m - 2` numbers is at least their weighted average, so some third label `e`
  makes `Phi_e(p)` at least the right side over `1 - t_y - t_z`.
* **`Gtz.exists_tripleGapForm_pos`** — THE COVERING.  When `2 t_y + t_z <= 1` and
  `t_y + 2 t_z <= 1` the right side is at least `(t_y + t_z)(p.p)`, so at every
  NONZERO probe some triple through `{y,z}` is STRICTLY positive.  Only FOUR of
  the twenty triples of a `(6,3)` design are used, and the margin
  `(t_y + t_z) / (1 - t_y - t_z)` is explicit.
* **`Gtz.exists_pair_lightSum`** — the weight condition is free at size four or
  more: of any four labels, one of the two disjoint pairs has weight total at most
  one half, because the four weights total at most one.

So `Gtz.sixThree_fourCones_cover` holds: at `(6,3)` the four open cones on which
the triples through a fixed light pair are strictly positive already cover every
nonzero probe.  `Gtz.GtzWeighted 6 3` asks that ONE cone be everything; this says
that FOUR of them exhaust the sphere, with a uniform margin.

The gap between the two is real and not a proof artifact.  With `B` symmetric and
`g_1, g_2` vectors, `max_i (B + g_i g_i^T)` can be strictly positive at every
nonzero probe while neither `B + g_i g_i^T` is positive semidefinite — take
`B = -1` and `g_1, g_2` twice the two coordinate axes at rank two.  So the
covering is strictly weaker than the selection, and any lane that reads this
module must supply the selection separately.

## The anchored specialisation

An ANCHORED pair is one whose unweighted sum has eigenvalue exactly one:
`(g_y g_y^T + g_z g_z^T) w = w` at a unit `w`.  Equivalently its pair gap minor
vanishes, which is the `K1` condition of `Gtz/Wave/KOneAnchor.lean`.  Two new laws
follow, both at every rank.

* **`Gtz.pairAnchor_gapForm_shadow`** — THE SHADOW COLLAPSE.  For a third atom
  BLIND to the anchor, the triple gap form does not read the anchor component of
  the probe at all:

      `Phi(p) = Phi(p - <p,w> w)` .

  So domination of such a triple is a question about the `k - 1` dimensional space
  `w^perp` and nothing else.  The two ingredients are exactly the landed
  `Gtz.pairAnchor_resolve` and `Gtz.pairAnchor_readings_sq_sum`.
* **`Gtz.dominates_of_planeCover`** — THE PRODUCER.  If the three readings cover
  the norm at every probe orthogonal to the anchor, the triple DOMINATES.  This is
  a producer, not a refusal: the campaign's `K1` arm had only refusals.
* **`Gtz.exists_anchorReading_one_le`** — THE ANCHOR READING FLOOR.  At every
  anchored pair of every weighted design, some atom OUTSIDE the pair reads the
  anchor with `<g_e,w>^2 >= 1`.  The aggregate at `p = w` gives
  `Sum_{e} t_e <g_e,w>^2 = 1 - t_y <g_y,w>^2 - t_z <g_z,w>^2 >= 1 - t_y - t_z
  = Sum_e t_e`, and a weighted average at least one has a member at least one.

The floor is sharp in shape: the erased atom of a `K1` dominator reads the anchor
at ZERO, so the atom the floor produces is always OUTSIDE the dominator.  That
recovers `Gtz.kOne_exists_strict_refusal` and makes it quantitative.

[MEASURED before proving, `scratchpad/k1complex/aggregate.jl`, double precision.
The aggregate identity was checked at 200000 random weighted designs of ranks two
to four and sizes four to eight, at random pairs and random probes: worst relative
error `4.9e-11`.  The anchored kernel law and the shadow collapse were checked at
200000 exact anchored pairs built as `S = w w^T + A v v^T`: worst residuals
`6.4e-15` and `8.5e-14`, against a control of `9.9e-14` on the landed determinant
update.  The plane aggregate of a `(6,3)` chart with an anchored pair stayed above
`+4.9e-2` over 20000 samples.]
-/
import Gtz.Wave.KOneAnchor
import Gtz.Wave.WeightedMomentDomination
import Gtz.Wave.CorankOneRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the gap form of a triple, and the aggregate over the third label -/

/-- The gap form of a subset at a probe: the total of the squared readings, less
the squared norm of the probe. -/
theorem gapForm_eq_readings_sub_normSq (D : WeightedDesign m k) (selected : Finset (Fin m))
    (probe : Fin k → ℝ) :
    probe ⬝ᵥ ((subsetSum D selected - 1) *ᵥ probe)
      = (∑ c ∈ selected, (D.atom c ⬝ᵥ probe) ^ 2) - probe ⬝ᵥ probe := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    dotProduct_subsetSum_finset_mulVec]

/-- The gap form of a TRIPLE, spelled out. -/
theorem gapForm_triple_eq (D : WeightedDesign m k) {first second third : Fin m}
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third) (probe : Fin k → ℝ) :
    probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe)
      = (D.atom first ⬝ᵥ probe) ^ 2 + (D.atom second ⬝ᵥ probe) ^ 2
        + (D.atom third ⬝ᵥ probe) ^ 2 - probe ⬝ᵥ probe := by
  classical
  rw [gapForm_eq_readings_sub_normSq, Finset.sum_insert (by simp [hfs, hft]),
    Finset.sum_insert (by simp [hst]), Finset.sum_singleton]
  ring

/-- The weights outside a pair total the complementary mass. -/
theorem sum_weight_pairCompl (D : WeightedDesign m k) {first second : Fin m}
    (hdistinct : first ≠ second) :
    ∑ label ∈ ({first, second} : Finset (Fin m))ᶜ, D.weight label
      = 1 - D.weight first - D.weight second := by
  classical
  have hsplit := Finset.sum_add_sum_compl ({first, second} : Finset (Fin m)) D.weight
  rw [Finset.sum_pair hdistinct, D.weight_sum_one] at hsplit
  linarith

/-- The squared readings outside a pair total the complementary Parseval mass. -/
theorem sum_weight_mul_sq_reading_pairCompl (D : WeightedDesign m k) {first second : Fin m}
    (hdistinct : first ≠ second) (probe : Fin k → ℝ) :
    ∑ label ∈ ({first, second} : Finset (Fin m))ᶜ,
        D.weight label * (D.atom label ⬝ᵥ probe) ^ 2
      = probe ⬝ᵥ probe - D.weight first * (D.atom first ⬝ᵥ probe) ^ 2
        - D.weight second * (D.atom second ⬝ᵥ probe) ^ 2 := by
  classical
  have hsplit := Finset.sum_add_sum_compl ({first, second} : Finset (Fin m))
    fun label => D.weight label * (D.atom label ⬝ᵥ probe) ^ 2
  rw [Finset.sum_pair hdistinct, sum_weight_mul_sq_reading_eq_normSq D probe] at hsplit
  linarith

/-- **THE PAIR-PROBE AGGREGATE.**  Fix two labels and a probe.  The weighted total,
over every third label, of the gap form of the resulting triple is a closed-form
expression in the two readings of the pair and the squared norm of the probe.

Hypothesis-free: every rank, every size, every pair, every probe.  Two contractions
of Parseval and nothing else.

This is `Gtz.kOne_outside_null_mass` with the anchor removed and the probe made
arbitrary. -/
theorem sum_offPair_weight_mul_gapForm (D : WeightedDesign m k) {first second : Fin m}
    (hdistinct : first ≠ second) (probe : Fin k → ℝ) :
    ∑ third ∈ ({first, second} : Finset (Fin m))ᶜ,
        D.weight third * (probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe))
      = (1 - 2 * D.weight first - D.weight second) * (D.atom first ⬝ᵥ probe) ^ 2
        + (1 - D.weight first - 2 * D.weight second) * (D.atom second ⬝ᵥ probe) ^ 2
        + (D.weight first + D.weight second) * (probe ⬝ᵥ probe) := by
  classical
  set readFirst := (D.atom first ⬝ᵥ probe) ^ 2 with hreadFirst
  set readSecond := (D.atom second ⬝ᵥ probe) ^ 2 with hreadSecond
  have hterm : ∀ third ∈ ({first, second} : Finset (Fin m))ᶜ,
      D.weight third * (probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe))
        = D.weight third * (readFirst + readSecond - probe ⬝ᵥ probe)
          + D.weight third * (D.atom third ⬝ᵥ probe) ^ 2 := by
    intro third hthird
    have hmem := Finset.mem_compl.mp hthird
    have hft : first ≠ third := by
      intro heq; exact hmem (by rw [← heq]; simp)
    have hst : second ≠ third := by
      intro heq; exact hmem (by rw [← heq]; simp)
    rw [gapForm_triple_eq D hdistinct hft hst probe, hreadFirst, hreadSecond]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_weight_pairCompl D hdistinct,
    sum_weight_mul_sq_reading_pairCompl D hdistinct probe]
  ring

/-! ## Part 2 — the probe floor and the covering -/

/-- The complement of a pair is nonempty at size three or more. -/
theorem pairCompl_nonempty (hsize : 3 ≤ m) (first second : Fin m) :
    (({first, second} : Finset (Fin m))ᶜ).Nonempty := by
  classical
  rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
  have hcard : ({first, second} : Finset (Fin m)).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by simp)
  omega

/-- **THE PROBE FLOOR.**  Some third label makes the triple gap form at least the
weighted average, which the aggregate computes in closed form. -/
theorem exists_tripleGapForm_ge (D : WeightedDesign m k) (hsize : 3 ≤ m)
    {first second : Fin m} (hdistinct : first ≠ second) (probe : Fin k → ℝ) :
    ∃ third : Fin m, first ≠ third ∧ second ≠ third ∧
      (1 - 2 * D.weight first - D.weight second) * (D.atom first ⬝ᵥ probe) ^ 2
          + (1 - D.weight first - 2 * D.weight second) * (D.atom second ⬝ᵥ probe) ^ 2
          + (D.weight first + D.weight second) * (probe ⬝ᵥ probe)
        ≤ (1 - D.weight first - D.weight second)
          * (probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe)) := by
  classical
  by_contra hnone
  push_neg at hnone
  set target := (1 - 2 * D.weight first - D.weight second) * (D.atom first ⬝ᵥ probe) ^ 2
      + (1 - D.weight first - 2 * D.weight second) * (D.atom second ⬝ᵥ probe) ^ 2
      + (D.weight first + D.weight second) * (probe ⬝ᵥ probe) with htarget
  set mass := 1 - D.weight first - D.weight second with hmass
  have hmassPos : 0 < mass := by
    rw [hmass, ← sum_weight_pairCompl D hdistinct]
    exact Finset.sum_pos (fun label _ => D.weight_pos label) (pairCompl_nonempty hsize _ _)
  have hstrict : ∀ third ∈ ({first, second} : Finset (Fin m))ᶜ,
      D.weight third * (probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe))
        < D.weight third * (target / mass) := by
    intro third hthird
    have hmem := Finset.mem_compl.mp hthird
    have hft : first ≠ third := by
      intro heq; exact hmem (by rw [← heq]; simp)
    have hst : second ≠ third := by
      intro heq; exact hmem (by rw [← heq]; simp)
    refine mul_lt_mul_of_pos_left ?_ (D.weight_pos third)
    rw [lt_div_iff₀ hmassPos, mul_comm]
    exact hnone third hft hst
  have hsum := Finset.sum_lt_sum_of_nonempty (pairCompl_nonempty hsize first second) hstrict
  rw [sum_offPair_weight_mul_gapForm D hdistinct probe, ← Finset.sum_mul,
    sum_weight_pairCompl D hdistinct, ← hmass, ← htarget] at hsum
  have hcancel : mass * (target / mass) = target := by
    field_simp
  rw [hcancel] at hsum
  exact lt_irrefl target hsum

/-- **THE COVERING, WITH A MARGIN.**  Under the two weight conditions the aggregate
is at least `(t_y + t_z)(p.p)`, so at every nonzero probe some triple through the
pair is STRICTLY positive, with the explicit margin
`(t_y + t_z) / (1 - t_y - t_z)`. -/
theorem exists_tripleGapForm_pos (D : WeightedDesign m k) (hsize : 3 ≤ m)
    {first second : Fin m} (hdistinct : first ≠ second)
    (hleft : 2 * D.weight first + D.weight second ≤ 1)
    (hright : D.weight first + 2 * D.weight second ≤ 1)
    {probe : Fin k → ℝ} (hprobe : probe ≠ 0) :
    ∃ third : Fin m, first ≠ third ∧ second ≠ third ∧
      (D.weight first + D.weight second) * (probe ⬝ᵥ probe)
        ≤ (1 - D.weight first - D.weight second)
          * (probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe)) := by
  obtain ⟨third, hft, hst, hfloor⟩ := exists_tripleGapForm_ge D hsize hdistinct probe
  refine ⟨third, hft, hst, le_trans ?_ hfloor⟩
  have hfirstSq : (0 : ℝ) ≤ (D.atom first ⬝ᵥ probe) ^ 2 := sq_nonneg _
  have hsecondSq : (0 : ℝ) ≤ (D.atom second ⬝ᵥ probe) ^ 2 := sq_nonneg _
  nlinarith [hfirstSq, hsecondSq, hleft, hright]

/-- **THE STRICT FORM.**  A nonzero probe has a strictly positive triple gap form
through the pair. -/
theorem exists_tripleGapForm_zero_lt (D : WeightedDesign m k) (hsize : 3 ≤ m)
    {first second : Fin m} (hdistinct : first ≠ second)
    (hleft : 2 * D.weight first + D.weight second ≤ 1)
    (hright : D.weight first + 2 * D.weight second ≤ 1)
    {probe : Fin k → ℝ} (hprobe : probe ≠ 0) :
    ∃ third : Fin m, first ≠ third ∧ second ≠ third ∧
      0 < probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe) := by
  obtain ⟨third, hft, hst, hmargin⟩ :=
    exists_tripleGapForm_pos D hsize hdistinct hleft hright hprobe
  refine ⟨third, hft, hst, ?_⟩
  have hnormPos : 0 < probe ⬝ᵥ probe := dotProduct_self_pos hprobe
  have hweight : 0 < D.weight first + D.weight second := by
    linarith [D.weight_pos first, D.weight_pos second]
  have hmassPos : 0 < 1 - D.weight first - D.weight second := by
    rw [← sum_weight_pairCompl D hdistinct]
    classical
    exact Finset.sum_pos (fun label _ => D.weight_pos label) (pairCompl_nonempty hsize _ _)
  nlinarith [hmargin, mul_pos hweight hnormPos, hmassPos]

/-! ## Part 3 — the weight condition is free at size four -/

/-- Four distinct weights of a design total at most one. -/
theorem sum_four_weight_le_one (D : WeightedDesign m k) {a b c d : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    D.weight a + D.weight b + D.weight c + D.weight d ≤ 1 := by
  classical
  have hsub : ({a, b, c, d} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun label _ _ => (D.weight_pos label).le)
  rw [D.weight_sum_one, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton] at hle
  linarith

/-- **THE LIGHT PAIR EXISTS.**  At size four or more some pair of labels satisfies
both weight conditions of the covering.  Of the two disjoint pairs inside any four
labels, one has weight total at most one half, because the four weights total at
most one. -/
theorem exists_pair_lightSum (D : WeightedDesign m k) (hsize : 4 ≤ m) :
    ∃ first second : Fin m, first ≠ second
      ∧ 2 * D.weight first + D.weight second ≤ 1
      ∧ D.weight first + 2 * D.weight second ≤ 1 := by
  have h0 : (0 : ℕ) < m := by omega
  set a : Fin m := ⟨0, by omega⟩ with ha
  set b : Fin m := ⟨1, by omega⟩ with hb
  set c : Fin m := ⟨2, by omega⟩ with hc
  set d : Fin m := ⟨3, by omega⟩ with hd
  have hab : a ≠ b := by simp [ha, hb, Fin.ext_iff]
  have hac : a ≠ c := by simp [ha, hc, Fin.ext_iff]
  have had : a ≠ d := by simp [ha, hd, Fin.ext_iff]
  have hbc : b ≠ c := by simp [hb, hc, Fin.ext_iff]
  have hbd : b ≠ d := by simp [hb, hd, Fin.ext_iff]
  have hcd : c ≠ d := by simp [hc, hd, Fin.ext_iff]
  have htotal := sum_four_weight_le_one D hab hac had hbc hbd hcd
  by_cases hsplit : D.weight a + D.weight b ≤ 1 / 2
  · exact ⟨a, b, hab, by linarith [(D.weight_pos a).le, (D.weight_pos b).le],
      by linarith [(D.weight_pos a).le, (D.weight_pos b).le]⟩
  · push_neg at hsplit
    have hcdSum : D.weight c + D.weight d ≤ 1 / 2 := by linarith
    exact ⟨c, d, hcd, by linarith [(D.weight_pos c).le, (D.weight_pos d).le],
      by linarith [(D.weight_pos c).le, (D.weight_pos d).le]⟩

/-- **EVERY PROBE IS STRICTLY COVERED.**  Hypothesis-free at every rank and every
size four or more: for every nonzero probe there is a triple whose gap form is
strictly positive at it, and the pair may be fixed in advance. -/
theorem exists_triple_gapForm_pos (D : WeightedDesign m k) (hsize : 4 ≤ m)
    {probe : Fin k → ℝ} (hprobe : probe ≠ 0) :
    ∃ first second third : Fin m, first ≠ second ∧ first ≠ third ∧ second ≠ third ∧
      0 < probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe) := by
  obtain ⟨first, second, hdistinct, hleft, hright⟩ := exists_pair_lightSum D hsize
  obtain ⟨third, hft, hst, hpos⟩ :=
    exists_tripleGapForm_zero_lt D (by omega) hdistinct hleft hright hprobe
  exact ⟨first, second, third, hdistinct, hft, hst, hpos⟩

/-- **THE FOUR CONES COVER AT `(6,3)`.**  The four triples through a fixed light
pair have strictly positive gap form somewhere at every nonzero probe.

`Gtz.GtzWeighted 6 3` asks that ONE of the twenty cones be everything.  This says
FOUR of them exhaust the sphere, with the uniform margin
`(t_y + t_z) / (1 - t_y - t_z)`.  The two are genuinely different: with `B`
symmetric and `g_1, g_2` vectors, `max_i (B + g_i g_i^T)` can be positive at every
nonzero probe while neither summand is positive semidefinite. -/
theorem sixThree_fourCones_cover (D : WeightedDesign 6 3) :
    ∃ first second : Fin 6, first ≠ second ∧
      ∀ probe : Fin 3 → ℝ, probe ≠ 0 →
        ∃ third : Fin 6, first ≠ third ∧ second ≠ third ∧
          0 < probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe) := by
  obtain ⟨first, second, hdistinct, hleft, hright⟩ := exists_pair_lightSum D (by norm_num)
  exact ⟨first, second, hdistinct, fun probe hprobe =>
    exists_tripleGapForm_zero_lt D (by norm_num) hdistinct hleft hright hprobe⟩

/-! ## Part 4 — the anchored specialisation: the shadow collapse and a producer

An ANCHORED pair has a unit vector the unweighted pair sum fixes.  The two scalar
consequences the collapse consumes are landed at rank three as
`Gtz.pairAnchor_resolve` and `Gtz.pairAnchor_readings_sq_sum`; they are taken as
hypotheses here so that the collapse holds at every rank. -/

/-- The anchor component of a probe is removed by the standard projection. -/
theorem dotProduct_shadowProbe {anchor probe : Fin k → ℝ} (hunit : anchor ⬝ᵥ anchor = 1) :
    (probe - (probe ⬝ᵥ anchor) • anchor) ⬝ᵥ anchor = 0 := by
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hunit, mul_one, sub_self]

/-- **THE SHADOW COLLAPSE.**  At an anchored pair, and at a third atom BLIND to the
anchor, the gap form of the triple does not read the anchor component of the probe.
So domination of such a triple is a question about `w^perp` alone.

The two hypotheses are the resolve identity and the reading normalisation, which
`Gtz.pairAnchor_resolve` and `Gtz.pairAnchor_readings_sq_sum` supply at rank
three. -/
theorem pairAnchor_gapForm_shadow (D : WeightedDesign m k) {first second third : Fin m}
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third)
    {anchor : Fin k → ℝ} (hunit : anchor ⬝ᵥ anchor = 1)
    (hresolve : (D.atom first ⬝ᵥ anchor) • D.atom first
      + (D.atom second ⬝ᵥ anchor) • D.atom second = anchor)
    (hreadings : (D.atom first ⬝ᵥ anchor) ^ 2 + (D.atom second ⬝ᵥ anchor) ^ 2 = 1)
    (hblind : D.atom third ⬝ᵥ anchor = 0) (probe : Fin k → ℝ) :
    probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe)
      = (probe - (probe ⬝ᵥ anchor) • anchor)
        ⬝ᵥ ((subsetSum D {first, second, third} - 1)
          *ᵥ (probe - (probe ⬝ᵥ anchor) • anchor)) := by
  have hmix : (D.atom first ⬝ᵥ anchor) * (D.atom first ⬝ᵥ probe)
      + (D.atom second ⬝ᵥ anchor) * (D.atom second ⬝ᵥ probe) = probe ⬝ᵥ anchor := by
    have hstep := congrArg (fun vec => vec ⬝ᵥ probe) hresolve
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hstep
    rw [dotProduct_comm probe anchor]
    linarith [hstep]
  have hreadFirst : D.atom first ⬝ᵥ (probe - (probe ⬝ᵥ anchor) • anchor)
      = (D.atom first ⬝ᵥ probe) - (probe ⬝ᵥ anchor) * (D.atom first ⬝ᵥ anchor) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hreadSecond : D.atom second ⬝ᵥ (probe - (probe ⬝ᵥ anchor) • anchor)
      = (D.atom second ⬝ᵥ probe) - (probe ⬝ᵥ anchor) * (D.atom second ⬝ᵥ anchor) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hreadThird : D.atom third ⬝ᵥ (probe - (probe ⬝ᵥ anchor) • anchor)
      = D.atom third ⬝ᵥ probe := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hblind, mul_zero, sub_zero]
  have hnorm : (probe - (probe ⬝ᵥ anchor) • anchor) ⬝ᵥ (probe - (probe ⬝ᵥ anchor) • anchor)
      = probe ⬝ᵥ probe - (probe ⬝ᵥ anchor) ^ 2 := by
    have hsym : anchor ⬝ᵥ probe = probe ⬝ᵥ anchor := dotProduct_comm _ _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hunit, hsym]
    ring
  rw [gapForm_triple_eq D hfs hft hst probe, gapForm_triple_eq D hfs hft hst _,
    hreadFirst, hreadSecond, hreadThird, hnorm]
  linear_combination (2 * (probe ⬝ᵥ anchor)) * hmix
    - ((probe ⬝ᵥ anchor) ^ 2) * hreadings

/-- The gap of a subset is symmetric. -/
theorem gapMatrix_isHermitian (D : WeightedDesign m k) (selected : Finset (Fin m)) :
    (subsetSum D selected - 1).IsHermitian :=
  isHermitian_of_transpose_eq (by
    rw [Matrix.transpose_sub, Matrix.transpose_one, subsetSum_transpose])

/-- **THE PRODUCER.**  At an anchored pair with a blind third atom, covering the
squared norm by the three readings at every probe ORTHOGONAL to the anchor is
enough for the triple to dominate.  The anchor direction costs nothing, because the
collapse removes it.

This is a producer, not a refusal.  The `K1` arm of the campaign owned only
refusals. -/
theorem dominates_of_planeCover (D : WeightedDesign m k) {first second third : Fin m}
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third)
    {anchor : Fin k → ℝ} (hunit : anchor ⬝ᵥ anchor = 1)
    (hresolve : (D.atom first ⬝ᵥ anchor) • D.atom first
      + (D.atom second ⬝ᵥ anchor) • D.atom second = anchor)
    (hreadings : (D.atom first ⬝ᵥ anchor) ^ 2 + (D.atom second ⬝ᵥ anchor) ^ 2 = 1)
    (hblind : D.atom third ⬝ᵥ anchor = 0)
    (hcover : ∀ shadow : Fin k → ℝ, shadow ⬝ᵥ anchor = 0 →
      shadow ⬝ᵥ shadow ≤ (D.atom first ⬝ᵥ shadow) ^ 2 + (D.atom second ⬝ᵥ shadow) ^ 2
        + (D.atom third ⬝ᵥ shadow) ^ 2) :
    Dominates D {first, second, third} := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨gapMatrix_isHermitian D _, fun probe => ?_⟩
  rw [star_trivial,
    pairAnchor_gapForm_shadow D hfs hft hst hunit hresolve hreadings hblind probe,
    gapForm_triple_eq D hfs hft hst _]
  have hshadow := hcover (probe - (probe ⬝ᵥ anchor) • anchor) (dotProduct_shadowProbe hunit)
  linarith [hshadow]

/-! ## Part 5 — the anchor reading floor -/

/-- **THE ANCHOR READING FLOOR.**  At every anchored pair of every weighted design
of size three or more, some atom OUTSIDE the pair reads the anchor with squared
reading at least one.

The aggregate at the anchor gives
`Sum_{e} t_e <g_e,w>^2 = 1 - t_y <g_y,w>^2 - t_z <g_z,w>^2`, which is at least
`1 - t_y - t_z = Sum_e t_e` because the two pair readings have squares totalling
one.  A weighted average at least one has a member at least one. -/
theorem exists_anchorReading_one_le (D : WeightedDesign m k) (hsize : 3 ≤ m)
    {first second : Fin m} (hdistinct : first ≠ second)
    {anchor : Fin k → ℝ} (hunit : anchor ⬝ᵥ anchor = 1)
    (hreadings : (D.atom first ⬝ᵥ anchor) ^ 2 + (D.atom second ⬝ᵥ anchor) ^ 2 = 1) :
    ∃ third : Fin m, first ≠ third ∧ second ≠ third
      ∧ 1 ≤ (D.atom third ⬝ᵥ anchor) ^ 2 := by
  classical
  by_contra hnone
  push_neg at hnone
  have hmass := sum_weight_pairCompl D hdistinct
  have hparseval := sum_weight_mul_sq_reading_pairCompl D hdistinct anchor
  rw [hunit] at hparseval
  have hfirstSq : (D.atom first ⬝ᵥ anchor) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (D.atom second ⬝ᵥ anchor), hreadings]
  have hsecondSq : (D.atom second ⬝ᵥ anchor) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (D.atom first ⬝ᵥ anchor), hreadings]
  have hfloor : ∑ third ∈ ({first, second} : Finset (Fin m))ᶜ, D.weight third
      ≤ ∑ third ∈ ({first, second} : Finset (Fin m))ᶜ,
          D.weight third * (D.atom third ⬝ᵥ anchor) ^ 2 := by
    rw [hmass, hparseval]
    nlinarith [D.weight_pos first, D.weight_pos second, hfirstSq, hsecondSq]
  have hstrict : ∑ third ∈ ({first, second} : Finset (Fin m))ᶜ,
      D.weight third * (D.atom third ⬝ᵥ anchor) ^ 2
      < ∑ third ∈ ({first, second} : Finset (Fin m))ᶜ, D.weight third := by
    refine Finset.sum_lt_sum_of_nonempty (pairCompl_nonempty hsize first second) ?_
    intro third hthird
    have hmem := Finset.mem_compl.mp hthird
    have hft : first ≠ third := by
      intro heq; exact hmem (by rw [← heq]; simp)
    have hst : second ≠ third := by
      intro heq; exact hmem (by rw [← heq]; simp)
    have hbound := hnone third hft hst
    nlinarith [D.weight_pos third, hbound]
  linarith [hfloor, hstrict]

/-- **THE `K1` READING.**  At a `K1` dominator the erased atom reads the null
direction at zero, so the atom the floor produces lies OUTSIDE the dominator.  This
is `Gtz.kOne_exists_strict_refusal` made quantitative: the outside atom does not
merely read the anchor nonzero, its squared reading clears ONE. -/
theorem exists_anchorReading_one_le_of_pairAnchor (D : WeightedDesign m 3) (hsize : 3 ≤ m)
    {first second : Fin m} (hdistinct : first ≠ second) {anchor : Fin 3 → ℝ}
    (hunit : anchor ⬝ᵥ anchor = 1)
    (hanchor : (atomMatrix (D.atom first) + atomMatrix (D.atom second)) *ᵥ anchor = anchor) :
    ∃ third : Fin m, first ≠ third ∧ second ≠ third
      ∧ 1 ≤ (D.atom third ⬝ᵥ anchor) ^ 2 :=
  exists_anchorReading_one_le D hsize hdistinct hunit
    (pairAnchor_readings_sq_sum hanchor hunit)

end Gtz
