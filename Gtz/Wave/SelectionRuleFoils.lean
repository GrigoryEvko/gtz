/-
# Two kernel foils for selection rules at the uniform weight

A KERNEL FOIL is an exact rational datum whose refutation the kernel checks.  This campaign
has learned twice that a selection rule with zero failures over hundreds of millions of
random charts can still be false at one exact frame, so only a kernel foil closes a shape.
This module lands the two foils that Program I proved and never landed.

**The setting.**  A uniform-weight `(6,3)` datum is a rank-three orthogonal projector `P` on
`R^6`, with every weight `1/6`.  A triple `C` DOMINATES when `P[C] - I/6` is positive
semidefinite, and the SPLIT of `C` CARRIES when `C` dominates or its complement does.  The
mirror `spec P[Cᶜ] = 1 - spec P[C]` makes the second half read `5I/6 - P[C] ⪰ 0`, so
`Gtz.BlockCarriesSplit` states both halves on the block of `C` alone.

**Foil one, `Gtz.not_signBlindSplitSixThree`.**  Every one of the seven principal minors of a
symmetric `3x3` block is a function of the diagonal, of the three squared cross entries, and
of the triangle product `P_ab P_bc P_ca`.  So a SIGN-BLIND argument, one that reads the
moduli and not the sign, cannot separate a block from the block with one cross entry
negated.  Those two blocks are the two real blocks of one set of moduli.  The foil is a
chart at which NO triple carries its split at both signs.  Its chart has denominator `130`.

**Foil two, `Gtz.not_maxMinWeakSelection_u6EdgeWeight`.**  Fix an edge weight on pairs.  Put
`m` for the largest, over the twenty triples, of the least edge of the triple.  A triple is
HEAVY when every edge is at least `m` and LIGHT when every edge is at most `m`.  The WEAK
statement asks some heavy or some light triple to carry its split.  It implies
`Gtz.GtzOriginal 6 3`.  The foil kills it for the U6 edge weight
`w a b = P_ab^2 / (P_aa P_bb)`, the squared cosine of the pair, in the orientation the U6
mechanism itself picks.  The chart has denominator `104471` and it carries four dominating
triples, so the rule is not vacuous there: it points at the wrong triples.

**Provenance.**  Agent `waJ4` of Program I produced a denominator-ten chart with the first
property and agent `waK2` produced the integer frame
`(2,2,3), (3,-1,2), (0,-3,3), (2,-6,-2), (-5,-2,2), (-1,0,4)` with the second.  Both
reproduce exactly in `Rational{BigInt}`, and the second chart is the one landed here.  The
first is replaced by a chart of denominator `130` from an exact search of small integer
frames, which is `1.4e8` times smaller and carries the same property.

**What is NOT here.**  The tree already refutes selection by the marginal order and by the
ratio order, at `Gtz.not_atomMarginalOrderSelectionClosed` and
`Gtz.not_atomRatioOrderSelectionClosed`, and it refutes a constant and a label-free choice of
subset in `Gtz/Ties/SelectionObstruction.lean`.  No pair-weight rule was refuted before this
module, and no sign-blind statement was closed by a witness.
-/
import Gtz.Reduction.CompactnessReduction

namespace Gtz

open Matrix

/-! ## The shared vocabulary -/

/-- **A PROBE OF NEGATIVE VALUE REFUTES POSITIVE SEMIDEFINITENESS.** -/
theorem not_posSemidef_of_probe {M : Matrix (Fin 3) (Fin 3) ℝ} (v : Fin 3 → ℝ)
    (hneg : v ⬝ᵥ (M *ᵥ v) < 0) : ¬ M.PosSemidef := by
  intro hpsd
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  simp only [star_trivial] at h
  exact absurd h (not_le.mpr hneg)

/-- The `3 x 3` block of a chart at a triple of slots. -/
def chartTripleBlock (chart : Matrix (Fin 6) (Fin 6) ℝ) (a b c : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![chart a a, chart a b, chart a c;
     chart a b, chart b b, chart b c;
     chart a c, chart b c, chart c c]

/-- The same block with the sign of the FIRST cross entry reversed.  It has the same
diagonal and the same squared cross entries, and the opposite triangle product. -/
def tripleBlockFlip (chart : Matrix (Fin 6) (Fin 6) ℝ) (a b c : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![chart a a, -chart a b, chart a c;
     -chart a b, chart b b, chart b c;
     chart a c, chart b c, chart c c]

/-- **THE BLOCK CARRIES ITS SPLIT.**  The triple dominates, or its complement does. -/
def BlockCarriesSplit (block : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (block - (1 / 6 : ℝ) • 1).PosSemidef ∨ ((5 / 6 : ℝ) • 1 - block).PosSemidef

/-! ## Foil one -- no sign-blind split statement holds -/

/-- **THE SIGN-BLIND FOIL CHART.**  The orthogonal projector onto the column space of the
integer frame `(0,2,-2), (3,0,-3), (1,0,1), (-1,1,3), (-3,3,3), (0,2,1)`.  Its shares are
`8/13`, `81/130`, `49/130`, `49/130`, `81/130` and `5/13`, all inside `(1/6, 5/6)`, and six
of its twenty triples dominate. -/
noncomputable def signBlindFoilChart : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![80/130, 30/130, -30/130, -30/130, 30/130, 20/130],
              ![30/130, 81/130, 27/130, -12/130, -36/130, 30/130],
              ![-30/130, 27/130, 49/130, 36/130, -12/130, 30/130],
              ![-30/130, -12/130, 36/130, 49/130, 27/130, 30/130],
              ![30/130, -36/130, -12/130, 27/130, 81/130, 30/130],
              ![20/130, 30/130, 30/130, 30/130, 30/130, 50/130]]

/-- The sign-blind foil chart is symmetric. -/
theorem signBlindFoilChart_transpose : signBlindFoilChartᵀ = signBlindFoilChart := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The sign-blind foil chart is idempotent, so it is an orthogonal projector. -/
theorem signBlindFoilChart_idempotent :
    signBlindFoilChart * signBlindFoilChart = signBlindFoilChart := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signBlindFoilChart, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num

/-- The sign-blind foil chart has trace three, so its rank is three. -/
theorem signBlindFoilChart_trace : Matrix.trace signBlindFoilChart = 3 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_six, signBlindFoilChart]
  norm_num

/-- **SIGN-BLIND SPLIT SELECTION AT `(6,3)`.**  Every uniform-weight datum has a triple whose
split is carried at BOTH signs of its triangle product.  A sign-blind squeeze would deliver a
statement of this shape. -/
def SignBlindSplitSixThree : Prop :=
  ∀ chart : Matrix (Fin 6) (Fin 6) ℝ, chartᵀ = chart → chart * chart = chart →
    Matrix.trace chart = 3 →
      ∃ a b c : Fin 6, a < b ∧ b < c ∧
        BlockCarriesSplit (chartTripleBlock chart a b c) ∧
        BlockCarriesSplit (tripleBlockFlip chart a b c)
/-- At the triple `0 1 2` of the sign-blind foil, the block itself fails to carry the split. -/
theorem signBlindFoil_triple_012 :
    ¬ BlockCarriesSplit (chartTripleBlock signBlindFoilChart 0 1 2) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 1, -1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -1, 0] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `0 1 3` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_013 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 0 1 3) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, -1, -2] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 1, 0] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `0 1 4` of the sign-blind foil, the block itself fails to carry the split. -/
theorem signBlindFoil_triple_014 :
    ¬ BlockCarriesSplit (chartTripleBlock signBlindFoilChart 0 1 4) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 1, 1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -1, 0] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `0 1 5` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_015 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 0 1 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, -1, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 1, 0] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `0 2 3` of the sign-blind foil, the block itself fails to carry the split. -/
theorem signBlindFoil_triple_023 :
    ¬ BlockCarriesSplit (chartTripleBlock signBlindFoilChart 0 2 3) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![0, -1, 1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 1, 1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `0 2 4` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_024 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 0 2 4) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 2, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 0, -1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `0 2 5` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_025 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 0 2 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![0, -1, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -1, -1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `0 3 4` of the sign-blind foil, the block itself fails to carry the split. -/
theorem signBlindFoil_triple_034 :
    ¬ BlockCarriesSplit (chartTripleBlock signBlindFoilChart 0 3 4) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, -1, 1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 0, -1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `0 3 5` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_035 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 0 3 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![0, -1, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -1, -1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `0 4 5` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_045 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 0 4 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, -1, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 1, 0] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `1 2 3` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_123 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 1 2 3) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![0, -1, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 1, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `1 2 4` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_124 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 1 2 4) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, -1, -1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 0, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `1 2 5` of the sign-blind foil, the block itself fails to carry the split. -/
theorem signBlindFoil_triple_125 :
    ¬ BlockCarriesSplit (chartTripleBlock signBlindFoilChart 1 2 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![0, -1, 1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -1, -1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `1 3 4` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_134 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 1 3 4) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 1, -1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 0, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `1 3 5` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_135 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 1 3 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![0, -1, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-2, -1, -1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `1 4 5` of the sign-blind foil, the block itself fails to carry the split. -/
theorem signBlindFoil_triple_145 :
    ¬ BlockCarriesSplit (chartTripleBlock signBlindFoilChart 1 4 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, -1, 1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 1, 0] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `2 3 4` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_234 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 2 3 4) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, -1, 0] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 1, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `2 3 5` of the sign-blind foil, the block itself fails to carry the split. -/
theorem signBlindFoil_triple_235 :
    ¬ BlockCarriesSplit (chartTripleBlock signBlindFoilChart 2 3 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 0, 1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -1, -1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `2 4 5` of the sign-blind foil, the flipped block fails to carry the split. -/
theorem signBlindFoil_triple_245 :
    ¬ BlockCarriesSplit (tripleBlockFlip signBlindFoilChart 2 4 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 0, 1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -2, -1] ?_ h
    simp [tripleBlockFlip, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- At the triple `3 4 5` of the sign-blind foil, the block itself fails to carry the split. -/
theorem signBlindFoil_triple_345 :
    ¬ BlockCarriesSplit (chartTripleBlock signBlindFoilChart 3 4 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 0, 1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -1, -1] ?_ h
    simp [chartTripleBlock, signBlindFoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

set_option maxHeartbeats 2000000 in
/-- **NO SIGN-BLIND SPLIT STATEMENT HOLDS AT `(6,3)`.**  At the foil chart every one of the
twenty triples fails to carry its split at one of the two signs, so the moduli alone never
decide a split.  The chart is an interior point: six of its triples do dominate. -/
theorem not_signBlindSplitSixThree : ¬ SignBlindSplitSixThree := by
  intro hsplit
  obtain ⟨a, b, c, hab, hbc, htrue, hflip⟩ :=
    hsplit signBlindFoilChart signBlindFoilChart_transpose signBlindFoilChart_idempotent
      signBlindFoilChart_trace
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
      | exact absurd hab (by decide)
      | exact absurd hbc (by decide)
      | exact signBlindFoil_triple_012 htrue
      | exact signBlindFoil_triple_013 hflip
      | exact signBlindFoil_triple_014 htrue
      | exact signBlindFoil_triple_015 hflip
      | exact signBlindFoil_triple_023 htrue
      | exact signBlindFoil_triple_024 hflip
      | exact signBlindFoil_triple_025 hflip
      | exact signBlindFoil_triple_034 htrue
      | exact signBlindFoil_triple_035 hflip
      | exact signBlindFoil_triple_045 hflip
      | exact signBlindFoil_triple_123 hflip
      | exact signBlindFoil_triple_124 hflip
      | exact signBlindFoil_triple_125 htrue
      | exact signBlindFoil_triple_134 hflip
      | exact signBlindFoil_triple_135 hflip
      | exact signBlindFoil_triple_145 htrue
      | exact signBlindFoil_triple_234 hflip
      | exact signBlindFoil_triple_235 htrue
      | exact signBlindFoil_triple_245 hflip
      | exact signBlindFoil_triple_345 htrue

/-! ## Foil two -- the U6 edge weight does not select -/

/-- **THE U6 FOIL CHART.**  The orthogonal projector onto the column space of the integer
frame `(2,2,3), (3,-1,2), (0,-3,3), (2,-6,-2), (-5,-2,2), (-1,0,4)`, recovered from agent
`waK2` of Program I.  Every share lies inside `(1/6, 5/6)` and four of its twenty triples
dominate. -/
noncomputable def u6FoilChart : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![41157/104471, 29054/104471, 11364/104471, -24206/104471, -22269/104471, 23467/104471],
              ![29054/104471, 37677/104471, 23496/104471, 17246/104471, -24531/104471, 14873/104471],
              ![11364/104471, 23496/104471, 40581/104471, 24264/104471, 22659/104471, 28449/104471],
              ![-24206/104471, 17246/104471, 24264/104471, 82904/104471, -4524/104471, -17188/104471],
              ![-22269/104471, -24531/104471, 22659/104471, -4524/104471, 74051/104471, 24921/104471],
              ![23467/104471, 14873/104471, 28449/104471, -17188/104471, 24921/104471, 37043/104471]]

/-- The U6 foil chart is symmetric. -/
theorem u6FoilChart_transpose : u6FoilChartᵀ = u6FoilChart := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The U6 foil chart is idempotent, so it is an orthogonal projector. -/
theorem u6FoilChart_idempotent : u6FoilChart * u6FoilChart = u6FoilChart := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u6FoilChart, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num

/-- The U6 foil chart has trace three, so its rank is three. -/
theorem u6FoilChart_trace : Matrix.trace u6FoilChart = 3 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_six, u6FoilChart]
  norm_num

/-- **THE U6 EDGE WEIGHT.**  The squared cosine of a pair, `P_ab^2 / (P_aa P_bb)`. -/
noncomputable def u6EdgeWeight (chart : Matrix (Fin 6) (Fin 6) ℝ) (a b : Fin 6) : ℝ :=
  chart a b ^ 2 / (chart a a * chart b b)

/-- A triple is HEAVY when every edge is at least the threshold. -/
def IsHeavyTriple (weight : Fin 6 → Fin 6 → ℝ) (threshold : ℝ) (a b c : Fin 6) : Prop :=
  threshold ≤ weight a b ∧ threshold ≤ weight a c ∧ threshold ≤ weight b c

/-- A triple is LIGHT when every edge is at most the threshold. -/
def IsLightTriple (weight : Fin 6 → Fin 6 → ℝ) (threshold : ℝ) (a b c : Fin 6) : Prop :=
  weight a b ≤ threshold ∧ weight a c ≤ threshold ∧ weight b c ≤ threshold

/-- **THE MAX-MIN THRESHOLD.**  Some triple has all three edges at least the threshold, and
no triple has all three edges above it.  That says the threshold is the largest, over the
twenty triples, of the least edge of the triple. -/
def IsMaxMinThreshold (weight : Fin 6 → Fin 6 → ℝ) (threshold : ℝ) : Prop :=
  (∃ a b c : Fin 6, a < b ∧ b < c ∧ IsHeavyTriple weight threshold a b c) ∧
    (∀ a b c : Fin 6, a < b → b < c →
      weight a b ≤ threshold ∨ weight a c ≤ threshold ∨ weight b c ≤ threshold)

/-- **THE WEAK MAX-MIN SELECTION STATEMENT.**  Some heavy or some light triple carries its
split.  It implies `Gtz.GtzOriginal 6 3`, because a carried split is a dominating triple. -/
def MaxMinWeakSelectionSixThree
    (edge : Matrix (Fin 6) (Fin 6) ℝ → Fin 6 → Fin 6 → ℝ) : Prop :=
  ∀ chart : Matrix (Fin 6) (Fin 6) ℝ, chartᵀ = chart → chart * chart = chart →
    Matrix.trace chart = 3 → ∀ threshold : ℝ,
      IsMaxMinThreshold (edge chart) threshold →
        ∃ a b c : Fin 6, a < b ∧ b < c ∧
          (IsHeavyTriple (edge chart) threshold a b c ∨
            IsLightTriple (edge chart) threshold a b c) ∧
          BlockCarriesSplit (chartTripleBlock chart a b c)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **THE MAX-MIN THRESHOLD OF THE U6 FOIL IS `57047809/333895959`.**  It is attained at the
triple `1 2 4`, whose least edge is the pair `2 4`. -/
theorem u6FoilChart_isMaxMinThreshold :
    IsMaxMinThreshold (u6EdgeWeight u6FoilChart) (57047809 / 333895959) := by
  constructor
  · refine ⟨1, 2, 4, by decide, by decide, ?_, ?_, ?_⟩ <;>
      (simp [u6EdgeWeight, u6FoilChart] <;> norm_num)
  · intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
        | exact absurd hab (by decide)
        | exact absurd hbc (by decide)
        | (refine Or.inl ?_; simp [u6EdgeWeight, u6FoilChart] <;> norm_num; done)
        | (refine Or.inr (Or.inl ?_); simp [u6EdgeWeight, u6FoilChart] <;> norm_num; done)
        | (refine Or.inr (Or.inr ?_); simp [u6EdgeWeight, u6FoilChart] <;> norm_num; done)
/-- The triple `1 2 4` of the U6 foil does not carry its split. -/
theorem u6Foil_triple_124 :
    ¬ BlockCarriesSplit (chartTripleBlock u6FoilChart 1 2 4) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 1, 0] ?_ h
    simp [chartTripleBlock, u6FoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 1, 3] ?_ h
    simp [chartTripleBlock, u6FoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- The triple `2 4 5` of the U6 foil does not carry its split. -/
theorem u6Foil_triple_245 :
    ¬ BlockCarriesSplit (chartTripleBlock u6FoilChart 2 4 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 0, 1] ?_ h
    simp [chartTripleBlock, u6FoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -1, -1] ?_ h
    simp [chartTripleBlock, u6FoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- The triple `0 2 4` of the U6 foil does not carry its split. -/
theorem u6Foil_triple_024 :
    ¬ BlockCarriesSplit (chartTripleBlock u6FoilChart 0 2 4) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-1, 1, -1] ?_ h
    simp [chartTripleBlock, u6FoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, 1, 2] ?_ h
    simp [chartTripleBlock, u6FoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

/-- The triple `1 3 5` of the U6 foil does not carry its split. -/
theorem u6Foil_triple_135 :
    ¬ BlockCarriesSplit (chartTripleBlock u6FoilChart 1 3 5) := by
  rintro (h | h)
  · refine not_posSemidef_of_probe ![-2, 1, 2] ?_ h
    simp [chartTripleBlock, u6FoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num
  · refine not_posSemidef_of_probe ![-1, -2, 0] ?_ h
    simp [chartTripleBlock, u6FoilChart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.one_apply]
    norm_num

set_option maxHeartbeats 4000000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **THE U6 EDGE WEIGHT DOES NOT SELECT AT `(6,3)`.**  At the foil chart the heavy class is
`{1,2,4}` and `{2,4,5}`, the light class is `{0,2,4}` and `{1,3,5}`, and not one of those four
triples carries its split, although the chart has four dominating triples. -/
theorem not_maxMinWeakSelection_u6EdgeWeight :
    ¬ MaxMinWeakSelectionSixThree u6EdgeWeight := by
  intro hweak
  obtain ⟨a, b, c, hab, hbc, hclass, hcarry⟩ :=
    hweak u6FoilChart u6FoilChart_transpose u6FoilChart_idempotent u6FoilChart_trace
      (57047809 / 333895959) u6FoilChart_isMaxMinThreshold
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
      | exact absurd hab (by decide)
      | exact absurd hbc (by decide)
      | exact u6Foil_triple_124 hcarry
      | exact u6Foil_triple_245 hcarry
      | exact u6Foil_triple_024 hcarry
      | exact u6Foil_triple_135 hcarry
      | (rcases hclass with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
           simp [u6EdgeWeight, u6FoilChart] at h1 h2 h3 <;>
           first
             | (norm_num at h1; done)
             | (norm_num at h2; done)
             | (norm_num at h3; done))

end Gtz
