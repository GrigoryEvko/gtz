/-
# Subset deflation: any family that carries a definite share of Parseval owns a
# dominating `k`-subset of ITSELF

`Gtz.exists_deflatedGapBound` deletes ONE label.  Its proof never uses that the
deleted set is a singleton: what it uses is that the SURVIVORS carry a positive
definite share of Parseval, so that whitening their own block turns them into a
smaller weighted design.  This module states and proves the general form, and
then spends it where the singleton form cannot reach.

## 1. The master theorem

`Gtz.exists_subDeflatedGapBound`.  Let `survivors` be any subset of the labels
of a design, of cardinality `sub`, whose own Parseval block

  `residue := ∑_{e ∈ survivors} t_e · g_e g_eᵀ`

is POSITIVE DEFINITE, and let weighted GTZ hold at size `sub`.  Then some
`k`-subset `T` OF THE SURVIVORS satisfies

  `(∑_{e ∈ survivors} t_e) · S_T  ⪰  residue` .

The construction is `Gtz.whitenedSubDesign`: rescale the survivors by the
whitener of their own residue and renormalise their weights by their own mass.
The pullback is one congruence.

At `survivors = {d}ᶜ` this is the landed singleton bound, and the proof is the
same three steps.  What is new is that the deleted set may be ANY size.

## 2. Where the singleton form cannot reach

At `(6,3)` the singleton form deletes one label and returns a triple of the
remaining FIVE — one of ten.  The PAIR form deletes two and returns a triple of
the remaining FOUR — one of four.  That is a strictly finer selector, and it is
available because `Gtz.gtzWeighted_of_le_five` covers size four as well as five.

`Gtz.exists_pairDeflatedGapBound_sixThree`: for every pair of labels `{c,c'}` of
a `(6,3)` design whose other four atoms SPAN, there is a triple `T` avoiding
both with

  `(1 - t_c - t_{c'})·(S_T - 1)  ⪰  t_c·(1 - g_c g_cᵀ) + t_{c'}·(1 - g_{c'} g_{c'}ᵀ)` .

The spanning hypothesis is free at a primitive tie: no plane holds four atoms
(`Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie`), so the four
survivors of any pair span, and `Gtz.posDef_residue_of_spanning` turns that into
the positive definiteness the master theorem asks for.

Deleting THREE labels is available too and is EMPTY: the survivors are then a
single triple, `T` is forced to be that triple, and the bound degenerates to
`∑_{e ∈ Wᶜ} (1 - t_W - t_e)·g_e g_eᵀ ⪰ 0`, which holds at every design because
`1 - t_W = ∑_{e ∈ Wᶜ} t_e`.  Recorded here so no successor spends a round on it:
the pair is the LAST informative deletion at `(6,3)`.

## 3. The weighted cone

Read the pair bound at a probe `z`.  If `T` fails at `z` — reads it at most
`|z|²` — then

  `t_c·⟨g_c,z⟩² + t_{c'}·⟨g_{c'},z⟩²  ≥  (t_c + t_{c'})·|z|²`

(`Gtz.pairDeflatedBound_cone`).  The DELETED PAIR carries at least its own
weighted share of every direction the selector is blind to.  The singleton form
gives the same statement with one atom; with two atoms it is a genuine weighted
average, and it forces at least one of the two deleted atoms to read the
direction long.

## 4. At a corank-two corner

Delete two INSIDE atoms of a corner.  Their plane leverages are both strictly
below one (`Gtz.corner_inside_planeLeverage_lt_one`), so the weighted average of
part 3 cannot reach `|z|²` on the axis-orthogonal plane.  Hence

  **`Gtz.corner_pairSelector_covers_plane`** — the selector of any two inside
  atoms of a corner reads EVERY nonzero plane probe strictly above its own
  square,

and the selector avoids two of the three inside atoms, so it is the complement
triple or one inside atom with an outside pair.  This is the sharpest plane
statement the corner admits: the landed `Gtz.outside_plane_cover_of_rankOneGap`
covers the plane with all three outside atoms, and this covers it with a triple
that may contain only two of them.

[MEASURED, double precision, two independent harnesses.

`scratchpad/signedwedge/paircheck.c`, 57168 designs — half random `(6,3)`
designs built as `g_c = V_c / sqrt(t_c)` from a `6 x 3` matrix with orthonormal
columns, half EXACT all-heavy corank-two corners built by construction.  For
every one of the 857520 pairs, all four triples of the four survivors were
tested for the pair bound, positive semidefiniteness decided by the SEVEN
principal minors and never by an eigensolver.

* Every pair has at least one carrying triple: `857520 / 857520`, zero misses.
  `Gtz.exists_pairDeflatedGapBound_sixThree` is not vacuous.
* `Gtz.pairDeflatedBound_cone`: 130619 probes that the carrying triple reads at
  most their own square — ZERO violations, worst relative slack `0`.
* `Gtz.corner_pairSelector_covers_plane`: 95585 inside-pair selectors at exact
  corners, 286755 plane probes, ZERO non-strict readings, and the smallest
  relative surplus over the probe's own square is `1.569e-01`.

`scratchpad/corner`, the exact eleven-parameter corner chart, 204200 feasible
points and five constrained minimisers: the margin of the corner stratum is
`min F ≈ 2.5·tau²` at weight floor `tau`, so no certificate with an absolute
constant exists and any proof of corner emptiness must consume weight positivity
QUADRATICALLY.  At the near-tie limit the corner scale is squeezed into
`[2.828227, 2.829515]`, so `lam ≤ 2` and the divided form of the corner axis law
are both FALSE there — the corner lives ABOVE the axis law's threshold, not
below it.  Confirmed with zero exceptions over the same points: no dominating
plane pair contains an inside atom, and no triple with two inside atoms is ever
the least-refused one.]
-/
import Gtz.Wave.DeflationConeCensus
import Gtz.Wave.TieStratumClassification
import Gtz.Reduction.Deflation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k : ℕ}

/-! ## Part 1 — the whitened subdesign

The survivors, rescaled by the whitener of their own Parseval block and
renormalised by their own mass, are a weighted design of their own size. -/

/-- **THE WHITENED SUBDESIGN.**  A family of labels whose own Parseval block is
congruent to the identity becomes a weighted design of its own size.  The atoms
absorb the mass loss through a square root, exactly as in the singleton
`Gtz.deflatedDesign`. -/
noncomputable def whitenedSubDesign {size sub : ℕ} (D : WeightedDesign size k)
    (pick : Fin sub → Fin size) (whitener : Matrix (Fin k) (Fin k) ℝ)
    (hmass : 0 < ∑ j, D.weight (pick j))
    (hwhiten : whitenerᵀ * (∑ j, D.weight (pick j) • atomMatrix (D.atom (pick j)))
        * whitener = 1) :
    WeightedDesign sub k where
  atom i := Real.sqrt (∑ j, D.weight (pick j)) • (whitenerᵀ *ᵥ D.atom (pick i))
  weight i := D.weight (pick i) / ∑ j, D.weight (pick j)
  weight_pos i := div_pos (D.weight_pos _) hmass
  weight_sum_one := by
    rw [← Finset.sum_div, div_self hmass.ne']
  isParseval := by
    have hterm : ∀ i : Fin sub,
        (D.weight (pick i) / ∑ j, D.weight (pick j))
            • atomMatrix (Real.sqrt (∑ j, D.weight (pick j))
              • (whitenerᵀ *ᵥ D.atom (pick i)))
          = D.weight (pick i) • atomMatrix (whitenerᵀ *ᵥ D.atom (pick i)) := by
      intro i
      rw [atomMatrix_smul, Real.sq_sqrt hmass.le, smul_smul, div_mul_cancel₀ _ hmass.ne']
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    have hconj : ∑ i, D.weight (pick i) • atomMatrix (whitenerᵀ *ᵥ D.atom (pick i))
        = whitenerᵀ * (∑ i, D.weight (pick i) • atomMatrix (D.atom (pick i))) * whitener := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Matrix.mul_smul, Matrix.smul_mul, transpose_mul_atomMatrix_mul]
    rw [hconj, hwhiten]

/-- The Parseval block of a family of labels. -/
noncomputable def subsetResidue (D : WeightedDesign m k) (survivors : Finset (Fin m)) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ e ∈ survivors, D.weight e • atomMatrix (D.atom e)

theorem subsetResidue_transpose (D : WeightedDesign m k) (survivors : Finset (Fin m)) :
    (subsetResidue D survivors)ᵀ = subsetResidue D survivors := by
  rw [subsetResidue, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun e _ => by
    rw [Matrix.transpose_smul,
      transpose_eq_of_isHermitian (posSemidef_atomMatrix (D.atom e)).1]

/-- **THE RESIDUE IS DEFINITE WHEN THE FAMILY SPANS.**  A family of atoms that
no plane contains carries a positive definite share of Parseval, because the
quadratic form is a positive combination of squared readings and some reading is
nonzero at every probe. -/
theorem posDef_residue_of_spanning (D : WeightedDesign m k) (survivors : Finset (Fin m))
    (hspan : ∀ probe : Fin k → ℝ, probe ≠ 0 → ∃ e ∈ survivors, D.atom e ⬝ᵥ probe ≠ 0) :
    (subsetResidue D survivors).PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose_eq (subsetResidue_transpose D survivors), fun probe hprobe => ?_⟩
  have hterm : ∀ e : Fin m,
      probe ⬝ᵥ ((D.weight e • atomMatrix (D.atom e)) *ᵥ probe)
        = D.weight e * (D.atom e ⬝ᵥ probe) ^ 2 := by
    intro e
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, atomMatrix, vecMulVec_mulVec_eq,
      dotProduct_smul, smul_eq_mul, dotProduct_comm probe (D.atom e)]
    ring
  rw [star_trivial, subsetResidue, Matrix.sum_mulVec, dotProduct_sum,
    Finset.sum_congr rfl fun e _ => hterm e]
  obtain ⟨witness, hwitnessMem, hwitnessNe⟩ := hspan probe hprobe
  exact Finset.sum_pos' (fun e _ => mul_nonneg (D.weight_pos e).le (sq_nonneg _))
    ⟨witness, hwitnessMem, mul_pos (D.weight_pos witness)
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hwitnessNe)))⟩

/-! ## Part 2 — the master bound -/

/-- **THE SUBSET DEFLATED GAP BOUND.**  Any family of labels whose own Parseval
block is positive definite, and whose size supports weighted GTZ, contains a
`k`-subset whose unweighted sum beats that block, scaled by the family's own
mass.

At a singleton complement this is `Gtz.exists_deflatedGapBound`; the point of the
general form is that the deleted set may be larger, which shrinks the pool the
selector is drawn from. -/
theorem exists_subDeflatedGapBound {sub : ℕ} (D : WeightedDesign m k)
    (survivors : Finset (Fin m)) (hcard : survivors.card = sub)
    (hne : survivors.Nonempty) (hsmaller : GtzWeighted sub k)
    (hresidue : (subsetResidue D survivors).PosDef) :
    ∃ selected : Finset (Fin m), selected.card = k ∧ selected ⊆ survivors ∧
      (((∑ e ∈ survivors, D.weight e) • subsetSum D selected)
        - subsetResidue D survivors).PosSemidef := by
  classical
  set pick : Fin sub → Fin m := fun i => survivors.orderEmbOfFin hcard i with hpick
  have hinj : Function.Injective pick := (survivors.orderEmbOfFin hcard).injective
  have hmem : ∀ i, pick i ∈ survivors := fun i => survivors.orderEmbOfFin_mem hcard i
  have hbridgeWeight : ∑ j, D.weight (pick j) = ∑ e ∈ survivors, D.weight e := by
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ survivors hcard]
    rw [Finset.sum_image fun a _ b _ hab => hinj hab]
  have hbridgeResidue : ∑ j, D.weight (pick j) • atomMatrix (D.atom (pick j))
      = subsetResidue D survivors := by
    rw [subsetResidue]
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ survivors hcard]
    rw [Finset.sum_image fun a _ b _ hab => hinj hab]
  have hmass : 0 < ∑ j, D.weight (pick j) := by
    rw [hbridgeWeight]
    exact Finset.sum_pos (fun e _ => D.weight_pos e) hne
  obtain ⟨whitener, hwhitenerUnit, hwhitenerRes⟩ := exists_congruence_to_one hresidue
  have hwhiten : whitenerᵀ * (∑ j, D.weight (pick j) • atomMatrix (D.atom (pick j)))
      * whitener = 1 := by rw [hbridgeResidue]; exact hwhitenerRes
  obtain ⟨small, hsmallCard, hsmallDom⟩ :=
    hsmaller (whitenedSubDesign D pick whitener hmass hwhiten)
  refine ⟨small.image pick, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, hsmallCard]
  · intro label hlabel
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hlabel
    exact hi ▸ hmem i
  · -- the deflated domination, in explicit-sum form
    have hdom : ((∑ i ∈ small, atomMatrix (Real.sqrt (∑ j, D.weight (pick j))
        • (whitenerᵀ *ᵥ D.atom (pick i)))) - 1).PosSemidef := hsmallDom
    have hSdef : ∑ i ∈ small, atomMatrix (Real.sqrt (∑ j, D.weight (pick j))
          • (whitenerᵀ *ᵥ D.atom (pick i)))
        = whitenerᵀ * ((∑ e ∈ survivors, D.weight e)
            • subsetSum D (small.image pick)) * whitener := by
      rw [subsetSum, Finset.sum_image fun a _ b _ hab => hinj hab, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, ← hbridgeWeight]
      exact Finset.sum_congr rfl fun i _ => by
        rw [atomMatrix_smul, Real.sq_sqrt hmass.le, transpose_mul_atomMatrix_mul]
    have hXsym : (((∑ e ∈ survivors, D.weight e) • subsetSum D (small.image pick))
          - subsetResidue D survivors)ᵀ
        = ((∑ e ∈ survivors, D.weight e) • subsetSum D (small.image pick))
          - subsetResidue D survivors := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, subsetSum_transpose,
        subsetResidue_transpose]
    refine (posSemidef_congr_right hXsym hwhitenerUnit).mpr ?_
    have hexpand : whitenerᵀ * (((∑ e ∈ survivors, D.weight e)
          • subsetSum D (small.image pick)) - subsetResidue D survivors) * whitener
        = (∑ i ∈ small, atomMatrix (Real.sqrt (∑ j, D.weight (pick j))
            • (whitenerᵀ *ᵥ D.atom (pick i)))) - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← hbridgeResidue, hwhiten, ← hSdef]
    rw [hexpand]
    exact hdom

/-! ## Part 2 — the pair instance at `(6,3)`

Deleting a PAIR leaves four labels, and `Gtz.gtzWeighted_of_le_five` covers size
four.  The selector is then drawn from four triples instead of ten. -/

-- #DUPLICATION (2026-08-22, verified by read): the same scalar is landed as
-- `Gtz.sum_compl_pair_weight` (Gtz/Wave/CertificateFreeMomentLaws.lean:353),
-- written `1 - (t_c + t_c')`.  That module is not on this file's import path,
-- and pulling it in for one line would drag the whole moment-law tower.  The
-- name here differs so the two never clash in the umbrella.
/-- The weight of the complement of a pair. -/
theorem complPair_weightTotal (D : WeightedDesign 6 k) {c c' : Fin 6} (hne : c ≠ c') :
    ∑ e ∈ (({c, c'} : Finset (Fin 6))ᶜ), D.weight e
      = 1 - D.weight c - D.weight c' := by
  classical
  have hsplit := Finset.sum_add_sum_compl ({c, c'} : Finset (Fin 6)) D.weight
  rw [Finset.sum_pair hne, D.weight_sum_one] at hsplit
  linarith

/-- The complement of a pair carries strictly positive weight. -/
theorem complPair_weightTotal_pos (D : WeightedDesign 6 k) {c c' : Fin 6} (hne : c ≠ c') :
    0 < 1 - D.weight c - D.weight c' := by
  classical
  rw [← complPair_weightTotal D hne]
  refine Finset.sum_pos (fun e _ => D.weight_pos e) ?_
  rw [← Finset.card_pos, Finset.card_compl, Finset.card_pair hne]
  simp

/-- The Parseval block of the complement of a pair, in closed form. -/
theorem subsetResidue_compl_pair (D : WeightedDesign 6 k) {c c' : Fin 6} (hne : c ≠ c') :
    subsetResidue D (({c, c'} : Finset (Fin 6))ᶜ)
      = 1 - D.weight c • atomMatrix (D.atom c) - D.weight c' • atomMatrix (D.atom c') := by
  classical
  have hsplit := Finset.sum_add_sum_compl ({c, c'} : Finset (Fin 6))
    (fun e => D.weight e • atomMatrix (D.atom e))
  rw [Finset.sum_pair hne, D.isParseval] at hsplit
  rw [subsetResidue, ← hsplit]
  abel

/-- **THE PAIR DEFLATED GAP BOUND AT `(6,3)`.**  For every pair of labels whose
other four atoms span, some triple avoiding BOTH satisfies

  `(1 - t_c - t_{c'})·(S_T - 1) ⪰ t_c·(1 - g_c g_cᵀ) + t_{c'}·(1 - g_{c'} g_{c'}ᵀ)` .

The selector is one of only four triples, where the singleton bound leaves ten. -/
theorem exists_pairDeflatedGapBound_sixThree (D : WeightedDesign 6 3) {c c' : Fin 6}
    (hne : c ≠ c')
    (hspan : ∀ probe : Fin 3 → ℝ, probe ≠ 0 →
      ∃ e ∈ (({c, c'} : Finset (Fin 6))ᶜ), D.atom e ⬝ᵥ probe ≠ 0) :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ c ∉ selected ∧ c' ∉ selected ∧
      (((1 - D.weight c - D.weight c') • (subsetSum D selected - 1))
        - (D.weight c • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix (D.atom c))
          + D.weight c' • ((1 : Matrix (Fin 3) (Fin 3) ℝ)
            - atomMatrix (D.atom c')))).PosSemidef := by
  classical
  have hcompCard : (({c, c'} : Finset (Fin 6))ᶜ).card = 4 := by
    rw [Finset.card_compl, Finset.card_pair hne]
    simp
  have hcompNe : (({c, c'} : Finset (Fin 6))ᶜ).Nonempty := by
    rw [← Finset.card_pos, hcompCard]; norm_num
  obtain ⟨selected, hcard, hsub, hbound⟩ :=
    exists_subDeflatedGapBound D (({c, c'} : Finset (Fin 6))ᶜ) hcompCard hcompNe
      (gtzWeighted_of_le_five 4 3 (by norm_num) (by norm_num))
      (posDef_residue_of_spanning D _ hspan)
  have hnotc : c ∉ selected := fun hmem =>
    (Finset.mem_compl.mp (hsub hmem)) (Finset.mem_insert_self c {c'})
  have hnotc' : c' ∉ selected := fun hmem =>
    (Finset.mem_compl.mp (hsub hmem))
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self c'))
  refine ⟨selected, hcard, hnotc, hnotc', ?_⟩
  rw [complPair_weightTotal D hne, subsetResidue_compl_pair D hne] at hbound
  have hrewrite : ((1 - D.weight c - D.weight c') • (subsetSum D selected - 1))
        - (D.weight c • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix (D.atom c))
          + D.weight c' • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix (D.atom c')))
      = ((1 - D.weight c - D.weight c') • subsetSum D selected)
        - (1 - D.weight c • atomMatrix (D.atom c)
          - D.weight c' • atomMatrix (D.atom c')) := by
    module
  rw [hrewrite]
  exact hbound

/-- **THE SPANNING HYPOTHESIS IS FREE AT A PRIMITIVE TIE.**  No plane holds four
atoms of a primitive `(6,3)` tie, and the complement of a pair has exactly
four. -/
theorem span_compl_pair_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) {c c' : Fin 6} (hne : c ≠ c')
    (probe : Fin 3 → ℝ) (hprobe : probe ≠ 0) :
    ∃ e ∈ (({c, c'} : Finset (Fin 6))ᶜ), D.atom e ⬝ᵥ probe ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hbound := card_coplanar_le_three_of_isPrimitiveDesign_of_isTie D hprimitive htie
    (({c, c'} : Finset (Fin 6))ᶜ) hprobe hall
  rw [Finset.card_compl, Finset.card_pair hne] at hbound
  simp at hbound

/-- **THE PAIR BOUND AT A PRIMITIVE TIE, UNCONDITIONALLY.** -/
theorem exists_pairDeflatedGapBound_of_isPrimitiveDesign_of_isTie (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) {c c' : Fin 6} (hne : c ≠ c') :
    ∃ selected : Finset (Fin 6), selected.card = 3 ∧ c ∉ selected ∧ c' ∉ selected ∧
      (((1 - D.weight c - D.weight c') • (subsetSum D selected - 1))
        - (D.weight c • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix (D.atom c))
          + D.weight c' • ((1 : Matrix (Fin 3) (Fin 3) ℝ)
            - atomMatrix (D.atom c')))).PosSemidef :=
  exists_pairDeflatedGapBound_sixThree D hne
    (span_compl_pair_of_isPrimitiveDesign_of_isTie D hprimitive htie hne)

/-! ## Part 3 — the weighted cone of the deleted pair -/

/-- **THE PAIR BOUND AT A PROBE.** -/
theorem pairDeflatedBound_quadForm (D : WeightedDesign 6 3) (selected : Finset (Fin 6))
    (c c' : Fin 6)
    (hbound : (((1 - D.weight c - D.weight c') • (subsetSum D selected - 1))
        - (D.weight c • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix (D.atom c))
          + D.weight c' • ((1 : Matrix (Fin 3) (Fin 3) ℝ)
            - atomMatrix (D.atom c')))).PosSemidef)
    (probe : Fin 3 → ℝ) :
    D.weight c * (probe ⬝ᵥ probe - (D.atom c ⬝ᵥ probe) ^ 2)
        + D.weight c' * (probe ⬝ᵥ probe - (D.atom c' ⬝ᵥ probe) ^ 2)
      ≤ (1 - D.weight c - D.weight c')
        * ((∑ e ∈ selected, (D.atom e ⬝ᵥ probe) ^ 2) - probe ⬝ᵥ probe) := by
  have hquad := (posSemidef_iff_quadForm_nonneg _
    (transpose_eq_of_isHermitian hbound.1)).mp hbound probe
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    quadForm_subsetSum_gap D selected probe,
    dotProduct_one_sub_atomMatrix_mulVec (D.atom c) probe,
    dotProduct_one_sub_atomMatrix_mulVec (D.atom c') probe] at hquad
  linarith

/-- **THE WEIGHTED CONE OF A DELETED PAIR.**  Every direction the selector is
blind to is carried by the deleted pair at at least its own weighted share.

With two atoms this is a genuine weighted average, so at least one of the two
deleted atoms reads the direction at least as long as the direction itself. -/
theorem pairDeflatedBound_cone (D : WeightedDesign 6 3) (selected : Finset (Fin 6))
    {c c' : Fin 6} (hne : c ≠ c')
    (hbound : (((1 - D.weight c - D.weight c') • (subsetSum D selected - 1))
        - (D.weight c • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix (D.atom c))
          + D.weight c' • ((1 : Matrix (Fin 3) (Fin 3) ℝ)
            - atomMatrix (D.atom c')))).PosSemidef)
    {probe : Fin 3 → ℝ}
    (hfail : (∑ e ∈ selected, (D.atom e ⬝ᵥ probe) ^ 2) ≤ probe ⬝ᵥ probe) :
    (D.weight c + D.weight c') * (probe ⬝ᵥ probe)
      ≤ D.weight c * (D.atom c ⬝ᵥ probe) ^ 2
        + D.weight c' * (D.atom c' ⬝ᵥ probe) ^ 2 := by
  have hread := pairDeflatedBound_quadForm D selected c c' hbound probe
  have hmass := complPair_weightTotal_pos D hne
  nlinarith [hread, hmass, hfail]

/-! ## Part 4 — at a corank-two corner

Delete two INSIDE atoms.  Their plane leverages are both strictly below one, so
the weighted average of part 3 cannot reach the probe's own square on the
axis-orthogonal plane, and the selector covers that plane STRICTLY. -/

/-- **THE PAIR SELECTOR OF TWO INSIDE ATOMS COVERS THE PLANE.**  At an all-heavy
corank-two corner, the triple returned by deleting two inside atoms reads every
nonzero probe of the axis-orthogonal plane strictly above the probe's own
square.

The selector avoids two of the three inside atoms, so it meets the corner in at
most one atom and carries at least two atoms of the complement. -/
theorem corner_pairSelector_covers_plane (D : WeightedDesign 6 3) (C : Finset (Fin 6))
    (hcard : C.card = 3) {lam : ℝ} (hlam : 0 < lam) {u : Fin 3 → ℝ} (hunit : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hheavy : ∀ e ∈ C, 1 < leverageOf (D.atom e))
    {a b : Fin 6} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) {selected : Finset (Fin 6)}
    (hbound : (((1 - D.weight a - D.weight b) • (subsetSum D selected - 1))
        - (D.weight a • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - atomMatrix (D.atom a))
          + D.weight b • ((1 : Matrix (Fin 3) (Fin 3) ℝ)
            - atomMatrix (D.atom b)))).PosSemidef)
    {probe : Fin 3 → ℝ} (hperp : u ⬝ᵥ probe = 0) (hprobeNe : probe ≠ 0) :
    probe ⬝ᵥ probe < ∑ e ∈ selected, (D.atom e ⬝ᵥ probe) ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hcone := pairDeflatedBound_cone D selected hab hbound hcon
  have hprobePos : 0 < probe ⬝ᵥ probe := dotProduct_self_pos hprobeNe
  have hcapA := corner_inside_planeLeverage_lt_one D C hcard hlam hunit hgap ha (hheavy a ha)
  have hcapB := corner_inside_planeLeverage_lt_one D C hcard hlam hunit hgap hb (hheavy b hb)
  have hcsA := sq_dotProduct_le_planeLeverage (u := u) (atomVec := D.atom a) (probe := probe)
    hunit hperp
  have hcsB := sq_dotProduct_le_planeLeverage (u := u) (atomVec := D.atom b) (probe := probe)
    hunit hperp
  have hshortA : (D.atom a ⬝ᵥ probe) ^ 2 < probe ⬝ᵥ probe := by
    nlinarith [hcsA, hcapA, hprobePos]
  have hshortB : (D.atom b ⬝ᵥ probe) ^ 2 < probe ⬝ᵥ probe := by
    nlinarith [hcsB, hcapB, hprobePos]
  nlinarith [hcone, hshortA, hshortB, D.weight_pos a, D.weight_pos b]

/-- **THE PAIR SELECTOR MEETS THE CORNER AT MOST ONCE, FOR FREE.**  It avoids
two of the three inside atoms by construction. -/
theorem corner_pairSelector_inter_card_le_one (C : Finset (Fin 6)) (hcard : C.card = 3)
    {a b : Fin 6} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) {selected : Finset (Fin 6)}
    (hnota : a ∉ selected) (hnotb : b ∉ selected) :
    (selected ∩ C).card ≤ 1 := by
  classical
  have hsub : selected ∩ C ⊆ C \ ({a, b} : Finset (Fin 6)) := by
    intro label hlabel
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hlabel).2, ?_⟩
    intro hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hnota (h ▸ (Finset.mem_inter.mp hlabel).1)
    · exact hnotb ((Finset.mem_singleton.mp h) ▸ (Finset.mem_inter.mp hlabel).1)
  have hpairSub : ({a, b} : Finset (Fin 6)) ⊆ C := by
    intro label hlabel
    rcases Finset.mem_insert.mp hlabel with h | h
    · exact h ▸ ha
    · exact (Finset.mem_singleton.mp h) ▸ hb
  have hcardSdiff : (C \ ({a, b} : Finset (Fin 6))).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpairSub, hcard, Finset.card_pair hab]
  exact le_of_le_of_eq (Finset.card_le_card hsub) hcardSdiff

/-! ## Part 5 — the four-set form, with no residue and no whitener

The pair form, read at the SURVIVORS rather than at the deleted pair, is a
statement about four atoms and their weights alone. -/

/-- **ONE OF FOUR ATOMS IS DOMINATED BY THE OTHER THREE.**  For every four-set
`S` of a rank-three design whose atoms span, some `ℓ ∈ S` satisfies

  `∑_{e ∈ S, e ≠ ℓ} (t_S - t_e) · g_e g_eᵀ  ⪰  t_ℓ · g_ℓ g_ℓᵀ` ,

where `t_S` is the four-set's own weight.  No residue, no whitener, no gap: only
the four atoms, their weights, and the four-set's total.

This is `Gtz.exists_subDeflatedGapBound` at `sub = 4` with the Parseval residue
rearranged, and it is the shape a successor should consume.  At `(6,3)` the
four-set is the complement of a pair, so there are fifteen instances. -/
theorem exists_dominatedSurvivor_of_fourSet (D : WeightedDesign m 3)
    (S : Finset (Fin m)) (hcard : S.card = 4)
    (hspan : ∀ probe : Fin 3 → ℝ, probe ≠ 0 → ∃ e ∈ S, D.atom e ⬝ᵥ probe ≠ 0) :
    ∃ leftover ∈ S,
      ((∑ e ∈ S.erase leftover,
          ((∑ x ∈ S, D.weight x) - D.weight e) • atomMatrix (D.atom e))
        - D.weight leftover • atomMatrix (D.atom leftover)).PosSemidef := by
  classical
  have hne : S.Nonempty := by rw [← Finset.card_pos, hcard]; norm_num
  obtain ⟨selected, hselCard, hsub, hbound⟩ :=
    exists_subDeflatedGapBound D S hcard hne
      (gtzWeighted_of_le_five 4 3 (by norm_num) (by norm_num))
      (posDef_residue_of_spanning D S hspan)
  have hdiffCard : (S \ selected).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard, hselCard]
  obtain ⟨leftover, hleftover⟩ := Finset.card_eq_one.mp hdiffCard
  have hmem : leftover ∈ S \ selected := by rw [hleftover]; exact Finset.mem_singleton_self _
  have hleftMem : leftover ∈ S := (Finset.mem_sdiff.mp hmem).1
  have hleftNot : leftover ∉ selected := (Finset.mem_sdiff.mp hmem).2
  have hEraseEq : S.erase leftover = selected := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro label hlabel
      exact Finset.mem_erase.mpr ⟨fun heq => hleftNot (heq ▸ hlabel), hsub hlabel⟩
    · rw [Finset.card_erase_of_mem hleftMem, hcard, hselCard]
  refine ⟨leftover, hleftMem, ?_⟩
  rw [hEraseEq]
  have hresidueSplit : subsetResidue D S
      = (∑ e ∈ selected, D.weight e • atomMatrix (D.atom e))
        + D.weight leftover • atomMatrix (D.atom leftover) := by
    rw [subsetResidue, ← hEraseEq, Finset.sum_erase_add _ _ hleftMem]
  have hrewrite : (∑ e ∈ selected,
        ((∑ x ∈ S, D.weight x) - D.weight e) • atomMatrix (D.atom e))
      - D.weight leftover • atomMatrix (D.atom leftover)
      = ((∑ x ∈ S, D.weight x) • subsetSum D selected) - subsetResidue D S := by
    rw [hresidueSplit, subsetSum, Finset.smul_sum]
    rw [show (∑ e ∈ selected, ((∑ x ∈ S, D.weight x) - D.weight e) • atomMatrix (D.atom e))
        = (∑ e ∈ selected, (∑ x ∈ S, D.weight x) • atomMatrix (D.atom e))
          - ∑ e ∈ selected, D.weight e • atomMatrix (D.atom e) from by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [sub_smul]]
    abel
  rw [hrewrite]
  exact hbound

end Gtz
