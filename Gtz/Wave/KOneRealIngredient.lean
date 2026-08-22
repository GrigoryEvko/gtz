/-
# The real ingredient the `K1` kill must consume: three atoms to a plane

`Gtz/Wave/KOneComplexFeasibility.lean` is a NO-GO.  The complex `(6,3)` hinge
witness is a primitive complex tie every one of whose dominators is `K1`, so no
field-blind instrument can empty the `K1` stratum.  That retires, at this stratum,
the leverage floor, the two weight caps, the strict bracket floor, the wedge
ceiling, the bracket budget, the strong-pair count and the trichotomy — every one
of them holds at the complex witness.

This module supplies the ingredient that does NOT hold there, and spends it on the
stratum.

## The ingredient

`Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie` caps a plane of a
primitive `(6,3)` tie at THREE atoms.  Its content is a stress: six symmetric
`3 x 3` matrices are a basis of a SIX-dimensional space, so a `(6,3)` design that
is stress-free has its directions on no conic, and a plane carrying four atoms
manufactures a line-pair conic.  Over `ℂ` the same six Hermitian matrices sit in a
NINE-dimensional real space and carry no stress at all, which is exactly why the
complex witness can put five of its six atoms in one plane.

## What is spent here

* **`Gtz.card_orthogonal_le_three_of_isPrimitiveDesign_of_isTie`** — at a primitive
  `(6,3)` tie at most THREE atoms are orthogonal to any fixed atom.  The atoms
  orthogonal to `g_c` lie in the plane `g_c^perp`, and a tie makes `g_c` nonzero
  through the leverage floor.
* **`Gtz.not_orthogonal_to_all_others_of_isPrimitiveDesign_of_isTie`** — NO SPIKE:
  no atom of a primitive `(6,3)` tie is orthogonal to the five others.  The complex
  witness has exactly such an atom (`Gtz.complexHingeSixOrth`), so this is the
  first clause of the contrast.
* **`Gtz.card_livePlane_le_three_of_kOne`** — at a `K1` dominator the LIVE PLANE,
  the plane of the two atoms whose pair minor vanishes, holds at most three atoms.
  The two live atoms are two of them, so AT MOST ONE further atom of the design
  lies in it.  The complex witness has five atoms in its live plane.
* **`Gtz.card_nullPlane_le_three_of_kOne`** — the NULL PLANE `w^perp` holds at most
  three atoms.  The erased atom is one of them and neither live atom is, so at most
  TWO of the three atoms outside the dominator are blind to the null direction.
* **`Gtz.kOne_realIngredient_contrast`** — the two halves in one sentence: the real
  cap, and the complex witness that breaks it.

The two plane caps are the first `K1` laws in the campaign that are NOT field-blind.
Every earlier one — `Gtz.kOne_two_lt_leverageSum`, `Gtz.kOne_sharp_weight_cap`,
`Gtz.kOne_erased_weight_cap`, `Gtz.kOne_bracket_gt_wedge`,
`Gtz.kOne_three_weight_collision` — is satisfied by
`Gtz.complexHingeSixDesign`, with `t_x [xyz]^2 = A` holding with EQUALITY, so no
combination of them can close the stratum.

[MEASURED at 512 bits, `scratchpad/k1complex/verify2.jl`.  At the complex witness
the live pair `{2,3}` has `A = 3`, `min(t_y,t_z) A = 48/55`, `[xyz]^2 = 75`,
`t_x [xyz]^2 = 3 = A` exactly, `crossNormSq = 3`, leverage total `71/2` and
reciprocal leverage total `61/25`: every landed real `K1` scalar law is satisfied,
one of them tightly.  The two plane counts there are FIVE and FIVE against the real
cap of three.]
-/
import Gtz.Wave.TieStratumClassification
import Gtz.Wave.KOneTransverse
import Gtz.Wave.KOneComplexFeasibility

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the two vocabularies are one formula

`Gtz.pairGapMinor` squares the pairing; `Gtz.complexPairGapMinor` multiplies the
two pairings.  Over `ℝ` those are the same number, so the `K1` predicate of
`Gtz/Wave/KOneComplexFeasibility.lean` really is the transport of the real one and
the no-go really does apply to the real arm. -/

/-- **THE REAL PAIR MINOR IN THE COMPLEX SHAPE.**  A `ring` identity. -/
theorem pairGapMinor_eq_product_form (leftVec rightVec : Fin 3 → ℝ) :
    pairGapMinor leftVec rightVec
      = (leverageOf leftVec - 1) * (leverageOf rightVec - 1)
        - (leftVec ⬝ᵥ rightVec) * (rightVec ⬝ᵥ leftVec) := by
  rw [pairGapMinor, dotProduct_comm rightVec leftVec]
  ring

/-! ## Part 2 — no atom of a primitive `(6,3)` tie is orthogonal to four others -/

/-- Every atom of a `(6,3)` tie is nonzero: the leverage floor puts its squared
length at least one. -/
theorem atom_ne_zero_of_isTie_sixThree (design : WeightedDesign 6 3) (htie : IsTie design)
    (label : Fin 6) : design.atom label ≠ 0 := by
  intro hzero
  have hfloor := leverage_one_le_of_isTie_sixThree design htie label
  rw [hzero] at hfloor
  simp only [leverageOf, Pi.zero_apply] at hfloor
  norm_num at hfloor

/-- **AT MOST THREE ATOMS ARE ORTHOGONAL TO ANY FIXED ATOM.**  They all lie in the
plane normal to that atom, and a primitive `(6,3)` tie puts at most three atoms in
any plane.

This is a REAL law.  Its ingredient is the stress count `dim Sym_3(ℝ) = 6`, which
over `ℂ` reads `dim Herm_3(ℂ) = 9` and gives nothing. -/
theorem card_orthogonal_le_three_of_isPrimitiveDesign_of_isTie (design : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign design) (htie : IsTie design) (pivot : Fin 6) :
    (Finset.univ.filter fun label => design.atom label ⬝ᵥ design.atom pivot = 0).card ≤ 3 := by
  classical
  refine card_coplanar_le_three_of_isPrimitiveDesign_of_isTie design hprimitive htie _
    (atom_ne_zero_of_isTie_sixThree design htie pivot) ?_
  intro label hlabel
  exact (Finset.mem_filter.mp hlabel).2

/-- **NO SPIKE.**  No atom of a primitive `(6,3)` tie is orthogonal to the five
others: that would put five atoms in one plane.

The complex `(6,3)` hinge witness HAS such an atom — its spike is orthogonal to the
five planar atoms (`Gtz.complexHingeSixOrth`) — so this is the exact clause that
separates the two fields at the `K1` stratum. -/
theorem not_orthogonal_to_all_others_of_isPrimitiveDesign_of_isTie
    (design : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign design) (htie : IsTie design)
    (pivot : Fin 6) :
    ¬ (∀ label : Fin 6, label ≠ pivot → design.atom label ⬝ᵥ design.atom pivot = 0) := by
  classical
  intro hall
  have hsubset : (Finset.univ.erase pivot)
      ⊆ Finset.univ.filter fun label => design.atom label ⬝ᵥ design.atom pivot = 0 := by
    intro label hlabel
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ label, hall label (Finset.ne_of_mem_erase hlabel)⟩
  have hcard : (Finset.univ.erase pivot).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ pivot), Finset.card_univ, Fintype.card_fin]
  have hle := Finset.card_le_card hsubset
  have hcap := card_orthogonal_le_three_of_isPrimitiveDesign_of_isTie design hprimitive htie pivot
  omega

/-! ## Part 3 — the two planes of a `K1` dominator

A `K1` dominator has two distinguished planes: the LIVE PLANE spanned by the two
atoms whose pair minor vanishes, and the NULL PLANE orthogonal to the dominator's
null direction.  The coplanarity cap prices both. -/

/-- **THE LIVE PLANE HOLDS AT MOST THREE ATOMS.**  Its normal is the cross product
of the two live atoms, which is nonzero because its squared length is the wedge
`A = l_y + l_z - 1 > 1` (`Gtz.pairAnchor_cross_normSq`).

The two live atoms are already in that plane, so AT MOST ONE further atom of the
design lies in it.  At the complex witness FIVE atoms do. -/
theorem card_livePlane_le_three_of_kOne (design : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign design) (htie : IsTie design) {liveLeft liveRight : Fin 6}
    {nullDir : Fin 3 → ℝ} (hunit : nullDir ⬝ᵥ nullDir = 1)
    (hanchor : (atomMatrix (design.atom liveLeft) + atomMatrix (design.atom liveRight))
      *ᵥ nullDir = nullDir)
    (hwedge : 1 < leverageOf (design.atom liveLeft) + leverageOf (design.atom liveRight) - 1) :
    (Finset.univ.filter fun label =>
        design.atom label ⬝ᵥ crossProduct (design.atom liveLeft) (design.atom liveRight)
          = 0).card ≤ 3 := by
  classical
  refine card_coplanar_le_three_of_isPrimitiveDesign_of_isTie design hprimitive htie _
    (pairAnchor_cross_ne_zero hanchor hunit hwedge) ?_
  intro label hlabel
  exact (Finset.mem_filter.mp hlabel).2

/-- **THE TWO LIVE ATOMS LIE IN THE LIVE PLANE.**  A cross product is orthogonal to
both of its factors, so the cap of
`Gtz.card_livePlane_le_three_of_kOne` leaves room for at most one more atom. -/
theorem live_mem_livePlane (design : WeightedDesign m 3) (liveLeft liveRight : Fin m) :
    design.atom liveLeft ⬝ᵥ crossProduct (design.atom liveLeft) (design.atom liveRight) = 0
      ∧ design.atom liveRight
        ⬝ᵥ crossProduct (design.atom liveLeft) (design.atom liveRight) = 0 :=
  ⟨cross_dot_left _ _, cross_dot_right _ _⟩

/-- **AT MOST ONE FURTHER ATOM LIES IN THE LIVE PLANE.**  The counting form: the
labels in the live plane other than the two live ones number at most one. -/
theorem card_livePlane_others_le_one_of_kOne (design : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign design) (htie : IsTie design) {liveLeft liveRight : Fin 6}
    (hdistinct : liveLeft ≠ liveRight) {nullDir : Fin 3 → ℝ} (hunit : nullDir ⬝ᵥ nullDir = 1)
    (hanchor : (atomMatrix (design.atom liveLeft) + atomMatrix (design.atom liveRight))
      *ᵥ nullDir = nullDir)
    (hwedge : 1 < leverageOf (design.atom liveLeft) + leverageOf (design.atom liveRight) - 1) :
    ((Finset.univ.filter fun label =>
        design.atom label ⬝ᵥ crossProduct (design.atom liveLeft) (design.atom liveRight) = 0)
      \ {liveLeft, liveRight}).card ≤ 1 := by
  classical
  set planeSet := Finset.univ.filter fun label =>
    design.atom label ⬝ᵥ crossProduct (design.atom liveLeft) (design.atom liveRight) = 0
    with hplaneSet
  have hleft : liveLeft ∈ planeSet := by
    rw [hplaneSet]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cross_dot_left _ _⟩
  have hright : liveRight ∈ planeSet := by
    rw [hplaneSet]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cross_dot_right _ _⟩
  have hpair : ({liveLeft, liveRight} : Finset (Fin 6)) ⊆ planeSet := by
    intro label hlabel
    rcases Finset.mem_insert.mp hlabel with heq | heq
    · rwa [heq]
    · rw [Finset.mem_singleton.mp heq]; exact hright
  have hcardPair : ({liveLeft, liveRight} : Finset (Fin 6)).card = 2 :=
    Finset.card_pair hdistinct
  have hsplit : (planeSet \ {liveLeft, liveRight}).card
      + ({liveLeft, liveRight} : Finset (Fin 6)).card = planeSet.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hpair]
  have hcap := card_livePlane_le_three_of_kOne design hprimitive htie hunit hanchor hwedge
  rw [← hplaneSet] at hcap
  omega

/-- **THE NULL PLANE HOLDS AT MOST THREE ATOMS.**  Its normal is the null direction
itself, which is a unit vector.  The erased atom of a `K1` dominator is one of the
three, so at most two other atoms are blind to the null direction. -/
theorem card_nullPlane_le_three_of_kOne (design : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign design) (htie : IsTie design) {nullDir : Fin 3 → ℝ}
    (hunit : nullDir ⬝ᵥ nullDir = 1) :
    (Finset.univ.filter fun label => design.atom label ⬝ᵥ nullDir = 0).card ≤ 3 := by
  classical
  have hne : nullDir ≠ 0 := by
    intro hzero
    rw [hzero, dotProduct_zero] at hunit
    norm_num at hunit
  refine card_coplanar_le_three_of_isPrimitiveDesign_of_isTie design hprimitive htie _ hne ?_
  intro label hlabel
  exact (Finset.mem_filter.mp hlabel).2

/-- **AT MOST TWO ATOMS BESIDES THE ERASED ONE ARE BLIND TO THE NULL DIRECTION.**
The erased atom of a `K1` dominator reads the null direction at zero
(`Gtz.nullReading_eq_zero_of_pairGapMinor_eq_zero`), so it occupies one of the three
places the cap allows. -/
theorem card_nullPlane_others_le_two_of_kOne (design : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign design) (htie : IsTie design) {nullDir : Fin 3 → ℝ}
    (hunit : nullDir ⬝ᵥ nullDir = 1) {erased : Fin 6}
    (herased : design.atom erased ⬝ᵥ nullDir = 0) :
    ((Finset.univ.filter fun label => design.atom label ⬝ᵥ nullDir = 0)
      \ {erased}).card ≤ 2 := by
  classical
  set blindSet := Finset.univ.filter fun label => design.atom label ⬝ᵥ nullDir = 0
    with hblindSet
  have hmem : ({erased} : Finset (Fin 6)) ⊆ blindSet := by
    intro label hlabel
    rw [Finset.mem_singleton.mp hlabel, hblindSet]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, herased⟩
  have hsplit : (blindSet \ {erased}).card + ({erased} : Finset (Fin 6)).card
      = blindSet.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hmem]
  have hcap := card_nullPlane_le_three_of_kOne design hprimitive htie hunit
  rw [← hblindSet] at hcap
  rw [Finset.card_singleton] at hsplit
  omega

/-! ## Part 4 — the contrast, in one sentence -/

/-- **WHERE REALNESS ENTERS THE `K1` STRATUM.**  Two clauses.

The first is a REAL theorem: no atom of a primitive `(6,3)` tie is orthogonal to
the five others.  The second is a COMPLEX fact: the spike of
`Gtz.complexHingeSixDesign` is orthogonal to its five planar atoms.  The complex
witness is a primitive complex tie every one of whose dominators is `K1`
(`Gtz.complexHingeSix_every_dominator_isKOne`), so this pair of clauses is a
complete answer to the complexification test at this stratum: the `K1` kill exists
only over `ℝ`, and the plane cap is where the field is consumed. -/
theorem kOne_realIngredient_contrast :
    (∀ design : WeightedDesign 6 3, IsPrimitiveDesign design → IsTie design →
        ∀ pivot : Fin 6,
          ¬ (∀ label : Fin 6, label ≠ pivot → design.atom label ⬝ᵥ design.atom pivot = 0))
      ∧ (∀ label : Fin 6, label ≠ 5 →
          star (complexHingeSixAtom label) ⬝ᵥ complexHingeSixAtom 5 = 0) :=
  ⟨fun design hprimitive htie pivot =>
      not_orthogonal_to_all_others_of_isPrimitiveDesign_of_isTie design hprimitive htie pivot,
    fun label hlabel => complexHingeSixOrth label hlabel⟩

end Gtz
