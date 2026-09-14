import Gtz.Wave.IntegerRefuterWitnesses
import Gtz.Wave.BlindPairRefuter
import Gtz.Quantitative.HollowInvolution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The regular tetrahedral edge frame and the coplanar-triple lemma

The six edges of a tetrahedron give six directions in `R^3`.  Three edges of one face are
coplanar.  The three atoms of a face triple span a plane, and their sum of dyads has a
kernel.  Such a triple never dominates.  Three edges at one vertex span `R^3`, a CLAW.  This
module lands the regular tetrahedron as a weighted design and reads its twenty triples.

## The coplanar-triple lemma

Take three atoms of a rank-three design and a nonzero vector orthogonal to all three.  The
sum of the three dyads kills that vector, so the shifted sum is negative on it, and the triple
does not dominate.  The lemma is general.  A determinant form follows: three atoms with a
vanishing `3x3` determinant are coplanar.

## The frame

The regular tetrahedron with vertices `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)` and `(-1,-1,1)` has
the six edge directions

    h_0 = (0,1,1), h_1 = (1,0,1), h_2 = (1,1,0), h_3 = (1,-1,0), h_4 = (1,0,-1), h_5 = (0,1,-1).

They satisfy `sum h_c h_c^T = 4 I`, so the frame weights are `1/4`.  The design at the
uniform weight `1/6` has the atoms `sqrt(3/2) h_c`, leverage `3` and share `1/2`.  It is an
equal-share design, and it is blocked at mass one.  The three opposite pairs `{0,5}`, `{1,4}`
and `{2,3}` have pairing zero, every other pairing is `+-3/2`.  The link word at base `0` is
`574`, in the class of the representative `58`.

## The twenty triples

* The four FACES `{0,1,3}`, `{0,2,4}`, `{1,2,5}`, `{3,4,5}` are coplanar and do not dominate.
* The four CLAWS `{0,1,2}`, `{0,3,4}`, `{1,3,5}`, `{2,4,5}` dominate strictly.  At a claw the
  shifted sum is `(3/2)` times the all-ones matrix plus `(1/2) I`, so the claw dominates with
  the Loewner margin `1/2`.
* The twelve PATHS have gap determinant `-1` and do not dominate.

Every claw is coherent and every face is incoherent.  The claws and the faces are the two
four-families of `K_4`: each atom lies in two members of each family.

## The pivot picture

In the frame form (atoms `sqrt(1/4) h_c`, scales `1/6`) every pivot has shifted diagonal
`1/3`, spike weight `1` and spike trace `1/4`.  At pivot `0` the pair `{1,2}` passes the exact
cell with margin `5/288` and fails the sign-blind bound by `1/72`.

## What is landed

* `Gtz.not_dominates_of_coplanar`, `Gtz.not_dominates_of_det_eq_zero` — the coplanar lemma.
* `Gtz.edgeTetraDesign` with its shares, pairings, link word, class and blocked facts.
* `Gtz.edgeTetraDesign_dominates_iff` — the four claws are the dominators.
* `Gtz.edgeTetraDesign_claw_margin` — the Loewner margin `1/2` at a claw.
* `Gtz.edgeTetraFrame_pair_one_two_cell`, `Gtz.edgeTetraFrame_pair_one_two_blind_fails` — the pivot
  picture at pivot `0`.

## What is NOT claimed

Nothing here speaks about a tetrahedron that is not regular.  Nothing here is a statement
about the pivot residue at a scale total below one.
-/

namespace Gtz

open Matrix

/- The six-entry tables of this module are read at index five through the tree's
`Gtz.foilCons6_5`, as in `Gtz.IntegerRefuterWitnesses`. -/
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  foilCons6_5

/-! ## Layer 0 — the coplanar-triple lemma -/

/-- A dyad kills every vector orthogonal to its atom. -/
theorem atomMatrix_mulVec_eq_zero_of_dot_eq_zero (g v : Fin 3 → ℝ) (hdot : g ⬝ᵥ v = 0) :
    atomMatrix g *ᵥ v = 0 := by
  rw [atomMatrix, Matrix.vecMulVec_mulVec, hdot]
  simp

/-- **THE COPLANAR-TRIPLE LEMMA.**  Three atoms orthogonal to one nonzero vector do not
dominate: the shifted sum of their dyads is negative on that vector. -/
theorem not_dominates_of_coplanar {m : ℕ} (D : WeightedDesign m 3) (a b c : Fin m)
    (normal : Fin 3 → ℝ) (hnormal : normal ≠ 0) (ha : D.atom a ⬝ᵥ normal = 0)
    (hb : D.atom b ⬝ᵥ normal = 0) (hc : D.atom c ⬝ᵥ normal = 0) :
    ¬ Dominates D ({a, b, c} : Finset (Fin m)) := by
  intro hdom
  have hnonneg := Matrix.PosSemidef.dotProduct_mulVec_nonneg hdom normal
  have hzero : subsetSum D {a, b, c} *ᵥ normal = 0 := by
    rw [subsetSum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact atomMatrix_mulVec_eq_zero_of_dot_eq_zero _ _ ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact atomMatrix_mulVec_eq_zero_of_dot_eq_zero _ _ hb
    · rw [Finset.mem_singleton.mp hx]
      exact atomMatrix_mulVec_eq_zero_of_dot_eq_zero _ _ hc
  rw [Matrix.sub_mulVec, hzero, Matrix.one_mulVec, zero_sub, star_trivial, dotProduct_neg]
    at hnonneg
  have hself : 0 ≤ normal ⬝ᵥ normal := Finset.sum_nonneg fun i _ => mul_self_nonneg (normal i)
  have hne : normal ⬝ᵥ normal ≠ 0 := fun h => hnormal (dotProduct_self_eq_zero.mp h)
  have hpos : 0 < normal ⬝ᵥ normal := lt_of_le_of_ne hself (Ne.symm hne)
  linarith

/-- **THE DETERMINANT FORM.**  Three atoms with a vanishing determinant are coplanar, so their
triple does not dominate. -/
theorem not_dominates_of_det_eq_zero {m : ℕ} (D : WeightedDesign m 3) (a b c : Fin m)
    (hdet : (Matrix.of ![D.atom a, D.atom b, D.atom c]).det = 0) :
    ¬ Dominates D ({a, b, c} : Finset (Fin m)) := by
  obtain ⟨normal, hnormal, hkill⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow : ∀ i : Fin 3, (Matrix.of ![D.atom a, D.atom b, D.atom c] *ᵥ normal) i
      = ![D.atom a, D.atom b, D.atom c] i ⬝ᵥ normal := fun i => rfl
  refine not_dominates_of_coplanar D a b c normal hnormal ?_ ?_ ?_
  · have := hrow 0
    rw [hkill] at this
    simpa using this.symm
  · have := hrow 1
    rw [hkill] at this
    simpa using this.symm
  · have := hrow 2
    rw [hkill] at this
    simpa using this.symm

/-! ## Layer 1 — the frame and the design -/

/-- The six edge directions of the regular tetrahedron. -/
noncomputable def edgeTetraRay : Fin 6 → (Fin 3 → ℝ) :=
  ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![1, -1, 0], ![1, 0, -1], ![0, 1, -1]]

/-- The frame weights of the tetrahedral edge frame: one quarter at every slot. -/
noncomputable def edgeTetraWeight : Fin 6 → ℝ := fun _ => 1 / 4

theorem edgeTetraWeight_nonneg : ∀ slot, 0 ≤ edgeTetraWeight slot := fun _ => by norm_num [edgeTetraWeight]

/-- Every tetrahedral ray has integer leverage `2`. -/
theorem edgeTetraRay_leverage (slot : Fin 6) : leverageOf (edgeTetraRay slot) = 2 := by
  fin_cases slot <;> norm_num [edgeTetraRay, leverageOf, Fin.sum_univ_three]

/-- **THE FRAME IDENTITY OF THE TETRAHEDRAL RAYS**, in matrix form: `sum h_c h_c^T = 4 I`. -/
theorem edgeTetra_parseval : (∑ slot, edgeTetraWeight slot • atomMatrix (edgeTetraRay slot)) = 1 := by
  ext rowIndex colIndex
  simp only [Matrix.sum_apply, Matrix.smul_apply, atomMatrix, Matrix.vecMulVec_apply,
    Fin.sum_univ_six, smul_eq_mul, edgeTetraRay, edgeTetraWeight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num [Matrix.one_apply]

/-- **THE FRAME IDENTITY OF THE TETRAHEDRAL RAYS**, in bilinear form. -/
theorem edgeTetra_bilinear : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, edgeTetraWeight slot * ((edgeTetraRay slot ⬝ᵥ probe) * (edgeTetraRay slot ⬝ᵥ direction)))
      = probe ⬝ᵥ direction := by
  intro probe direction
  simp only [edgeTetraWeight, edgeTetraRay, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.tail_cons, Fin.isValue]
  ring

/-- **THE TETRAHEDRAL EDGE FRAME**: the rays scaled by one half. -/
noncomputable def edgeTetraFrame : Fin 6 → (Fin 3 → ℝ) := sqrtFrame edgeTetraWeight edgeTetraRay

/-- The tetrahedral edge frame is a tight frame. -/
theorem edgeTetraFrame_frame : ∀ probe direction : Fin 3 → ℝ,
    (∑ slot, (edgeTetraFrame slot ⬝ᵥ probe) * (edgeTetraFrame slot ⬝ᵥ direction))
      = probe ⬝ᵥ direction :=
  sqrtFrame_frame_of_parseval edgeTetraWeight edgeTetraRay edgeTetraWeight_nonneg edgeTetra_bilinear

/-- **THE REGULAR TETRAHEDRAL DESIGN.**  The atoms are the rays scaled by `sqrt(3/2)` and the
weights are `1/6`.  The weighted Parseval identity is the frame identity of the rays. -/
noncomputable def edgeTetraDesign : WeightedDesign 6 3 where
  atom := sqrtFrame (fun _ => (3 / 2 : ℝ)) edgeTetraRay
  weight := fun _ => 1 / 6
  weight_pos := fun _ => by norm_num
  weight_sum_one := by simp
  isParseval := by
    have hatom : ∀ slot, atomMatrix (sqrtFrame (fun _ => (3 / 2 : ℝ)) edgeTetraRay slot)
        = (3 / 2 : ℝ) • atomMatrix (edgeTetraRay slot) :=
      fun slot => atomMatrix_sqrtFrame (fun _ => (3 / 2 : ℝ)) edgeTetraRay slot (by norm_num)
    simp only [hatom, smul_smul]
    refine (Finset.sum_congr rfl fun slot _ => ?_).trans edgeTetra_parseval
    norm_num [edgeTetraWeight]

theorem edgeTetraDesign_atom (slot : Fin 6) :
    edgeTetraDesign.atom slot = Real.sqrt (3 / 2) • edgeTetraRay slot := rfl

theorem edgeTetraDesign_weight (slot : Fin 6) : edgeTetraDesign.weight slot = 1 / 6 := rfl

/-- Every atom of the tetrahedral design has leverage `3`. -/
theorem edgeTetraDesign_leverage (slot : Fin 6) : leverageOf (edgeTetraDesign.atom slot) = 3 := by
  rw [show leverageOf (edgeTetraDesign.atom slot) = 3 / 2 * leverageOf (edgeTetraRay slot) from
    leverageOf_sqrtFrame (fun _ => (3 / 2 : ℝ)) edgeTetraRay slot (by norm_num), edgeTetraRay_leverage]
  norm_num

/-- A pairing of two tetrahedral atoms is `3/2` times the integer pairing. -/
theorem edgeTetraDesign_dot (slotOne slotTwo : Fin 6) :
    edgeTetraDesign.atom slotOne ⬝ᵥ edgeTetraDesign.atom slotTwo
      = 3 / 2 * (edgeTetraRay slotOne ⬝ᵥ edgeTetraRay slotTwo) := by
  show sqrtFrame (fun _ => (3 / 2 : ℝ)) edgeTetraRay slotOne
    ⬝ᵥ sqrtFrame (fun _ => (3 / 2 : ℝ)) edgeTetraRay slotTwo = _
  rw [sqrtFrame_dotProduct_sqrtFrame, Real.mul_self_sqrt (by norm_num)]

/-- The atom pairing of the tetrahedral design, in the vocabulary of the sector. -/
theorem edgeTetraDesign_atomPairing (slotOne slotTwo : Fin 6) :
    atomPairing edgeTetraDesign slotOne slotTwo = 3 / 2 * (edgeTetraRay slotOne ⬝ᵥ edgeTetraRay slotTwo) :=
  edgeTetraDesign_dot slotOne slotTwo

/-- Every share of the tetrahedral design is one half. -/
theorem edgeTetraDesign_atomShare (slot : Fin 6) : atomShare edgeTetraDesign slot = 1 / 2 := by
  rw [atomShare, edgeTetraDesign_leverage, edgeTetraDesign_weight]
  norm_num

/-- **THE TETRAHEDRAL DESIGN IS AN EQUAL-SHARE DESIGN.** -/
theorem edgeTetraDesign_isEqualShare : IsEqualShare edgeTetraDesign :=
  ⟨fun slot => by rw [edgeTetraDesign_weight]; norm_num,
   fun slot => by rw [edgeTetraDesign_leverage]; norm_num⟩

/-- **THE TETRAHEDRAL DESIGN IS BLOCKED AT MASS ONE**: `3 s_c <= 2 + t_c` at every atom. -/
theorem edgeTetraDesign_blocked (slot : Fin 6) :
    3 * atomShare edgeTetraDesign slot ≤ 2 + edgeTetraDesign.weight slot := by
  rw [edgeTetraDesign_atomShare, edgeTetraDesign_weight]
  norm_num

/-- The three opposite pairs of the tetrahedron have pairing zero. -/
theorem edgeTetraDesign_atomPairing_zero :
    atomPairing edgeTetraDesign 0 5 = 0 ∧ atomPairing edgeTetraDesign 1 4 = 0
      ∧ atomPairing edgeTetraDesign 2 3 = 0 := by
  simp only [edgeTetraDesign_atomPairing]
  norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]

/-- The fifteen pairing signs of the tetrahedral design, `true` where the pairing is negative.
The zero pairings read as nonnegative. -/
def edgeTetraNeg : Fin 6 → Fin 6 → Bool :=
  ![![false, false, false, true, true, false],
    ![false, false, false, false, false, true],
    ![false, false, false, false, false, false],
    ![true, false, false, false, false, true],
    ![true, false, false, false, false, false],
    ![false, true, false, true, false, false]]

/-- The edge signs of the tetrahedral design read the sign table. -/
theorem edgeTetraDesign_edgeSign (slotOne slotTwo : Fin 6) :
    edgeSign edgeTetraDesign slotOne slotTwo = if edgeTetraNeg slotOne slotTwo then -1 else 1 := by
  rw [edgeSign, edgeTetraDesign_atomPairing]
  fin_cases slotOne <;> fin_cases slotTwo <;>
    norm_num [edgeTetraRay, edgeTetraNeg, dotProduct, Fin.sum_univ_three]

/-- **THE LINK WORD OF THE TETRAHEDRAL DESIGN AT BASE `0` IS `574`.** -/
theorem edgeTetraDesign_linkWordOf : linkWordOf edgeTetraDesign = 574 := by
  rw [linkWordOf_eq_packTenBits_of_negTable edgeTetraDesign edgeTetraNeg edgeTetraDesign_edgeSign]
  decide

/-- The relabelling that sends the tetrahedral link word to the representative `58`. -/
def edgeTetraRelabel : Equiv.Perm (Fin 6) :=
  ⟨![2, 0, 5, 3, 1, 4], ![1, 4, 0, 3, 5, 2], by decide, by decide⟩

theorem edgeTetraRelabel_linkWord : relabelLinkWord edgeTetraRelabel 574 = 58 := by
  decide

/-- **THE TETRAHEDRAL DESIGN LIES IN CLASS `58`.** -/
theorem edgeTetraDesign_relabel_linkWordOf :
    linkWordOf (relabelDesign edgeTetraDesign edgeTetraRelabel) = 58 := by
  rw [linkWordOf_relabelDesign, edgeTetraDesign_linkWordOf]
  exact edgeTetraRelabel_linkWord

/-! ## Layer 2 — the twenty triples -/

/-- The four faces of the tetrahedron have a vanishing determinant. -/
theorem edgeTetraRay_face_det_zero :
    (Matrix.of ![edgeTetraRay 0, edgeTetraRay 1, edgeTetraRay 3]).det = 0
      ∧ (Matrix.of ![edgeTetraRay 0, edgeTetraRay 2, edgeTetraRay 4]).det = 0
      ∧ (Matrix.of ![edgeTetraRay 1, edgeTetraRay 2, edgeTetraRay 5]).det = 0
      ∧ (Matrix.of ![edgeTetraRay 3, edgeTetraRay 4, edgeTetraRay 5]).det = 0 := by
  norm_num [Matrix.det_fin_three, edgeTetraRay]

/-- The atoms of a face are orthogonal to the face normal. -/
theorem edgeTetraDesign_dot_normal (slot : Fin 6) (normal : Fin 3 → ℝ)
    (hray : edgeTetraRay slot ⬝ᵥ normal = 0) : edgeTetraDesign.atom slot ⬝ᵥ normal = 0 := by
  rw [edgeTetraDesign_atom, smul_dotProduct, hray, smul_zero]

/-- **NO FACE DOMINATES.**  Each face is coplanar with an explicit normal. -/
theorem edgeTetraDesign_not_dominates_face :
    ¬ Dominates edgeTetraDesign {0, 1, 3} ∧ ¬ Dominates edgeTetraDesign {0, 2, 4}
      ∧ ¬ Dominates edgeTetraDesign {1, 2, 5} ∧ ¬ Dominates edgeTetraDesign {3, 4, 5} := by
  refine ⟨not_dominates_of_coplanar edgeTetraDesign 0 1 3 ![1, 1, -1] ?_ ?_ ?_ ?_,
    not_dominates_of_coplanar edgeTetraDesign 0 2 4 ![-1, 1, -1] ?_ ?_ ?_ ?_,
    not_dominates_of_coplanar edgeTetraDesign 1 2 5 ![-1, 1, 1] ?_ ?_ ?_ ?_,
    not_dominates_of_coplanar edgeTetraDesign 3 4 5 ![1, 1, 1] ?_ ?_ ?_ ?_⟩ <;>
    first
      | (intro h; have := congrFun h 0; norm_num at this)
      | (apply edgeTetraDesign_dot_normal; norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three])

/-- The claw `{0, 1, 2}` dominates strictly. -/
theorem edgeTetraDesign_posDef_012 : (subsetSum edgeTetraDesign {0, 1, 2} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary edgeTetraDesign 0 1 2 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [edgeTetraDesign_leverage]; norm_num
  · rw [pairGapMinor]
    simp only [edgeTetraDesign_leverage, edgeTetraDesign_dot]
    norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [edgeTetraDesign_leverage, edgeTetraDesign_dot]
    norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]

/-- The claw `{0, 3, 4}` dominates strictly. -/
theorem edgeTetraDesign_posDef_034 : (subsetSum edgeTetraDesign {0, 3, 4} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary edgeTetraDesign 0 3 4 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [edgeTetraDesign_leverage]; norm_num
  · rw [pairGapMinor]
    simp only [edgeTetraDesign_leverage, edgeTetraDesign_dot]
    norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [edgeTetraDesign_leverage, edgeTetraDesign_dot]
    norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]

/-- The claw `{1, 3, 5}` dominates strictly. -/
theorem edgeTetraDesign_posDef_135 : (subsetSum edgeTetraDesign {1, 3, 5} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary edgeTetraDesign 1 3 5 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [edgeTetraDesign_leverage]; norm_num
  · rw [pairGapMinor]
    simp only [edgeTetraDesign_leverage, edgeTetraDesign_dot]
    norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [edgeTetraDesign_leverage, edgeTetraDesign_dot]
    norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]

/-- The claw `{2, 4, 5}` dominates strictly. -/
theorem edgeTetraDesign_posDef_245 : (subsetSum edgeTetraDesign {2, 4, 5} - 1).PosDef := by
  refine (subsetSum_posDef_iff_pairVocabulary edgeTetraDesign 2 4 5 (by decide) (by decide)
    (by decide)).mpr ⟨?_, ?_, ?_⟩
  · rw [edgeTetraDesign_leverage]; norm_num
  · rw [pairGapMinor]
    simp only [edgeTetraDesign_leverage, edgeTetraDesign_dot]
    norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]
  · rw [tripleGapDet]
    simp only [edgeTetraDesign_leverage, edgeTetraDesign_dot]
    norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]

theorem edgeTetraDesign_dominates_012 : Dominates edgeTetraDesign {0, 1, 2} :=
  edgeTetraDesign_posDef_012.posSemidef

theorem edgeTetraDesign_dominates_034 : Dominates edgeTetraDesign {0, 3, 4} :=
  edgeTetraDesign_posDef_034.posSemidef

theorem edgeTetraDesign_dominates_135 : Dominates edgeTetraDesign {1, 3, 5} :=
  edgeTetraDesign_posDef_135.posSemidef

theorem edgeTetraDesign_dominates_245 : Dominates edgeTetraDesign {2, 4, 5} :=
  edgeTetraDesign_posDef_245.posSemidef

/-- **THE FOUR CLAWS ARE THE DOMINATORS.**  Of the twenty triples exactly the four claws
dominate.  Every face and every path has a negative gap determinant. -/
theorem edgeTetraDesign_dominates_iff (first second third : Fin 6)
    (hfirstSecond : first < second) (hsecondThird : second < third) :
    Dominates edgeTetraDesign {first, second, third}
      ↔ (first = 0 ∧ second = 1 ∧ third = 2) ∨ (first = 0 ∧ second = 3 ∧ third = 4)
        ∨ (first = 1 ∧ second = 3 ∧ third = 5) ∨ (first = 2 ∧ second = 4 ∧ third = 5) := by
  fin_cases first <;> fin_cases second <;> fin_cases third <;>
    first
      | exact absurd hfirstSecond (by decide)
      | exact absurd hsecondThird (by decide)
      | exact iff_of_true edgeTetraDesign_dominates_012 (by decide)
      | exact iff_of_true edgeTetraDesign_dominates_034 (by decide)
      | exact iff_of_true edgeTetraDesign_dominates_135 (by decide)
      | exact iff_of_true edgeTetraDesign_dominates_245 (by decide)
      | exact iff_of_false (not_dominates_of_tripleGapDet_neg edgeTetraDesign _ _ _ (by decide)
          (by decide) (by decide) (by
            rw [tripleGapDet]
            simp only [edgeTetraDesign_leverage, edgeTetraDesign_dot]
            norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]))
          (by decide)

/-- Every claw is coherent and every face is incoherent. -/
theorem edgeTetraDesign_tripleParity :
    tripleParity edgeTetraDesign 0 1 2 = 1 ∧ tripleParity edgeTetraDesign 0 3 4 = 1
      ∧ tripleParity edgeTetraDesign 1 3 5 = 1 ∧ tripleParity edgeTetraDesign 2 4 5 = 1
      ∧ tripleParity edgeTetraDesign 0 1 3 = -1 ∧ tripleParity edgeTetraDesign 0 2 4 = -1
      ∧ tripleParity edgeTetraDesign 1 2 5 = -1 ∧ tripleParity edgeTetraDesign 3 4 5 = -1 := by
  simp only [tripleParity, edgeTetraDesign_edgeSign]
  norm_num [edgeTetraNeg]

/-! ## Layer 3 — the Loewner margin at a claw -/

/-- The shifted sum at the claw `{0, 1, 2}` less one half is `3/2` times the all-ones
matrix. -/
theorem edgeTetraDesign_claw_shift :
    subsetSum edgeTetraDesign {0, 1, 2} - 1 - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      = Matrix.of fun _ _ => (3 / 2 : ℝ) := by
  have hatom : ∀ slot, atomMatrix (edgeTetraDesign.atom slot) = (3 / 2 : ℝ) • atomMatrix (edgeTetraRay slot) :=
    fun slot => atomMatrix_sqrtFrame (fun _ => (3 / 2 : ℝ)) edgeTetraRay slot (by norm_num)
  rw [subsetSum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hatom, hatom, hatom]
  ext rowIndex colIndex
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, atomMatrix,
    Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul, edgeTetraRay, Matrix.one_apply]
  fin_cases rowIndex <;> fin_cases colIndex <;> norm_num

/-- **THE CLAW MARGIN.**  The claw `{0, 1, 2}` dominates with the Loewner margin `1/2`. -/
theorem edgeTetraDesign_claw_margin :
    (subsetSum edgeTetraDesign {0, 1, 2} - 1 - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  rw [edgeTetraDesign_claw_shift]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext rowIndex colIndex
    simp [Matrix.conjTranspose_apply]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]

/-! ## Layer 4 — the pivot picture at pivot `0` -/

/-- The Gram of the tetrahedral edge frame is one quarter of the integer Gram. -/
theorem edgeTetraFrame_gram (slotOne slotTwo : Fin 6) :
    atomGram edgeTetraFrame slotOne slotTwo = 1 / 4 * (edgeTetraRay slotOne ⬝ᵥ edgeTetraRay slotTwo) := by
  show atomGram (sqrtFrame edgeTetraWeight edgeTetraRay) slotOne slotTwo = _
  rw [atomGram_sqrtFrame, edgeTetraWeight, edgeTetraWeight, Real.mul_self_sqrt (by norm_num)]

/-- The scales of the pivot picture: `1/6` at every slot. -/
noncomputable def edgeTetraScale : Fin 6 → ℝ := fun _ => 1 / 6

/-- At pivot `0` the shifted diagonal is `1/3` and the spike weight is `1`. -/
theorem edgeTetraFrame_pivot_zero :
    atomShiftedDiag edgeTetraFrame edgeTetraScale 0 = 1 / 3
      ∧ pivotSpikeWeight edgeTetraFrame edgeTetraScale 0 = 1 := by
  simp only [atomShiftedDiag, pivotSpikeWeight, edgeTetraFrame_gram, edgeTetraScale]
  norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]

/-- **THE EXACT CELL AT PIVOT `0` THROUGH THE PAIR `{1, 2}`**, with margin `5/288`. -/
theorem edgeTetraFrame_pair_one_two_cell :
    0 < deflatedGram edgeTetraFrame edgeTetraScale 0 1 1 - edgeTetraScale 1
      ∧ 0 < deflatedGram edgeTetraFrame edgeTetraScale 0 2 2 - edgeTetraScale 2
      ∧ (deflatedGram edgeTetraFrame edgeTetraScale 0 1 1 - edgeTetraScale 1)
          * (deflatedGram edgeTetraFrame edgeTetraScale 0 2 2 - edgeTetraScale 2)
        - deflatedGram edgeTetraFrame edgeTetraScale 0 1 2 ^ 2 = 5 / 288 := by
  simp only [deflatedGram, atomShiftedDiag, edgeTetraFrame_gram, edgeTetraScale]
  norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]

/-- **THE SIGN-BLIND BOUND FAILS AT PIVOT `0` THROUGH THE PAIR `{1, 2}`**, by `1/72`. -/
theorem edgeTetraFrame_pair_one_two_blind_fails :
    (deflatedGram edgeTetraFrame edgeTetraScale 0 1 1 - edgeTetraScale 1)
        * (deflatedGram edgeTetraFrame edgeTetraScale 0 2 2 - edgeTetraScale 2)
      - (|projectedGram edgeTetraFrame 0 1 2|
          + pivotSpikeWeight edgeTetraFrame edgeTetraScale 0
            * (|kernelSpike edgeTetraFrame 0 1| * |kernelSpike edgeTetraFrame 0 2|)) ^ 2
      = -(1 / 72) := by
  have hproj : |projectedGram edgeTetraFrame 0 1 2| = 1 / 8 := by
    rw [abs_of_pos]
    · simp only [projectedGram, edgeTetraFrame_gram]
      norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]
    · simp only [projectedGram, edgeTetraFrame_gram]
      norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]
  have hspike : ∀ slot, slot = 1 ∨ slot = 2 → |kernelSpike edgeTetraFrame 0 slot| = 1 / 4 := by
    rintro slot (rfl | rfl) <;>
      · rw [abs_of_pos]
        · simp only [kernelSpike, edgeTetraFrame_gram]
          norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]
        · simp only [kernelSpike, edgeTetraFrame_gram]
          norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]
  rw [hproj, hspike 1 (Or.inl rfl), hspike 2 (Or.inr rfl), edgeTetraFrame_pivot_zero.2]
  simp only [deflatedGram, atomShiftedDiag, edgeTetraFrame_gram, edgeTetraScale]
  norm_num [edgeTetraRay, dotProduct, Fin.sum_univ_three]

end Gtz
