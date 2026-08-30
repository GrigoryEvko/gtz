/-
# The two-null obstruction of adjacent weak triples

Let two triples share the pair `{a,e}` and differ by `x <-> y`.  Their
four-atom anchor is

```
  M = aa^T + ee^T + xx^T + yy^T - I.
```

When both removals are weak, their canonical null vectors are `M^-1 y` and
`M^-1 x`.  The determinant which kills a transverse split of `e` is therefore
`[e, M^-1 y, M^-1 x]`.  This module removes the inverses from that determinant:

```
  [M e, y, x] = (a.e) [a,y,x] + (|e|^2-1) [e,y,x].
```

At the classified `(5,3)` tie, one of the two brackets on the right is a
dependent triple and vanishes.  The other is independent.  Thus either a
nonzero pairing `a.e`, or strict heaviness of `e`, gives the exact two-null
split obstruction.  No chart, square root, eigenvector choice, or limiting
argument occurs here.
-/
import Gtz.Wave.DiamondNeighborhoodMirror
import Gtz.Wave.FourBlockEqualityCongruence
import Gtz.Wave.AdjacentDominatorStress
import Gtz.Ties.RankTwoTieStructure
import Gtz.Wave.NaimarkDualExistence
import Gtz.Wave.PrimitiveTieSharpTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-- The positive four-atom anchor shared by two adjacent triple removals. -/
noncomputable def adjacentFourGap
    (a e x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  atomMatrix a + atomMatrix e + atomMatrix x + atomMatrix y - 1

/-- **THE DENOMINATOR-FREE ADJACENT-SPLIT IDENTITY.** -/
theorem tripleBracket_adjacentFourGap_mulVec
    (a e x y : Fin 3 → ℝ) :
    tripleBracket (adjacentFourGap a e x y *ᵥ e) y x
      = (a ⬝ᵥ e) * tripleBracket a y x
        + (leverageOf e - 1) * tripleBracket e y x := by
  simp only [adjacentFourGap, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, atomMatrix_mulVec_eq_smul, tripleBracket_eq,
    leverageOf, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Reading one makes the two inverse images the literal null vectors of the
two adjacent removals. -/
theorem adjacentFourGap_inverse_nulls
    (a e x y : Fin 3 → ℝ)
    (hM : (adjacentFourGap a e x y).PosDef)
    (hy : y ⬝ᵥ ((adjacentFourGap a e x y)⁻¹ *ᵥ y) = 1)
    (hx : x ⬝ᵥ ((adjacentFourGap a e x y)⁻¹ *ᵥ x) = 1) :
    ((adjacentFourGap a e x y - atomMatrix y)
          *ᵥ ((adjacentFourGap a e x y)⁻¹ *ᵥ y) = 0)
      ∧ ((adjacentFourGap a e x y - atomMatrix x)
          *ᵥ ((adjacentFourGap a e x y)⁻¹ *ᵥ x) = 0) := by
  have hunit : IsUnit (adjacentFourGap a e x y).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos)
  constructor
  · rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec,
      atomMatrix_mulVec_eq_smul, hy, one_smul, sub_self]
  · rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec,
      atomMatrix_mulVec_eq_smul, hx, one_smul, sub_self]

/-- If the triple through `e` is the dependent one, the surviving term is the
pairing `a.e` times the independent bracket. -/
theorem adjacentFourGap_inverseBracket_ne_zero_of_right_dependent
    (a e x y : Fin 3 → ℝ)
    (hM : (adjacentFourGap a e x y).PosDef)
    (hdependent : tripleBracket e y x = 0)
    (hpairing : a ⬝ᵥ e ≠ 0)
    (hindependent : tripleBracket a y x ≠ 0) :
    tripleBracket e
      ((adjacentFourGap a e x y)⁻¹ *ᵥ y)
      ((adjacentFourGap a e x y)⁻¹ *ᵥ x) ≠ 0 := by
  let M := adjacentFourGap a e x y
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos)
  have hbase : tripleBracket (M *ᵥ e) y x ≠ 0 := by
    rw [show M = adjacentFourGap a e x y from rfl,
      tripleBracket_adjacentFourGap_mulVec, hdependent, mul_zero, add_zero]
    exact mul_ne_zero hpairing hindependent
  have hback : M⁻¹ *ᵥ (M *ᵥ e) = e := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  have htransport := tripleBracket_transpose_mulVec (M⁻¹)ᵀ (M *ᵥ e) y x
  rw [Matrix.transpose_transpose, hback, Matrix.det_transpose] at htransport
  rw [htransport]
  exact mul_ne_zero hbase (Matrix.isUnit_nonsing_inv_det M hunit).ne_zero

/-- If the triple through `a` is the dependent one, strict excess of `e`
multiplies the surviving independent bracket. -/
theorem adjacentFourGap_inverseBracket_ne_zero_of_left_dependent
    (a e x y : Fin 3 → ℝ)
    (hM : (adjacentFourGap a e x y).PosDef)
    (hdependent : tripleBracket a y x = 0)
    (hexcess : leverageOf e - 1 ≠ 0)
    (hindependent : tripleBracket e y x ≠ 0) :
    tripleBracket e
      ((adjacentFourGap a e x y)⁻¹ *ᵥ y)
      ((adjacentFourGap a e x y)⁻¹ *ᵥ x) ≠ 0 := by
  let M := adjacentFourGap a e x y
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos)
  have hbase : tripleBracket (M *ᵥ e) y x ≠ 0 := by
    rw [show M = adjacentFourGap a e x y from rfl,
      tripleBracket_adjacentFourGap_mulVec, hdependent, mul_zero, zero_add]
    exact mul_ne_zero hexcess hindependent
  have hback : M⁻¹ *ᵥ (M *ᵥ e) = e := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  have htransport := tripleBracket_transpose_mulVec (M⁻¹)ᵀ (M *ᵥ e) y x
  rw [Matrix.transpose_transpose, hback, Matrix.det_transpose] at htransport
  rw [htransport]
  exact mul_ne_zero hbase (Matrix.isUnit_nonsing_inv_det M hunit).ne_zero

/-- **THE TWO-NULL SPLIT OBSTRUCTION, PAIRING BRANCH.**  The two canonical
inverse images are null for their removals and, under the classified bracket
pattern, transverse to every nonzero split direction. -/
theorem adjacentFourGap_twoNull_obstruction_of_right_dependent
    (a e x y : Fin 3 → ℝ)
    (hM : (adjacentFourGap a e x y).PosDef)
    (hy : y ⬝ᵥ ((adjacentFourGap a e x y)⁻¹ *ᵥ y) = 1)
    (hx : x ⬝ᵥ ((adjacentFourGap a e x y)⁻¹ *ᵥ x) = 1)
    (hdependent : tripleBracket e y x = 0)
    (hpairing : a ⬝ᵥ e ≠ 0)
    (hindependent : tripleBracket a y x ≠ 0) :
    let u := (adjacentFourGap a e x y)⁻¹ *ᵥ y
    let v := (adjacentFourGap a e x y)⁻¹ *ᵥ x
    (adjacentFourGap a e x y - atomMatrix y) *ᵥ u = 0
      ∧ (adjacentFourGap a e x y - atomMatrix x) *ᵥ v = 0
      ∧ tripleBracket e u v ≠ 0 := by
  dsimp
  exact ⟨(adjacentFourGap_inverse_nulls a e x y hM hy hx).1,
    (adjacentFourGap_inverse_nulls a e x y hM hy hx).2,
    adjacentFourGap_inverseBracket_ne_zero_of_right_dependent
      a e x y hM hdependent hpairing hindependent⟩

/-- **THE TWO-NULL SPLIT OBSTRUCTION, HEAVINESS BRANCH.** -/
theorem adjacentFourGap_twoNull_obstruction_of_left_dependent
    (a e x y : Fin 3 → ℝ)
    (hM : (adjacentFourGap a e x y).PosDef)
    (hy : y ⬝ᵥ ((adjacentFourGap a e x y)⁻¹ *ᵥ y) = 1)
    (hx : x ⬝ᵥ ((adjacentFourGap a e x y)⁻¹ *ᵥ x) = 1)
    (hdependent : tripleBracket a y x = 0)
    (hexcess : leverageOf e - 1 ≠ 0)
    (hindependent : tripleBracket e y x ≠ 0) :
    let u := (adjacentFourGap a e x y)⁻¹ *ᵥ y
    let v := (adjacentFourGap a e x y)⁻¹ *ᵥ x
    (adjacentFourGap a e x y - atomMatrix y) *ᵥ u = 0
      ∧ (adjacentFourGap a e x y - atomMatrix x) *ᵥ v = 0
      ∧ tripleBracket e u v ≠ 0 := by
  dsimp
  exact ⟨(adjacentFourGap_inverse_nulls a e x y hM hy hx).1,
    (adjacentFourGap_inverse_nulls a e x y hM hy hx).2,
    adjacentFourGap_inverseBracket_ne_zero_of_left_dependent
      a e x y hM hdependent hexcess hindependent⟩

/-! ## The design-level adjacent-dominator consumer -/

/-- **EVERY FOUR-SET OF A `(5,3)` TIE DOMINATES STRICTLY.**  Choose a sharp
rank-two dual.  Ties transport to the sharp design, every rank-two tie is
strictly all-heavy, and `allHeavy_naimarkSharpDesign_iff` translates that
strict heaviness back into strict domination of every co-atom four-set.

No primitivity hypothesis is needed. -/
theorem forall_posDef_gap_erase_of_isTie_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D) (label : Fin 5) :
    (subsetSum D (Finset.univ.erase label) - 1).PosDef := by
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 2) := exists_naimarkDual D (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N (by norm_num)
  let sharp := naimarkSharpDesign F (by norm_num : (2 : ℕ) ≤ 5)
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie F (by norm_num) htie
  have hheavy : AllHeavy sharp :=
    allHeavy_of_isTie_rankTwo sharp (by norm_num) htieSharp
  exact (allHeavy_naimarkSharpDesign_iff F (by norm_num)).mp hheavy label

/-- The label-free card-four form of the preceding theorem. -/
theorem posDef_fourSet_of_isTie_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (F : Finset (Fin 5)) (hcard : F.card = 4) :
    (subsetSum D F - 1).PosDef := by
  have hcomplCard : Fᶜ.card = 1 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  obtain ⟨omitted, hcompl⟩ := Finset.card_eq_one.mp hcomplCard
  have hF : F = Finset.univ.erase omitted := by
    ext label
    have hcomplMem : label ∈ Fᶜ ↔ label = omitted := by
      rw [hcompl]
      exact Finset.mem_singleton
    simp only [Finset.mem_compl] at hcomplMem
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  rw [hF]
  exact forall_posDef_gap_erase_of_isTie_fiveThree D htie omitted

/-- Four distinct labels expand the abstract anchor into their actual
four-set gap. -/
theorem adjacentFourGap_eq_subsetSum
    (D : WeightedDesign m 3) {a e x y : Fin m}
    (hae : a ≠ e) (hax : a ≠ x) (hay : a ≠ y)
    (hex : e ≠ x) (hey : e ≠ y) (hxy : x ≠ y) :
    adjacentFourGap (D.atom a) (D.atom e) (D.atom x) (D.atom y)
      = subsetSum D {a, e, x, y} - 1 := by
  rw [subsetSum, Finset.sum_insert (by simp [hae, hax, hay]),
    Finset.sum_insert (by simp [hex, hey]),
    Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
  simp only [adjacentFourGap]
  abel

/-- **THE DESIGN-LEVEL TWO-NULL SPLIT OBSTRUCTION.**  At a tie, let two weak
dominators share `{a,e}` and differ by `x <-> y`.  If their four-set gap is
positive definite, the tie pins the two removal readings to one.  Whenever
one of the two classified opposite triples is dependent and the surviving
coefficient is nonzero, the two actual triple gaps have null vectors `u,v`
with `[g_e,u,v] != 0`.

The disjunction is exactly the two algebraic branches above:

* `[e,y,x]=0`, `(a.e)[a,y,x] != 0`; or
* `[a,y,x]=0`, `(ell_e-1)[e,y,x] != 0`.
-/
theorem exists_adjacentDominator_twoNull_splitObstruction
    (D : WeightedDesign m 3) (htie : IsTie D)
    {a e x y : Fin m}
    (hae : a ≠ e) (hax : a ≠ x) (hay : a ≠ y)
    (hex : e ≠ x) (hey : e ≠ y) (hxy : x ≠ y)
    (hfour : (subsetSum D {a, e, x, y} - 1).PosDef)
    (hdomX : Dominates D {a, e, x})
    (hdomY : Dominates D {a, e, y})
    (hbranch :
      (tripleBracket (D.atom e) (D.atom y) (D.atom x) = 0
        ∧ D.atom a ⬝ᵥ D.atom e ≠ 0
        ∧ tripleBracket (D.atom a) (D.atom y) (D.atom x) ≠ 0)
      ∨ (tripleBracket (D.atom a) (D.atom y) (D.atom x) = 0
        ∧ leverageOf (D.atom e) - 1 ≠ 0
        ∧ tripleBracket (D.atom e) (D.atom y) (D.atom x) ≠ 0)) :
    ∃ u v : Fin 3 → ℝ,
      (subsetSum D {a, e, x} - 1) *ᵥ u = 0
        ∧ (subsetSum D {a, e, y} - 1) *ᵥ v = 0
        ∧ tripleBracket (D.atom e) u v ≠ 0 := by
  let F : Finset (Fin m) := {a, e, x, y}
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    adjacentFourGap (D.atom a) (D.atom e) (D.atom x) (D.atom y)
  have hcard : F.card = 4 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem (by simp [hae, hax, hay]),
      Finset.card_insert_of_notMem (by simp [hex, hey]),
      Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
  have haMem : a ∈ F := by simp [F]
  have heMem : e ∈ F := by simp [F]
  have hxMem : x ∈ F := by simp [F]
  have hyMem : y ∈ F := by simp [F]
  have heraseX : F.erase x = {a, e, y} := by
    ext label
    simp only [F, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have heraseY : F.erase y = {a, e, x} := by
    ext label
    simp only [F, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hMshape : M = subsetSum D F - 1 := by
    dsimp only [M, F]
    exact adjacentFourGap_eq_subsetSum D hae hax hay hex hey hxy
  have hM : M.PosDef := by rwa [hMshape]
  have hyRead : D.atom y ⬝ᵥ (M⁻¹ *ᵥ D.atom y) = 1 := by
    rw [hMshape]
    exact removal_reading_eq_one_of_isTie_of_dominates D htie hcard hfour
      hyMem (by rwa [heraseY])
  have hxRead : D.atom x ⬝ᵥ (M⁻¹ *ᵥ D.atom x) = 1 := by
    rw [hMshape]
    exact removal_reading_eq_one_of_isTie_of_dominates D htie hcard hfour
      hxMem (by rwa [heraseX])
  have hgapX : M - atomMatrix (D.atom y) = subsetSum D {a, e, x} - 1 := by
    have herase := erase_gap_eq D hyMem
    rw [heraseY] at herase
    rw [hMshape]
    exact herase.symm
  have hgapY : M - atomMatrix (D.atom x) = subsetSum D {a, e, y} - 1 := by
    have herase := erase_gap_eq D hxMem
    rw [heraseX] at herase
    rw [hMshape]
    exact herase.symm
  rcases hbranch with hright | hleft
  · have hobs := adjacentFourGap_twoNull_obstruction_of_right_dependent
      (D.atom a) (D.atom e) (D.atom x) (D.atom y) hM
      hyRead hxRead hright.1 hright.2.1 hright.2.2
    dsimp only [M] at hobs ⊢
    refine ⟨_, _, ?_, ?_, hobs.2.2⟩
    · rw [← hgapX]
      exact hobs.1
    · rw [← hgapY]
      exact hobs.2.1
  · have hobs := adjacentFourGap_twoNull_obstruction_of_left_dependent
      (D.atom a) (D.atom e) (D.atom x) (D.atom y) hM
      hyRead hxRead hleft.1 hleft.2.1 hleft.2.2
    dsimp only [M] at hobs ⊢
    refine ⟨_, _, ?_, ?_, hobs.2.2⟩
    · rw [← hgapX]
      exact hobs.1
    · rw [← hgapY]
      exact hobs.2.1

/-- **THE `(5,3)` ADJACENT SPLIT OBSTRUCTION.**  The positive four-set is now
free: every card-four subset of a `(5,3)` tie is strictly dominating.  Thus
two adjacent weak dominators plus either classified bracket branch already
produce the two transverse null directions. -/
theorem exists_adjacentDominator_twoNull_splitObstruction_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D)
    {a e x y : Fin 5}
    (hae : a ≠ e) (hax : a ≠ x) (hay : a ≠ y)
    (hex : e ≠ x) (hey : e ≠ y) (hxy : x ≠ y)
    (hdomX : Dominates D {a, e, x})
    (hdomY : Dominates D {a, e, y})
    (hbranch :
      (tripleBracket (D.atom e) (D.atom y) (D.atom x) = 0
        ∧ D.atom a ⬝ᵥ D.atom e ≠ 0
        ∧ tripleBracket (D.atom a) (D.atom y) (D.atom x) ≠ 0)
      ∨ (tripleBracket (D.atom a) (D.atom y) (D.atom x) = 0
        ∧ leverageOf (D.atom e) - 1 ≠ 0
        ∧ tripleBracket (D.atom e) (D.atom y) (D.atom x) ≠ 0)) :
    ∃ u v : Fin 3 → ℝ,
      (subsetSum D {a, e, x} - 1) *ᵥ u = 0
        ∧ (subsetSum D {a, e, y} - 1) *ᵥ v = 0
        ∧ tripleBracket (D.atom e) u v ≠ 0 := by
  have hcard : ({a, e, x, y} : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hae, hax, hay]),
      Finset.card_insert_of_notMem (by simp [hex, hey]),
      Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
  exact exists_adjacentDominator_twoNull_splitObstruction D htie
    hae hax hay hex hey hxy
    (posDef_fourSet_of_isTie_fiveThree D htie {a, e, x, y} hcard)
    hdomX hdomY hbranch

end Gtz
