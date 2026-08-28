/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# The captured-plane line kill: the collinear branch of the (6,3) endgame dies

The forced capture (`Gtz.exists_dependent_triple_of_supportLawAt`) gives a
primitive `(6,3)` tie one dependent triple `{x, y, z}`.  The three atoms of
that triple lie in one plane.  The cross product `c` of the first two atoms
is a normal of that plane.  Each outside atom splits into a SHADOW in the
plane plus a multiple of `c`.  The sibling module
`Gtz/Wave/CapturedPlaneFrame.lean` proves the frame and a trichotomy on the
three outside shadows.  This module kills the COLLINEAR horn: if the outside
shadows are pairwise parallel, the configuration is contradictory.  The
headline `Gtz.captured_line_branch_false` concludes `False`.

## The route

Step 1 (private).  No outside shadow vanishes.  A vanished shadow makes the
outside atom orthogonal to the two plane atoms `x` and `y`.  The triple
`{x, y, w}` is independent by Lemma A.  As a result it dominates, and its
gap determinant is zero at the tie.  That determinant equals
`(l_w - 1) * pairGapMinor(x, y)`.  The minor is positive and the tie is
all-heavy.  The product is then not zero.

Step 2 (`Gtz.captured_line_outside_triple_dependent`).  The outside triple
is dependent.  Each outside atom is a shadow plus a multiple of `c`.  The
bracket expands into four brackets that each contain two shadows, and the
collinear hypothesis kills each one.  Only the line hypothesis enters.

Step 2b (`Gtz.captured_line_inside_atom_off_line`).  No inside atom is
parallel to an outside shadow.  A parallel inside atom puts four atoms into
the plane of the shadow line and `c`.  The landed coplanar cap
`Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie` forbids that.

Step 3 (`Gtz.captured_line_mixed_triple_dominates`).  Every triple with two
outside labels and one inside label dominates.  Its bracket cannot vanish:
the outside triple already gives the outside pair one vanished bracket, and
Lemma A (`Gtz.false_of_two_vanishing_brackets_on_pair`) forbids a second.
The mirrored nine inside-pair triples dominate the same way, against the
dependent triple itself.  Both families reuse the support law `hlaw`.

Steps 4 thru 7 (private).  Write `E = xi . xi` and `F = c . c` with `xi` the
shadow of the reference outside label `o1`.  Set `a_i = g_i . xi` and
`b_i = g_i . (c x xi)` for the inside atoms.  Six vanished gap determinants
collapse to exact laws with two constants `beta = l_o1 - 1` and
`gamma = (b_x ^ 2 - E * F) / a_x ^ 2`:

* the inside law `b_i ^ 2 = E * F + gamma * a_i ^ 2` for the three inside
  labels, with one shared `gamma`,
* the master pair relation, for each inside pair `{i, j}`:
  `2 * (beta - E) * (gamma * a_i ^ 2 * a_j ^ 2 - a_i * b_i * a_j * b_j)
    = beta * E * (E * F + gamma * (a_i ^ 2 + a_j ^ 2))`.

Two probe readings of the dominant triples give the signs.  The probe `c` at
`{x, y, o1}` gives `beta >= E`.  The probe `c x xi` at `{o1, o2, x}` gives
`gamma >= 0`.  The master relation then forces `beta > E` and
`a_i * b_i * a_j * b_j < gamma * a_i ^ 2 * a_j ^ 2` for each pair.  But the
inside law gives `(a_i * b_i * a_j * b_j) ^ 2` strictly more than
`(gamma * a_i ^ 2 * a_j ^ 2) ^ 2`.  A nonnegative product then exceeds
`gamma * a_i ^ 2 * a_j ^ 2`, a contradiction.  All three pair products
`(a_i b_i)(a_j b_j)` are negative.  Their product is the square
`(a_x b_x a_y b_y a_z b_z) ^ 2`, and three negative reals cannot multiply
to a nonnegative total.  `False`.

## The diamond gate

[MEASURED 2026-08-28, `scratchpad` check, `mpmath` at 60 digits.  The
`(5,3)` design `Gtz.diamondDesign` carries the same shapes.  Its dependent
triple `{0, 1, 3}` is the captured plane and the labels `{2, 4}` sit
outside.  The two outside shadows are exactly parallel: the diamond sits
in the collinear branch.  All nine inside-pair determinant zeros hold, and
`beta` is consistent across the two outside labels.  The inside law and the
master relation hold EXACTLY on the pair `{1, 3}`, with
`W_1 * W_3 = a_1 b_1 a_3 b_3 < 0`, `beta - E = 3/2`, `gamma = 10`.  In unit
frame the constants read `beta_hat = 2`, `gamma_hat = 2`,
`a_i ^ 2 = 3/4`, `b_i ^ 2 = 5/2`, `nu ^ 2 = 5/2`, pair minor `2` — the hand
record to the digit.  The diamond ESCAPES the kill because its second
dependent triple `{0, 2, 4}` deletes the outside-pair law at the inside
label `0`: the laws hold at `{1, 3}` only, and one negative pair is
consistent.  At `(6,3)` Lemma A restores all three pairs, and the sign trap
closes.]
-/
import Gtz.Wave.TieSignLaw
import Gtz.Wave.KOneTransverse
import Gtz.Wave.NullRowClosed
import Gtz.Wave.PairMinorBudget
import Gtz.Design.SphereExistence
import Gtz.LinAlg.PlaneTwoForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

/-! ## 1. The identity kit -/

/-- The product of two brackets with a shared rear pair is a Gram
determinant.  This is the polarized form of
`Gtz.sq_tripleBracket_eq_gramDet`, with two different front slots. -/
private theorem tripleBracket_mul_shared (a b n t : Fin 3 → ℝ) :
    tripleBracket a n t * tripleBracket b n t
      = (a ⬝ᵥ b) * ((n ⬝ᵥ n) * (t ⬝ᵥ t) - (n ⬝ᵥ t) ^ 2)
        - (a ⬝ᵥ n) * ((b ⬝ᵥ n) * (t ⬝ᵥ t) - (n ⬝ᵥ t) * (b ⬝ᵥ t))
        + (a ⬝ᵥ t) * ((b ⬝ᵥ n) * (n ⬝ᵥ t) - (n ⬝ᵥ n) * (b ⬝ᵥ t)) := by
  simp only [tripleBracket_eq, dotProduct, Fin.sum_univ_three]
  ring

/-- A bracket of three vectors on one line modulo one common direction
vanishes.  The bracket expands into four brackets, and each one reads a
vanished cross product of two line vectors. -/
private theorem lineShift_bracket_zero {su sv sw n : Fin 3 → ℝ} (pu pv pw : ℝ)
    (huv : crossProduct su sv = 0) (huw : crossProduct su sw = 0)
    (hvw : crossProduct sv sw = 0) :
    tripleBracket (su + pu • n) (sv + pv • n) (sw + pw • n) = 0 := by
  have hz1 : tripleBracket su sv sw = 0 := by
    rw [← cross_dot_erased_eq_bracket, hvw, dotProduct_zero]
  have hz2 : tripleBracket su sv n = 0 := by
    rw [← tripleBracket_cyclic, ← cross_dot_erased_eq_bracket, huv, dotProduct_zero]
  have hz3 : tripleBracket su n sw = 0 := by
    rw [tripleBracket_swapRight, ← tripleBracket_cyclic,
      ← cross_dot_erased_eq_bracket, huw, dotProduct_zero, neg_zero]
  have hz4 : tripleBracket n sv sw = 0 := by
    rw [← cross_dot_erased_eq_bracket, hvw, dotProduct_zero]
  have hexpand : tripleBracket (su + pu • n) (sv + pv • n) (sw + pw • n)
      = tripleBracket su sv sw + pw * tripleBracket su sv n
        + pv * tripleBracket su n sw + pu * tripleBracket n sv sw := by
    simp only [tripleBracket_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hexpand, hz1, hz2, hz3, hz4]
  ring

/-! ## 2. Step 1: no outside shadow vanishes -/

/-- **The shadow of an outside atom does not vanish.**  A vanished shadow
puts the outside atom on the normal axis, and the atom then reads zero
against the two front plane atoms.  The triple `{x, y, w}` dominates by the
support law, and its gap determinant is zero at the tie.  It collapses to
`(l_w - 1)` against the positive pair minor of `{x, y}`, and the all-heavy
law refuses `l_w = 1`. -/
private theorem capturedLine_shadow_ne_zero (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    (hminor : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0)
    {w : Fin 6} (hw : w ∉ ({x, y, z} : Finset (Fin 6))) :
    D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
        (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
      crossProduct (D.atom x) (D.atom y) ≠ 0 := by
  have hxw : x ≠ w := by rintro rfl; exact hw (Finset.mem_insert_self _ _)
  have hyw : y ≠ w := by rintro rfl; exact hw (by simp)
  have hzw : z ≠ w := by rintro rfl; exact hw (by simp)
  intro hzero
  have hpar : D.atom w = ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
      (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
        crossProduct (D.atom x) (D.atom y) := sub_eq_zero.mp hzero
  have hxw0 : D.atom x ⬝ᵥ D.atom w = 0 := by
    rw [hpar, dotProduct_smul, smul_eq_mul, cross_dot_left, mul_zero]
  have hyw0 : D.atom y ⬝ᵥ D.atom w = 0 := by
    rw [hpar, dotProduct_smul, smul_eq_mul, cross_dot_right, mul_zero]
  have hbr : tripleBracket (D.atom x) (D.atom y) (D.atom w) ≠ 0 := fun h0 =>
    false_of_two_vanishing_brackets_on_pair D hprim htie hxy hxz hxw hyz hyw hzw hdep h0
  have hdet0 := gapDet_eq_zero_of_dominates_of_isTie D htie
    (card_triple_eq hxy hxw hyw) (hlaw x y w hxy hxw hyw hbr)
  rw [subsetSum_gapDet_eq_tripleGapDet D x y w hxy hxw hyw, tripleGapDet,
    hxw0, hyw0] at hdet0
  have hMxy := hminor x y hxy
  rw [pairGapMinor] at hMxy
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie w
  have hprod : (leverageOf (D.atom w) - 1)
      * ((leverageOf (D.atom x) - 1) * (leverageOf (D.atom y) - 1)
        - (D.atom x ⬝ᵥ D.atom y) ^ 2) = 0 := by
    linear_combination hdet0
  exact absurd hprod (ne_of_gt (mul_pos (by linarith) hMxy))

/-! ## 3. Step 2: the outside triple is dependent -/

/-- **THE OUTSIDE TRIPLE IS DEPENDENT.**  On the collinear branch the three
outside atoms lie in the plane of the shadow line and the normal axis, and
their bracket vanishes.  Only the line hypothesis enters: no tie, no
primitivity, no support law. -/
theorem captured_line_outside_triple_dependent (D : WeightedDesign 6 3)
    {x y z : Fin 6}
    (hline : ∀ v w : Fin 6, v ∉ ({x, y, z} : Finset (Fin 6)) →
      w ∉ ({x, y, z} : Finset (Fin 6)) →
        crossProduct
          (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y))
          (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y)) = 0)
    {p q r : Fin 6} (hp : p ∉ ({x, y, z} : Finset (Fin 6)))
    (hq : q ∉ ({x, y, z} : Finset (Fin 6)))
    (hr : r ∉ ({x, y, z} : Finset (Fin 6))) :
    tripleBracket (D.atom p) (D.atom q) (D.atom r) = 0 := by
  have hdecomp : ∀ w : Fin 6, D.atom w
      = (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y))
        + ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
          crossProduct (D.atom x) (D.atom y) := fun w => (sub_add_cancel _ _).symm
  rw [hdecomp p, hdecomp q, hdecomp r]
  exact lineShift_bracket_zero _ _ _ (hline p q hp hq) (hline p r hp hr) (hline q r hq hr)

/-! ## 4. Step 2b: the inside atoms leave the shadow line -/

/-- **NO INSIDE ATOM IS PARALLEL TO AN OUTSIDE SHADOW.**  A parallel inside
atom lies on the intersection line of the captured plane and the outside
plane.  Then the three outside atoms and this inside atom share the plane
with normal `crossProduct` of the shadow and the axis, against the landed
coplanar cap. -/
theorem captured_line_inside_atom_off_line (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    (hminor : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0)
    (hline : ∀ v w : Fin 6, v ∉ ({x, y, z} : Finset (Fin 6)) →
      w ∉ ({x, y, z} : Finset (Fin 6)) →
        crossProduct
          (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y))
          (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y)) = 0)
    {i v : Fin 6} (hi : i ∈ ({x, y, z} : Finset (Fin 6)))
    (hv : v ∉ ({x, y, z} : Finset (Fin 6))) :
    crossProduct (D.atom i)
      (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
        crossProduct (D.atom x) (D.atom y)) ≠ 0 := by
  intro hcross
  have hcne : crossProduct (D.atom x) (D.atom y) ≠ 0 := by
    rw [← bracketNormal_eq_crossProduct]
    exact bracketNormal_atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprim x y hxy
  have hF : 0 < crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y) :=
    dotProduct_self_pos hcne
  have hsvne : D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
      (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
        crossProduct (D.atom x) (D.atom y) ≠ 0 :=
    capturedLine_shadow_ne_zero D htie hprim hlaw hminor hxy hxz hyz hdep hv
  have hgine : D.atom i ≠ 0 :=
    atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprim i
  obtain ⟨ρ0, hρ0⟩ := eq_smul_of_crossProduct_eq_zero hgine hcross
  -- the plane normal of the outside plane
  have hsvc : (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
      (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
        crossProduct (D.atom x) (D.atom y)) ⬝ᵥ crossProduct (D.atom x) (D.atom y) = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul,
      div_mul_cancel₀ _ (ne_of_gt hF), sub_self]
  have hnn : crossProduct
        (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y)) (crossProduct (D.atom x) (D.atom y))
      ⬝ᵥ crossProduct
        (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y)) (crossProduct (D.atom x) (D.atom y))
      = leverageOf (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y))
          * leverageOf (crossProduct (D.atom x) (D.atom y)) - 0 ^ 2 := by
    rw [← crossNormSq_eq_crossProduct_dotProduct, crossNormSq_eq_leverage_mul_sub_sq, hsvc]
  have hnpos : 0 < crossProduct
        (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y)) (crossProduct (D.atom x) (D.atom y))
      ⬝ᵥ crossProduct
        (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y)) (crossProduct (D.atom x) (D.atom y)) := by
    rw [hnn]
    have h1 : 0 < leverageOf (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
        (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
          crossProduct (D.atom x) (D.atom y)) := by
      rw [← dotProduct_self_eq_leverage]
      exact dotProduct_self_pos hsvne
    have h2 : 0 < leverageOf (crossProduct (D.atom x) (D.atom y)) := by
      rw [← dotProduct_self_eq_leverage]
      exact hF
    nlinarith [h1, h2]
  have hnne : crossProduct
      (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
        (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
          crossProduct (D.atom x) (D.atom y)) (crossProduct (D.atom x) (D.atom y)) ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hnpos
    exact lt_irrefl 0 hnpos
  -- every outside atom reads zero on the normal
  have hout : ∀ w : Fin 6, w ∉ ({x, y, z} : Finset (Fin 6)) →
      D.atom w ⬝ᵥ crossProduct
        (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y)) (crossProduct (D.atom x) (D.atom y)) = 0 := by
    intro w hwmem
    obtain ⟨ρ, hρ⟩ := eq_smul_of_crossProduct_eq_zero hsvne (hline v w hv hwmem)
    have hdw : D.atom w = ρ • (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
        (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
          crossProduct (D.atom x) (D.atom y))
        + ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
          crossProduct (D.atom x) (D.atom y) := by
      rw [← hρ]
      exact (sub_add_cancel _ _).symm
    rw [hdw, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      cross_dot_left, cross_dot_right, mul_zero, mul_zero, add_zero]
  -- the inside atom reads zero on the normal
  have hiread : D.atom i ⬝ᵥ crossProduct
      (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
        (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
          crossProduct (D.atom x) (D.atom y)) (crossProduct (D.atom x) (D.atom y)) = 0 := by
    rw [hρ0, cross_smul_left, dotProduct_smul, cross_dot_left, smul_eq_mul, mul_zero]
  -- the four coplanar labels
  have hcompl : (({x, y, z} : Finset (Fin 6))ᶜ).card = 3 := by
    rw [Finset.card_compl, card_triple_eq hxy hxz hyz, Fintype.card_fin]
  obtain ⟨o1, o2, o3, h12, h13, h23, hoeq⟩ := Finset.card_eq_three.mp hcompl
  have ho1 : o1 ∉ ({x, y, z} : Finset (Fin 6)) := by
    refine Finset.mem_compl.mp ?_
    rw [hoeq]
    exact Finset.mem_insert_self _ _
  have ho2 : o2 ∉ ({x, y, z} : Finset (Fin 6)) := by
    refine Finset.mem_compl.mp ?_
    rw [hoeq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ho3 : o3 ∉ ({x, y, z} : Finset (Fin 6)) := by
    refine Finset.mem_compl.mp ?_
    rw [hoeq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ho1i : o1 ≠ i := by rintro rfl; exact ho1 hi
  have ho2i : o2 ≠ i := by rintro rfl; exact ho2 hi
  have ho3i : o3 ≠ i := by rintro rfl; exact ho3 hi
  have hcop : ∀ label ∈ ({o1, o2, o3, i} : Finset (Fin 6)),
      D.atom label ⬝ᵥ crossProduct
        (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y)) (crossProduct (D.atom x) (D.atom y)) = 0 := by
    intro label hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl | rfl | rfl
    · exact hout label ho1
    · exact hout label ho2
    · exact hout label ho3
    · exact hiread
  have hbound := card_coplanar_le_three_of_isPrimitiveDesign_of_isTie D hprim htie
    ({o1, o2, o3, i} : Finset (Fin 6)) hnne hcop
  have hcard4 : ({o1, o2, o3, i} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, ho1i]),
      Finset.card_insert_of_notMem (by simp [h23, ho2i]),
      Finset.card_insert_of_notMem (by simp [ho3i]), Finset.card_singleton]
  omega

/-! ## 5. Step 3: the mirrored dominations -/

/-- **AN OUTSIDE PAIR PLUS AN INSIDE ATOM DOMINATES.**  The outside triple
gives the outside pair one vanished bracket, and Lemma A forbids a second
one on the same pair.  So the mixed bracket is nonzero and the support law
fires. -/
theorem captured_line_mixed_triple_dominates (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hline : ∀ v w : Fin 6, v ∉ ({x, y, z} : Finset (Fin 6)) →
      w ∉ ({x, y, z} : Finset (Fin 6)) →
        crossProduct
          (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y))
          (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y)) = 0)
    {v w i : Fin 6} (hv : v ∉ ({x, y, z} : Finset (Fin 6)))
    (hw : w ∉ ({x, y, z} : Finset (Fin 6))) (hvw : v ≠ w)
    (hi : i ∈ ({x, y, z} : Finset (Fin 6))) :
    Dominates D ({v, w, i} : Finset (Fin 6)) := by
  have hvi : v ≠ i := by rintro rfl; exact hv hi
  have hwi : w ≠ i := by rintro rfl; exact hw hi
  have hcompl : (({x, y, z} : Finset (Fin 6))ᶜ).card = 3 := by
    rw [Finset.card_compl, card_triple_eq hxy hxz hyz, Fintype.card_fin]
  have hsub : ({v, w} : Finset (Fin 6)) ⊆ ({x, y, z} : Finset (Fin 6))ᶜ := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_compl.mpr hv
    · rw [Finset.mem_singleton] at ha
      subst ha
      exact Finset.mem_compl.mpr hw
  have hnonempty : ((({x, y, z} : Finset (Fin 6))ᶜ) \ ({v, w} : Finset (Fin 6))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcompl,
      Finset.card_pair hvw]
    norm_num
  obtain ⟨u, hu⟩ := hnonempty
  rw [Finset.mem_sdiff] at hu
  obtain ⟨humem, hunotvw⟩ := hu
  have hu' : u ∉ ({x, y, z} : Finset (Fin 6)) := Finset.mem_compl.mp humem
  have huv : u ≠ v := by rintro rfl; exact hunotvw (Finset.mem_insert_self _ _)
  have huw : u ≠ w := by rintro rfl; exact hunotvw (by simp)
  have hui : u ≠ i := by rintro rfl; exact hu' hi
  have hdep3 : tripleBracket (D.atom v) (D.atom w) (D.atom u) = 0 :=
    captured_line_outside_triple_dependent D hline hv hw hu'
  have hbr : tripleBracket (D.atom v) (D.atom w) (D.atom i) ≠ 0 := fun h0 =>
    false_of_two_vanishing_brackets_on_pair D hprim htie hvw huv.symm hvi huw.symm hwi hui
      hdep3 h0
  exact hlaw v w i hvw hvi hwi hbr

/-- An inside pair plus an outside atom dominates.  The dependent triple
gives the inside pair one vanished bracket, and Lemma A forbids a second
one.  This is the Lane A family, here as a private step. -/
private theorem capturedLine_inside_pair_dominates (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0)
    {i j w : Fin 6} (hij : i ≠ j) (hi : i ∈ ({x, y, z} : Finset (Fin 6)))
    (hj : j ∈ ({x, y, z} : Finset (Fin 6)))
    (hw : w ∉ ({x, y, z} : Finset (Fin 6))) :
    Dominates D ({i, j, w} : Finset (Fin 6)) := by
  have hxw : x ≠ w := by rintro rfl; exact hw (Finset.mem_insert_self _ _)
  have hyw : y ≠ w := by rintro rfl; exact hw (by simp)
  have hzw : z ≠ w := by rintro rfl; exact hw (by simp)
  have hiw : i ≠ w := by rintro rfl; exact hw hi
  have hjw : j ≠ w := by rintro rfl; exact hw hj
  have hd4 : tripleBracket (D.atom z) (D.atom x) (D.atom y) = 0 := by
    rw [tripleBracket_cyclic]
    exact hdep
  have hd5 : tripleBracket (D.atom y) (D.atom z) (D.atom x) = 0 := by
    rw [tripleBracket_cyclic]
    exact hd4
  have hd2 : tripleBracket (D.atom y) (D.atom x) (D.atom z) = 0 := by
    rw [tripleBracket_swapLeft, hdep, neg_zero]
  have hd3 : tripleBracket (D.atom x) (D.atom z) (D.atom y) = 0 := by
    rw [tripleBracket_swapRight, hdep, neg_zero]
  have hd6 : tripleBracket (D.atom z) (D.atom y) (D.atom x) = 0 := by
    rw [tripleBracket_swapLeft, hd5, neg_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  have key : tripleBracket (D.atom i) (D.atom j) (D.atom w) ≠ 0 := by
    intro h0
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact hij rfl
    · exact false_of_two_vanishing_brackets_on_pair D hprim htie
        hxy hxz hxw hyz hyw hzw hdep h0
    · exact false_of_two_vanishing_brackets_on_pair D hprim htie
        hxz hxy hxw hyz.symm hzw hyw hd3 h0
    · exact false_of_two_vanishing_brackets_on_pair D hprim htie
        hxy.symm hyz hyw hxz hxw hzw hd2 h0
    · exact hij rfl
    · exact false_of_two_vanishing_brackets_on_pair D hprim htie
        hyz hxy.symm hyw hxz.symm hzw hxw hd5 h0
    · exact false_of_two_vanishing_brackets_on_pair D hprim htie
        hxz.symm hyz.symm hzw hxy hxw hyw hd4 h0
    · exact false_of_two_vanishing_brackets_on_pair D hprim htie
        hyz.symm hxz.symm hzw hxy.symm hyw hxw hd6 h0
    · exact hij rfl
  exact hlaw i j w hij hiw hjw key

/-! ## 6. The scalar endgame -/

/-- **THE MASTER PAIR RELATION.**  One inside-pair determinant zero, the two
excess laws, the mixed reading and the transverse product collapse to one
exact relation between the pair product `a_i b_i a_j b_j` and the constants.
The certificate is exact and machine-checked. -/
private theorem capturedLine_master_relation (E F γ β Li Lj m ai aj bi bj : ℝ)
    (hF : F ≠ 0)
    (hAi : E * F * (Li - 1) = (F + γ) * ai ^ 2)
    (hAj : E * F * (Lj - 1) = (F + γ) * aj ^ 2)
    (hm : E * F * m = F * (ai * aj) + bi * bj)
    (hCC : bi ^ 2 * bj ^ 2 = (E * F + γ * ai ^ 2) * (E * F + γ * aj ^ 2))
    (hK : (Li - 1) * aj ^ 2 + (Lj - 1) * ai ^ 2 - 2 * m * ai * aj
      = β * ((Li - 1) * (Lj - 1) - m ^ 2)) :
    2 * (β - E) * (γ * (ai ^ 2 * aj ^ 2) - ai * bi * (aj * bj))
      = β * E * (E * F + γ * (ai ^ 2 + aj ^ 2)) := by
  have hCF : (2 * (β - E) * (γ * (ai ^ 2 * aj ^ 2) - ai * bi * (aj * bj))) * F
      = (β * E * (E * F + γ * (ai ^ 2 + aj ^ 2))) * F := by
    linear_combination (-(E * F) ^ 2) * hK
      + (E * F * aj ^ 2 - β * (E * F * (Lj - 1))) * hAi
      + (E * F * ai ^ 2 - β * ((F + γ) * ai ^ 2)) * hAj
      + (-(2 * E * F * (ai * aj)) + β * (E * F * m + (F * (ai * aj) + bi * bj))) * hm
      + β * hCC
  exact mul_right_cancel₀ hF hCF

/-- **THE SIGN TRAP.**  Under the master relation with `beta >= E` and
`gamma >= 0`, the pair product `p bp q bq` is negative.  The right side is
positive, and the gap `gamma p ^ 2 q ^ 2 - p bp q bq` is then positive.
The two transverse laws square the product STRICTLY above the gap
threshold.  A nonnegative product is not possible. -/
private theorem capturedLine_pair_product_neg (E F γ β p q bp bq : ℝ)
    (hE : 0 < E) (hF : 0 < F) (hγ0 : 0 ≤ γ) (hβ : 0 < β) (hβE : E ≤ β)
    (hp2 : 0 < p ^ 2) (hq2 : 0 < q ^ 2)
    (hbp : bp ^ 2 = E * F + γ * p ^ 2) (hbq : bq ^ 2 = E * F + γ * q ^ 2)
    (hC : 2 * (β - E) * (γ * (p ^ 2 * q ^ 2) - p * bp * (q * bq))
      = β * E * (E * F + γ * (p ^ 2 + q ^ 2))) :
    p * bp * (q * bq) < 0 := by
  have hEF : 0 < E * F := mul_pos hE hF
  have hS : 0 ≤ γ * (p ^ 2 + q ^ 2) := mul_nonneg hγ0 (by positivity)
  have hRpos : 0 < β * E * (E * F + γ * (p ^ 2 + q ^ 2)) :=
    mul_pos (mul_pos hβ hE) (by linarith)
  have hfac : 0 < (β - E) * (γ * (p ^ 2 * q ^ 2) - p * bp * (q * bq)) := by
    nlinarith [hC, hRpos]
  have hgap : 0 < γ * (p ^ 2 * q ^ 2) - p * bp * (q * bq) := by
    rcases mul_pos_iff.mp hfac with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact absurd h1 (not_lt.mpr (by linarith))
  by_contra hcon
  push Not at hcon
  have hWsq : (p * bp * (q * bq)) ^ 2 = p ^ 2 * q ^ 2 * (bp ^ 2 * bq ^ 2) := by
    ring
  rw [hbp, hbq] at hWsq
  have hprodpos : 0 ≤ (γ * (p ^ 2 * q ^ 2) - p * bp * (q * bq))
      * (γ * (p ^ 2 * q ^ 2) + p * bp * (q * bq)) :=
    mul_nonneg (le_of_lt hgap)
      (add_nonneg (mul_nonneg hγ0 (by positivity)) hcon)
  have hdiff : 0 ≤ (γ * (p ^ 2 * q ^ 2)) ^ 2 - (p * bp * (q * bq)) ^ 2 := by
    calc (0:ℝ) ≤ (γ * (p ^ 2 * q ^ 2) - p * bp * (q * bq))
        * (γ * (p ^ 2 * q ^ 2) + p * bp * (q * bq)) := hprodpos
      _ = (γ * (p ^ 2 * q ^ 2)) ^ 2 - (p * bp * (q * bq)) ^ 2 := by ring
  rw [hWsq] at hdiff
  have hkey : (γ * (p ^ 2 * q ^ 2)) ^ 2
      - p ^ 2 * q ^ 2 * ((E * F + γ * p ^ 2) * (E * F + γ * q ^ 2))
      = -(p ^ 2 * q ^ 2 * (E * F * (E * F)))
        - p ^ 2 * q ^ 2 * (E * F) * (γ * (p ^ 2 + q ^ 2)) := by
    ring
  rw [hkey] at hdiff
  linarith [mul_pos (mul_pos hp2 hq2) (mul_pos hEF hEF),
    mul_nonneg (mul_nonneg (le_of_lt (mul_pos hp2 hq2)) (le_of_lt hEF))
      (mul_nonneg hγ0 (by positivity : (0:ℝ) ≤ p ^ 2 + q ^ 2))]

/-- **THE SCALAR KILL.**  The six vanished gap determinants of the frame,
the two probe floors, the all-heavy floors and the outside pair minor are
contradictory.  The route: the outside-pair equations force the three
readings `a` nonzero and one shared ratio.  The inside law
`b ^ 2 = E * F + gamma * a ^ 2` follows with one `gamma >= 0`.  Each
inside-pair equation collapses to the master relation with
`beta = L1 - 1 >= E`, and every pair product `a_i b_i a_j b_j` is
negative.
Three negative pair products multiply to the square
`(a_x b_x a_y b_y a_z b_z) ^ 2`, a contradiction. -/
private theorem capturedLine_scalar_kill
    (E F r2 ax ay az bx by' bz Lx Ly Lz L1 L2 mxy mxz myz G : ℝ)
    (hE : 0 < E) (hF : 0 < F)
    (hT6x : E * F * Lx = F * ax ^ 2 + bx ^ 2)
    (hT6y : E * F * Ly = F * ay ^ 2 + by' ^ 2)
    (hT6z : E * F * Lz = F * az ^ 2 + bz ^ 2)
    (hT7xy : E * F * mxy = F * (ax * ay) + bx * by')
    (hT7xz : E * F * mxz = F * (ax * az) + bx * bz)
    (hT7yz : E * F * myz = F * (ay * az) + by' * bz)
    (hZ1 : (Lx - 1) * (Ly - 1) * (L1 - 1) - (Lx - 1) * ay ^ 2 - (Ly - 1) * ax ^ 2
      - (L1 - 1) * mxy ^ 2 + 2 * mxy * ax * ay = 0)
    (hZ2 : (Lx - 1) * (Lz - 1) * (L1 - 1) - (Lx - 1) * az ^ 2 - (Lz - 1) * ax ^ 2
      - (L1 - 1) * mxz ^ 2 + 2 * mxz * ax * az = 0)
    (hZ3 : (Ly - 1) * (Lz - 1) * (L1 - 1) - (Ly - 1) * az ^ 2 - (Lz - 1) * ay ^ 2
      - (L1 - 1) * myz ^ 2 + 2 * myz * ay * az = 0)
    (hZ4 : (L1 - 1) * (L2 - 1) * (Lx - 1) - (L1 - 1) * (r2 * ax) ^ 2 - (L2 - 1) * ax ^ 2
      - (Lx - 1) * G ^ 2 + 2 * G * ax * (r2 * ax) = 0)
    (hZ5 : (L1 - 1) * (L2 - 1) * (Ly - 1) - (L1 - 1) * (r2 * ay) ^ 2 - (L2 - 1) * ay ^ 2
      - (Ly - 1) * G ^ 2 + 2 * G * ay * (r2 * ay) = 0)
    (hZ6 : (L1 - 1) * (L2 - 1) * (Lz - 1) - (L1 - 1) * (r2 * az) ^ 2 - (L2 - 1) * az ^ 2
      - (Lz - 1) * G ^ 2 + 2 * G * az * (r2 * az) = 0)
    (hL1E : E + 1 ≤ L1) (hbx : E * F ≤ bx ^ 2)
    (hLx : 1 < Lx) (hLy : 1 < Ly) (hLz : 1 < Lz)
    (hM12 : 0 < (L1 - 1) * (L2 - 1) - G ^ 2) : False := by
  -- the outside-pair keys
  have hkx : (Lx - 1) * ((L1 - 1) * (L2 - 1) - G ^ 2)
      = ax ^ 2 * ((L1 - 1) * r2 ^ 2 + (L2 - 1) - 2 * G * r2) := by
    linear_combination hZ4
  have hky : (Ly - 1) * ((L1 - 1) * (L2 - 1) - G ^ 2)
      = ay ^ 2 * ((L1 - 1) * r2 ^ 2 + (L2 - 1) - 2 * G * r2) := by
    linear_combination hZ5
  have hkz : (Lz - 1) * ((L1 - 1) * (L2 - 1) - G ^ 2)
      = az ^ 2 * ((L1 - 1) * r2 ^ 2 + (L2 - 1) - 2 * G * r2) := by
    linear_combination hZ6
  have hax2 : 0 < ax ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h0 : ax ^ 2 = 0 := le_antisymm hcon (sq_nonneg ax)
    have hK : 0 < (Lx - 1) * ((L1 - 1) * (L2 - 1) - G ^ 2) :=
      mul_pos (by linarith) hM12
    rw [hkx, h0, zero_mul] at hK
    exact lt_irrefl 0 hK
  have hay2 : 0 < ay ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h0 : ay ^ 2 = 0 := le_antisymm hcon (sq_nonneg ay)
    have hK : 0 < (Ly - 1) * ((L1 - 1) * (L2 - 1) - G ^ 2) :=
      mul_pos (by linarith) hM12
    rw [hky, h0, zero_mul] at hK
    exact lt_irrefl 0 hK
  have haz2 : 0 < az ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h0 : az ^ 2 = 0 := le_antisymm hcon (sq_nonneg az)
    have hK : 0 < (Lz - 1) * ((L1 - 1) * (L2 - 1) - G ^ 2) :=
      mul_pos (by linarith) hM12
    rw [hkz, h0, zero_mul] at hK
    exact lt_irrefl 0 hK
  -- the shared inside ratio
  have hcrossxy : (Lx - 1) * ay ^ 2 = (Ly - 1) * ax ^ 2 := by
    have hmm : ((L1 - 1) * (L2 - 1) - G ^ 2)
        * ((Lx - 1) * ay ^ 2 - (Ly - 1) * ax ^ 2) = 0 := by
      linear_combination ay ^ 2 * hkx - ax ^ 2 * hky
    rcases mul_eq_zero.mp hmm with h | h
    · exact absurd h (ne_of_gt hM12)
    · exact sub_eq_zero.mp h
  have hcrossxz : (Lx - 1) * az ^ 2 = (Lz - 1) * ax ^ 2 := by
    have hmm : ((L1 - 1) * (L2 - 1) - G ^ 2)
        * ((Lx - 1) * az ^ 2 - (Lz - 1) * ax ^ 2) = 0 := by
      linear_combination az ^ 2 * hkx - ax ^ 2 * hkz
    rcases mul_eq_zero.mp hmm with h | h
    · exact absurd h (ne_of_gt hM12)
    · exact sub_eq_zero.mp h
  -- the transverse coefficient
  obtain ⟨γ, hγdef⟩ : ∃ g : ℝ, g = (bx ^ 2 - E * F) / ax ^ 2 := ⟨_, rfl⟩
  have hbx2 : bx ^ 2 = E * F + γ * ax ^ 2 := by
    rw [hγdef, div_mul_cancel₀ _ (ne_of_gt hax2)]
    ring
  have hγ0 : 0 ≤ γ := by
    rw [hγdef]
    exact div_nonneg (by linarith) (le_of_lt hax2)
  have hby2 : by' ^ 2 = E * F + γ * ay ^ 2 := by
    have htrans : (bx ^ 2 - E * F) * ay ^ 2 = (by' ^ 2 - E * F) * ax ^ 2 := by
      linear_combination E * F * hcrossxy - ay ^ 2 * hT6x + ax ^ 2 * hT6y
    have h2 : γ * ay ^ 2 * ax ^ 2 = (by' ^ 2 - E * F) * ax ^ 2 := by
      linear_combination htrans - ay ^ 2 * hbx2
    have h3 := mul_right_cancel₀ (ne_of_gt hax2) h2
    linarith
  have hbz2 : bz ^ 2 = E * F + γ * az ^ 2 := by
    have htrans : (bx ^ 2 - E * F) * az ^ 2 = (bz ^ 2 - E * F) * ax ^ 2 := by
      linear_combination E * F * hcrossxz - az ^ 2 * hT6x + ax ^ 2 * hT6z
    have h2 : γ * az ^ 2 * ax ^ 2 = (bz ^ 2 - E * F) * ax ^ 2 := by
      linear_combination htrans - az ^ 2 * hbx2
    have h3 := mul_right_cancel₀ (ne_of_gt hax2) h2
    linarith
  -- the excess coefficients
  have hAx : E * F * (Lx - 1) = (F + γ) * ax ^ 2 := by
    linear_combination hT6x + hbx2
  have hAy : E * F * (Ly - 1) = (F + γ) * ay ^ 2 := by
    linear_combination hT6y + hby2
  have hAz : E * F * (Lz - 1) = (F + γ) * az ^ 2 := by
    linear_combination hT6z + hbz2
  -- the transverse square products
  have hCCxy : bx ^ 2 * by' ^ 2 = (E * F + γ * ax ^ 2) * (E * F + γ * ay ^ 2) := by
    linear_combination by' ^ 2 * hbx2 + (E * F + γ * ax ^ 2) * hby2
  have hCCxz : bx ^ 2 * bz ^ 2 = (E * F + γ * ax ^ 2) * (E * F + γ * az ^ 2) := by
    linear_combination bz ^ 2 * hbx2 + (E * F + γ * ax ^ 2) * hbz2
  have hCCyz : by' ^ 2 * bz ^ 2 = (E * F + γ * ay ^ 2) * (E * F + γ * az ^ 2) := by
    linear_combination bz ^ 2 * hby2 + (E * F + γ * ay ^ 2) * hbz2
  -- the pair relations
  have hKxy : (Lx - 1) * ay ^ 2 + (Ly - 1) * ax ^ 2 - 2 * mxy * ax * ay
      = (L1 - 1) * ((Lx - 1) * (Ly - 1) - mxy ^ 2) := by
    linear_combination -hZ1
  have hKxz : (Lx - 1) * az ^ 2 + (Lz - 1) * ax ^ 2 - 2 * mxz * ax * az
      = (L1 - 1) * ((Lx - 1) * (Lz - 1) - mxz ^ 2) := by
    linear_combination -hZ2
  have hKyz : (Ly - 1) * az ^ 2 + (Lz - 1) * ay ^ 2 - 2 * myz * ay * az
      = (L1 - 1) * ((Ly - 1) * (Lz - 1) - myz ^ 2) := by
    linear_combination -hZ3
  -- the master relations and the three negative pair products
  have hβ : 0 < L1 - 1 := by linarith
  have hβE : E ≤ L1 - 1 := by linarith
  have hWxy : ax * bx * (ay * by') < 0 :=
    capturedLine_pair_product_neg E F γ (L1 - 1) ax ay bx by' hE hF hγ0 hβ hβE hax2 hay2
      hbx2 hby2
      (capturedLine_master_relation E F γ (L1 - 1) Lx Ly mxy ax ay bx by'
        (ne_of_gt hF) hAx hAy hT7xy hCCxy hKxy)
  have hWxz : ax * bx * (az * bz) < 0 :=
    capturedLine_pair_product_neg E F γ (L1 - 1) ax az bx bz hE hF hγ0 hβ hβE hax2 haz2
      hbx2 hbz2
      (capturedLine_master_relation E F γ (L1 - 1) Lx Lz mxz ax az bx bz
        (ne_of_gt hF) hAx hAz hT7xz hCCxz hKxz)
  have hWyz : ay * by' * (az * bz) < 0 :=
    capturedLine_pair_product_neg E F γ (L1 - 1) ay az by' bz hE hF hγ0 hβ hβE hay2 haz2
      hby2 hbz2
      (capturedLine_master_relation E F γ (L1 - 1) Ly Lz myz ay az by' bz
        (ne_of_gt hF) hAy hAz hT7yz hCCyz hKyz)
  -- three negative pair products cannot multiply to a square
  have hpp : 0 < ax * bx * (ay * by') * (ax * bx * (az * bz)) :=
    mul_pos_of_neg_of_neg hWxy hWxz
  have hneg : ax * bx * (ay * by') * (ax * bx * (az * bz)) * (ay * by' * (az * bz)) < 0 :=
    mul_neg_of_pos_of_neg hpp hWyz
  nlinarith [hneg, sq_nonneg (ax * bx * (ay * by') * (az * bz))]

/-- **THE VECTOR KILL.**  The frame data of the collinear branch, with the
six vanished determinants and the two probe floors, is contradictory.  The
proof expands every dot product in the orthogonal frame
`(xi, crossProduct c xi, c)` and calls the scalar kill. -/
private theorem capturedLine_vector_kill
    {gx gy gz go1 go2 ξ c : Fin 3 → ℝ} {q1 q2 r2 : ℝ}
    (hcne : c ≠ 0) (hξne : ξ ≠ 0)
    (hgo1 : go1 = ξ + q1 • c) (hgo2 : go2 = r2 • ξ + q2 • c)
    (hxc : gx ⬝ᵥ c = 0) (hyc : gy ⬝ᵥ c = 0) (hzc : gz ⬝ᵥ c = 0) (hξc : ξ ⬝ᵥ c = 0)
    (hZxy : tripleGapDet gx gy go1 = 0) (hZxz : tripleGapDet gx gz go1 = 0)
    (hZyz : tripleGapDet gy gz go1 = 0)
    (hZx : tripleGapDet go1 go2 gx = 0) (hZy : tripleGapDet go1 go2 gy = 0)
    (hZz : tripleGapDet go1 go2 gz = 0)
    (hprobeC : 0 ≤ (gx ⬝ᵥ c) ^ 2 + (gy ⬝ᵥ c) ^ 2 + (go1 ⬝ᵥ c) ^ 2 - c ⬝ᵥ c)
    (hprobeT : 0 ≤ (go1 ⬝ᵥ crossProduct c ξ) ^ 2 + (go2 ⬝ᵥ crossProduct c ξ) ^ 2
        + (gx ⬝ᵥ crossProduct c ξ) ^ 2 - crossProduct c ξ ⬝ᵥ crossProduct c ξ)
    (hLx : 1 < leverageOf gx) (hLy : 1 < leverageOf gy) (hLz : 1 < leverageOf gz)
    (hM12 : 0 < pairGapMinor go1 go2) : False := by
  have hE : 0 < ξ ⬝ᵥ ξ := dotProduct_self_pos hξne
  have hF : 0 < c ⬝ᵥ c := dotProduct_self_pos hcne
  have hcξ : c ⬝ᵥ ξ = 0 := by
    rw [dotProduct_comm]
    exact hξc
  -- the mixed dot products
  have hxgo1 : gx ⬝ᵥ go1 = gx ⬝ᵥ ξ := by
    rw [hgo1, dotProduct_add, dotProduct_smul, smul_eq_mul, hxc, mul_zero, add_zero]
  have hygo1 : gy ⬝ᵥ go1 = gy ⬝ᵥ ξ := by
    rw [hgo1, dotProduct_add, dotProduct_smul, smul_eq_mul, hyc, mul_zero, add_zero]
  have hzgo1 : gz ⬝ᵥ go1 = gz ⬝ᵥ ξ := by
    rw [hgo1, dotProduct_add, dotProduct_smul, smul_eq_mul, hzc, mul_zero, add_zero]
  have hgo1x : go1 ⬝ᵥ gx = gx ⬝ᵥ ξ := by
    rw [dotProduct_comm go1 gx]
    exact hxgo1
  have hgo1y : go1 ⬝ᵥ gy = gy ⬝ᵥ ξ := by
    rw [dotProduct_comm go1 gy]
    exact hygo1
  have hgo1z : go1 ⬝ᵥ gz = gz ⬝ᵥ ξ := by
    rw [dotProduct_comm go1 gz]
    exact hzgo1
  have hgo2x : go2 ⬝ᵥ gx = r2 * (gx ⬝ᵥ ξ) := by
    rw [hgo2, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm ξ gx, dotProduct_comm c gx, hxc, mul_zero, add_zero]
  have hgo2y : go2 ⬝ᵥ gy = r2 * (gy ⬝ᵥ ξ) := by
    rw [hgo2, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm ξ gy, dotProduct_comm c gy, hyc, mul_zero, add_zero]
  have hgo2z : go2 ⬝ᵥ gz = r2 * (gz ⬝ᵥ ξ) := by
    rw [hgo2, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm ξ gz, dotProduct_comm c gz, hzc, mul_zero, add_zero]
  have hgo1c : go1 ⬝ᵥ c = q1 * (c ⬝ᵥ c) := by
    rw [hgo1, add_dotProduct, smul_dotProduct, smul_eq_mul, hξc, zero_add]
  have hL1v : leverageOf go1 = ξ ⬝ᵥ ξ + q1 ^ 2 * (c ⬝ᵥ c) := by
    rw [← dotProduct_self_eq_leverage, hgo1]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hξc, hcξ]
    ring
  -- the transverse axis readings
  have ho1τ : go1 ⬝ᵥ crossProduct c ξ = 0 := by
    rw [hgo1, add_dotProduct, smul_dotProduct, smul_eq_mul, cross_dot_right, cross_dot_left,
      mul_zero, add_zero]
  have ho2τ : go2 ⬝ᵥ crossProduct c ξ = 0 := by
    rw [hgo2, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      cross_dot_right, cross_dot_left, mul_zero, mul_zero, add_zero]
  have hττ : crossProduct c ξ ⬝ᵥ crossProduct c ξ = (c ⬝ᵥ c) * (ξ ⬝ᵥ ξ) := by
    rw [← crossNormSq_eq_crossProduct_dotProduct, crossNormSq_eq_leverage_mul_sub_sq,
      ← dotProduct_self_eq_leverage, ← dotProduct_self_eq_leverage, hcξ]
    ring
  -- the probe floors
  have hL1E : (ξ ⬝ᵥ ξ) + 1 ≤ leverageOf go1 := by
    rw [hxc, hyc, hgo1c] at hprobeC
    rw [hL1v]
    nlinarith [hprobeC, hF]
  have hbxsq : (ξ ⬝ᵥ ξ) * (c ⬝ᵥ c) ≤ (gx ⬝ᵥ crossProduct c ξ) ^ 2 := by
    rw [ho1τ, ho2τ, hττ] at hprobeT
    nlinarith [hprobeT]
  -- the frame resolution of the plane atoms
  have hbrx : gx ⬝ᵥ crossProduct c ξ = tripleBracket gx c ξ :=
    cross_dot_erased_eq_bracket c ξ gx
  have hbry : gy ⬝ᵥ crossProduct c ξ = tripleBracket gy c ξ :=
    cross_dot_erased_eq_bracket c ξ gy
  have hbrz : gz ⬝ᵥ crossProduct c ξ = tripleBracket gz c ξ :=
    cross_dot_erased_eq_bracket c ξ gz
  have hT6x : (ξ ⬝ᵥ ξ) * (c ⬝ᵥ c) * leverageOf gx
      = (c ⬝ᵥ c) * (gx ⬝ᵥ ξ) ^ 2 + (gx ⬝ᵥ crossProduct c ξ) ^ 2 := by
    have h := tripleBracket_mul_shared gx gx c ξ
    rw [← hbrx, hxc, hcξ, dotProduct_self_eq_leverage] at h
    linear_combination -h
  have hT6y : (ξ ⬝ᵥ ξ) * (c ⬝ᵥ c) * leverageOf gy
      = (c ⬝ᵥ c) * (gy ⬝ᵥ ξ) ^ 2 + (gy ⬝ᵥ crossProduct c ξ) ^ 2 := by
    have h := tripleBracket_mul_shared gy gy c ξ
    rw [← hbry, hyc, hcξ, dotProduct_self_eq_leverage] at h
    linear_combination -h
  have hT6z : (ξ ⬝ᵥ ξ) * (c ⬝ᵥ c) * leverageOf gz
      = (c ⬝ᵥ c) * (gz ⬝ᵥ ξ) ^ 2 + (gz ⬝ᵥ crossProduct c ξ) ^ 2 := by
    have h := tripleBracket_mul_shared gz gz c ξ
    rw [← hbrz, hzc, hcξ, dotProduct_self_eq_leverage] at h
    linear_combination -h
  have hT7xy : (ξ ⬝ᵥ ξ) * (c ⬝ᵥ c) * (gx ⬝ᵥ gy)
      = (c ⬝ᵥ c) * ((gx ⬝ᵥ ξ) * (gy ⬝ᵥ ξ))
        + (gx ⬝ᵥ crossProduct c ξ) * (gy ⬝ᵥ crossProduct c ξ) := by
    have h := tripleBracket_mul_shared gx gy c ξ
    rw [← hbrx, ← hbry, hxc, hyc, hcξ] at h
    linear_combination -h
  have hT7xz : (ξ ⬝ᵥ ξ) * (c ⬝ᵥ c) * (gx ⬝ᵥ gz)
      = (c ⬝ᵥ c) * ((gx ⬝ᵥ ξ) * (gz ⬝ᵥ ξ))
        + (gx ⬝ᵥ crossProduct c ξ) * (gz ⬝ᵥ crossProduct c ξ) := by
    have h := tripleBracket_mul_shared gx gz c ξ
    rw [← hbrx, ← hbrz, hxc, hzc, hcξ] at h
    linear_combination -h
  have hT7yz : (ξ ⬝ᵥ ξ) * (c ⬝ᵥ c) * (gy ⬝ᵥ gz)
      = (c ⬝ᵥ c) * ((gy ⬝ᵥ ξ) * (gz ⬝ᵥ ξ))
        + (gy ⬝ᵥ crossProduct c ξ) * (gz ⬝ᵥ crossProduct c ξ) := by
    have h := tripleBracket_mul_shared gy gz c ξ
    rw [← hbry, ← hbrz, hyc, hzc, hcξ] at h
    linear_combination -h
  -- the six determinant equations in scalar form
  have hZ1s : (leverageOf gx - 1) * (leverageOf gy - 1) * (leverageOf go1 - 1)
      - (leverageOf gx - 1) * (gy ⬝ᵥ ξ) ^ 2 - (leverageOf gy - 1) * (gx ⬝ᵥ ξ) ^ 2
      - (leverageOf go1 - 1) * (gx ⬝ᵥ gy) ^ 2
      + 2 * (gx ⬝ᵥ gy) * (gx ⬝ᵥ ξ) * (gy ⬝ᵥ ξ) = 0 := by
    have h := hZxy
    rw [tripleGapDet, hxgo1, hygo1] at h
    linear_combination h
  have hZ2s : (leverageOf gx - 1) * (leverageOf gz - 1) * (leverageOf go1 - 1)
      - (leverageOf gx - 1) * (gz ⬝ᵥ ξ) ^ 2 - (leverageOf gz - 1) * (gx ⬝ᵥ ξ) ^ 2
      - (leverageOf go1 - 1) * (gx ⬝ᵥ gz) ^ 2
      + 2 * (gx ⬝ᵥ gz) * (gx ⬝ᵥ ξ) * (gz ⬝ᵥ ξ) = 0 := by
    have h := hZxz
    rw [tripleGapDet, hxgo1, hzgo1] at h
    linear_combination h
  have hZ3s : (leverageOf gy - 1) * (leverageOf gz - 1) * (leverageOf go1 - 1)
      - (leverageOf gy - 1) * (gz ⬝ᵥ ξ) ^ 2 - (leverageOf gz - 1) * (gy ⬝ᵥ ξ) ^ 2
      - (leverageOf go1 - 1) * (gy ⬝ᵥ gz) ^ 2
      + 2 * (gy ⬝ᵥ gz) * (gy ⬝ᵥ ξ) * (gz ⬝ᵥ ξ) = 0 := by
    have h := hZyz
    rw [tripleGapDet, hygo1, hzgo1] at h
    linear_combination h
  have hZ4s : (leverageOf go1 - 1) * (leverageOf go2 - 1) * (leverageOf gx - 1)
      - (leverageOf go1 - 1) * (r2 * (gx ⬝ᵥ ξ)) ^ 2
      - (leverageOf go2 - 1) * (gx ⬝ᵥ ξ) ^ 2
      - (leverageOf gx - 1) * (go1 ⬝ᵥ go2) ^ 2
      + 2 * (go1 ⬝ᵥ go2) * (gx ⬝ᵥ ξ) * (r2 * (gx ⬝ᵥ ξ)) = 0 := by
    have h := hZx
    rw [tripleGapDet, hgo1x, hgo2x] at h
    linear_combination h
  have hZ5s : (leverageOf go1 - 1) * (leverageOf go2 - 1) * (leverageOf gy - 1)
      - (leverageOf go1 - 1) * (r2 * (gy ⬝ᵥ ξ)) ^ 2
      - (leverageOf go2 - 1) * (gy ⬝ᵥ ξ) ^ 2
      - (leverageOf gy - 1) * (go1 ⬝ᵥ go2) ^ 2
      + 2 * (go1 ⬝ᵥ go2) * (gy ⬝ᵥ ξ) * (r2 * (gy ⬝ᵥ ξ)) = 0 := by
    have h := hZy
    rw [tripleGapDet, hgo1y, hgo2y] at h
    linear_combination h
  have hZ6s : (leverageOf go1 - 1) * (leverageOf go2 - 1) * (leverageOf gz - 1)
      - (leverageOf go1 - 1) * (r2 * (gz ⬝ᵥ ξ)) ^ 2
      - (leverageOf go2 - 1) * (gz ⬝ᵥ ξ) ^ 2
      - (leverageOf gz - 1) * (go1 ⬝ᵥ go2) ^ 2
      + 2 * (go1 ⬝ᵥ go2) * (gz ⬝ᵥ ξ) * (r2 * (gz ⬝ᵥ ξ)) = 0 := by
    have h := hZz
    rw [tripleGapDet, hgo1z, hgo2z] at h
    linear_combination h
  rw [pairGapMinor] at hM12
  exact capturedLine_scalar_kill (ξ ⬝ᵥ ξ) (c ⬝ᵥ c) r2 (gx ⬝ᵥ ξ) (gy ⬝ᵥ ξ) (gz ⬝ᵥ ξ)
    (gx ⬝ᵥ crossProduct c ξ) (gy ⬝ᵥ crossProduct c ξ) (gz ⬝ᵥ crossProduct c ξ)
    (leverageOf gx) (leverageOf gy) (leverageOf gz) (leverageOf go1) (leverageOf go2)
    (gx ⬝ᵥ gy) (gx ⬝ᵥ gz) (gy ⬝ᵥ gz) (go1 ⬝ᵥ go2)
    hE hF hT6x hT6y hT6z hT7xy hT7xz hT7yz hZ1s hZ2s hZ3s hZ4s hZ5s hZ6s
    hL1E hbxsq hLx hLy hLz hM12

/-! ## 7. The headline -/

/-- **THE COLLINEAR BRANCH IS EMPTY.**  Take a primitive `(6,3)` tie with
the support law and the strict pair minors, one dependent triple
`{x, y, z}`, and pairwise parallel outside shadows.  Then `False`.  The
outside shadows exist and are nonzero, the outside triple is dependent, the
six mixed triples through the reference outside pair dominate, and the two
probe floors feed the scalar sign trap. -/
theorem captured_line_branch_false (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hlaw : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
        Dominates D ({x, y, z} : Finset (Fin 6)))
    (hminor : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdep : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0)
    (hline : ∀ v w : Fin 6, v ∉ ({x, y, z} : Finset (Fin 6)) →
      w ∉ ({x, y, z} : Finset (Fin 6)) →
        crossProduct
          (D.atom v - ((D.atom v ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y))
          (D.atom w - ((D.atom w ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y)) = 0) :
    False := by
  -- the outside labels
  have hcompl : (({x, y, z} : Finset (Fin 6))ᶜ).card = 3 := by
    rw [Finset.card_compl, card_triple_eq hxy hxz hyz, Fintype.card_fin]
  obtain ⟨o1, o2, o3, h12, h13, h23, hoeq⟩ := Finset.card_eq_three.mp hcompl
  have ho1 : o1 ∉ ({x, y, z} : Finset (Fin 6)) := by
    refine Finset.mem_compl.mp ?_
    rw [hoeq]
    exact Finset.mem_insert_self _ _
  have ho2 : o2 ∉ ({x, y, z} : Finset (Fin 6)) := by
    refine Finset.mem_compl.mp ?_
    rw [hoeq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hxm : x ∈ ({x, y, z} : Finset (Fin 6)) := Finset.mem_insert_self _ _
  have hym : y ∈ ({x, y, z} : Finset (Fin 6)) := by simp
  have hzm : z ∈ ({x, y, z} : Finset (Fin 6)) := by simp
  have hxo1 : x ≠ o1 := by rintro rfl; exact ho1 hxm
  have hyo1 : y ≠ o1 := by rintro rfl; exact ho1 hym
  have hzo1 : z ≠ o1 := by rintro rfl; exact ho1 hzm
  have ho1x : o1 ≠ x := hxo1.symm
  have ho2x : o2 ≠ x := by rintro rfl; exact ho2 hxm
  have ho2y : o2 ≠ y := by rintro rfl; exact ho2 hym
  have ho2z : o2 ≠ z := by rintro rfl; exact ho2 hzm
  -- the six dominant triples
  have hdomxy : Dominates D ({x, y, o1} : Finset (Fin 6)) :=
    capturedLine_inside_pair_dominates D htie hprim hlaw hxy hxz hyz hdep hxy hxm hym ho1
  have hdomxz : Dominates D ({x, z, o1} : Finset (Fin 6)) :=
    capturedLine_inside_pair_dominates D htie hprim hlaw hxy hxz hyz hdep hxz hxm hzm ho1
  have hdomyz : Dominates D ({y, z, o1} : Finset (Fin 6)) :=
    capturedLine_inside_pair_dominates D htie hprim hlaw hxy hxz hyz hdep hyz hym hzm ho1
  have hdomX : Dominates D ({o1, o2, x} : Finset (Fin 6)) :=
    captured_line_mixed_triple_dominates D htie hprim hlaw hxy hxz hyz hline ho1 ho2 h12 hxm
  have hdomY : Dominates D ({o1, o2, y} : Finset (Fin 6)) :=
    captured_line_mixed_triple_dominates D htie hprim hlaw hxy hxz hyz hline ho1 ho2 h12 hym
  have hdomZ : Dominates D ({o1, o2, z} : Finset (Fin 6)) :=
    captured_line_mixed_triple_dominates D htie hprim hlaw hxy hxz hyz hline ho1 ho2 h12 hzm
  -- the six vanished determinants
  have hZxy : tripleGapDet (D.atom x) (D.atom y) (D.atom o1) = 0 := by
    have h := gapDet_eq_zero_of_dominates_of_isTie D htie
      (card_triple_eq hxy hxo1 hyo1) hdomxy
    rwa [subsetSum_gapDet_eq_tripleGapDet D x y o1 hxy hxo1 hyo1] at h
  have hZxz : tripleGapDet (D.atom x) (D.atom z) (D.atom o1) = 0 := by
    have h := gapDet_eq_zero_of_dominates_of_isTie D htie
      (card_triple_eq hxz hxo1 hzo1) hdomxz
    rwa [subsetSum_gapDet_eq_tripleGapDet D x z o1 hxz hxo1 hzo1] at h
  have hZyz : tripleGapDet (D.atom y) (D.atom z) (D.atom o1) = 0 := by
    have h := gapDet_eq_zero_of_dominates_of_isTie D htie
      (card_triple_eq hyz hyo1 hzo1) hdomyz
    rwa [subsetSum_gapDet_eq_tripleGapDet D y z o1 hyz hyo1 hzo1] at h
  have hZX : tripleGapDet (D.atom o1) (D.atom o2) (D.atom x) = 0 := by
    have h := gapDet_eq_zero_of_dominates_of_isTie D htie
      (card_triple_eq h12 ho1x ho2x) hdomX
    rwa [subsetSum_gapDet_eq_tripleGapDet D o1 o2 x h12 ho1x ho2x] at h
  have hZY : tripleGapDet (D.atom o1) (D.atom o2) (D.atom y) = 0 := by
    have h := gapDet_eq_zero_of_dominates_of_isTie D htie
      (card_triple_eq h12 hyo1.symm ho2y) hdomY
    rwa [subsetSum_gapDet_eq_tripleGapDet D o1 o2 y h12 hyo1.symm ho2y] at h
  have hZZ : tripleGapDet (D.atom o1) (D.atom o2) (D.atom z) = 0 := by
    have h := gapDet_eq_zero_of_dominates_of_isTie D htie
      (card_triple_eq h12 hzo1.symm ho2z) hdomZ
    rwa [subsetSum_gapDet_eq_tripleGapDet D o1 o2 z h12 hzo1.symm ho2z] at h
  -- the plane geometry
  have hcne : crossProduct (D.atom x) (D.atom y) ≠ 0 := by
    rw [← bracketNormal_eq_crossProduct]
    exact bracketNormal_atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprim x y hxy
  have hF : 0 < crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y) :=
    dotProduct_self_pos hcne
  have hxc : D.atom x ⬝ᵥ crossProduct (D.atom x) (D.atom y) = 0 := cross_dot_left _ _
  have hyc : D.atom y ⬝ᵥ crossProduct (D.atom x) (D.atom y) = 0 := cross_dot_right _ _
  have hzc : D.atom z ⬝ᵥ crossProduct (D.atom x) (D.atom y) = 0 := by
    rw [cross_dot_erased_eq_bracket, tripleBracket_cyclic]
    exact hdep
  have hξne : D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
      (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
        crossProduct (D.atom x) (D.atom y) ≠ 0 :=
    capturedLine_shadow_ne_zero D htie hprim hlaw hminor hxy hxz hyz hdep ho1
  have hξc : (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
      (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
        crossProduct (D.atom x) (D.atom y)) ⬝ᵥ crossProduct (D.atom x) (D.atom y) = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul,
      div_mul_cancel₀ _ (ne_of_gt hF), sub_self]
  have hgo1 : D.atom o1 = (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
      (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
        crossProduct (D.atom x) (D.atom y))
      + ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
        crossProduct (D.atom x) (D.atom y) := (sub_add_cancel _ _).symm
  obtain ⟨r2, hr2⟩ := eq_smul_of_crossProduct_eq_zero hξne (hline o1 o2 ho1 ho2)
  have hgo2 : D.atom o2
      = r2 • (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y))
        + ((D.atom o2 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
          crossProduct (D.atom x) (D.atom y) := by
    rw [← hr2]
    exact (sub_add_cancel _ _).symm
  -- the two probe floors
  have hprobeC : 0 ≤ (D.atom x ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2
      + (D.atom y ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2
      + (D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) ^ 2
      - crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y) := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdomxy).2
      (crossProduct (D.atom x) (D.atom y))
    rw [star_trivial,
      kOne_tripleGap_form D hxy hxo1 hyo1 (crossProduct (D.atom x) (D.atom y))] at hq
    exact hq
  have hprobeT : 0 ≤ (D.atom o1 ⬝ᵥ crossProduct (crossProduct (D.atom x) (D.atom y))
        (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y))) ^ 2
      + (D.atom o2 ⬝ᵥ crossProduct (crossProduct (D.atom x) (D.atom y))
          (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y))) ^ 2
      + (D.atom x ⬝ᵥ crossProduct (crossProduct (D.atom x) (D.atom y))
          (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y))) ^ 2
      - crossProduct (crossProduct (D.atom x) (D.atom y))
          (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y))
        ⬝ᵥ crossProduct (crossProduct (D.atom x) (D.atom y))
          (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y)) := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdomX).2
      (crossProduct (crossProduct (D.atom x) (D.atom y))
        (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
          (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
            crossProduct (D.atom x) (D.atom y)))
    rw [star_trivial,
      kOne_tripleGap_form D h12 ho1x ho2x
        (crossProduct (crossProduct (D.atom x) (D.atom y))
          (D.atom o1 - ((D.atom o1 ⬝ᵥ crossProduct (D.atom x) (D.atom y)) /
            (crossProduct (D.atom x) (D.atom y) ⬝ᵥ crossProduct (D.atom x) (D.atom y))) •
              crossProduct (D.atom x) (D.atom y)))] at hq
    exact hq
  -- assemble
  have hAll := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie
  exact capturedLine_vector_kill hcne hξne hgo1 hgo2 hxc hyc hzc hξc
    hZxy hZxz hZyz hZX hZY hZZ hprobeC hprobeT (hAll x) (hAll y) (hAll z)
    (hminor o1 o2 h12)

end Gtz
