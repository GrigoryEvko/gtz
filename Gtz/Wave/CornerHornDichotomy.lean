/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Design.LineClassObstructions
import Gtz.Wave.CorankOnePlanePair
import Gtz.Wave.TieStratumClassification
import Gtz.Wave.SignatureSelection
import Gtz.Wave.CornerLambdaTwo

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

/-!
# The Schur obstruction of an axis-heavy triple, and the parallel-shadow plane

The corner campaign splits the strict branch by the axis readings.  When some
inside atom reads the axis with square above one, the lift of
`Gtz.posDef_of_normalSurplus_planeCover` is armed, and only the strict Schur
cross-term stands between the tie and a strictly dominating triple.  This
module lands that fork as a theorem.

**THE OBSTRUCTION.**  At a tie, every triple that holds an atom with squared
axis reading above one carries a Schur obstruction probe: a nonzero in-plane
direction where the cross-term square REACHES the product of the two
surpluses.  If no such probe existed, the lift would make the triple a strict
dominator, and a tie holds none.

**THE COVERING FORM.**  Rank-two GTZ supplies a pair that covers the whole
axis plane (`Gtz.exists_plane_covering_pair`).  For the triple of that pair
and the axis-heavy atom, the plane surplus of the obstruction probe is
nonnegative, so the failure is a genuine boundary Schur equality shape and
not a sign artifact.

**THE PARALLEL-SHADOW PLANE.**  Two atoms whose shadows on the axis plane
are parallel lie, together with the axis, in one plane.  The coplanar cap of
a primitive `(6,3)` tie then holds that plane to three atoms.  This is the
bridge from the rank-two classification of the shadow design to the landed
coplanar rigidity: parallel shadow classes manufacture planes through the
axis, and the cap counts them.

The two obstruction theorems are formal consequences of the tie and are
field-blind.  The realness of the Horn-2 kill enters later, through the
rank-two classification, which is real-only.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## Part 1 — the Schur obstruction probe -/

/-- **THE SCHUR OBSTRUCTION OF AN AXIS-HEAVY TRIPLE.**  At a tie, a triple
with axis-reading square total above one has a nonzero in-plane probe where
the Schur cross-term square reaches the surplus product.  Without such a
probe the lift makes the triple strictly dominate, and a tie forbids that. -/
theorem tie_axisHeavy_schur_obstruction (D : WeightedDesign m 3)
    (htie : IsTie D) (T : Finset (Fin m)) (hcard : T.card = 3)
    {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hsurplus : 1 < ∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) :
    ∃ probe : Fin 3 → ℝ, probe ⬝ᵥ u = 0 ∧ probe ≠ 0 ∧
      ((∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1)
          * ((∑ c ∈ T, (D.atom c ⬝ᵥ probe) ^ 2) - probe ⬝ᵥ probe)
        ≤ (∑ c ∈ T, (D.atom c ⬝ᵥ probe) * (D.atom c ⬝ᵥ u)) ^ 2 := by
  by_contra hno
  push Not at hno
  refine htie.2 T hcard ?_
  exact posDef_of_normalSurplus_planeCover D T u hu hsurplus
    (fun probe hperp hne => hno probe hperp hne)

/-- **THE COVERING FORM OF THE OBSTRUCTION.**  Take the axis-heavy atom and a
pair that covers the axis plane.  The obstruction probe of that triple has
NONNEGATIVE plane surplus, so the Schur failure is a boundary equality shape:
the cross-term square reaches a product of two nonnegative factors. -/
theorem tie_axisHeavy_coveringPair_obstruction (D : WeightedDesign m 3)
    (htie : IsTie D) {a p q : Fin m} (hap : a ≠ p) (haq : a ≠ q) (hpq : p ≠ q)
    {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hheavy : 1 < (D.atom a ⬝ᵥ u) ^ 2)
    (hcover : ∀ inPlane : Fin 3 → ℝ, inPlane ⬝ᵥ u = 0 →
      inPlane ⬝ᵥ inPlane
        ≤ (D.atom p ⬝ᵥ inPlane) ^ 2 + (D.atom q ⬝ᵥ inPlane) ^ 2) :
    ∃ probe : Fin 3 → ℝ, probe ⬝ᵥ u = 0 ∧ probe ≠ 0 ∧
      0 ≤ (∑ c ∈ ({a, p, q} : Finset (Fin m)), (D.atom c ⬝ᵥ probe) ^ 2)
            - probe ⬝ᵥ probe ∧
      ((∑ c ∈ ({a, p, q} : Finset (Fin m)), (D.atom c ⬝ᵥ u) ^ 2) - 1)
          * ((∑ c ∈ ({a, p, q} : Finset (Fin m)), (D.atom c ⬝ᵥ probe) ^ 2)
              - probe ⬝ᵥ probe)
        ≤ (∑ c ∈ ({a, p, q} : Finset (Fin m)),
            (D.atom c ⬝ᵥ probe) * (D.atom c ⬝ᵥ u)) ^ 2 := by
  classical
  have hcard : ({a, p, q} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hap, haq]),
      Finset.card_insert_of_notMem (by simp [hpq]), Finset.card_singleton]
  have hsurplus : 1 < ∑ c ∈ ({a, p, q} : Finset (Fin m)), (D.atom c ⬝ᵥ u) ^ 2 := by
    rw [Finset.sum_insert (by simp [hap, haq]),
      Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
    nlinarith [hheavy, sq_nonneg (D.atom p ⬝ᵥ u), sq_nonneg (D.atom q ⬝ᵥ u)]
  obtain ⟨probe, hperp, hne, hfail⟩ :=
    tie_axisHeavy_schur_obstruction D htie _ hcard hu hsurplus
  refine ⟨probe, hperp, hne, ?_, hfail⟩
  have hc := hcover probe hperp
  rw [Finset.sum_insert (by simp [hap, haq]),
    Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  nlinarith [hc, sq_nonneg (D.atom a ⬝ᵥ probe)]

/-! ## Part 2 — the parallel-shadow plane -/

/-- **PARALLEL SHADOWS SPAN A PLANE WITH THE AXIS.**  Two atoms whose axis
shadows are parallel lie in one plane through the axis.  The normal of that
plane is the cross of the axis and the first shadow, and it is nonzero when
the first shadow is. -/
theorem parallel_shadows_coplanar_with_axis {u gp gq : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) {ratio : ℝ}
    (hpar : gq - (gq ⬝ᵥ u) • u = ratio • (gp - (gp ⬝ᵥ u) • u))
    (hshadow : gp - (gp ⬝ᵥ u) • u ≠ 0) :
    atomCross u (gp - (gp ⬝ᵥ u) • u) ≠ 0 ∧
      u ⬝ᵥ atomCross u (gp - (gp ⬝ᵥ u) • u) = 0 ∧
      gp ⬝ᵥ atomCross u (gp - (gp ⬝ᵥ u) • u) = 0 ∧
      gq ⬝ᵥ atomCross u (gp - (gp ⬝ᵥ u) • u) = 0 := by
  set s : Fin 3 → ℝ := gp - (gp ⬝ᵥ u) • u with hs
  have hus : u ⬝ᵥ s = 0 := by
    rw [hs, dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one,
      dotProduct_comm u gp, sub_self]
  have hnormal : u ⬝ᵥ atomCross u s = 0 := by
    rw [dotProduct_comm]
    exact atomCross_dot_left u s
  have hshadowRead : s ⬝ᵥ atomCross u s = 0 := by
    rw [dotProduct_comm]
    exact atomCross_dot_right u s
  have hpRead : gp ⬝ᵥ atomCross u s = 0 := by
    have hsplit : gp = s + (gp ⬝ᵥ u) • u := by rw [hs]; abel
    rw [hsplit, add_dotProduct, hshadowRead, smul_dotProduct, hnormal,
      smul_eq_mul, mul_zero, add_zero]
  have hqRead : gq ⬝ᵥ atomCross u s = 0 := by
    have hsplit : gq = ratio • s + (gq ⬝ᵥ u) • u := by
      rw [← hpar]; abel
    rw [hsplit, add_dotProduct, smul_dotProduct, hshadowRead, smul_eq_mul,
      mul_zero, smul_dotProduct, hnormal, smul_eq_mul, mul_zero, add_zero]
  refine ⟨?_, hnormal, hpRead, hqRead⟩
  intro hzero
  have hlen := atomCross_self_dot u s
  rw [hzero] at hlen
  simp only [zero_dotProduct] at hlen
  rw [hu, hus] at hlen
  have hspos := dotProduct_self_pos hshadow
  nlinarith [hlen, hspos]

/-- **THE PARALLEL-SHADOW PLANE HOLDS THREE ATOMS.**  At a primitive `(6,3)`
tie, the plane of two parallel-shadow atoms and the axis holds at most three
atoms of the design.  The two atoms are two of them, so at most one more atom
of the design lies in that plane. -/
theorem parallel_shadows_card_coplanar_le_three (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {p q : Fin 6} {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) {ratio : ℝ}
    (hpar : D.atom q - (D.atom q ⬝ᵥ u) • u
      = ratio • (D.atom p - (D.atom p ⬝ᵥ u) • u))
    (hshadow : D.atom p - (D.atom p ⬝ᵥ u) • u ≠ 0)
    (coplanarSet : Finset (Fin 6))
    (hmem : ∀ c ∈ coplanarSet,
      D.atom c ⬝ᵥ atomCross u (D.atom p - (D.atom p ⬝ᵥ u) • u) = 0) :
    coplanarSet.card ≤ 3 := by
  obtain ⟨hne, _, _, _⟩ :=
    parallel_shadows_coplanar_with_axis (gp := D.atom p) (gq := D.atom q)
      hu hpar hshadow
  exact card_coplanar_le_three_of_isPrimitiveDesign_of_isTie D hprimitive htie
    coplanarSet hne hmem

/-! ## Part 3 — the corner entry above the wall -/

/-- **ABOVE THE WALL SOME INSIDE ATOM IS AXIS-HEAVY.**  A corner with gap
scale above two carries an inside atom whose squared axis reading is above
one.  The three squared readings total `1 + lam > 3`, and three numbers at
most one cannot. -/
theorem corner_exists_axisHeavy_of_two_lt_gapScale (D : WeightedDesign m 3)
    (C : Finset (Fin m)) (hcard : C.card = 3) {lam : ℝ} {u : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hgap : subsetSum D C - 1 = lam • atomMatrix u)
    (hlam : 2 < lam) :
    ∃ a ∈ C, 1 < (D.atom a ⬝ᵥ u) ^ 2 := by
  classical
  by_contra hno
  push Not at hno
  have hsum := corner_sum_axisReading_sq D C hcard hu hgap
  have hle : ∑ a ∈ C, (D.atom a ⬝ᵥ u) ^ 2 ≤ 3 := by
    calc ∑ a ∈ C, (D.atom a ⬝ᵥ u) ^ 2
        ≤ ∑ _a ∈ C, (1 : ℝ) := Finset.sum_le_sum fun a ha => hno a ha
      _ = 3 := by rw [Finset.sum_const, hcard]; norm_num
  linarith

/-- **THE SCHUR OBSTRUCTION ABOVE THE WALL.**  At a tie whose corner has gap
scale above two, some inside atom is axis-heavy, and EVERY triple through
that atom carries a Schur obstruction probe.  This is the Horn-2 entry of
the strict-branch program: once `2 < lam` lands, the whole fight is the
obstruction family this theorem produces. -/
theorem corner_two_lt_gapScale_schur_obstruction (D : WeightedDesign m 3)
    (htie : IsTie D) (C : Finset (Fin m)) (hcard : C.card = 3)
    {lam : ℝ} {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hgap : subsetSum D C - 1 = lam • atomMatrix u) (hlam : 2 < lam) :
    ∃ a ∈ C, 1 < (D.atom a ⬝ᵥ u) ^ 2 ∧
      ∀ T : Finset (Fin m), T.card = 3 → a ∈ T →
        ∃ probe : Fin 3 → ℝ, probe ⬝ᵥ u = 0 ∧ probe ≠ 0 ∧
          ((∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2) - 1)
              * ((∑ c ∈ T, (D.atom c ⬝ᵥ probe) ^ 2) - probe ⬝ᵥ probe)
            ≤ (∑ c ∈ T, (D.atom c ⬝ᵥ probe) * (D.atom c ⬝ᵥ u)) ^ 2 := by
  classical
  obtain ⟨a, haC, hheavy⟩ :=
    corner_exists_axisHeavy_of_two_lt_gapScale D C hcard hu hgap hlam
  refine ⟨a, haC, hheavy, fun T hT haT => ?_⟩
  refine tie_axisHeavy_schur_obstruction D htie T hT hu ?_
  calc (1 : ℝ) < (D.atom a ⬝ᵥ u) ^ 2 := hheavy
    _ ≤ ∑ c ∈ T, (D.atom c ⬝ᵥ u) ^ 2 :=
        Finset.single_le_sum (f := fun c => (D.atom c ⬝ᵥ u) ^ 2)
          (fun c _ => sq_nonneg _) haT

end Gtz
