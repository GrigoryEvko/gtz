/-
# A transversal of a rank-two tie reproduces Parseval

At a rank-two tie, two parallel atoms have equal leverage, so their squared
readings agree at every probe.  Parseval then collapses onto any transversal,
one atom from each parallel class: the probe energy equals the sum over the
transversal of the class weight times the squared reading.  The three
transversal atoms alone carry the whole Parseval identity, weighted by their
classes.

At a tie-branch pole of a `(6,3)` design the planar design is such a tie.
Three atoms that are pairwise not coplanar with the pole form a transversal.
For every probe orthogonal to the pole, the probe energy equals `(1 - t_e)`
times the class-weighted squared readings of the three atoms.  So the planar
block of the gap of that triple is `sum_r (1 - T_r) (g_r . p)^2` with `T_r`
the absolute class weight, positive definite with margin `1 - max T_r`.
-/
import Gtz.Wave.PolarTiltMatching
import Gtz.Design.DirectionBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix

variable {m : ℕ}

/-! ## 1. Parallel atoms of a rank-two tie read alike -/

/-- Membership in a parallel class is symmetric. -/
theorem mem_parallelClass_symm (D : WeightedDesign m 2) {a b : Fin m}
    (h : b ∈ rankTwoParallelClass D a) : a ∈ rankTwoParallelClass D b := by
  rw [mem_parallelClass_iff] at h ⊢
  unfold pairBracket at h ⊢
  linear_combination -h

/-- **PARALLEL ATOMS OF A RANK-TWO TIE READ ALIKE.**  At a rank-two tie two
parallel atoms have equal leverage, so their squared readings agree at every
probe. -/
theorem sq_dotProduct_eq_of_pairBracket_eq_zero_of_isTie (D : WeightedDesign m 2)
    (hm : 2 ≤ m) (htie : IsTie D) {a b : Fin m} (hbracket : pairBracket D a b = 0)
    (x : Fin 2 → ℝ) :
    (D.atom b ⬝ᵥ x) ^ 2 = (D.atom a ⬝ᵥ x) ^ 2 := by
  have hlev := leverage_eq_of_pairBracket_eq_zero_of_isTie D hm htie hbracket
  have hone := one_le_leverage_of_isTie_rankTwo D hm htie a
  simp only [leverageOf, Fin.sum_univ_two] at hlev hone
  unfold pairBracket at hbracket
  have hL : 0 < D.atom a 0 ^ 2 + D.atom a 1 ^ 2 := by linarith
  have h00 : D.atom b 0 * D.atom b 0 = D.atom a 0 * D.atom a 0 := by
    refine mul_right_cancel₀ hL.ne' ?_
    linear_combination (-(D.atom a 0 ^ 2)) * hlev
      - (D.atom a 0 * D.atom b 1 + D.atom a 1 * D.atom b 0) * hbracket
  have h11 : D.atom b 1 * D.atom b 1 = D.atom a 1 * D.atom a 1 := by
    refine mul_right_cancel₀ hL.ne' ?_
    linear_combination (-(D.atom a 1 ^ 2)) * hlev
      + (D.atom a 0 * D.atom b 1 + D.atom a 1 * D.atom b 0) * hbracket
  have h01 : D.atom b 0 * D.atom b 1 = D.atom a 0 * D.atom a 1 := by
    refine mul_right_cancel₀ hL.ne' ?_
    linear_combination (-(D.atom a 0 * D.atom a 1)) * hlev
      + (D.atom a 0 * D.atom b 0 - D.atom a 1 * D.atom b 1) * hbracket
  simp only [dotProduct, Fin.sum_univ_two]
  linear_combination x 0 ^ 2 * h00 + 2 * x 0 * x 1 * h01 + x 1 ^ 2 * h11

/-! ## 2. The transversal Parseval identity -/

/-- **A TRANSVERSAL REPRODUCES PARSEVAL.**  At a rank-two tie, a set `T` that
meets every parallel class in exactly one atom carries the Parseval identity:
the probe energy is the sum over `T` of the class weight times the squared
reading. -/
theorem transversal_parseval_of_isTie_rankTwo (D : WeightedDesign m 2) (hm : 2 ≤ m)
    (htie : IsTie D) (T : Finset (Fin m))
    (hmeets : ∀ c : Fin m, ∃ r ∈ T, r ∈ rankTwoParallelClass D c)
    (hdistinct : ∀ r ∈ T, ∀ r' ∈ T, r' ∈ rankTwoParallelClass D r → r' = r)
    (x : Fin 2 → ℝ) :
    x ⬝ᵥ x = ∑ r ∈ T, classWeight D (rankTwoParallelClass D r) * (D.atom r ⬝ᵥ x) ^ 2 := by
  classical
  have hlive : ∀ label : Fin m, D.atom label 0 ≠ 0 ∨ D.atom label 1 ≠ 0 :=
    fun label => atom_coordinate_ne_zero_of_one_le_leverage D
      (one_le_leverage_of_isTie_rankTwo D hm htie label)
  choose rep hrepT hrepClass using hmeets
  have hsq : ∀ c, (D.atom c ⬝ᵥ x) ^ 2 = (D.atom (rep c) ⬝ᵥ x) ^ 2 := fun c =>
    (sq_dotProduct_eq_of_pairBracket_eq_zero_of_isTie D hm htie
      ((mem_parallelClass_iff D c (rep c)).mp (hrepClass c)) x).symm
  -- the fiber of a transversal atom is its class
  have hfiber : ∀ r ∈ T, Finset.univ.filter (fun c => rep c = r) = rankTwoParallelClass D r := by
    intro r hr
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc
      have hclass : rankTwoParallelClass D r = rankTwoParallelClass D c := by
        rw [← hc]
        exact parallelClass_eq_of_mem D hlive (hrepClass c)
      rw [hclass]
      exact self_mem_parallelClass D c
    · intro hc
      have hclass : rankTwoParallelClass D c = rankTwoParallelClass D r :=
        parallelClass_eq_of_mem D hlive hc
      have hmem : rep c ∈ rankTwoParallelClass D r := by
        rw [← hclass]
        exact hrepClass c
      exact hdistinct r hr (rep c) (hrepT c) hmem
  calc x ⬝ᵥ x
      = ∑ c, D.weight c * (D.atom c ⬝ᵥ x) ^ 2 := (sum_weight_mul_sq_reading D x).symm
    _ = ∑ c, D.weight c * (D.atom (rep c) ⬝ᵥ x) ^ 2 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hsq c]
    _ = ∑ r ∈ T, ∑ c ∈ Finset.univ.filter (fun c => rep c = r),
          D.weight c * (D.atom (rep c) ⬝ᵥ x) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (fun c _ => hrepT c) _).symm
    _ = ∑ r ∈ T, classWeight D (rankTwoParallelClass D r) * (D.atom r ⬝ᵥ x) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [classWeight, ← hfiber r hr, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [(Finset.mem_filter.mp hc).2]

/-- **A TRANSVERSAL COVERS AT THE INVERSE OF THE HEAVIEST CLASS.**  If every
class weight is at most `bound`, the transversal reads every probe with
energy at least the probe energy divided by `bound`. -/
theorem transversal_cover_of_isTie_rankTwo (D : WeightedDesign m 2) (hm : 2 ≤ m)
    (htie : IsTie D) (T : Finset (Fin m))
    (hmeets : ∀ c : Fin m, ∃ r ∈ T, r ∈ rankTwoParallelClass D c)
    (hdistinct : ∀ r ∈ T, ∀ r' ∈ T, r' ∈ rankTwoParallelClass D r → r' = r)
    {bound : ℝ} (hbound : ∀ r ∈ T, classWeight D (rankTwoParallelClass D r) ≤ bound)
    (x : Fin 2 → ℝ) :
    x ⬝ᵥ x ≤ bound * ∑ r ∈ T, (D.atom r ⬝ᵥ x) ^ 2 := by
  rw [transversal_parseval_of_isTie_rankTwo D hm htie T hmeets hdistinct x, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  exact mul_le_mul_of_nonneg_right (hbound r hr) (sq_nonneg _)

/-! ## 3. The transversal at a tie-branch pole -/

/-- **THE TRANSVERSAL AT A TIE-BRANCH POLE.**  At a long pole whose planar
design is a rank-two tie, three atoms pairwise not coplanar with the pole
form a transversal.  For every probe orthogonal to the pole, the probe energy
is `(1 - t_e)` times the class-weighted squared readings of the three. -/
theorem transversal_planar_parseval_of_polarPlanarDesignAt_isTie (D : WeightedDesign 6 3)
    {pole : Fin 6} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (htieE : IsTie (polarPlanarDesignAt D hlong)) {x y z : Fin 5}
    (hxy : tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove y)) ≠ 0)
    (hxz : tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove z)) ≠ 0)
    (hyz : tripleBracket (D.atom pole) (D.atom (pole.succAbove y)) (D.atom (pole.succAbove z)) ≠ 0)
    (p : Fin 3 → ℝ) (hp : p ⬝ᵥ D.atom pole = 0) :
    p ⬝ᵥ p = (1 - D.weight pole) * ∑ r ∈ ({x, y, z} : Finset (Fin 5)),
        classWeight (polarPlanarDesignAt D hlong)
            (rankTwoParallelClass (polarPlanarDesignAt D hlong) r)
          * (D.atom (pole.succAbove r) ⬝ᵥ p) ^ 2 := by
  classical
  set E := polarPlanarDesignAt D hlong with hE
  have hslack : 0 < 1 - D.weight pole := by
    linarith [weight_lt_one_of_one_lt_selfDotProduct D hlong]
  have hsq : Real.sqrt (1 - D.weight pole) * Real.sqrt (1 - D.weight pole)
      = 1 - D.weight pole := Real.mul_self_sqrt hslack.le
  -- the six non-memberships
  have hnot : ∀ a b : Fin 5,
      tripleBracket (D.atom pole) (D.atom (pole.succAbove a)) (D.atom (pole.succAbove b)) ≠ 0 →
      b ∉ rankTwoParallelClass E a := fun a b hab hmem =>
    hab ((mem_parallelClass_polarPlanarDesignAt_iff D hlong a b).mp hmem)
  have hyx : y ∉ rankTwoParallelClass E x := hnot x y hxy
  have hzx : z ∉ rankTwoParallelClass E x := hnot x z hxz
  have hzy : z ∉ rankTwoParallelClass E y := hnot y z hyz
  have hxy' : x ∉ rankTwoParallelClass E y := fun h => hyx (mem_parallelClass_symm E h)
  have hxz' : x ∉ rankTwoParallelClass E z := fun h => hzx (mem_parallelClass_symm E h)
  have hyz' : y ∉ rankTwoParallelClass E z := fun h => hzy (mem_parallelClass_symm E h)
  -- the three classes are distinct, so they are all the classes
  have hne : ∀ a b : Fin 5, b ∉ rankTwoParallelClass E a →
      rankTwoParallelClass E a ≠ rankTwoParallelClass E b := fun a b hab heq => by
    refine hab ?_
    rw [heq]
    exact self_mem_parallelClass E b
  have hcxy := hne x y hyx
  have hcxz := hne x z hzx
  have hcyz := hne y z hzy
  have hcard := (card_parallelClasses_eq_three_and_classDefect_eq_zero E (by norm_num) htieE).1
  have hsub : ({rankTwoParallelClass E x, rankTwoParallelClass E y, rankTwoParallelClass E z}
      : Finset (Finset (Fin 5))) ⊆ parallelClasses E := by
    intro block hblock
    simp only [Finset.mem_insert, Finset.mem_singleton] at hblock
    rcases hblock with rfl | rfl | rfl <;> exact parallelClass_mem_parallelClasses E _
  have hnotx : rankTwoParallelClass E x
      ∉ ({rankTwoParallelClass E y, rankTwoParallelClass E z} : Finset (Finset (Fin 5))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hcxy, hcxz⟩
  have hall : parallelClasses E
      = {rankTwoParallelClass E x, rankTwoParallelClass E y, rankTwoParallelClass E z} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [hcard, Finset.card_insert_of_notMem hnotx, Finset.card_pair hcyz]
  have hmeets : ∀ c : Fin 5, ∃ r ∈ ({x, y, z} : Finset (Fin 5)), r ∈ rankTwoParallelClass E c := by
    intro c
    have hc : rankTwoParallelClass E c ∈ parallelClasses E := parallelClass_mem_parallelClasses E c
    rw [hall] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hc | hc | hc
    · exact ⟨x, by simp, by rw [hc]; exact self_mem_parallelClass E x⟩
    · exact ⟨y, by simp, by rw [hc]; exact self_mem_parallelClass E y⟩
    · exact ⟨z, by simp, by rw [hc]; exact self_mem_parallelClass E z⟩
  have hdistinct : ∀ r ∈ ({x, y, z} : Finset (Fin 5)), ∀ r' ∈ ({x, y, z} : Finset (Fin 5)),
      r' ∈ rankTwoParallelClass E r → r' = r := by
    intro r hr r' hr' hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr hr'
    rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl
    · rfl
    · exact absurd hmem hyx
    · exact absurd hmem hzx
    · exact absurd hmem hxy'
    · rfl
    · exact absurd hmem hzy
    · exact absurd hmem hxz'
    · exact absurd hmem hyz'
    · rfl
  -- read the probe in the frame of the pole
  set coeff : Fin 2 → ℝ := fun j => p ⬝ᵥ poleFrame D pole j with hcoeff
  have hlift : p = planarLift (poleFrame D pole) coeff := poleFrame_span D hlong p hp
  have hread : ∀ i : Fin 5, E.atom i ⬝ᵥ coeff
      = Real.sqrt (1 - D.weight pole) * (D.atom (pole.succAbove i) ⬝ᵥ p) := by
    intro i
    conv_rhs => rw [hlift]
    rw [dotProduct_planarLift]
    simp only [hE, polarPlanarDesignAt, polarPlanarDesign, dotProduct, Fin.sum_univ_two, hcoeff]
    ring
  have hnorm : coeff ⬝ᵥ coeff = p ⬝ᵥ p := by
    conv_rhs => rw [hlift]
    rw [planarLift_dotProduct_self (poleFrame D pole) (poleFrame_orthonormal D pole)]
  have hpars := transversal_parseval_of_isTie_rankTwo E (by norm_num) htieE _ hmeets hdistinct coeff
  rw [hnorm] at hpars
  rw [hpars, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hread r]
  linear_combination (classWeight E (rankTwoParallelClass E r)
    * (D.atom (pole.succAbove r) ⬝ᵥ p) ^ 2) * hsq

/-- **THE TRANSVERSAL COVERS THE PLANE OF THE POLE.**  If every absolute
class weight `(1 - t_e) W` at a tie-branch pole is at most `bound`, three
atoms pairwise not coplanar with the pole read every probe orthogonal to the
pole with energy at least the probe energy divided by `bound`. -/
theorem transversal_planar_cover_of_polarPlanarDesignAt_isTie (D : WeightedDesign 6 3)
    {pole : Fin 6} (hlong : 1 < D.atom pole ⬝ᵥ D.atom pole)
    (htieE : IsTie (polarPlanarDesignAt D hlong)) {x y z : Fin 5}
    (hxy : tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove y)) ≠ 0)
    (hxz : tripleBracket (D.atom pole) (D.atom (pole.succAbove x)) (D.atom (pole.succAbove z)) ≠ 0)
    (hyz : tripleBracket (D.atom pole) (D.atom (pole.succAbove y)) (D.atom (pole.succAbove z)) ≠ 0)
    {bound : ℝ}
    (hbound : ∀ r : Fin 5, (1 - D.weight pole)
      * classWeight (polarPlanarDesignAt D hlong)
          (rankTwoParallelClass (polarPlanarDesignAt D hlong) r) ≤ bound)
    (p : Fin 3 → ℝ) (hp : p ⬝ᵥ D.atom pole = 0) :
    p ⬝ᵥ p ≤ bound * ∑ r ∈ ({x, y, z} : Finset (Fin 5)), (D.atom (pole.succAbove r) ⬝ᵥ p) ^ 2 := by
  rw [transversal_planar_parseval_of_polarPlanarDesignAt_isTie D hlong htieE hxy hxz hyz p hp,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  calc (1 - D.weight pole)
        * (classWeight (polarPlanarDesignAt D hlong)
            (rankTwoParallelClass (polarPlanarDesignAt D hlong) r)
          * (D.atom (pole.succAbove r) ⬝ᵥ p) ^ 2)
      = ((1 - D.weight pole)
          * classWeight (polarPlanarDesignAt D hlong)
              (rankTwoParallelClass (polarPlanarDesignAt D hlong) r))
        * (D.atom (pole.succAbove r) ⬝ᵥ p) ^ 2 := by ring
    _ ≤ bound * (D.atom (pole.succAbove r) ⬝ᵥ p) ^ 2 :=
        mul_le_mul_of_nonneg_right (hbound r) (sq_nonneg _)

end Gtz
