/-
# The coexistence reduction: one Prop carries Target A

The three coexistence Props of `Gtz.Wave.CoexistenceSharedPair` refuse the
three overlap patterns of a dominator and an independent failing triple at a
primitive `(6,3)` tie with strict pair minors.  This module proves that the
shared-atom Prop and the disjoint Prop follow from the shared-pair Prop.

**The mechanism.**  Take a mixed triple that meets the dominator in two labels
and the enemy in one label.  At a tie with strict pair minors every triple is a
dominator, an independent enemy, or a dependent triple (the trichotomy of
section 1).  A dominating mixed triple shares a pair with the enemy, and an
enemy mixed triple shares a pair with the dominator.  In the two cases the
shared-pair Prop refuses the configuration.  If every mixed triple is
dependent, the atoms are parallel (against primitivity) or coplanar (against
the independence of the enemy).

**The consequence.**  `Gtz.SharedPairCoexistenceEmptySixThree` alone gives the
co-minor family at every primitive `(6,3)` tie with strict pair minors
(`Gtz.coMinorNonnegAt_of_sharedPairCoexistenceEmpty`).  The disjoint case and
the shared-atom case are not open problems.  The open surface of Target A is
the shared-pair case alone.
-/
import Gtz.Wave.CoexistenceSharedPair
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.TieSignLaw
import Gtz.Wave.DependencyAtomCap
import Gtz.Wave.KOneTransverse
import Gtz.Design.LinePatternEnumeration

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-! ## 1. The trichotomy of a triple at a tie with strict pair minors -/

/-- **THE TRIPLE TRICHOTOMY.**  At a primitive `(6,3)` tie with strict pair
minors, every triple of distinct labels dominates, or it is an independent
triple with a negative gap determinant, or it is dependent.  The tie sign law
gives a nonpositive determinant, and a zero determinant with a strict pair
minor gives domination. -/
theorem triple_trichotomy_of_isTie_of_pairGapMinor_pos (D : WeightedDesign 6 3)
    (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b))
    {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Dominates D ({x, y, z} : Finset (Fin 6))
      ∨ ((subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det < 0
          ∧ tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0)
      ∨ tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0 := by
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie
  have hnonpos := gapDet_nonpos_of_pairGapMinor_pos D htie.2 hxy hxz hyz
    (hstrict x y hxy) (hheavy x) (hheavy y)
  rcases hnonpos.lt_or_eq with hneg | hzero
  · by_cases hbr : tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0
    · exact Or.inr (Or.inr hbr)
    · exact Or.inr (Or.inl ⟨hneg, hbr⟩)
  · exact Or.inl (dominates_of_gapDet_eq_zero_of_pairGapMinor_pos D hxy hxz hyz
      (hstrict x y hxy) (hheavy x) hzero)

/-- A heavy atom is not the zero vector. -/
theorem vec_ne_zero_of_one_lt_leverage {g : Fin 3 → ℝ} (hheavy : 1 < leverageOf g) :
    g ≠ 0 := by
  intro hzero
  have hzeroLev : leverageOf (0 : Fin 3 → ℝ) = 0 := by simp [leverageOf]
  rw [hzero, hzeroLev] at hheavy
  exact absurd hheavy (by norm_num)

/-! ## 2. Bracket algebra: two coplanarities force a parallel pair -/

/-- The Cramer resolution, read in one coordinate.  A polynomial identity in the
twelve coordinates of four vectors. -/
theorem bracket_mul_apply_eq_cramer (a w1 w2 e : Fin 3 → ℝ) (i : Fin 3) :
    tripleBracket a w1 w2 * e i
      = tripleBracket e w1 w2 * a i + tripleBracket a e w2 * w1 i
        + tripleBracket a w1 e * w2 i := by
  fin_cases i <;> simp only [tripleBracket_eq, Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Fin.reduceFinMk] <;> ring

/-- **TWO COPLANARITIES THROUGH A BASIS ATOM FORCE A PARALLEL PAIR.**  If the
vector `e` is coplanar with `a, w1` and with `a, w2`, and `a, w1, w2` is a
basis, then `e` is a multiple of `a`. -/
theorem exists_eq_smul_of_two_brackets_eq_zero {a w1 w2 e : Fin 3 → ℝ}
    (hbasis : tripleBracket a w1 w2 ≠ 0)
    (h1 : tripleBracket a w1 e = 0) (h2 : tripleBracket a w2 e = 0) :
    ∃ ratio : ℝ, e = ratio • a := by
  refine ⟨tripleBracket e w1 w2 / tripleBracket a w1 w2, ?_⟩
  funext i
  have hcramer := bracket_mul_apply_eq_cramer a w1 w2 e i
  have h2' : tripleBracket a e w2 = 0 := by
    rw [tripleBracket_swapRight, h2, neg_zero]
  rw [h2', h1, zero_mul, zero_mul, add_zero, add_zero] at hcramer
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hbasis]
  linarith

/-! ## 3. Label permutations of a triple -/

/-- Reorder the last two labels of a triple. -/
theorem tripleFinset_swap_last (x y z : Fin 6) :
    ({x, y, z} : Finset (Fin 6)) = {x, z, y} := by
  rw [Finset.pair_comm]

/-- Move the last label of a triple to the front. -/
theorem tripleFinset_rotate_last (x y z : Fin 6) :
    ({x, y, z} : Finset (Fin 6)) = {z, x, y} := by
  ext t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-! ## 4. The shared-atom Prop follows from the shared-pair Prop -/

/-- **THE SHARED-ATOM CASE FOLLOWS FROM THE SHARED-PAIR CASE.**  Take the
dominator `{a, w1, w2}` and the enemy `{a, e1, e2}`.  The mixed triple
`{a, w1, e1}` dominates (then it shares the pair `{a, e1}` with the enemy),
or it is an enemy (then it shares the pair `{a, w1}` with the dominator), or it
is dependent.  The same holds for `{a, w2, e1}`.  Two dependencies through the
basis atom `a` make `e1` parallel to `a`, against primitivity. -/
theorem sharedAtomCoexistenceEmpty_of_sharedPair
    (hshared2 : SharedPairCoexistenceEmptySixThree) :
    SharedAtomCoexistenceEmptySixThree := by
  intro D htie hprim hstrict a e1 e2 w1 w2 hae1 hae2 he12 haw1 haw2 hw12
    he1w1 he1w2 he2w1 he2w2 hbr hneg hdom
  have hbasis : tripleBracket (D.atom a) (D.atom w1) (D.atom w2) ≠ 0 :=
    tripleBracket_ne_zero_of_dominates D haw1 haw2 hw12 hdom
  have hfirst : tripleBracket (D.atom a) (D.atom w1) (D.atom e1) = 0 := by
    rcases triple_trichotomy_of_isTie_of_pairGapMinor_pos D htie hprim hstrict
        haw1 hae1 (Ne.symm he1w1) with hdomT | ⟨hnegT, hbrT⟩ | hdep
    · rw [tripleFinset_swap_last] at hdomT
      exact absurd hdomT (fun h => hshared2 D htie hprim hstrict a e1 e2 w1
        hae1 hae2 he12 haw1 he1w1 he2w1 hbr hneg h)
    · exact absurd hnegT (fun h => hshared2 D htie hprim hstrict a w1 e1 w2
        haw1 hae1 (Ne.symm he1w1) haw2 hw12 he1w2 hbrT h hdom)
    · exact hdep
  have hsecond : tripleBracket (D.atom a) (D.atom w2) (D.atom e1) = 0 := by
    rcases triple_trichotomy_of_isTie_of_pairGapMinor_pos D htie hprim hstrict
        haw2 hae1 (Ne.symm he1w2) with hdomT | ⟨hnegT, hbrT⟩ | hdep
    · rw [tripleFinset_swap_last] at hdomT
      exact absurd hdomT (fun h => hshared2 D htie hprim hstrict a e1 e2 w2
        hae1 hae2 he12 haw2 he1w2 he2w2 hbr hneg h)
    · have hdom' : Dominates D ({a, w2, w1} : Finset (Fin 6)) := by
        rw [← tripleFinset_swap_last]
        exact hdom
      exact absurd hnegT (fun h => hshared2 D htie hprim hstrict a w2 e1 w1
        haw2 hae1 (Ne.symm he1w2) haw1 (Ne.symm hw12) he1w1 hbrT h hdom')
    · exact hdep
  obtain ⟨ratio, hratio⟩ := exists_eq_smul_of_two_brackets_eq_zero hbasis hfirst hsecond
  exact hprim a e1 ratio hae1 hratio

/-! ## 5. The disjoint Prop follows from the shared-pair Prop -/

/-- **THE DISJOINT CASE FOLLOWS FROM THE SHARED-ATOM AND SHARED-PAIR CASES.**
Take the enemy `{x, y, z}` and the dominator on its complement `{p, q, r}`.
The mixed triple `{p, q, s}` with `s` in the enemy dominates (then it shares
the atom `s` with the enemy), or it is an enemy (then it shares the pair
`{p, q}` with the dominator), or it is dependent.  Three dependencies on the
pair `{p, q}` put the enemy in one plane, against its independence. -/
theorem disjointCoexistenceEmpty_of_sharedPair_of_sharedAtom
    (hshared2 : SharedPairCoexistenceEmptySixThree)
    (hshared1 : SharedAtomCoexistenceEmptySixThree) :
    DisjointCoexistenceEmptySixThree := by
  intro D htie hprim hstrict x y z hxy hxz hyz hbr hneg hdom
  have hheavy := allHeavy_of_isPrimitiveDesign_of_isTie_sixThree D hprim htie
  have hcard : (({x, y, z} : Finset (Fin 6))ᶜ).card = 3 := by
    rw [Finset.card_compl, card_triple_eq hxy hxz hyz, Fintype.card_fin]
  obtain ⟨p, q, r, hpq, hpr, hqr, hcompl⟩ := Finset.card_eq_three.mp hcard
  have hmem : ∀ t ∈ ({p, q, r} : Finset (Fin 6)), t ≠ x ∧ t ≠ y ∧ t ≠ z := by
    intro t ht
    rw [← hcompl, Finset.mem_compl] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ht
  obtain ⟨hpx, hpy, hpz⟩ := hmem p (by simp)
  obtain ⟨hqx, hqy, hqz⟩ := hmem q (by simp)
  obtain ⟨hrx, hry, hrz⟩ := hmem r (by simp)
  rw [hcompl] at hdom
  -- Every mixed triple `{p, q, s}` with `s` in the enemy is dependent.
  have hdep : ∀ s : Fin 6, s ≠ p → s ≠ q →
      s ∈ ({x, y, z} : Finset (Fin 6)) →
      tripleBracket (D.atom p) (D.atom q) (D.atom s) = 0 := by
    intro s hsp hsq hs
    have hsr : s ≠ r := by
      intro hsr
      subst hsr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with h | h | h
      · exact hrx h
      · exact hry h
      · exact hrz h
    rcases triple_trichotomy_of_isTie_of_pairGapMinor_pos D htie hprim hstrict
        hpq (Ne.symm hsp) (Ne.symm hsq) with hdomT | ⟨hnegT, hbrT⟩ | hdepT
    · -- The dominator `{p, q, s}` shares the atom `s` with the enemy.
      exfalso
      rw [tripleFinset_rotate_last] at hdomT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with hsx | hsy | hsz
      · subst hsx
        exact hshared1 D htie hprim hstrict s y z p q hxy hxz hyz hsp hsq hpq
          (Ne.symm hpy) (Ne.symm hqy) (Ne.symm hpz) (Ne.symm hqz) hbr hneg hdomT
      · subst hsy
        have hbr' : tripleBracket (D.atom s) (D.atom x) (D.atom z) ≠ 0 := by
          rw [tripleBracket_swapLeft, neg_ne_zero]
          exact hbr
        have hneg' : (subsetSum D ({s, x, z} : Finset (Fin 6)) - 1).det < 0 := by
          rw [Finset.insert_comm]
          exact hneg
        exact hshared1 D htie hprim hstrict s x z p q (Ne.symm hxy) hyz hxz hsp hsq hpq
          (Ne.symm hpx) (Ne.symm hqx) (Ne.symm hpz) (Ne.symm hqz) hbr' hneg' hdomT
      · subst hsz
        have hbr' : tripleBracket (D.atom s) (D.atom x) (D.atom y) ≠ 0 := by
          rw [tripleBracket_cyclic]
          exact hbr
        have hneg' : (subsetSum D ({s, x, y} : Finset (Fin 6)) - 1).det < 0 := by
          rw [← tripleFinset_rotate_last]
          exact hneg
        exact hshared1 D htie hprim hstrict s x y p q (Ne.symm hxz) (Ne.symm hyz) hxy
          hsp hsq hpq (Ne.symm hpx) (Ne.symm hqx) (Ne.symm hpy) (Ne.symm hqy) hbr' hneg' hdomT
    · -- The enemy `{p, q, s}` shares the pair `{p, q}` with the dominator.
      exfalso
      exact hshared2 D htie hprim hstrict p q s r hpq (Ne.symm hsp) (Ne.symm hsq)
        hpr hqr hsr hbrT hnegT hdom
    · exact hdepT
  have hnx := hdep x (Ne.symm hpx) (Ne.symm hqx) (by simp)
  have hny := hdep y (Ne.symm hpy) (Ne.symm hqy) (by simp)
  have hnz := hdep z (Ne.symm hpz) (Ne.symm hqz) (by simp)
  have hnormal : bracketNormal (D.atom p) (D.atom q) ≠ 0 :=
    bracketNormal_ne_zero_of_not_parallel (D.atom p) (D.atom q)
      (vec_ne_zero_of_one_lt_leverage (hheavy p)) (fun ratio => hprim p q ratio hpq)
  apply hbr
  refine tripleBracket_eq_zero_of_forall_dotProduct_eq_zero (D.atom x) (D.atom y) (D.atom z)
    (bracketNormal (D.atom p) (D.atom q)) hnormal ?_ ?_ ?_
  · rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact hnx
  · rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact hny
  · rw [dotProduct_comm, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact hnz

/-- **THE DISJOINT CASE FOLLOWS FROM THE SHARED-PAIR CASE ALONE.** -/
theorem disjointCoexistenceEmpty_of_sharedPair
    (hshared2 : SharedPairCoexistenceEmptySixThree) :
    DisjointCoexistenceEmptySixThree :=
  disjointCoexistenceEmpty_of_sharedPair_of_sharedAtom hshared2
    (sharedAtomCoexistenceEmpty_of_sharedPair hshared2)

/-! ## 6. One Prop carries the co-minor family -/

/-- **ONE PROP CARRIES THE CO-MINOR FAMILY.**  The shared-pair Prop alone gives
the co-minor family at every primitive `(6,3)` tie with strict pair minors.
The shared-atom and disjoint cases of the consumer are discharged by the
reductions of sections 4 and 5. -/
theorem coMinorNonnegAt_of_sharedPairCoexistenceEmpty
    (hshared2 : SharedPairCoexistenceEmptySixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (hstrict : ∀ a b : Fin 6, a ≠ b → 0 < pairGapMinor (D.atom a) (D.atom b)) :
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      tripleBracket (D.atom x) (D.atom y) (D.atom z) ≠ 0 →
      0 ≤ (subsetSum D ({x, y, z} : Finset (Fin 6)) - 1).det :=
  coMinorNonnegAt_of_coexistenceEmpty hshared2
    (sharedAtomCoexistenceEmpty_of_sharedPair hshared2)
    (disjointCoexistenceEmpty_of_sharedPair hshared2) D htie hprim hstrict

end Gtz
