/-
# The cocircuit exchange: the hinge at `(m,k)` is the flat law at `(m, m-k)`

## What this module proves

The campaign carries the hinge only as a statement about the design itself: a tie
has two parallel atoms.  `Gtz.hasParallelPair_iff_hasSparseDependency` already
reads a parallel pair as a dependency that lives on two labels.  This module
reads the OTHER side of the Naimark pairing, at every rank, every size and every
weight:

  **`Gtz.hasParallelPair_of_coFlat`** -- if one nonzero vector of `ℝ^(m-k)`
  annihilates every DUAL atom except two, then the design has a parallel pair.

  **`Gtz.hasParallelPair_naimarkSharpDesign_of_flat`** -- if one nonzero vector of
  `ℝ^k` annihilates every atom except two, then the SHARP DESIGN has a parallel
  pair.

The two statements are the same statement read from the two sides.  Both come
from one line of the Naimark dependency law: for every `a : ℝ^k`,

    `Σ_c (t_c ⟨g_c, a⟩) · co_c = 0`      and      `Σ_c (t_c ⟨co_c, b⟩) · g_c = 0` .

Reading the first with `a` a normal to `m - 2` of the atoms leaves a dependency of
the dual on two labels.  Reading the second with `b` a normal to `m - 2` of the
dual atoms leaves a dependency of the design on two labels.  Neither reading uses
a rank, a size, a chart, a whitener or a determinant.

## The mechanism the band's endpoint was missing

Define the CO-HINGE at a cell as: every tie has `size - 2` atoms in a hyperplane.
Then, at every rank and size,

  **`Gtz.hingeHoldsAtSize_of_coHingeHoldsAtSize`** :
    `CoHingeHoldsAtSize m (m - k)  →  HingeHoldsAtSize m k` .

So the sharp duality DOES transport the hinge -- not to itself, but to the flat
law one cell across the Naimark pairing.  `Gtz.hinge_not_preserved_by_duality`
records that `HasParallelPair` itself does not move; the co-hinge is what does.

This locates the band's lower endpoint exactly.  The target cell of the transport
is `(m, m - k)`, and

* below `size = 2 * rank` the target has STRICTLY LOWER rank
  (`Gtz.naimark_rank_lt_of_size_lt_two_mul`), but the hinge is FALSE there at
  every rank (`Gtz.not_hingeHoldsAtSize_succ_rank`), so the descent has nothing
  to descend to,
* at `size = 2 * rank` the target IS the source cell, and the transport is an
  endomorphism of one statement,
* above `size = 2 * rank` the target has STRICTLY HIGHER rank.

The transport is therefore a reduction at no cell of the band.  That is the
obstruction, stated rather than hoped for.

## The field verdict

Every theorem in Parts 1 to 3 is FIELD-BLIND.  Parseval, the dependency law, the
dual Parseval law and the dependency reading of a parallel pair all survive
verbatim over `ℂ` with `ᴴ` in place of `ᵀ`.  Complex GTZ is FALSE at every
`m ≥ k + 2` (`Gtz.not_complexGtzWeighted_of_rank_add_two_le_size`), so no theorem
here can prove any hinge, and none claims to.  What they do is exchange one open
statement for another at a different cell.

## What is NOT proved here

The converse of the exchange.  "A parallel pair of the design forces a normal to
all but two dual atoms" needs the rank formula for a Gale pair, which is the
orthogonality of the full `m × m` Naimark frame and is not in the tree at general
rank.  Only the direction that manufactures a parallel pair is landed, and that is
the direction the hinge consumes.
-/
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.RankFourDependencyChart
import Gtz.Wave.ComplementaryStraddle
import Gtz.Design.OneLineComplementCap
import Gtz.Design.WeightedFormCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Finset

variable {m k r : ℕ} {D : WeightedDesign m k}

/-! ## Part 1 -- the off-hyperplane law, at every rank

`Gtz.one_le_offPlaneWeightedLeverage` is the rank-three reading.  Its proof is
Parseval against the normal and one Cauchy-Schwarz, and neither step knows the
rank. -/

/-- **THE OFF-HYPERPLANE SHARE IS AT LEAST ONE**, at every rank and every size.
Parseval in the direction of the normal is carried entirely by the atoms that miss
the hyperplane, and each of them contributes at most its own share. -/
theorem one_le_sum_offFlat_share (D : WeightedDesign m k) (flat : Finset (Fin m))
    {normal : Fin k → ℝ} (hnormal : normal ≠ 0)
    (hflat : ∀ label ∈ flat, D.atom label ⬝ᵥ normal = 0) :
    1 ≤ ∑ label ∈ flatᶜ, D.weight label * leverageOf (D.atom label) := by
  classical
  have hnormPos : 0 < normal ⬝ᵥ normal := dotProduct_self_pos hnormal
  have henergy := sum_compl_weighted_sq_eq_energy_of_orthogonal D flat normal hflat
  have hbound : ∑ label ∈ flatᶜ, D.weight label * (D.atom label ⬝ᵥ normal) ^ 2
      ≤ ∑ label ∈ flatᶜ,
          D.weight label * leverageOf (D.atom label) * (normal ⬝ᵥ normal) := by
    refine Finset.sum_le_sum fun label _ => ?_
    have hcs := sq_dotProduct_le_leverage_mul (D.atom label) normal
    have hw := (D.weight_pos label).le
    nlinarith [hcs, hw]
  rw [henergy, ← Finset.sum_mul] at hbound
  have hstep : normal ⬝ᵥ normal
      ≤ (∑ label ∈ flatᶜ, D.weight label * leverageOf (D.atom label))
        * (normal ⬝ᵥ normal) := hbound
  nlinarith [hstep, hnormPos]

/-- **A HYPERPLANE OF A DESIGN WITH NO FULL SHARE MISSES AT LEAST TWO ATOMS.**
The off-hyperplane shares total at least one and each is below one, so there are at
least two of them. -/
theorem two_le_card_offFlat_of_forall_share_lt_one (D : WeightedDesign m k)
    (hshare : ∀ label : Fin m, D.weight label * leverageOf (D.atom label) < 1)
    (flat : Finset (Fin m)) {normal : Fin k → ℝ} (hnormal : normal ≠ 0)
    (hflat : ∀ label ∈ flat, D.atom label ⬝ᵥ normal = 0) :
    2 ≤ flatᶜ.card := by
  classical
  have hfloor := one_le_sum_offFlat_share D flat hnormal hflat
  by_contra hsmall
  push_neg at hsmall
  interval_cases hcard : flatᶜ.card
  · rw [Finset.card_eq_zero] at hcard
    rw [hcard, Finset.sum_empty] at hfloor
    linarith
  · obtain ⟨label, hlabel⟩ := Finset.card_eq_one.mp hcard
    rw [hlabel, Finset.sum_singleton] at hfloor
    linarith [hshare label]

/-- **AT MOST `size - 2` ATOMS LIE IN A HYPERPLANE**, whenever no atom carries a
full share.  The complementary reading of the previous theorem. -/
theorem card_flat_le_of_forall_share_lt_one (D : WeightedDesign m k)
    (hshare : ∀ label : Fin m, D.weight label * leverageOf (D.atom label) < 1)
    (flat : Finset (Fin m)) {normal : Fin k → ℝ} (hnormal : normal ≠ 0)
    (hflat : ∀ label ∈ flat, D.atom label ⬝ᵥ normal = 0) :
    flat.card + 2 ≤ m := by
  have hoff := two_le_card_offFlat_of_forall_share_lt_one D hshare flat hnormal hflat
  have hsplit := Finset.card_add_card_compl flat
  rw [Fintype.card_fin] at hsplit
  omega

/-- **A FULL SHARE ORTHOGONALISES EVERY OTHER ATOM.**  Parseval against the atom's
own direction is an equality, so every other term of the Parseval sum vanishes.
At every rank, every size and every weight. -/
theorem dotProduct_eq_zero_of_share_eq_one (D : WeightedDesign m k) {full : Fin m}
    (hshare : D.weight full * leverageOf (D.atom full) = 1) (other : Fin m)
    (hother : other ≠ full) : D.atom other ⬝ᵥ D.atom full = 0 := by
  classical
  have hparseval := parseval_weighted_sum_sq D (D.atom full)
  have hlev : D.atom full ⬝ᵥ D.atom full = leverageOf (D.atom full) := by
    rw [leverageOf_eq_dotProduct]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun c => D.weight c * (D.atom c ⬝ᵥ D.atom full) ^ 2) (Finset.mem_univ full)
  have hnonneg : ∀ c ∈ Finset.univ.erase full,
      0 ≤ D.weight c * (D.atom c ⬝ᵥ D.atom full) ^ 2 := fun c _ => by
    have := (D.weight_pos c).le; positivity
  have hrest : ∑ c ∈ Finset.univ.erase full,
      D.weight c * (D.atom c ⬝ᵥ D.atom full) ^ 2 = 0 := by
    have hlead : D.weight full * (D.atom full ⬝ᵥ D.atom full) ^ 2
        = leverageOf (D.atom full) := by
      rw [hlev]
      calc D.weight full * leverageOf (D.atom full) ^ 2
          = (D.weight full * leverageOf (D.atom full)) * leverageOf (D.atom full) := by ring
        _ = leverageOf (D.atom full) := by rw [hshare, one_mul]
    have htotal : D.weight full * (D.atom full ⬝ᵥ D.atom full) ^ 2
        + ∑ c ∈ Finset.univ.erase full, D.weight c * (D.atom c ⬝ᵥ D.atom full) ^ 2
        = leverageOf (D.atom full) := by
      rw [hsplit, hparseval, hlev]
    rw [hlead] at htotal
    linarith
  have hterm : D.weight other * (D.atom other ⬝ᵥ D.atom full) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrest other
      (Finset.mem_erase.mpr ⟨hother, Finset.mem_univ other⟩)
  rcases mul_eq_zero.mp hterm with hw | hsq
  · exact absurd hw (D.weight_pos other).ne'
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq


/-! ## Part 2 -- the two dependency laws of the Naimark pairing

`NaimarkDual.dependency` says the weighted mixed moment of the atoms against the
dual atoms vanishes.  Read once in each slot it gives two families of exact
dependencies, one on each side of the pairing.  Nothing else is used below. -/

/-- **THE DUAL PARSEVAL LAW, AS A SUM OF SQUARES.**  The twin of
`Gtz.parseval_weighted_sum_sq` on the dual side. -/
theorem coParseval_weighted_sum_sq (N : NaimarkDual D r) (probe : Fin r → ℝ) :
    ∑ c, D.weight c * (N.co c ⬝ᵥ probe) ^ 2 = probe ⬝ᵥ probe := by
  have hkey : probe ⬝ᵥ ((∑ c, D.weight c • atomMatrix (N.co c)) *ᵥ probe)
      = ∑ c, D.weight c * (N.co c ⬝ᵥ probe) ^ 2 := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_atomMatrix_mulVec_self]
  rw [N.coParseval, Matrix.one_mulVec] at hkey
  exact hkey.symm

/-- **THE DUAL ATOMS SPAN.**  A vector annihilated by every dual atom is zero. -/
theorem exists_co_dotProduct_ne_zero (N : NaimarkDual D r) {probe : Fin r → ℝ}
    (hprobe : probe ≠ 0) : ∃ c : Fin m, N.co c ⬝ᵥ probe ≠ 0 := by
  by_contra hnone
  push_neg at hnone
  have hsum := coParseval_weighted_sum_sq N probe
  have hzero : ∑ c, D.weight c * (N.co c ⬝ᵥ probe) ^ 2 = 0 :=
    Finset.sum_eq_zero fun c _ => by rw [hnone c]; ring
  rw [hzero] at hsum
  exact absurd hsum.symm (ne_of_gt (dotProduct_self_pos hprobe))

/-- **THE ATOMS SPAN.**  A vector annihilated by every atom is zero. -/
theorem exists_atom_dotProduct_ne_zero (D : WeightedDesign m k) {probe : Fin k → ℝ}
    (hprobe : probe ≠ 0) : ∃ c : Fin m, D.atom c ⬝ᵥ probe ≠ 0 := by
  by_contra hnone
  push_neg at hnone
  have hsum := parseval_weighted_sum_sq D probe
  have hzero : ∑ c, D.weight c * (D.atom c ⬝ᵥ probe) ^ 2 = 0 :=
    Finset.sum_eq_zero fun c _ => by rw [hnone c]; ring
  rw [hzero] at hsum
  exact absurd hsum.symm (ne_of_gt (dotProduct_self_pos hprobe))

/-- **EVERY PROBE OF THE DESIGN IS A DEPENDENCY OF THE DUAL.**  The atom readings,
weighted, annihilate the dual atoms.  This is `NaimarkDual.dependency` contracted
against the probe in the design slot. -/
theorem sum_weightedReading_smul_co (N : NaimarkDual D r) (probe : Fin k → ℝ) :
    ∑ c, (D.weight c * (D.atom c ⬝ᵥ probe)) • N.co c = 0 := by
  funext coord
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hrow : ∀ c : Fin m, D.weight c * (D.atom c ⬝ᵥ probe) * N.co c coord
      = ∑ i, probe i * (D.weight c * D.atom c i * N.co c coord) := by
    intro c
    rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun c _ => hrow c, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, N.dependency i coord, mul_zero]

/-- **EVERY PROBE OF THE DUAL IS A DEPENDENCY OF THE DESIGN.**  The same law
contracted in the dual slot. -/
theorem sum_weightedCoReading_smul_atom (N : NaimarkDual D r) (probe : Fin r → ℝ) :
    ∑ c, (D.weight c * (N.co c ⬝ᵥ probe)) • D.atom c = 0 := by
  funext coord
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hrow : ∀ c : Fin m, D.weight c * (N.co c ⬝ᵥ probe) * D.atom c coord
      = ∑ j, probe j * (D.weight c * D.atom c coord * N.co c j) := by
    intro c
    rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun c _ => hrow c, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, N.dependency coord j, mul_zero]

/-! ## Part 3 -- the exchange

A hyperplane that holds all but two of one side manufactures a parallel pair on
the other side.  Both directions are one application of Part 2. -/

/-- **A FLAT OF THE DUAL IS A PARALLEL PAIR OF THE DESIGN.**  If one nonzero vector
annihilates every dual atom outside a two-element set, the design carries a
dependency on those two labels.  Every rank, every size, every weight. -/
theorem hasSparseDependency_of_coFlat (N : NaimarkDual D r) {probe : Fin r → ℝ}
    (hprobe : probe ≠ 0) {first second : Fin m} (hne : first ≠ second)
    (hflat : ∀ c : Fin m, c ≠ first → c ≠ second → N.co c ⬝ᵥ probe = 0) :
    HasSparseDependency D := by
  classical
  obtain ⟨live, hlive⟩ := exists_co_dotProduct_ne_zero N hprobe
  refine ⟨fun c => D.weight c * (N.co c ⬝ᵥ probe), first, second, hne, ?_, ?_,
    sum_weightedCoReading_smul_atom N probe⟩
  · intro hzero
    have := congrFun hzero live
    simp only [Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with hw | hread
    · exact absurd hw (D.weight_pos live).ne'
    · exact hlive hread
  · intro other hfirst hsecond
    show D.weight other * (N.co other ⬝ᵥ probe) = 0
    rw [hflat other hfirst hsecond, mul_zero]

/-- **THE EXCHANGE, IN THE HINGE VOCABULARY.** -/
theorem hasParallelPair_of_coFlat (N : NaimarkDual D r) {probe : Fin r → ℝ}
    (hprobe : probe ≠ 0) {first second : Fin m} (hne : first ≠ second)
    (hflat : ∀ c : Fin m, c ≠ first → c ≠ second → N.co c ⬝ᵥ probe = 0) :
    HasParallelPair D :=
  (hasParallelPair_iff_hasSparseDependency D).mpr
    (hasSparseDependency_of_coFlat N hprobe hne hflat)

/-- **A FLAT OF THE DESIGN IS A PARALLEL PAIR OF THE SHARP DESIGN.**  The mirror
statement, at every rank.  `Gtz.hasParallelPair_naimarkSharpDesign_of_fourCoplanar`
is the `(6,3)` instance, which needed the fifteen-pairs-to-twenty-quadruples
bijection of that one cell; this needs nothing but the dependency law. -/
theorem hasSparseDependency_naimarkSharpDesign_of_flat {N : NaimarkDual D r}
    (F : SharpFrame N) (hm : 2 ≤ m) {probe : Fin k → ℝ} (hprobe : probe ≠ 0)
    {first second : Fin m} (hne : first ≠ second)
    (hflat : ∀ c : Fin m, c ≠ first → c ≠ second → D.atom c ⬝ᵥ probe = 0) :
    HasSparseDependency (naimarkSharpDesign F hm) := by
  classical
  obtain ⟨live, hlive⟩ := exists_atom_dotProduct_ne_zero D hprobe
  refine ⟨fun c => D.weight c * (D.atom c ⬝ᵥ probe) / sharpScale D c, first, second, hne,
    ?_, ?_, ?_⟩
  · intro hzero
    have hterm := congrFun hzero live
    simp only [Pi.zero_apply] at hterm
    rcases div_eq_zero_iff.mp hterm with hnum | hden
    · rcases mul_eq_zero.mp hnum with hw | hread
      · exact absurd hw (D.weight_pos live).ne'
      · exact hlive hread
    · exact absurd hden (sharpScale_pos D hm live).ne'
  · intro other hfirst hsecond
    show D.weight other * (D.atom other ⬝ᵥ probe) / sharpScale D other = 0
    rw [hflat other hfirst hsecond, mul_zero, zero_div]
  · have hterm : ∀ c : Fin m,
        (D.weight c * (D.atom c ⬝ᵥ probe) / sharpScale D c) •
            (naimarkSharpDesign F hm).atom c
          = F.whitenᵀ *ᵥ ((D.weight c * (D.atom c ⬝ᵥ probe)) • N.co c) := by
      intro c
      have hscale : D.weight c * (D.atom c ⬝ᵥ probe) / sharpScale D c * sharpScale D c
          = D.weight c * (D.atom c ⬝ᵥ probe) :=
        div_mul_cancel₀ _ (sharpScale_pos D hm c).ne'
      rw [naimarkSharpDesign_atom, naimarkSharpAtom]
      simp only [Matrix.mulVec_smul, smul_smul, hscale]
    rw [Finset.sum_congr rfl fun c _ => hterm c, ← Matrix.mulVec_sum,
      sum_weightedReading_smul_co N probe, Matrix.mulVec_zero]

/-- **THE MIRROR EXCHANGE, IN THE HINGE VOCABULARY.** -/
theorem hasParallelPair_naimarkSharpDesign_of_flat {N : NaimarkDual D r}
    (F : SharpFrame N) (hm : 2 ≤ m) {probe : Fin k → ℝ} (hprobe : probe ≠ 0)
    {first second : Fin m} (hne : first ≠ second)
    (hflat : ∀ c : Fin m, c ≠ first → c ≠ second → D.atom c ⬝ᵥ probe = 0) :
    HasParallelPair (naimarkSharpDesign F hm) :=
  (hasParallelPair_iff_hasSparseDependency _).mpr
    (hasSparseDependency_naimarkSharpDesign_of_flat F hm hprobe hne hflat)

/-- **A FULL SHARE IS A PARALLEL PAIR OF THE SHARP DESIGN.**  A share-one atom
orthogonalises every other atom, so its own direction is a normal to all but one
of them, hence to all but two.  At every rank and every size from three up. -/
theorem hasParallelPair_naimarkSharpDesign_of_share_eq_one {N : NaimarkDual D r}
    (F : SharpFrame N) (hm : 2 ≤ m) (hthree : 3 ≤ m) {full : Fin m}
    (hshare : D.weight full * leverageOf (D.atom full) = 1) :
    HasParallelPair (naimarkSharpDesign F hm) := by
  classical
  have hlev : 0 < leverageOf (D.atom full) := by
    have hw := D.weight_pos full
    nlinarith [hshare]
  have hne : D.atom full ≠ 0 := by
    intro hzero
    rw [hzero] at hlev
    simp only [leverageOf, Pi.zero_apply] at hlev
    norm_num at hlev
  obtain ⟨other, hother⟩ := Fintype.exists_ne_of_one_lt_card
    (by simp only [Fintype.card_fin]; omega) full
  exact hasParallelPair_naimarkSharpDesign_of_flat F hm hne (hother.symm)
    (fun c hcfull _ => dotProduct_eq_zero_of_share_eq_one D hshare c hcfull)


/-! ## Part 4 -- the co-hinge, and the hinge it implies

The hinge asks a tie for two parallel atoms.  The CO-HINGE asks a tie for one
hyperplane that holds all but two of its atoms.  Part 3 turns the second into the
first across the Naimark pairing, at every rank and every size. -/

/-- **THE CO-HINGE AT A CELL.**  Every tie of the cell carries a nonzero normal
that annihilates all but two of its atoms.

`Gtz.card_flat_le_of_forall_share_lt_one` says `size - 2` is the largest number of
atoms a hyperplane can hold whenever no atom carries a full share, so the co-hinge
asks for the EXTREME case of that bound. -/
def CoHingeHoldsAtSize (size rank : ℕ) : Prop :=
  ∀ D : WeightedDesign size rank, IsTie D →
    ∃ (normal : Fin rank → ℝ) (first second : Fin size),
      normal ≠ 0 ∧ first ≠ second
        ∧ ∀ c : Fin size, c ≠ first → c ≠ second → D.atom c ⬝ᵥ normal = 0

/-- An invertible square matrix moves no nonzero vector to zero. -/
theorem mulVec_ne_zero_of_isUnit_det {size : ℕ} {A : Matrix (Fin size) (Fin size) ℝ}
    (hA : IsUnit A.det) {v : Fin size → ℝ} (hv : v ≠ 0) : A *ᵥ v ≠ 0 := by
  intro hzero
  refine hv ?_
  have hback : A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  rw [hzero, Matrix.mulVec_zero] at hback
  exact hback.symm

/-- **A NORMAL OF THE SHARP DESIGN IS A NORMAL OF THE DUAL ATOMS.**  The whitener is
an invertible congruence and the sharp scale is positive, so the two flat
conditions are the same condition read through one change of basis. -/
theorem co_dotProduct_eq_zero_of_naimarkSharpAtom_dotProduct_eq_zero {N : NaimarkDual D r}
    (F : SharpFrame N) (hm : 2 ≤ m) {normal : Fin r → ℝ} {c : Fin m}
    (hread : (naimarkSharpDesign F hm).atom c ⬝ᵥ normal = 0) :
    N.co c ⬝ᵥ (F.whiten *ᵥ normal) = 0 := by
  have hexpand : (naimarkSharpDesign F hm).atom c ⬝ᵥ normal
      = sharpScale D c * (N.co c ⬝ᵥ (F.whiten *ᵥ normal)) := by
    rw [naimarkSharpDesign_atom, naimarkSharpAtom,
      dotProduct_mulVec_transpose F.whiten (sharpScale D c • N.co c) normal,
      smul_dotProduct, smul_eq_mul]
  rw [hexpand] at hread
  rcases mul_eq_zero.mp hread with hscale | hzero
  · exact absurd hscale (sharpScale_pos D hm c).ne'
  · exact hzero

/-- **THE CO-HINGE ONE CELL ACROSS IMPLIES THE HINGE.**  At every rank, every
corank and every size: if every tie of the cell `(size, corank)` has `size - 2`
atoms in a hyperplane, then every tie of the cell `(size, rank)` has a parallel
pair.

The chain is three landed steps and one new one.  The tie transports to the sharp
design at every weight (`Gtz.isTie_naimarkSharpDesign_of_isTie`), the co-hinge
supplies a normal there, the whitener carries that normal to the dual atoms, and
`Gtz.hasParallelPair_of_coFlat` turns it into a parallel pair of the design. -/
theorem hingeHoldsAtSize_of_coHingeHoldsAtSize {size rank corank : ℕ}
    (hsum : rank + corank = size) (hsize : 2 ≤ size)
    (hco : CoHingeHoldsAtSize size corank) : HingeHoldsAtSize size rank := by
  intro D htie
  obtain ⟨N⟩ := exists_naimarkDual D hsum
  obtain ⟨F⟩ := exists_sharpFrame N hsize
  have hdualTie : IsTie (naimarkSharpDesign F hsize) :=
    isTie_naimarkSharpDesign_of_isTie F hsize htie
  obtain ⟨normal, first, second, hnormal, hne, hflat⟩ := hco _ hdualTie
  exact hasParallelPair_of_coFlat N (mulVec_ne_zero_of_isUnit_det F.unit hnormal) hne
    fun c hfirst hsecond =>
      co_dotProduct_eq_zero_of_naimarkSharpAtom_dotProduct_eq_zero F hsize
        (hflat c hfirst hsecond)

/-- **AT THE SELF-DUAL CELL THE TRANSPORT IS AN ENDOMORPHISM.**  `size = 2 * rank`
sends the cell to itself, so the co-hinge and the hinge are two statements about
the SAME cell.  This is the exact sense in which the duality stops descending at
the band's lower endpoint. -/
theorem hingeHoldsAtSize_of_coHinge_selfDual {rank : ℕ} (hrank : 1 ≤ rank)
    (hco : CoHingeHoldsAtSize (2 * rank) rank) : HingeHoldsAtSize (2 * rank) rank :=
  hingeHoldsAtSize_of_coHingeHoldsAtSize (by omega) (by omega) hco

/-- **BELOW THE SELF-DUAL CELL THE TRANSPORT LOWERS THE RANK.**  `Gtz.naimark_rank_lt_of_size_lt_two_mul`
records the rank drop; here it is in the hinge vocabulary.  It buys nothing,
because `Gtz.not_hingeHoldsAtSize_succ_rank` refutes the hinge at every cell of
size `rank + 1`, and the tie tower of `Gtz/Wave/BandTieTower.lean` inhabits every
cell below the endpoint. -/
theorem hingeHoldsAtSize_of_coHinge_belowSelfDual {size rank : ℕ} (hsize : 2 ≤ size)
    (hbelow : rank < size) (hstrict : size < 2 * rank)
    (hco : CoHingeHoldsAtSize size (size - rank)) : HingeHoldsAtSize size rank :=
  hingeHoldsAtSize_of_coHingeHoldsAtSize (by omega) hsize hco

/-- **THE FIRST BAND CELL OF RANK FOUR.**  `(8,4)` is self-dual, so its co-hinge is a
statement about `(8,4)` itself: every `(8,4)` tie has six atoms in a hyperplane of
`ℝ^4`. -/
theorem hingeHoldsAtSize_eight_four_of_coHinge (hco : CoHingeHoldsAtSize 8 4) :
    HingeHoldsAtSize 8 4 :=
  hingeHoldsAtSize_of_coHingeHoldsAtSize (by norm_num) (by norm_num) hco

/-- **THE SECOND BAND CELL OF RANK FOUR.**  `(9,4)` is above its self-dual cell, so
the transport raises the rank: the co-hinge that decides it lives at `(9,5)`. -/
theorem hingeHoldsAtSize_nine_four_of_coHinge (hco : CoHingeHoldsAtSize 9 5) :
    HingeHoldsAtSize 9 4 :=
  hingeHoldsAtSize_of_coHingeHoldsAtSize (by norm_num) (by norm_num) hco

/-- **THE THRESHOLD CELL OF RANK FOUR.**  `(10,4)` transports to `(10,6)`. -/
theorem hingeHoldsAtSize_ten_four_of_coHinge (hco : CoHingeHoldsAtSize 10 6) :
    HingeHoldsAtSize 10 4 :=
  hingeHoldsAtSize_of_coHingeHoldsAtSize (by norm_num) (by norm_num) hco

/-- **THE THRESHOLD CELL OF RANK THREE.**  `(6,3)` is self-dual too, and the
transport is the same endomorphism there: every `(6,3)` tie with four coplanar
atoms is a `(6,3)` tie with a parallel pair.  This recovers, with no bracket and no
cell-specific bijection, the direction of the `(6,3)` dictionary that
`Gtz.hasParallelPair_naimarkSharpDesign_of_fourCoplanar` carries at that one
cell. -/
theorem hingeHoldsAtSize_six_three_of_coHinge (hco : CoHingeHoldsAtSize 6 3) :
    HingeHoldsAtSize 6 3 :=
  hingeHoldsAtSize_of_coHingeHoldsAtSize (by norm_num) (by norm_num) hco

end Gtz
