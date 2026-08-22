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
import Gtz.Wave.SubsetDeterminantLayerProfile
import Gtz.Design.StratumEmptinessLedger
import Gtz.Wave.DualityMonotone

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


/-! ## Part 5 -- the self-dual cell, at every rank

`Gtz.naimark_rank_eq_iff_size_eq_two_mul` names `size = 2 * rank` as the cell the
Naimark dual maps to itself.  The campaign carried the tie involution there only
at `(6,3)`, and only through a bracket bijection of that one cell.  The sharp
transport of `Gtz/Wave/PrimitiveTieSharpTransport.lean` is already general; what
was missing is the BICONDITIONAL, which needs the dual rank to equal the rank. -/

/-- **THE TIE INVOLUTION AT EVERY SELF-DUAL CELL, AT EVERY WEIGHT.**  A design of the
cell `size = 2 * rank` is a tie exactly when its sharp design is.

`Gtz.isTie_naimarkSharpDesign_iff_sixThree` is the `(6,3)` instance.
`Gtz.isTie_naimarkDual_iff_of_uniform` is the same statement across the NAIMARK
dual, and it needs the weight to be uniform; this one carries the design's own
weights. -/
theorem isTie_naimarkSharpDesign_iff_selfDual (D : WeightedDesign m k) {N : NaimarkDual D k}
    (F : SharpFrame N) (hm : 2 ≤ m) :
    IsTie (naimarkSharpDesign F hm) ↔ IsTie D := by
  classical
  refine ⟨fun hdual => ⟨?_, fun S hcardS hstrict => ?_⟩,
    isTie_naimarkSharpDesign_of_isTie F hm⟩
  · obtain ⟨C, hcard, hdom⟩ := hdual.1
    refine ⟨Cᶜ, card_compl_of_naimark' (N := N) hcard, ?_⟩
    refine (dominates_iff_dominates_naimarkSharpDesign_compl_finset F hm Cᶜ
      (card_compl_of_naimark' (N := N) hcard)).mpr ?_
    rwa [compl_compl]
  · exact hdual.2 Sᶜ (card_compl_of_naimark N hcardS)
      ((posDef_gap_iff_posDef_gap_naimarkSharpDesign_compl_finset F hm S hcardS).mp hstrict)

/-- **THE FREE INVOLUTION ON THE TIES OF A SELF-DUAL CELL.**  The sharp design of a
tie is a tie of the same cell, sharpening twice returns the design, and the sharp
design is never the design.  So the ties of a self-dual cell come in genuine
pairs, at every rank. -/
theorem exists_partner_isTie_selfDual (D : WeightedDesign m k) (hself : k + k = m)
    (hm : 2 ≤ m) (htie : IsTie D) :
    ∃ E : WeightedDesign m k, IsTie E ∧ E ≠ D := by
  obtain ⟨N⟩ := exists_naimarkDual D hself
  obtain ⟨F⟩ := exists_sharpFrame N hm
  exact ⟨naimarkSharpDesign F hm, isTie_naimarkSharpDesign_of_isTie F hm htie,
    naimarkSharpDesign_ne_self N F hm⟩

/-! ## Part 6 -- the complementary straddle at every self-dual cell

`Gtz.tie_straddles_every_complementary_pair` is the `(6,3)` instance of a normal
form whose every ingredient is already general.  The only cell-specific input is
that the complement of a `rank`-subset is a `rank`-subset, which
`Gtz.card_compl_eq_rank_of_two_mul` supplies at every self-dual cell. -/

/-- **A DESIGN WITH NO DOMINATOR STRADDLES EVERY COMPLEMENTARY PAIR**, at every
self-dual cell.  The `C(2·rank, rank)` selections are `C(2·rank, rank)/2`
complementary pairs, each governed by ONE matrix against ONE background. -/
theorem straddles_every_complementary_pair_selfDual {rank : ℕ}
    (D : WeightedDesign (2 * rank) rank)
    (hnodom : ∀ selected : Finset (Fin (2 * rank)), selected.card = rank →
      ¬ Dominates D selected)
    (selected : Finset (Fin (2 * rank))) (hcard : selected.card = rank) :
    ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosSemidef
      ∧ ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) - complementDiff D selected).PosSemidef :=
  (straddle_iff_no_dominator D selected).mp
    ⟨hnodom selected hcard, hnodom selectedᶜ (card_compl_eq_rank_of_two_mul hcard)⟩

/-- **A DOUBLY DOMINATING PAIR RAISES THE WHOLE ATOM TOTAL TO TWICE THE IDENTITY.**
The two gap matrices of a complementary pair are the two signs of one matrix
against the background `S_all - 2·1`, so their sum is twice that background.  No
self-duality is used: only that the two selections are complementary. -/
theorem background_posSemidef_of_dominates_compl (D : WeightedDesign m k)
    (selected : Finset (Fin m)) (hdom : Dominates D selected)
    (hcompl : Dominates D selectedᶜ) :
    (subsetSum D Finset.univ - (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
  have hplus := (dominates_iff_posSemidef_add_complementDiff D selected).mp hdom
  have hminus := (dominates_compl_iff_posSemidef_sub_complementDiff D selected).mp hcompl
  have hsum := hplus.add hminus
  have hrewrite : ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected)
      + ((subsetSum D Finset.univ - (2 : ℝ) • 1) - complementDiff D selected)
      = (2 : ℝ) • (subsetSum D Finset.univ - (2 : ℝ) • 1) := by module
  rw [hrewrite] at hsum
  exact (posSemidef_two_smul_iff _).mp hsum

/-- **NO COMPLEMENTARY PAIR IS DOUBLY DOMINATING WHEN THE TOTAL DIPS BELOW TWO.**
The contrapositive, in the form the counting uses: if one probe reads the
unweighted atom total below twice its own norm, then each complementary pair
contributes at most one dominator. -/
theorem not_dominates_compl_of_energy_lt (D : WeightedDesign m k)
    (selected : Finset (Fin m)) {probe : Fin k → ℝ}
    (hprobe : probe ⬝ᵥ (subsetSum D Finset.univ *ᵥ probe) < 2 * (probe ⬝ᵥ probe)) :
    ¬ (Dominates D selected ∧ Dominates D selectedᶜ) := by
  rintro ⟨hdom, hcompl⟩
  have hback := background_posSemidef_of_dominates_compl D selected hdom hcompl
  have hread := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hback).2 probe
  rw [star_trivial] at hread
  have hexpand : probe ⬝ᵥ ((subsetSum D Finset.univ
        - (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ probe)
      = probe ⬝ᵥ (subsetSum D Finset.univ *ᵥ probe) - 2 * (probe ⬝ᵥ probe) := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  rw [hexpand] at hread
  linarith

/-- Doubling neither creates nor destroys positive definiteness.  The definite twin
of `Gtz.posSemidef_two_smul_iff`. -/
theorem posDef_two_smul_iff (form : Matrix (Fin k) (Fin k) ℝ) :
    ((2 : ℝ) • form).PosDef ↔ form.PosDef := by
  constructor
  · intro hform
    have := hform.smul (by norm_num : (0:ℝ) < 1 / 2)
    simpa [smul_smul] using this
  · intro hform
    exact hform.smul (by norm_num : (0:ℝ) < 2)

/-- **A TIE HAS NO DEFINITE SIGN AT ANY COMPLEMENTARY PAIR.**  A tie refuses every
strict dominator, and the two gap matrices of a complementary pair are the two
signs of one matrix against the background `S_all - 2·1`.  So at a self-dual cell
BOTH signs of every pair matrix fail to clear the background definitely. -/
theorem tie_no_definite_sign_at_complementary_pair {rank : ℕ}
    (D : WeightedDesign (2 * rank) rank) (htie : IsTie D)
    (selected : Finset (Fin (2 * rank))) (hcard : selected.card = rank) :
    ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosDef
      ∧ ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) - complementDiff D selected).PosDef := by
  have hcompl := card_compl_eq_rank_of_two_mul hcard
  constructor
  · intro hposDef
    refine htie.2 selected hcard ?_
    refine (posDef_two_smul_iff _).mp ?_
    rw [two_smul_gap_eq D selected]
    exact hposDef
  · intro hposDef
    refine htie.2 selectedᶜ hcompl ?_
    refine (posDef_two_smul_iff _).mp ?_
    rw [two_smul_gap_compl_eq D selected]
    exact hposDef

/-- **AND ONE PAIR CARRIES A SEMIDEFINITE SIGN.**  The dominating selection of a tie
puts its own pair matrix inside the background at one end, while every sign of
every pair stays off the definite cone. -/
theorem exists_complementary_pair_semidefinite_of_isTie {rank : ℕ}
    (D : WeightedDesign (2 * rank) rank) (htie : IsTie D) :
    ∃ (selected : Finset (Fin (2 * rank))), selected.card = rank
      ∧ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosSemidef
      ∧ ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosDef := by
  obtain ⟨C, hcard, hdom⟩ := htie.1
  exact ⟨C, hcard, (dominates_iff_posSemidef_add_complementDiff D C).mp hdom,
    (tie_no_definite_sign_at_complementary_pair D htie C hcard).1⟩

/-- **THE `(8,4)` STRADDLE, IN MATRIX FORM.**  At the self-dual cell of rank four the
seventy four-subsets are THIRTY-FIVE complementary pairs, each governed by ONE
matrix against ONE background.  A tie leaves every sign of every pair matrix off
the definite cone, and puts at least one of them on its boundary.

The dependency-space reading is `Gtz.eightFour_straddle_of_isTie`; this is the
matrix reading, which the tree carried only at `(6,3)` and only for a design with
NO dominator at all. -/
theorem eightFour_tie_straddle (D : WeightedDesign 8 4) (htie : IsTie D)
    (selected : Finset (Fin 8)) (hcard : selected.card = 4) :
    ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosDef
      ∧ ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) - complementDiff D selected).PosDef :=
  tie_no_definite_sign_at_complementary_pair (rank := 4) D htie selected hcard

/-- **THE `(8,4)` BACKGROUND IS POSITIVE.**  Every leverage at least two caps every
weight by one half (`Gtz.weight_le_half_of_two_le_leverage`), and then the
background clears zero, so the straddle is a genuine two-sided condition rather
than a vacuous one. -/
theorem eightFour_background_posSemidef (D : WeightedDesign 8 4)
    (hshare : ∀ c, D.weight c * leverageOf (D.atom c) ≤ 1)
    (hlev : ∀ c, 2 ≤ leverageOf (D.atom c)) :
    (subsetSum D Finset.univ - (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef :=
  background_posSemidef_of_weight_le_half D (weight_le_half_of_two_le_leverage D hshare hlev)

/-- **THE `(8,4)` TIE INVOLUTION.**  `(8,4)` is the self-dual cell of rank four, so
the sharp duality is a free involution on its ties, at every weight. -/
theorem eightFour_exists_partner_isTie (D : WeightedDesign 8 4) (htie : IsTie D) :
    ∃ E : WeightedDesign 8 4, IsTie E ∧ E ≠ D :=
  exists_partner_isTie_selfDual D (by norm_num) (by norm_num) htie


/-! ## Part 7 -- the pair layer of the determinant profile, at rank four

`Gtz.sum_det_subsetSum_sub_one_layer` is general: at every subset size from the
rank up, the aggregate of the gap determinants is one integral combination of the
elementary symmetric functions of the unweighted moment `N = Σ_c g_c g_cᵀ`, with
the count `C(size - level, chosenCard - level)` on the layer `level`.

The rank-three residual reads two of those layers, the RANK layer and the CO-ATOM
layer.  At rank three their counts on the PAIR layer agree, so the pair layer --
the only layer that sees pair geometry, since `e_2(N) = Σ_{a<b} w_ab` by
Cauchy-Binet -- cancels from their difference, and no argument built on the
spectrum of `N` alone can separate the two.  That cancellation is a coincidence of
the rank, not of the size: it holds at every size at rank three, and at NO size
from six up at rank four. -/

/-- **THE TWO LAYERS THE RESIDUAL READS, AS ONE COMBINATION.**  The rank layer minus
the co-atom layer, with the count differences exposed. -/
theorem sum_det_gap_rank_layer_sub_coAtom_layer (D : WeightedDesign m k) (hk : k ≤ m - 1) :
    (∑ selected ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (subsetSum D selected - 1).det)
      - (∑ selected ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - 1),
          (subsetSum D selected - 1).det)
      = ∑ level ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k + level)
          * ((((m - level).choose (k - level) : ℕ) : ℝ)
              - (((m - level).choose (m - 1 - level) : ℕ) : ℝ))
          * principalMinorTotal (subsetSum D Finset.univ) level := by
  rw [sum_det_subsetSum_sub_one_layer D (le_refl k), sum_det_subsetSum_sub_one_layer D hk,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun level _ => by ring

/-- **AT RANK THREE THE PAIR LAYER CANCELS.**  The two counts on `e_2` agree at every
size, because `C(n, 1) = C(n, n - 1)`. -/
theorem layerCount_pair_eq_of_rank_three (size : ℕ) (hsize : 3 ≤ size) :
    (size - 2).choose (3 - 2) = (size - 2).choose (size - 1 - 2) := by
  have hshift : size - 1 - 2 = (size - 2) - 1 := by omega
  rw [hshift, Nat.choose_symm (by omega)]

/-- **AT RANK FOUR IT NEVER CANCELS**, from size six up.  The rank layer counts
`C(size - 2, 2)` and the co-atom layer counts `C(size - 2, 1) = size - 2`, and the
first exceeds the second at every size from six. -/
theorem layerCount_pair_ne_of_rank_four (size : ℕ) (hsize : 6 ≤ size) :
    (size - 2).choose (4 - 2) ≠ (size - 2).choose (size - 1 - 2) := by
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hsize
  subst hextra
  have hleft : (6 + extra - 2).choose (4 - 2) = (extra + 4).choose 2 := by
    congr 1 <;> omega
  have hright : (6 + extra - 2).choose (6 + extra - 1 - 2) = extra + 4 := by
    have hindex : 6 + extra - 1 - 2 = (6 + extra - 2) - 1 := by omega
    have hbase : 6 + extra - 2 = extra + 4 := by omega
    rw [hindex, Nat.choose_symm (by omega), Nat.choose_one_right, hbase]
  rw [hleft, hright]
  have hsplit : (extra + 4).choose 2 = (extra + 3).choose 1 + (extra + 3).choose 2 := by
    have := Nat.choose_succ_succ (extra + 3) 1
    simpa using this
  have hfloor : (3 : ℕ).choose 2 ≤ (extra + 3).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  rw [Nat.choose_one_right] at hsplit
  norm_num at hfloor
  omega

/-- **THE PAIR-LAYER COUNTS AT `(8,4)`.**  Fifteen against six.  The pair layer
survives the difference of the two hypotheses at the first band cell of rank four,
which is exactly what it does not do at rank three. -/
theorem layerCount_pair_eight_four :
    (8 - 2).choose (4 - 2) = 15 ∧ (8 - 2).choose (8 - 1 - 2) = 6 := by
  constructor <;> decide

/-- The same counts at the threshold cell of rank four: twenty-eight against
eight. -/
theorem layerCount_pair_ten_four :
    (10 - 2).choose (4 - 2) = 28 ∧ (10 - 2).choose (10 - 1 - 2) = 8 := by
  constructor <;> decide

/-! ## Part 8 -- the transfer map from `(6,3)` to `(8,4)`

`Gtz.sixThree_primitiveTie_selfDualPackage` assembles nine clauses about a
primitive `(6,3)` tie.  This part carries across exactly the clauses whose proofs
do not spend `6 = dim Sym_3(ℝ)`, and names the ones that do.

CARRIED: the tie transports to the sharp design and back (Part 5, at every
self-dual cell); the duality is free; the sharp design is all-heavy exactly when
every co-atom set dominates strictly (`Gtz.allHeavy_naimarkSharpDesign_iff`,
already general); the complementary straddle (Part 6); and the flat exchange
(Part 3).

NOT CARRIED, and each for a stated reason:

* ALL-HEAVY.  The dichotomy `Gtz.allHeavy_or_exists_leverage_eq_one_of_isTie` IS
  general and fires at `(8,4)` from the predecessor cell, but the unit-atom branch
  is closed at `(6,3)` only, by `Gtz.hasParallelPair_of_isTie_sixThree_of_unitAtom`,
  whose route spends the rank-two three-class law at `(5,3)`.
* NO `rank + 1` ATOMS IN A HYPERPLANE.  `Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie`
  is size-six and rank-three.  Its proof builds a second plane from a cross axis,
  turns the two planes into a nonzero element of `Sym_3(ℝ)`, and spends the
  six-atom stress trichotomy.  Nothing of that survives when `size < dim Sym_k(ℝ)`.
  What DOES survive at every rank is the weaker cap of Part 1: at most `size - 2`
  atoms lie in a hyperplane whenever no atom carries a full share.
* THE SHARP DUAL IS AGAIN PRIMITIVE.  This is the previous clause read through the
  exchange, so it fails with it. -/

/-- **THE `(8,4)` SELF-DUAL PACKAGE.**  Everything the campaign's `(6,3)` package
states that survives at the self-dual cell of rank four, as one theorem. -/
theorem eightFour_tie_selfDualPackage (D : WeightedDesign 8 4) {N : NaimarkDual D 4}
    (F : SharpFrame N) (height : (2 : ℕ) ≤ 8) (htie : IsTie D) :
    IsTie (naimarkSharpDesign F height)
      ∧ (IsTie (naimarkSharpDesign F height) ↔ IsTie D)
      ∧ naimarkSharpDesign F height ≠ D
      ∧ (AllHeavy (naimarkSharpDesign F height)
          ↔ ∀ label : Fin 8, (subsetSum D (Finset.univ.erase label) - 1).PosDef)
      ∧ (∀ selected : Finset (Fin 8), selected.card = 4 →
          ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosDef
            ∧ ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1)
                - complementDiff D selected).PosDef)
      ∧ (∀ (probe : Fin 4 → ℝ) (first second : Fin 8), probe ≠ 0 → first ≠ second →
          (∀ c : Fin 8, c ≠ first → c ≠ second → D.atom c ⬝ᵥ probe = 0) →
          HasParallelPair (naimarkSharpDesign F height)) := by
  refine ⟨isTie_naimarkSharpDesign_of_isTie F height htie,
    isTie_naimarkSharpDesign_iff_selfDual D F height,
    naimarkSharpDesign_ne_self N F height,
    allHeavy_naimarkSharpDesign_iff F height,
    fun selected hcard => eightFour_tie_straddle D htie selected hcard,
    fun probe first second hprobe hne hflat =>
      hasParallelPair_naimarkSharpDesign_of_flat F height hprobe hne hflat⟩

/-- **THE `(8,4)` PACKAGE WITH THE DUAL OBTAINED.**  Every `(8,4)` tie carries a dual
and a whitening frame, so the package applies with no data supplied. -/
theorem exists_eightFour_tie_selfDualPackage (D : WeightedDesign 8 4) (htie : IsTie D) :
    ∃ E : WeightedDesign 8 4, IsTie E ∧ E ≠ D
      ∧ (∀ selected : Finset (Fin 8), selected.card = 4 →
          ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1) + complementDiff D selected).PosDef
            ∧ ¬ ((subsetSum D Finset.univ - (2 : ℝ) • 1)
                - complementDiff D selected).PosDef) := by
  obtain ⟨N⟩ := exists_naimarkDual D (r := 4) (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N (by norm_num)
  obtain ⟨hdualTie, _, hne, _, hstraddle, _⟩ :=
    eightFour_tie_selfDualPackage D F (by norm_num) htie
  exact ⟨naimarkSharpDesign F (by norm_num), hdualTie, hne, hstraddle⟩

/-- **THE ALL-HEAVY DICHOTOMY AT `(8,4)`.**  The general dichotomy
`Gtz.allHeavy_or_exists_leverage_eq_one_of_isTie` fires at the first band cell of
rank four as soon as the predecessor cell is granted -- and the predecessor cell
is exactly the hypothesis `Skeleton.obligationSubThresholdBandHinge` already
carries there.  So the all-heavy clause of the `(6,3)` package reduces at `(8,4)`
to the UNIT-ATOM branch alone. -/
theorem eightFour_allHeavy_or_exists_unitAtom (D : WeightedDesign 8 4)
    (hpredecessor : GtzWeighted 7 4) (htie : IsTie D) :
    AllHeavy D ∨ ∃ label : Fin 8, leverageOf (D.atom label) = 1 :=
  allHeavy_or_exists_leverage_eq_one_of_isTie (m := 7) (k := 4) D (by norm_num)
    hpredecessor htie

/-- **THE THRESHOLD CELL OF RANK FOUR REPEATS THE RANK-THREE BASIS COINCIDENCE.**
`10 = dim Sym_4(ℝ)`, so `(10,4)` carries exactly as many atoms as the ambient
symmetric space has dimensions, which is the numerology that makes a stress-free
design of `(6,3)` carry a UNIQUE common quadric.  The band cells `(8,4)` and
`(9,4)` carry fewer, and `(8,4)` carries fewer than `(6,3)` does relative to its
own ambient. -/
theorem thresholdCell_dim_sym_rank_four : 4 * (4 + 1) / 2 = 10 ∧ 3 * (3 + 1) / 2 = 6 := by
  constructor <;> norm_num

/-- The two band cells of rank four sit STRICTLY BELOW their ambient symmetric
dimension, which the threshold cell of rank three does not. -/
theorem bandCells_below_dim_sym_rank_four : 8 < 10 ∧ 9 < 10 := by
  constructor <;> norm_num


/-! ## Part 9 -- the duality invariant, and the halving it buys

`Gtz.det_chartGap_mul_det_chartGap_naimarkSharpDesign` is general: the two chart
gap determinants multiply to `(-1)^size` times the pair product `∏_c t_c(1 - t_c)`.
Squaring erases the sign at every size, so the SQUARED determinant and the pair
product are exact reciprocals across the duality.  The tree carried the squared
form only at `(6,3)`.

At a self-dual cell the sharp design sits at the SAME cell and carries the SAME
weights, so the reciprocal law is a statement about two designs of one cell with
one pair product between them.  Exactly one side of every orbit can exceed the
pair product, which halves the stratum. -/

/-- **THE SQUARED RECIPROCAL LAW, AT EVERY RANK AND EVERY SIZE.**  The parity of the
size drops out under the square.  `Gtz.sq_det_chartGap_mul_sq_det_chartGap_sixThree`
is the `(6,3)` instance. -/
theorem sq_det_chartGap_mul_sq_det_chartGap {N : NaimarkDual D r} (F : SharpFrame N)
    (hm : 2 ≤ m) :
    (chartGapOfDesign D).det ^ 2 * (chartGapOfDesign (naimarkSharpDesign F hm)).det ^ 2
      = (∏ c, D.weight c * (1 - D.weight c)) ^ 2 := by
  have hbase := det_chartGap_mul_det_chartGap_naimarkSharpDesign F hm
  have hsign : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc (chartGapOfDesign D).det ^ 2 * (chartGapOfDesign (naimarkSharpDesign F hm)).det ^ 2
      = ((chartGapOfDesign D).det * (chartGapOfDesign (naimarkSharpDesign F hm)).det) ^ 2 := by
        ring
    _ = ((-1 : ℝ) ^ m * ∏ c, D.weight c * (1 - D.weight c)) ^ 2 := by rw [hbase]
    _ = (∏ c, D.weight c * (1 - D.weight c)) ^ 2 := by rw [mul_pow, hsign, one_mul]

/-- The pair product is strictly positive: every weight lies strictly between zero
and one. -/
theorem prod_pairWeight_pos (D : WeightedDesign m k) (hm : 2 ≤ m) :
    0 < ∏ c, D.weight c * (1 - D.weight c) := by
  refine Finset.prod_pos fun c _ => ?_
  have hpos := D.weight_pos c
  have hlt := weight_lt_one D hm c
  nlinarith

/-- **THE DUALITY HALVING.**  At a self-dual cell every tie has a partner tie of the
SAME cell, with the SAME weights, whose squared chart-gap determinant does not
exceed the pair product.

The two squared determinants multiply to the square of the pair product, so they
cannot both exceed it.  The partner is the design itself when the design is
already on the low side. -/
theorem exists_partner_isTie_sq_det_chartGap_le (D : WeightedDesign m k) (hself : k + k = m)
    (hm : 2 ≤ m) (htie : IsTie D) :
    ∃ E : WeightedDesign m k, IsTie E ∧ (∀ c, E.weight c = D.weight c)
      ∧ (chartGapOfDesign E).det ^ 2 ≤ ∏ c, E.weight c * (1 - E.weight c) := by
  classical
  obtain ⟨N⟩ := exists_naimarkDual D hself
  obtain ⟨F⟩ := exists_sharpFrame N hm
  set pairProduct : ℝ := ∏ c, D.weight c * (1 - D.weight c) with hpairProduct
  have hpairPos : 0 < pairProduct := prod_pairWeight_pos D hm
  by_cases hlow : (chartGapOfDesign D).det ^ 2 ≤ pairProduct
  · exact ⟨D, htie, fun _ => rfl, hlow⟩
  · push_neg at hlow
    refine ⟨naimarkSharpDesign F hm, isTie_naimarkSharpDesign_of_isTie F hm htie,
      fun c => rfl, ?_⟩
    have hproduct := sq_det_chartGap_mul_sq_det_chartGap F hm
    have hweights : (∏ c, (naimarkSharpDesign F hm).weight c
        * (1 - (naimarkSharpDesign F hm).weight c)) = pairProduct := rfl
    rw [hweights]
    nlinarith [hproduct, hpairPos, hlow, sq_nonneg (chartGapOfDesign (naimarkSharpDesign F hm)).det]

/-- **THE LOW SIDE DECIDES THE WHOLE STRATUM.**  At a self-dual cell, if no tie sits
on the low side of the duality invariant then the cell carries no tie at all.  The
free involution of `Gtz.exists_partner_isTie_selfDual` acts on the stratum, and
this halving says the two halves are decided together. -/
theorem not_isTie_of_lowSide_empty_selfDual {k m : ℕ} (hself : k + k = m) (hm : 2 ≤ m)
    (hlow : ∀ E : WeightedDesign m k, IsTie E →
      (chartGapOfDesign E).det ^ 2 ≤ (∏ c, E.weight c * (1 - E.weight c)) → False)
    (D : WeightedDesign m k) : ¬ IsTie D := by
  intro htie
  obtain ⟨E, htieE, _, hbound⟩ := exists_partner_isTie_sq_det_chartGap_le D hself hm htie
  exact hlow E htieE hbound

/-- **THE `(8,4)` HALVING.**  Thirty-five complementary pairs and one duality
invariant: the tie stratum of the first band cell of rank four is empty as soon
as its low side is. -/
theorem not_isTie_eightFour_of_lowSide_empty
    (hlow : ∀ E : WeightedDesign 8 4, IsTie E →
      (chartGapOfDesign E).det ^ 2 ≤ (∏ c, E.weight c * (1 - E.weight c)) → False)
    (D : WeightedDesign 8 4) : ¬ IsTie D :=
  not_isTie_of_lowSide_empty_selfDual (by norm_num) (by norm_num) hlow D

/-- **THE `(6,3)` HALVING**, the same statement at the self-dual cell of rank
three. -/
theorem not_isTie_sixThree_of_lowSide_empty
    (hlow : ∀ E : WeightedDesign 6 3, IsTie E →
      (chartGapOfDesign E).det ^ 2 ≤ (∏ c, E.weight c * (1 - E.weight c)) → False)
    (D : WeightedDesign 6 3) : ¬ IsTie D :=
  not_isTie_of_lowSide_empty_selfDual (by norm_num) (by norm_num) hlow D


/-! ## Part 10 -- the exchange is an equivalence

Part 3 manufactures a parallel pair from a flat.  The converse needs one dimension
count, and only one: the dependency space of a design has dimension `size - rank`,
the dual atoms inject into it, so they FILL it.  Then every dependency of the
design -- in particular the two-label one that a parallel pair names -- is read by
a vector of `ℝ^(size - rank)`, and that vector is a normal to all but two of the
dual atoms. -/

/-- The dependency map: a coefficient vector to the combination it names. -/
noncomputable def dependencyMap (D : WeightedDesign m k) : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun coeff := ∑ c, coeff c • D.atom c
  map_add' x y := by
    simp only [Pi.add_apply, add_smul]
    rw [Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
    rw [Finset.smul_sum]

@[simp] theorem dependencyMap_apply (D : WeightedDesign m k) (coeff : Fin m → ℝ) :
    dependencyMap D coeff = ∑ c, coeff c • D.atom c := rfl

/-- **THE DEPENDENCY MAP IS ONTO.**  Parseval names a preimage of every target
explicitly: the weighted readings of the target. -/
theorem dependencyMap_surjective (D : WeightedDesign m k) :
    Function.Surjective (dependencyMap D) := by
  intro target
  refine ⟨fun c => D.weight c * (D.atom c ⬝ᵥ target), ?_⟩
  have hterm : ∀ c : Fin m, (D.weight c * (D.atom c ⬝ᵥ target)) • D.atom c
      = (D.weight c • atomMatrix (D.atom c)) *ᵥ target := by
    intro c
    rw [Matrix.smul_mulVec, atomMatrix, vecMulVec_mulVec_eq, smul_smul]
  rw [dependencyMap_apply, Finset.sum_congr rfl fun c _ => hterm c, ← Matrix.sum_mulVec,
    D.isParseval, Matrix.one_mulVec]

/-- The co-dependency map: a probe of the dual to the dependency of the design it
names.  `Gtz.sum_weightedCoReading_smul_atom` says it lands in the kernel. -/
noncomputable def coDependencyMap (N : NaimarkDual D r) : (Fin r → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun probe := fun c => D.weight c * (N.co c ⬝ᵥ probe)
  map_add' x y := by
    funext c
    simp only [Pi.add_apply, dotProduct_add]
    ring
  map_smul' a x := by
    funext c
    simp only [Pi.smul_apply, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem coDependencyMap_apply (N : NaimarkDual D r) (probe : Fin r → ℝ) (c : Fin m) :
    coDependencyMap N probe c = D.weight c * (N.co c ⬝ᵥ probe) := rfl

/-- **THE CO-DEPENDENCY MAP IS INJECTIVE.**  A vector in its kernel is annihilated by
every dual atom, and the dual Parseval law makes that vector zero. -/
theorem coDependencyMap_injective (N : NaimarkDual D r) :
    Function.Injective (coDependencyMap N) := by
  rw [← LinearMap.ker_eq_bot]
  refine (Submodule.eq_bot_iff _).mpr fun probe hprobe => ?_
  by_contra hne
  obtain ⟨live, hlive⟩ := exists_co_dotProduct_ne_zero N hne
  rw [LinearMap.mem_ker] at hprobe
  have hzero : D.weight live * (N.co live ⬝ᵥ probe) = 0 := by
    have := congrFun hprobe live
    simpa using this
  rcases mul_eq_zero.mp hzero with hw | hread
  · exact absurd hw (D.weight_pos live).ne'
  · exact hlive hread

/-- The image of the co-dependency map sits inside the dependency space. -/
theorem range_coDependencyMap_le_ker (N : NaimarkDual D r) :
    LinearMap.range (coDependencyMap N) ≤ LinearMap.ker (dependencyMap D) := by
  rintro dep ⟨probe, rfl⟩
  rw [LinearMap.mem_ker, dependencyMap_apply]
  exact sum_weightedCoReading_smul_atom N probe

/-- **THE DUAL ATOMS FILL THE DEPENDENCY SPACE.**  The dependency space has dimension
`size - rank`, the co-dependency map is injective from a space of exactly that
dimension, and its image lies inside.  So the image is the whole space. -/
theorem range_coDependencyMap_eq_ker (N : NaimarkDual D r) :
    LinearMap.range (coDependencyMap N) = LinearMap.ker (dependencyMap D) := by
  have hrankAdd := N.rankAdd
  have hsurj : LinearMap.range (dependencyMap D) = ⊤ :=
    LinearMap.range_eq_top.mpr (dependencyMap_surjective D)
  have hnullity := LinearMap.finrank_range_add_finrank_ker (dependencyMap D)
  have hdomain : Module.finrank ℝ (Fin m → ℝ) = m := by simp
  have hcodomain : Module.finrank ℝ (Fin k → ℝ) = k := by simp
  have hrangeTop : Module.finrank ℝ (LinearMap.range (dependencyMap D)) = k := by
    rw [hsurj, finrank_top, hcodomain]
  have hkerDim : Module.finrank ℝ (LinearMap.ker (dependencyMap D)) = r := by
    rw [hdomain, hrangeTop] at hnullity
    omega
  have hrangeCo : Module.finrank ℝ (LinearMap.range (coDependencyMap N)) = r := by
    rw [LinearMap.finrank_range_of_inj (coDependencyMap_injective N)]
    simp
  exact Submodule.eq_of_le_of_finrank_eq (range_coDependencyMap_le_ker N)
    (by rw [hrangeCo, hkerDim])

/-- **A PARALLEL PAIR IS A FLAT OF THE DUAL.**  The converse of Part 3, at every
rank, every size and every weight. -/
theorem exists_coFlat_of_hasParallelPair (N : NaimarkDual D r) (hpair : HasParallelPair D) :
    ∃ (probe : Fin r → ℝ) (first second : Fin m), probe ≠ 0 ∧ first ≠ second
      ∧ ∀ c : Fin m, c ≠ first → c ≠ second → N.co c ⬝ᵥ probe = 0 := by
  obtain ⟨dep, first, second, hne, hdepNe, hsupport, hsum⟩ :=
    (hasParallelPair_iff_hasSparseDependency D).mp hpair
  have hmem : dep ∈ LinearMap.ker (dependencyMap D) := by
    rw [LinearMap.mem_ker, dependencyMap_apply]
    exact hsum
  rw [← range_coDependencyMap_eq_ker N] at hmem
  obtain ⟨probe, hprobe⟩ := hmem
  refine ⟨probe, first, second, ?_, hne, ?_⟩
  · intro hzero
    rw [hzero, map_zero] at hprobe
    exact hdepNe hprobe.symm
  · intro c hfirst hsecond
    have hc := congrFun hprobe c
    rw [coDependencyMap_apply, hsupport c hfirst hsecond] at hc
    rcases mul_eq_zero.mp hc with hw | hread
    · exact absurd hw (D.weight_pos c).ne'
    · exact hread

/-- **THE GALE COCIRCUIT DICTIONARY**, at every rank, every size and every weight: a
design has a parallel pair exactly when one nonzero vector annihilates all but two
of its dual atoms.

The campaign carried this only at `(6,3)`, only in bracket vocabulary, and only
through the fifteen-pairs-to-twenty-quadruples bijection of that one cell. -/
theorem hasParallelPair_iff_exists_coFlat (N : NaimarkDual D r) :
    HasParallelPair D
      ↔ ∃ (probe : Fin r → ℝ) (first second : Fin m), probe ≠ 0 ∧ first ≠ second
          ∧ ∀ c : Fin m, c ≠ first → c ≠ second → N.co c ⬝ᵥ probe = 0 := by
  refine ⟨exists_coFlat_of_hasParallelPair N, ?_⟩
  rintro ⟨probe, first, second, hprobe, hne, hflat⟩
  exact hasParallelPair_of_coFlat N hprobe hne hflat

/-- A flat of the atoms of `D`, read through the congruence, is a flat of the dual
atoms that `Gtz.sharpNaimarkDual` supplies for the sharp design. -/
theorem exists_flat_of_sharpCoAtom_flat (D : WeightedDesign m k) (hm : 2 ≤ m)
    (congruence : Matrix (Fin k) (Fin k) ℝ) {probe : Fin k → ℝ} {first second : Fin m}
    (hflat : ∀ c : Fin m, c ≠ first → c ≠ second → sharpCoAtom D congruence c ⬝ᵥ probe = 0) :
    ∀ c : Fin m, c ≠ first → c ≠ second → D.atom c ⬝ᵥ (congruence *ᵥ probe) = 0 := by
  intro c hfirst hsecond
  have hread := hflat c hfirst hsecond
  rw [sharpCoAtom, smul_dotProduct, smul_eq_mul,
    dotProduct_mulVec_transpose congruence (D.atom c) probe] at hread
  rcases mul_eq_zero.mp hread with hscale | hzero
  · exact absurd hscale (coSharpScale_pos D hm c).ne'
  · exact hzero

/-- **THE SHARP DICTIONARY AT EVERY RANK.**  The sharp design has a parallel pair
exactly when one nonzero vector annihilates all but two of the ATOMS.

`Gtz.fourCoplanar_iff_crossNormSq_naimarkSharpAtom` is the `(6,3)` instance, where
`size - 2 = 4` and a hyperplane of `ℝ^3` is a plane. -/
theorem hasParallelPair_naimarkSharpDesign_iff_exists_flat {N : NaimarkDual D r}
    (F : SharpFrame N) (hm : 2 ≤ m) :
    HasParallelPair (naimarkSharpDesign F hm)
      ↔ ∃ (probe : Fin k → ℝ) (first second : Fin m), probe ≠ 0 ∧ first ≠ second
          ∧ ∀ c : Fin m, c ≠ first → c ≠ second → D.atom c ⬝ᵥ probe = 0 := by
  refine ⟨fun hpair => ?_, ?_⟩
  · obtain ⟨congruence, hunit, hcongr⟩ := exists_congruence_to_one (posDef_totalGap D hm)
    obtain ⟨probe, first, second, hprobe, hne, hflat⟩ :=
      exists_coFlat_of_hasParallelPair (sharpNaimarkDual F hm congruence hcongr) hpair
    exact ⟨congruence *ᵥ probe, first, second,
      mulVec_ne_zero_of_isUnit_det hunit hprobe, hne,
      exists_flat_of_sharpCoAtom_flat D hm congruence hflat⟩
  · rintro ⟨probe, first, second, hprobe, hne, hflat⟩
    exact hasParallelPair_naimarkSharpDesign_of_flat F hm hprobe hne hflat

/-! ## Part 11 -- the hinge and the co-hinge are the same statement, one cell across

With both directions of the exchange the reduction of Part 4 becomes an
equivalence.  That is what makes the reading of the band's endpoint a theorem
rather than a picture: the duality carries the hinge at `(size, rank)` EXACTLY
onto the co-hinge at `(size, size - rank)`, and at `size = 2 * rank` those are the
same cell. -/

/-- **THE HINGE IS THE CO-HINGE ONE CELL ACROSS.**  At every rank, every corank and
every size. -/
theorem coHingeHoldsAtSize_iff_hingeHoldsAtSize {size rank corank : ℕ}
    (hsum : rank + corank = size) (hsize : 2 ≤ size) :
    CoHingeHoldsAtSize size corank ↔ HingeHoldsAtSize size rank := by
  refine ⟨hingeHoldsAtSize_of_coHingeHoldsAtSize hsum hsize, fun hhinge E htie => ?_⟩
  obtain ⟨N⟩ := exists_naimarkDual E (by omega : corank + rank = size)
  obtain ⟨F⟩ := exists_sharpFrame N hsize
  have hsharpTie : IsTie (naimarkSharpDesign F hsize) :=
    isTie_naimarkSharpDesign_of_isTie F hsize htie
  exact (hasParallelPair_naimarkSharpDesign_iff_exists_flat F hsize).mp
    (hhinge _ hsharpTie)

/-- **THE SELF-DUAL READING.**  At `size = 2 * rank` the co-hinge and the hinge are two
readings of ONE cell, so the duality is an endomorphism of the statement and buys
no reduction.  This is the exact obstruction at the band's lower endpoint. -/
theorem coHingeHoldsAtSize_iff_hingeHoldsAtSize_selfDual {rank : ℕ} (hrank : 1 ≤ rank) :
    CoHingeHoldsAtSize (2 * rank) rank ↔ HingeHoldsAtSize (2 * rank) rank :=
  coHingeHoldsAtSize_iff_hingeHoldsAtSize (by omega) (by omega)

/-- The first band cell of rank four, as an equivalence. -/
theorem coHingeHoldsAtSize_eight_four_iff : CoHingeHoldsAtSize 8 4 ↔ HingeHoldsAtSize 8 4 :=
  coHingeHoldsAtSize_iff_hingeHoldsAtSize (by norm_num) (by norm_num)

/-- The second band cell of rank four transports to rank FIVE, so the duality
raises the rank there. -/
theorem coHingeHoldsAtSize_nine_five_iff : CoHingeHoldsAtSize 9 5 ↔ HingeHoldsAtSize 9 4 :=
  coHingeHoldsAtSize_iff_hingeHoldsAtSize (by norm_num) (by norm_num)

/-- The threshold cell of rank four transports to rank SIX. -/
theorem coHingeHoldsAtSize_ten_six_iff : CoHingeHoldsAtSize 10 6 ↔ HingeHoldsAtSize 10 4 :=
  coHingeHoldsAtSize_iff_hingeHoldsAtSize (by norm_num) (by norm_num)

/-- The threshold cell of rank three is self-dual, so the equivalence closes on
itself there too. -/
theorem coHingeHoldsAtSize_six_three_iff : CoHingeHoldsAtSize 6 3 ↔ HingeHoldsAtSize 6 3 :=
  coHingeHoldsAtSize_iff_hingeHoldsAtSize (by norm_num) (by norm_num)

/-- **THE DUALITY DESCENDS THE HINGE NOWHERE IN THE BAND.**  Inside the band
`2 * rank ≤ size`, the target cell of the transport has corank at most the rank,
so the transport never lowers the rank.  Below the band it does, and the hinge is
false there (`Gtz.not_hingeHoldsAtSize_succ_rank`); at `size = 2 * rank` it is an
endomorphism; above, it raises the rank. -/
theorem corank_le_rank_of_two_mul_le {size rank : ℕ} (hband : 2 * rank ≤ size) :
    rank ≤ size - rank := by omega

end Gtz
