/-
# The class `55`: the class statement, its pinned target and its share structure

The class `55` is the orbit of the link word `55` (`Gtz.linkWordOf`) under relabelling. The
type-D uniform split tie `Gtz.splitTieDDesign` has the word `620`, and it is in this class.

## The class statement and the pinned target

The class statement at `55` is `Gtz.BlockedClassDominatorStatement 55`. The share budget law
removes the blocked hypothesis (`Gtz.classDominatorStatement_iff_blocked`). The pinned target of
the class is `Gtz.NoPrimitivePinnedTieOnClass 55`. The target includes only primitive ties,
because a pinned tie with a parallel pair does not exist
(`Gtz.not_dominatorsPinnedAt_of_isTie_sixThree_of_parallel`).

`Gtz.classFiftyFiveBlockedDominator_of_noPinnedTie`: the pinned target gives the blocked class
statement. `Gtz.noPinnedTieOnClassFiftyFive_of_noPinnedTieAt`: if no `(6,3)` tie is pinned, then
the pinned target of the class is true.

## The share structure

The representative `55` has two fully coherent edges, `{0, 5}` and `{3, 4}`, and one fully
incoherent edge, `{1, 2}` (`Gtz.isFullyCoherentEdge_representatives_iff`,
`Gtz.isFullyIncoherentEdge_representatives_iff`). `Gtz.classFiftyFive_share_structure`: at a
design of the class with fifteen nonzero pairings, the share sum of each fully coherent edge is
less than one. The share sum of the fully incoherent edge is more than one.
-/
import Mathlib
import Gtz.ClassLayer.LinkClassReduction
import Gtz.Quantitative.TwoGraphCollision
import Gtz.Reduction.BranchTransferConstants

namespace Gtz

/-! ## 1. The class statement from the pinned target -/

/-- **THE BLOCKED CLASS STATEMENT AT `55` FROM THE PINNED TARGET.** The hypothesis is that no
primitive tie of the class `55` with fifteen nonzero pairings is pinned. Then each blocked design
of the class with fifteen nonzero pairings has a dominating triple. -/
theorem classFiftyFiveBlockedDominator_of_noPinnedTie (hpin : NoPrimitivePinnedTieOnClass 55) :
    BlockedClassDominatorStatement 55 :=
  (classDominatorStatement_iff_blocked 55).mp
    (classDominatorStatement_of_noPrimitivePinnedTieOnClass 55 hpin)

/-- **THE PINNED TARGET AT `55` FROM THE ABSENCE OF PINNED TIES.** If no `(6,3)` tie is pinned,
then no primitive tie of the class `55` is pinned. The conjecture gives the hypothesis
(`Gtz.noPinnedTieAt_six_three_of_gtzWeighted`). -/
theorem noPinnedTieOnClassFiftyFive_of_noPinnedTieAt (hnone : NoPinnedTieAt 6 3) :
    NoPrimitivePinnedTieOnClass 55 :=
  fun D htie _ _ _ x => hnone D htie x

/-! ## 2. The share structure of the class -/

/-- The parity of a triple at a design with the link word `55`, read from the word. -/
private theorem tripleParity_of_word_fiftyFive (E : WeightedDesign 6 3)
    (hword : linkWordOf E = 55) (a b c : Fin 6) :
    tripleParity E a b c = if sectorIncoherent 55 a b c then -1 else 1 := by
  have hdict := sectorIncoherent_linkWordOf E a b c
  rw [hword] at hdict
  rcases tripleParity_eq_one_or_neg_one E a b c with hone | hneg
  · rw [hone] at hdict ⊢
    rw [hdict]
    norm_num
  · rw [hneg] at hdict ⊢
    rw [hdict]
    norm_num

/-- **THE SHARE STRUCTURE OF THE CLASS `55`.** The design has fifteen nonzero pairings, and its
relabelling by `σ` has the link word `55`. Then the two fully coherent edges `{σ 0, σ 5}` and
`{σ 3, σ 4}` have share sums less than one. The fully incoherent edge `{σ 1, σ 2}` has a share
sum more than one. The proof applies the edge laws
`Gtz.atomShare_add_atomShare_lt_one_of_coherentEdge` and
`Gtz.one_lt_atomShare_add_atomShare_of_incoherentEdge` to the relabelled design. -/
theorem classFiftyFive_share_structure (D : WeightedDesign 6 3)
    (hne : ∀ c d : Fin 6, c ≠ d → atomPairing D c d ≠ 0) (σ : Equiv.Perm (Fin 6))
    (hσ : linkWordOf (relabelDesign D σ) = 55) :
    atomShare D (σ 0) + atomShare D (σ 5) < 1
      ∧ atomShare D (σ 3) + atomShare D (σ 4) < 1
      ∧ 1 < atomShare D (σ 1) + atomShare D (σ 2) := by
  set E := relabelDesign D σ with hE
  have hneE : ∀ first second : Fin 6, first ≠ second → atomPairing E first second ≠ 0 := by
    intro first second hfs
    rw [hE, atomPairing_relabelDesign]
    exact hne _ _ (fun h => hfs (σ.injective h))
  have hpar := tripleParity_of_word_fiftyFive E hσ
  have hshare : ∀ i : Fin 6, atomShare E i = atomShare D (σ i) := fun i => rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := atomShare_add_atomShare_lt_one_of_coherentEdge E hneE (edgeFirst := 0)
      (edgeSecond := 5) (by decide) (fun other h0 h5 => by
        have hbit : sectorIncoherent 55 0 5 other = false := by
          revert other; decide
        rw [hpar, hbit]; norm_num)
    rwa [hshare, hshare] at h
  · have h := atomShare_add_atomShare_lt_one_of_coherentEdge E hneE (edgeFirst := 3)
      (edgeSecond := 4) (by decide) (fun other h3 h4 => by
        have hbit : sectorIncoherent 55 3 4 other = false := by
          revert other; decide
        rw [hpar, hbit]; norm_num)
    rwa [hshare, hshare] at h
  · have h := one_lt_atomShare_add_atomShare_of_incoherentEdge E hneE (edgeFirst := 1)
      (edgeSecond := 2) (by decide) (fun other h1 h2 => by
        have hbit : sectorIncoherent 55 1 2 other = true := by
          revert other; decide
        rw [hpar, hbit]; norm_num)
    rwa [hshare, hshare] at h

end Gtz
