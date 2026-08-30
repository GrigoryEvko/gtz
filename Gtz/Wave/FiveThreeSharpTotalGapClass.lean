/-
# The sharp rank-two total gap is the canonical one-plus-two-plus-two gap

After the canonical `(1,2,2)` relabeling, members of each two-atom class have
the same atom matrix.  Therefore the unweighted total gap of the actual sharp
design is exactly

```
  A(alpha) + 2 A(beta) + 2 A(gamma) - I.
```

This weld lets the class-level inverse-reading formulas apply to the named
sharp design without a coordinate model.
-/
import Gtz.Wave.RankTwoClassTotalGapReading
import Gtz.Wave.SelectionCanonicalClassData

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- **THE ACTUAL `(1,2,2)` TOTAL GAP IS THE CANONICAL CLASS GAP.** -/
theorem totalGap_eq_selectionClassTotalGap_of_twoTwoOne
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    totalGap design = selectionClassTotalGap
      (design.atom (relabel 0)) (design.atom (relabel 1))
      (design.atom (relabel 3)) := by
  obtain ⟨hbetaMatrix, hgammaMatrix⟩ :=
    selectionPairClasses_atomMatrix_eq design htie relabel hbeta hgamma
  have hsum :
      ∑ label : Fin 5, atomMatrix (design.atom label)
        = ∑ slot : Fin 5, atomMatrix (design.atom (relabel slot)) := by
    exact (Equiv.sum_comp relabel
      (fun label => atomMatrix (design.atom label))).symm
  rw [totalGap, subsetSum, hsum, Fin.sum_univ_five,
    hbetaMatrix, hgammaMatrix]
  simp only [selectionClassTotalGap]
  module

/-- The canonical class gap is invertible at every rank-two design of at least
two atoms, because it is the actual positive-definite total gap. -/
theorem isUnit_det_selectionClassTotalGap_of_twoTwoOne
    (design : WeightedDesign 5 2) (htie : IsTie design)
    (relabel : Equiv.Perm (Fin 5))
    (hbeta : tieClass design (relabel 1) = {relabel 1, relabel 2})
    (hgamma : tieClass design (relabel 3) = {relabel 3, relabel 4}) :
    IsUnit (selectionClassTotalGap
      (design.atom (relabel 0)) (design.atom (relabel 1))
      (design.atom (relabel 3))).det := by
  rw [← totalGap_eq_selectionClassTotalGap_of_twoTwoOne
    design htie relabel hbeta hgamma]
  exact isUnit_det_totalGap design (by norm_num)

end Gtz
