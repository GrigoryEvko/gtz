import Gtz.Wave.PairDefectLaw

/-!
# The share-weight law at a minimum-weight label

`Gtz.ShareWeightLawSixThree` asks that `atomShare D c + D.weight c < 1` at every
label of every primitive `(6,3)` tie.  This module proves the law at every label
of minimal weight, from the landed five-set share law: the floor `tau = t_p`
satisfies the floor hypothesis at the other five labels exactly when `p` has
minimal weight, and the five-set law returns `t_p < 1 - atomShare D p`.

The general law stays open, and the sharp-share check of 2026-08-28 records the
exact reason.  The sharp share of a label is the leverage score of the
reweighted Gale dual, with row weights `t_c^2 / (1 - t_c)`, while the share
defect `1 - atomShare` is the leverage score of the same rows at weights `t_c`.
The two totals are three.  At the fixture `Gtz.nonUniformLeverageTieDesign` the
sharp shares are `7/27` at the heavy atoms and `20/27` at the light atoms,
against share defects `8/27` and `19/27`.  So the landed sharp heaviness is
neither stronger nor weaker than the law pointwise, and the surplus side is the
proportionally heavy-weight side, which is where the measured escape violates
the law.  No spectral estimate of the sharp share reaches the law away from a
minimal label.
-/

namespace Gtz

/-- **THE SHARE-WEIGHT LAW AT A MINIMUM-WEIGHT LABEL.**  At a primitive `(6,3)`
tie, a label of minimal weight has `atomShare + weight < 1`.  The five-set share
law fires at the floor `tau = t_p`, because minimality supplies the floor at the
other five labels. -/
theorem atomShare_add_weight_lt_one_of_forall_weight_le
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    {p : Fin 6} (hmin : ∀ c : Fin 6, D.weight p ≤ D.weight c) :
    atomShare D p + D.weight p < 1 := by
  have hfloor : ∀ c : Fin 6, c ≠ p → D.weight p ≤ D.weight c := fun c _ => hmin c
  have hlaw := weightFloor_lt_one_sub_atomShare_of_isPrimitiveDesign_of_isTie
    D hprimitive htie p hfloor
  linarith

/-- **SOME LABEL SATISFIES THE SHARE-WEIGHT LAW.**  Every primitive `(6,3)` tie
has a label with `atomShare + weight < 1`, because a minimal weight exists over
the six labels. -/
theorem exists_atomShare_add_weight_lt_one
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D) :
    ∃ p : Fin 6, atomShare D p + D.weight p < 1 := by
  obtain ⟨p, -, hmin⟩ :=
    Finset.exists_min_image Finset.univ D.weight ⟨0, Finset.mem_univ 0⟩
  exact ⟨p, atomShare_add_weight_lt_one_of_forall_weight_le D hprimitive htie
    fun c => hmin c (Finset.mem_univ c)⟩

end Gtz
