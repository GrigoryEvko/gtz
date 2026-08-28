/-
# The disjoint isolator sign is the atom-only Cramer-weight sign

At a primitive six-atom tie the isolating quadric of a label is unique.  Its
pairing with a complementary subset gap is already fixed by Parseval:

  `tr(F_i (S_C-I)) = -t_i` for `i ∉ C`.

So the disjoint endgame is not to construct another isolator.  Its geometric
content is to force the atom-determined Cramer coordinate of some label to be
nonpositive from the eighteen mixed refusals.

`Gtz.weight_mul_det_veroneseGrid` is the division-free Cramer law

  `t_i det V = Delta_i`,

where `V` is the six-row Veronese grid and `Delta_i` is its `i`-th weight
minor.  Combining it with the isolator pairing gives the exact polynomial
bridge

  `(det V)^2 tr(F_i(S_C-I)) = - det V Delta_i`.

Off the conic locus (`det V != 0`), nonnegative isolator pairing is therefore
equivalent to `det V * Delta_i <= 0`.  At a primitive tie the latter is
impossible: stress-freeness and positive weights make all six products
strictly positive.  This module lands that corrected final interface.
-/
import Gtz.Wave.DisjointWeightTrace
import Gtz.Wave.VeroneseWeightElimination
import Gtz.Wave.TieStratumClassification

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix Finset

/-- **THE POLYNOMIAL BRIDGE FROM AN ISOLATOR PAIRING TO A CRAMER WEIGHT.**
No tie, primitivity, or stress-freeness is used. -/
theorem sq_det_veroneseGrid_mul_isolator_subsetGap_pairing_eq
    (D : WeightedDesign 6 3) (isolated : Fin 6) (C : Finset (Fin 6))
    (houtside : isolated ∉ C) (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hread : ∀ label : Fin 6,
      D.atom label ⬝ᵥ (form *ᵥ D.atom label)
        = if label = isolated then 1 else 0) :
    (veroneseGrid D.atom).det ^ 2
        * Matrix.trace (form * (subsetSum D C - 1))
      = -(veroneseGrid D.atom).det
          * veroneseWeightMinor D.atom isolated := by
  rw [trace_mul_subsetGap_eq_neg_weight_of_isolating_quadric
      D isolated C houtside form hread,
    ← weight_mul_det_veroneseGrid D isolated]
  ring

/-- **THE ISOLATOR SIGN AND THE ATOM-ONLY CRAMER SIGN ARE EQUIVALENT OFF THE
CONIC LOCUS.** -/
theorem isolator_subsetGap_pairing_nonneg_iff_cramerWeightProduct_nonpos
    (D : WeightedDesign 6 3) (isolated : Fin 6) (C : Finset (Fin 6))
    (houtside : isolated ∉ C) (form : Matrix (Fin 3) (Fin 3) ℝ)
    (hread : ∀ label : Fin 6,
      D.atom label ⬝ᵥ (form *ᵥ D.atom label)
        = if label = isolated then 1 else 0)
    (hdet : (veroneseGrid D.atom).det ≠ 0) :
    0 ≤ Matrix.trace (form * (subsetSum D C - 1))
      ↔ (veroneseGrid D.atom).det * veroneseWeightMinor D.atom isolated ≤ 0 := by
  have hidentity := sq_det_veroneseGrid_mul_isolator_subsetGap_pairing_eq
    D isolated C houtside form hread
  have hsq : 0 < (veroneseGrid D.atom).det ^ 2 := sq_pos_of_ne_zero hdet
  constructor <;> intro hsign <;> nlinarith

/-- **EVERY ATOM-ONLY CRAMER WEIGHT PRODUCT IS STRICTLY POSITIVE AT A
PRIMITIVE TIE.** -/
theorem det_mul_veroneseWeightMinor_pos_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (label : Fin 6) :
    0 < (veroneseGrid D.atom).det * veroneseWeightMinor D.atom label := by
  exact det_mul_veroneseWeightMinor_pos D
    (isStressFreeDesign_of_isPrimitiveDesign_of_isTie D hprimitive htie) label

/-- **THE ATOM-ONLY CRAMER-SIGN CONSUMER.**  To kill the disjoint branch it
now suffices to force one Cramer product nonpositive from the atom geometry. -/
theorem false_of_cramerWeightProduct_nonpos_of_isPrimitiveDesign_of_isTie
    (D : WeightedDesign 6 3) (hprimitive : IsPrimitiveDesign D) (htie : IsTie D)
    (label : Fin 6)
    (hnonpos : (veroneseGrid D.atom).det * veroneseWeightMinor D.atom label ≤ 0) :
    False := by
  linarith [det_mul_veroneseWeightMinor_pos_of_isPrimitiveDesign_of_isTie
    D hprimitive htie label]

end Gtz
