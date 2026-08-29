/-
# Sharp transport of the private triple and its lighter weight

For complementary triples in the self-dual `(6,3)` cell, the Naimark bracket
law transports independence through the named sharp design.  Together with
the unchanged weights, this is the low-level input for orienting a shared-pair
coexistence so that its erased private atom is the lighter one.
-/
import Gtz.Wave.ComplementVolumeRowLaw
import Gtz.Wave.PrimitiveTieSharpTransport
import Gtz.Wave.PrimitiveTiePackage
import Gtz.Wave.PairMinorTarget
import Gtz.Wave.TieSignLaw
import Gtz.Wave.CoexistenceReduction
import Gtz.Wave.ProjectionTaxLaw
import Gtz.Design.LineBranchLineFreeCoordinates
import Gtz.Design.RigidityBridge
import Gtz.Reduction.PolarDeletionWhitening

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

open Matrix

/-- **COMPLEMENTARY INDEPENDENCE SURVIVES THE NAMED SHARP DESIGN.**  If one
triple of a `(6,3)` design is independent, then the complementary triple of
the sharp design is independent. -/
theorem tripleBracket_naimarkSharp_compl_ne_zero
    (D : WeightedDesign 6 3) (N : NaimarkDual D 3) (F : SharpFrame N)
    (hsix : (2 : ℕ) ≤ 6)
    {a b e w f g : Fin 6}
    (hpart : Function.Bijective
      (Sum.elim ![a, b, e] ![w, f, g]))
    (hbr : tripleBracket (D.atom a) (D.atom b) (D.atom e) ≠ 0) :
    tripleBracket ((naimarkSharpDesign F hsix).atom w)
      ((naimarkSharpDesign F hsix).atom f)
      ((naimarkSharpDesign F hsix).atom g) ≠ 0 := by
  have hlaw := naimark_bracket_law N ![a, b, e] ![w, f, g] hpart
  rw [det_naimarkGram_triple, det_naimarkCoGram_triple,
    Fin.prod_univ_three, Fin.prod_univ_three] at hlaw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hlaw
  have hleftWeight :
      D.weight a * D.weight b * D.weight e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (D.weight_pos a).ne' (D.weight_pos b).ne')
      (D.weight_pos e).ne'
  have hleft :
      D.weight a * D.weight b * D.weight e *
        tripleBracket (D.atom a) (D.atom b) (D.atom e) ^ 2 ≠ 0 :=
    mul_ne_zero hleftWeight (pow_ne_zero 2 hbr)
  have hright :
      D.weight w * D.weight f * D.weight g *
        tripleBracket (N.co w) (N.co f) (N.co g) ^ 2 ≠ 0 := by
    rw [← hlaw]
    exact hleft
  have hco : tripleBracket (N.co w) (N.co f) (N.co g) ≠ 0 := by
    intro hzero
    apply hright
    rw [hzero]
    ring
  change tripleBracket (naimarkSharpAtom F w)
    (naimarkSharpAtom F f) (naimarkSharpAtom F g) ≠ 0
  rw [naimarkSharpAtom, naimarkSharpAtom, naimarkSharpAtom,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    tripleBracket_smul_slots, tripleBracket_transpose_mulVec]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (sharpScale_pos D hsix w).ne'
        (sharpScale_pos D hsix f).ne')
      (sharpScale_pos D hsix g).ne')
    (mul_ne_zero hco (isUnit_iff_ne_zero.mp F.unit))

/-- **ONE OF TWO PRIVATE ATOMS HAS WEIGHT AT MOST ONE HALF.**  The sharp
design carries the same weights, so a shared-pair coexistence may be oriented
at the lighter private atom once the complementary coexistence is transported. -/
theorem min_pair_weight_le_half (D : WeightedDesign 6 3)
    {e w : Fin 6} (hew : e ≠ w) :
    min (D.weight e) (D.weight w) ≤ (1 : ℝ) / 2 := by
  have hpair := weight_pair_lt_one D hew (by norm_num)
  have hleft := min_le_left (D.weight e) (D.weight w)
  have hright := min_le_right (D.weight e) (D.weight w)
  linarith

/-- **A SHARED-PAIR COEXISTENCE SWAPS ITS PRIVATE ATOMS UNDER SHARP
DUALITY.**  The complement of the original dominator dominates the sharp
design, while the complement of the independent enemy is again an independent
enemy.  Thus `e` and `w` exchange their private roles. -/
theorem sharedPair_private_swap_naimarkSharp
    (hpositive : PairMinorPositiveSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hsix : (2 : ℕ) ≤ 6)
    {a b e w f g : Fin 6}
    (hwf : w ≠ f) (hwg : w ≠ g) (hfg : f ≠ g)
    (hpartEnemy : Function.Bijective
      (Sum.elim ![a, b, e] ![w, f, g]))
    (hpartDominator : Function.Bijective
      (Sum.elim ![a, b, w] ![e, f, g]))
    (hbr : tripleBracket (D.atom a) (D.atom b) (D.atom e) ≠ 0)
    (hneg : (subsetSum D ({a, b, e} : Finset (Fin 6)) - 1).det < 0)
    (hdom : Dominates D ({a, b, w} : Finset (Fin 6))) :
    Dominates (naimarkSharpDesign F hsix) ({e, f, g} : Finset (Fin 6))
      ∧ tripleBracket ((naimarkSharpDesign F hsix).atom w)
          ((naimarkSharpDesign F hsix).atom f)
          ((naimarkSharpDesign F hsix).atom g) ≠ 0
      ∧ (subsetSum (naimarkSharpDesign F hsix) ({w, f, g} : Finset (Fin 6))
          - 1).det < 0 := by
  let sharp := naimarkSharpDesign F hsix
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie F hsix htie
  have hprimSharp : IsPrimitiveDesign sharp :=
    isPrimitiveDesign_naimarkSharpDesign_of_isPrimitiveDesign_of_isTie
      D N F hsix hprim htie
  have hstrictSharp := hpositive sharp htieSharp hprimSharp
  have hdomImage : Dominates D (Finset.image ![a, b, w] Finset.univ) := by
    simpa only [image_tripleSlots] using hdom
  have hdomSharpImage :
      Dominates sharp (Finset.image ![e, f, g] Finset.univ) :=
    (dominates_iff_dominates_naimarkSharpDesign_compl
      F hsix ![a, b, w] ![e, f, g] hpartDominator).mp hdomImage
  have hdomSharp : Dominates sharp ({e, f, g} : Finset (Fin 6)) := by
    simpa only [image_tripleSlots] using hdomSharpImage
  have hbrSharp : tripleBracket (sharp.atom w) (sharp.atom f) (sharp.atom g) ≠ 0 :=
    tripleBracket_naimarkSharp_compl_ne_zero D N F hsix hpartEnemy hbr
  have hnotDomSharp : ¬ Dominates sharp ({w, f, g} : Finset (Fin 6)) := by
    intro hdomSharpEnemy
    have hdomSharpEnemyImage :
        Dominates sharp (Finset.image ![w, f, g] Finset.univ) := by
      simpa only [image_tripleSlots] using hdomSharpEnemy
    have hdomBackImage : Dominates D (Finset.image ![a, b, e] Finset.univ) :=
      (dominates_iff_dominates_naimarkSharpDesign_compl
        F hsix ![a, b, e] ![w, f, g] hpartEnemy).mpr hdomSharpEnemyImage
    have hdomBack : Dominates D ({a, b, e} : Finset (Fin 6)) := by
      simpa only [image_tripleSlots] using hdomBackImage
    exact (not_lt_of_ge hdomBack.det_nonneg) hneg
  have hnegSharp :
      (subsetSum sharp ({w, f, g} : Finset (Fin 6)) - 1).det < 0 := by
    rcases triple_trichotomy_of_isTie_of_pairGapMinor_pos
        sharp htieSharp hprimSharp hstrictSharp hwf hwg hfg with
      hdomCase | ⟨hnegCase, -⟩ | hdepCase
    · exact False.elim (hnotDomSharp hdomCase)
    · exact hnegCase
    · exact False.elim (hbrSharp hdepCase)
  exact ⟨hdomSharp, hbrSharp, hnegSharp⟩

/-- **ORIENT TARGET A AT A PRIVATE ATOM OF WEIGHT AT MOST ONE HALF.**  If the
original enemy-private atom is not the lighter one, sharp duality supplies the
swapped coexistence whose enemy-private atom is the original dominator-private
atom. -/
theorem private_weight_le_half_or_sharp_swapped
    (hpositive : PairMinorPositiveSixThree)
    (D : WeightedDesign 6 3) (htie : IsTie D) (hprim : IsPrimitiveDesign D)
    (N : NaimarkDual D 3) (F : SharpFrame N) (hsix : (2 : ℕ) ≤ 6)
    {a b e w f g : Fin 6} (hew : e ≠ w)
    (hwf : w ≠ f) (hwg : w ≠ g) (hfg : f ≠ g)
    (hpartEnemy : Function.Bijective
      (Sum.elim ![a, b, e] ![w, f, g]))
    (hpartDominator : Function.Bijective
      (Sum.elim ![a, b, w] ![e, f, g]))
    (hbr : tripleBracket (D.atom a) (D.atom b) (D.atom e) ≠ 0)
    (hneg : (subsetSum D ({a, b, e} : Finset (Fin 6)) - 1).det < 0)
    (hdom : Dominates D ({a, b, w} : Finset (Fin 6))) :
    D.weight e ≤ (1 : ℝ) / 2
      ∨ ((naimarkSharpDesign F hsix).weight w ≤ (1 : ℝ) / 2
        ∧ Dominates (naimarkSharpDesign F hsix) ({e, f, g} : Finset (Fin 6))
        ∧ tripleBracket ((naimarkSharpDesign F hsix).atom w)
            ((naimarkSharpDesign F hsix).atom f)
            ((naimarkSharpDesign F hsix).atom g) ≠ 0
        ∧ (subsetSum (naimarkSharpDesign F hsix) ({w, f, g} : Finset (Fin 6))
            - 1).det < 0) := by
  have hhalf := min_pair_weight_le_half D hew
  rcases le_total (D.weight e) (D.weight w) with hle | hle
  · left
    rw [min_eq_left hle] at hhalf
    exact hhalf
  · right
    rw [min_eq_right hle] at hhalf
    have hswap := sharedPair_private_swap_naimarkSharp
      hpositive D htie hprim N F hsix hwf hwg hfg hpartEnemy hpartDominator
      hbr hneg hdom
    exact ⟨by simpa using hhalf, hswap.1, hswap.2.1, hswap.2.2⟩

end Gtz
